import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s41486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1843393) (lf 8560181037701221892104) (lf 57349)) (node (lf 31338833174537) (lf 1008913530189774888) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 7527091322972686172188) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 972862741059141644) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143932939) (lf 3359035) (lf 8560027921910960783380) (lf 42333143932939)) (node (lf 131403384971407) (lf 954873085252239432) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 7527082322370501181480) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 738675561106538518) (lf 7986864231) (lf 7986864231))) (node (node (lf 1237015) (lf 3482023) (lf 8781541981979301953572) (lf 1237015)) (node (lf 65424633258007) (lf 98966650126366) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 7822320302841473335342) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773485231) (lf 1098969578946330662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 105014031999119) (lf 14228676692) (lf 1099005860212703300) (lf 105014031999119)) (node (lf 1564827) (lf 138550679928886) (lf 1564827) (lf 1564827)) (node (lf 123709622493385) (lf 963886874261880910) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577781943) (lf 1130538760359821392) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3383707) (lf 9076861008551869251592) (lf 872488965)) (node (lf 101716168335497) (lf 864786796906020910) (lf 101716168335497) (lf 101716168335497)) (node (lf 117661167575234) (lf 6420223629252828135454) (lf 117661167575234) (lf 117661167575234)) (node (lf 1843421) (lf 1130494775464869902) (lf 1843421) (lf 1843421))) (node (node (lf 918828892453707914) (lf 3162439) (lf 8560226080294565445652) (lf 918828892453707914)) (node (lf 532527) (lf 1144026463994478659) (lf 532527) (lf 532527)) (node (lf 990906280989769868) (lf 9371864816135868874792) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9076870068535266164902) (lf 1062934734277804054) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117659959222418) (lf 3441021) (lf 9003056033251550101540) (lf 117659959222418)) (node (lf 105015642742935) (lf 109962437656616) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269854716114) (lf 7822284277342989189172) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 893009) (lf 1071957876786708536) (lf 893009) (lf 893009))) (node (node (lf 1351843) (lf 783715955829489692) (lf 8781623070961850581072) (lf 1351843)) (node (lf 8389107765) (lf 139651399532616) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 698136016694919176) (lf 2056413) (lf 2056413)) (node (lf 2007273) (lf 1108013062084804712) (lf 2007273) (lf 2007273)))) (node (node (node (lf 738671712145571973) (lf 3424537) (lf 7969930265536739541004) (lf 738671712145571973)) (node (lf 11611234443) (lf 1135006073083625524) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 9297978755151535980574) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 1130534357884059662) (lf 1876131) (lf 1876131))) (node (node (lf 11678236815) (lf 3408215) (lf 7674674279463350894614) (lf 11678236815)) (node (lf 1482805) (lf 1144030864524427348) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 7822239236948668891180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726091) (lf 1130512369127571492) (lf 15906726091) (lf 15906726091))) (node (node (lf 1261056277933637640) (lf 13087506460) (lf 891813885987291192) (lf 1261056277933637640)) (node (lf 3825655849) (lf 117659287601196) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748167) (lf 9371864823832450269238) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 138004547862596) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99517413499013) (lf 878294296917508126) (lf 9076897092324469669996) (lf 99517413499013)) (node (lf 4362592287) (lf 123159664394326) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 1130512367248523272) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 5534689829625983565832) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13422895236) (lf 3309861) (lf 9002749776382260445198) (lf 13422895236)) (node (lf 103915460010125) (lf 105558351306816) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013001) (lf 6641602578033813061672) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 891797948303196180) (lf 7315693605) (lf 7315693605))) (node (node (lf 5704491029) (lf 3473761) (lf 7969741127546529169444) (lf 5704491029)) (node (lf 101716973625493) (lf 94568469331996) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027423944) (lf 7527082325669036064814) (lf 14027423944) (lf 14027423944)) (node (lf 130307497500845) (lf 828753601303609382) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 85837127663780156267462668) (lf 12885426211) (lf 1044943972181000260) (lf 85837127663780156267462668)) (node (lf 864792845495992488) (lf 105565196386356) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 48934106603593) (lf 9298077857433082495048) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975260727) (lf 1130534361642156102) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100617059377319) (lf 1135014319085289502) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325151) (lf 6641602571436743295004) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 1130538755527983112) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544902529118) (lf 6789149491433807593480) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 9076689871766028861448) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 783720904101576748) (lf 2751766537) (lf 2751766537)) (node (lf 97926090784102505085681668) (lf 7527172387765978988572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 1062934733606715404) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9887797121270128132100) (lf 3375425) (lf 9002758786880050085908) (lf 9887797121270128132100)) (node (lf 131404458745999) (lf 1144024264971190339) (lf 131404458745999) (lf 131404458745999)) (node (lf 42336231399437) (lf 7822239234749645635624) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798631) (lf 1130504671606538262) (lf 7986798631) (lf 7986798631))) (node (node (lf 5838921751) (lf 3162487) (lf 8560226089090658467876) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 112160789856286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 7896125293534955274286) (lf 64327403610133) (lf 64327403610133)) (node (lf 131407344877742) (lf 101165472186424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15101075615) (lf 15033172003) (lf 8560226107782356140102) (lf 15101075615)) (node (lf 2056371) (lf 12885540928) (lf 2056371) (lf 2056371)) (node (lf 1008925627905638600) (lf 9372081013107238862932) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135805189939383) (lf 1130533263338471512) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 6125057699778824273932) (lf 1409392645)) (node (lf 128105521160357) (lf 107214061289518) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 6715389548831227346974) (lf 1646665) (lf 1646665)) (node (lf 1843409) (lf 137998239301646) (lf 1843409) (lf 1843409))) (node (node (lf 43432789794827) (lf 3293511) (lf 9076843000750429503508) (lf 43432789794827)) (node (lf 532521) (lf 117653516173379) (lf 532521) (lf 532521)) (node (lf 1062970472298815628) (lf 7527055302971760164908) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 13282128667113555558440) (lf 1098963531296833558) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3825393685) (lf 3359103) (lf 8560118003799113007142) (lf 3825393685)) (node (lf 7010591510958326464662) (lf 117659019165736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 918833285265195060) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913395) (lf 1130538758749208632) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351717) (lf 878301993364799516) (lf 8781695128555888640080) (lf 1351717)) (node (lf 12953559221) (lf 123158993305676) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 698140414741495816) (lf 2056415) (lf 2056415)) (node (lf 16443580601) (lf 1099008061853302892) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 9076842996352382992396) (lf 4764803079)) (node (lf 15771984011) (lf 1144013269854871604) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 7822320294045380313118) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 1130538755930636302) (lf 1892515) (lf 1892515))) (node (node (lf 82814444134824463330082835) (lf 3211609) (lf 7674737329858134196246) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 1135024766928781398) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465229) (lf 7527172396562072010796) (lf 5436465229) (lf 5436465229)) (node (lf 9224444023324234301610) (lf 1130517866685792292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 253979) (lf 11274838056) (lf 7674737348549831868472) (lf 253979)) (node (lf 4362543145) (lf 98967723868206) (lf 4362543145) (lf 4362543145)) (node (lf 135804250415255) (lf 918839882334961728) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662517) (lf 138005084799044) (lf 16443662517) (lf 16443662517))) (node (node (lf 8412526040113757855906) (lf 810734798842003486) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341879) (lf 139653010145376) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 972862740790706184) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 7674512142180183867400) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1138699) (lf 3227943) (lf 8781587005880947834894) (lf 1138699)) (node (lf 1062952877763674276) (lf 963877535526600768) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 972891882211819656) (lf 7895981175048344272936) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906709733) (lf 972862741596012564) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525670547) (lf 3162467) (lf 7969822192339821985828) (lf 117108525670547)) (node (lf 134702322458773) (lf 105563585773596) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 9297969756748374245422) (lf 1728595) (lf 1728595)) (node (lf 1067481769849749676) (lf 891803996086911014) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14832345229) (lf 13422362659) (lf 1107994367903711300) (lf 14832345229)) (node (lf 1007677) (lf 116560312827956) (lf 1007677) (lf 1007677)) (node (lf 5973401673) (lf 1144024264971239496) (lf 5973401673) (lf 5973401673)) (node (lf 13798732086116386390102) (lf 1130538759688732742) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 819750800968704162) (lf 878296496611885096) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1581247) (lf 6715398554930970476572) (lf 1581247) (lf 1581247)) (node (lf 6510338127) (lf 698140415009931276) (lf 6510338127) (lf 6510338127)) (node (lf 17114783983) (lf 7305739390291907379208) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8781587002582412951560) (lf 1597573)) (node (lf 57727112224777) (lf 864785697394393132) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 7822338307344378200092) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348688) (lf 1098963530625744908) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552835723) (lf 3522881) (lf 891794094777991188) (lf 112711552835723)) (node (lf 1071961176664260750) (lf 954875276826345539) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 900812289685913640) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 891797948437413910) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 3309943) (lf 9076734923155465437220) (lf 47832447049751)) (node (lf 101717107957911) (lf 123155906297886) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 7896161322331974303790) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449976937) (lf 936849887965347896) (lf 7449976937) (lf 7449976937))) (node (node (lf 123158188507292) (lf 16912449603) (lf 8560262136579375169606) (lf 123158188507292)) (node (lf 9224227824150015983770) (lf 138551351017536) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 90170356359204) (lf 778323) (lf 778323)) (node (lf 16577896665) (lf 1108004265991782488) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 7674584201973245181964) (lf 4630683653)) (node (lf 1044936279962468516) (lf 864790095440904244) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 7379481342685233922078) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 1130517865209397262) (lf 942183) (lf 942183))) (node (node (lf 9961593097067773902854) (lf 3490125) (lf 738672806824542230) (lf 9961593097067773902854)) (node (lf 7717969971) (lf 138551552344142) (lf 7717969971) (lf 7717969971)) (node (lf 52232238784527) (lf 7527082324569524437036) (lf 52232238784527) (lf 52232238784527)) (node (lf 15638241481) (lf 1130494776941264932) (lf 15638241481) (lf 15638241481))) (node (node (lf 5973155863) (lf 3473791) (lf 7969885243834116915238) (lf 5973155863)) (node (lf 9076653869361651826838) (lf 95669054717996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 7896161325630509187124) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 114359611818052) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414891845003001860) (lf 918823944650850332) (lf 9003074071839315427408) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 14362001486) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 747682759421771784) (lf 1728667) (lf 1728667)) (node (lf 1777849) (lf 1108015258960576620) (lf 1777849) (lf 1777849)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 6125057700878335901710) (lf 2617434119)) (node (lf 4094009381) (lf 900827140072210486) (lf 4094009381) (lf 4094009381)) (node (lf 57730333745161) (lf 9298077834343338311710) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990819) (lf 1130493676355878932) (lf 1990819) (lf 1990819))) (node (node (lf 12013723795) (lf 3440987) (lf 9076734915458884042774) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 1135030264486920288) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750395977) (lf 7822338316140471222316) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389500973) (lf 1130531060825522212) (lf 8389500973) (lf 8389500973))) (node (node (lf 1302683) (lf 13087637548) (lf 8707800052675719594040) (lf 1302683)) (node (lf 12416639157) (lf 112161863598126) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 9371864829330008408128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547861) (lf 1130517868967493702) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368103) (lf 864777994370547742) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 7526983236581629083676) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 1130531058946473992) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050138345532) (lf 7674521149379438624776) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 80396297311661228071944203) (lf 3162411) (lf 7674521155976508391444) (lf 80396297311661228071944203)) (node (lf 1062952877763625100) (lf 1135012667535679552) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874766045320) (lf 7379481348182792060968) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15906676901) (lf 1062934734143586324) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 3342691) (lf 936838887815807012) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 116558702215196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 7822239238048180518958) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 972868789379727398) (lf 1957999) (lf 1957999))) (node (node (lf 10551960965571011592206) (lf 13690830883) (lf 1071971067906097220) (lf 10551960965571011592206)) (node (lf 94905178124558540946620442) (lf 139650057355316) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 9372081006510169096264) (lf 6510288969) (lf 6510288969)) (node (lf 13798732086115580952630) (lf 1130531063778312272) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1384489) (lf 810740296400142376) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 9371729701549977747484) (lf 1597507) (lf 1597507)) (node (lf 8523604055) (lf 1130494775330652172) (lf 8523604055) (lf 8523604055)) (node (lf 17114833121) (lf 8707691939896383438856) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 8781623031379431981064) (lf 1335443)) (node (lf 57728185999369) (lf 107213927071788) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217785703672605851654) (lf 954848888547295260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321425) (lf 698140415144149006) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552966797) (lf 3227973) (lf 7674737328758622568468) (lf 112711552966797)) (node (lf 4362461229) (lf 1008918477656555596) (lf 4362461229) (lf 4362461229)) (node (lf 114912724082829) (lf 9298059825442386935848) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911015) (lf 972862741730230294) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782145171) (lf 3219847) (lf 9002983975657512042532) (lf 118209782145171)) (node (lf 135802102669463) (lf 95668786282536) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400518164) (lf 7379517383576880857140) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 909417) (lf 1044936279022436408) (lf 909417) (lf 909417))) (node (node (lf 303139) (lf 17046683715) (lf 9076843028238220197958) (lf 303139)) (node (lf 4362575901) (lf 116561655005256) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608356753915930) (lf 138005084799003) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023609) (lf 1071984265065775208) (lf 2023609) (lf 2023609)))) (node (node (node (lf 11074084997) (lf 3244303) (lf 9076536751577721241612) (lf 11074084997)) (node (lf 1044936279962452104) (lf 98961281540148) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745223) (lf 7527082316872943042590) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 1130531059349127182) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911371) (lf 3244369) (lf 8560027923010472411158) (lf 96217938911371)) (node (lf 12282388627) (lf 963886881576763476) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465414) (lf 9371756731943835041836) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 137999715696676) (lf 1925227) (lf 1925227))) (node (node (lf 5973155849) (lf 117660831105059) (lf 8707800042780114944038) (lf 5973155849)) (node (lf 31339772813353) (lf 109962706092076) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426780905495) (lf 7527172402059630149686) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 138003205521476) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 125905692598437) (lf 1134996726765027356) (lf 9003074076237361938520) (lf 125905692598437)) (node (lf 16980091053) (lf 117661971955796) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 74771354312712) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 1108016360619688046) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4899282953) (lf 3178789) (lf 7674584203072756809742) (lf 4899282953)) (node (lf 7315234829) (lf 1135007169977540662) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906183) (lf 9298113863140357341214) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258181) (lf 1130504671472320532) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3318163) (lf 6789149506826970382372) (lf 1220629)) (node (lf 134702322573477) (lf 1144052852273938499) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396644407632502292552) (lf 9371900847131911159852) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104127639725) (lf 1130534359360454692) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10478020865789331144716) (lf 12080144436) (lf 9076843020541638803512) (lf 10478020865789331144716)) (node (lf 106115288703145) (lf 123156980039726) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061472918) (lf 9371900858127027437632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 1130531063107223622) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88859811120685952419553314) (lf 954849988058832926) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292319) (lf 6420223628153316507676) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1130534357481406472) (lf 16980353237) (lf 16980353237)) (node (lf 16980484317) (lf 7674584199774221926408) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13624270987) (lf 3424565) (lf 738671707312914452) (lf 13624270987)) (node (lf 7449468943) (lf 918844280247222307) (lf 7449468943) (lf 7449468943)) (node (lf 5167996939) (lf 9371729708147047514152) (lf 5167996939) (lf 5167996939)) (node (lf 7449944167) (lf 1098963531162615828) (lf 7449944167) (lf 7449944167))) (node (node (lf 954862087519248530) (lf 3342697) (lf 7674737337554715590692) (lf 954862087519248530)) (node (lf 31339772698647) (lf 139648446742556) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 7822284274044454305838) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8523735087) (lf 1062940781927301158) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671546511) (lf 639043) (lf 1062968266563715140) (lf 10671546511)) (node (lf 1548443) (lf 12214452278) (lf 1548443) (lf 1548443)) (node (lf 14564384981) (lf 9298113888429124780108) (lf 14564384981) (lf 14564384981)) (node (lf 16577880247) (lf 1130534362313244752) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727112241189) (lf 918841537642201128) (lf 57727112241189) (lf 57727112241189)) (node (lf 680003) (lf 7896017197248293535772) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 891797947766325260) (lf 8523603999) (lf 8523603999)) (node (lf 17114603713) (lf 1044909887320522760) (lf 17114603713) (lf 17114603713)))))) (node (node (node (node (node (lf 90117) (lf 139654889996480) (lf 8707754990291166740488) (lf 90117)) (node (lf 57728185999399) (lf 1134999476013858856) (lf 57728185999399) (lf 57728185999399)) (node (lf 55531042086981) (lf 7822239228152575868956) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587295) (lf 1130522263121756172) (lf 17114587295) (lf 17114587295))) (node (node (lf 42333143932933) (lf 3391803) (lf 9002749779680795328532) (lf 42333143932933)) (node (lf 105015105872015) (lf 963880284506996808) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772246155) (lf 7822230227550390878248) (lf 15772246155) (lf 15772246155)) (node (lf 7449927751) (lf 747682760361295894) (lf 7449927751) (lf 7449927751))) (node (node (lf 2080563219) (lf 3195253) (lf 9002902910864219226148) (lf 2080563219)) (node (lf 34638307581975) (lf 100066161770526) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133264076869) (lf 8265042160611307880494) (lf 51133264076869) (lf 51133264076869)) (node (lf 140203773452463) (lf 1130537658029604902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8191210140077751713934) (lf 14362632278) (lf 1108013059601662020) (lf 8191210140077751713934)) (node (lf 2056383) (lf 139650191573046) (lf 2056383) (lf 2056383)) (node (lf 15101272277) (lf 1135023662652096590) (lf 15101272277) (lf 15101272277)) (node (lf 16577650871) (lf 1044953871208480856) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 6051171644292049518604) (lf 1409359877)) (node (lf 128105521160359) (lf 900827139535339566) (lf 128105521160359) (lf 128105521160359)) (node (lf 126457260597442) (lf 7527028273677414498334) (lf 126457260597442) (lf 126457260597442)) (node (lf 15101272273) (lf 828747553117241358) (lf 15101272273) (lf 15101272273))) (node (node (lf 7527046286980775231620) (lf 3211591) (lf 8781587009179482718228) (lf 7527046286980775231620)) (node (lf 4362444841) (lf 1144026468625399884) (lf 4362444841) (lf 4362444841)) (node (lf 1062963875027697804) (lf 9298113868637915480104) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1908841) (lf 1130533258909286422) (lf 1908841) (lf 1908841))) (node (node (lf 117659959279767) (lf 3473789) (lf 9076843009546522525732) (lf 117659959279767)) (node (lf 135802505322663) (lf 112161460944936) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679573217428) (lf 7527172400960118521908) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 860241) (lf 1130534360702631992) (lf 860241) (lf 860241))) (node (node (lf 1368227) (lf 878297595318222876) (lf 9002983999846767853648) (lf 1368227)) (node (lf 4094009373) (lf 13690847308) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 1130481580922486792) (lf 1810587) (lf 1810587)) (node (lf 2007257) (lf 1130538761970434152) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1006706695) (lf 3375389) (lf 8707800028486463782924) (lf 1006706695)) (node (lf 15772000427) (lf 1135006070465912884) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 9371765731446508404766) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 1098963530759962638) (lf 1925351) (lf 1925351))) (node (node (lf 95668115988618) (lf 3424599) (lf 7969822184643240591382) (lf 95668115988618)) (node (lf 31339638464533) (lf 1144030866671910996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 7896026213243641315372) (lf 1712209) (lf 1712209)) (node (lf 15906726059) (lf 936838887815544859) (lf 15906726059) (lf 15906726059))) (node (node (lf 1261056277933621256) (lf 10603749406) (lf 936849882932084792) (lf 1261056277933621256)) (node (lf 35737953542185) (lf 123156845821996) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610110881991) (lf 1135007169977630774) (lf 122610110881991) (lf 122610110881991)) (node (lf 112434676543674628493180980) (lf 130852286480452) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 125906229502117) (lf 774708756708950046) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 138552827412566) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 936833943771676680) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 6789068426640514777096) (lf 2089211) (lf 2089211)))) (node (node (node (lf 109962438189188) (lf 3326245) (lf 9076536752677232869390) (lf 109962438189188)) (node (lf 130304812884133) (lf 954868685058244672) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 7379472340983537303592) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 1130512368053829652) (lf 7852564549) (lf 7852564549))) (node (node (lf 5704687637) (lf 3490145) (lf 8560036937906308562980) (lf 5704687637)) (node (lf 134702591025317) (lf 95667980976156) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034097868) (lf 810743595673223214) (lf 15034097868) (lf 15034097868)) (node (lf 139104127393965) (lf 1130504672680280102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537312397) (lf 12886237248) (lf 1062958370958917700) (lf 10537312397)) (node (lf 516157) (lf 109963242962996) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 9371864833728054919240) (lf 5973401685) (lf 5973401685)) (node (lf 69826975162423) (lf 1098987171132375110) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 127005338443943) (lf 1144003926154002462) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581121) (lf 7527046286976412385308) (lf 1581121) (lf 1581121)) (node (lf 9298167940976408625308) (lf 698136016963354636) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14093884496544902398014) (lf 7674593206973476683784) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7969930263337716285448) (lf 1138821)) (node (lf 7046766629) (lf 878297596391964716) (lf 7046766629) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 7822320292945868685340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1130533258238197772) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887797121271134789636) (lf 3408193) (lf 7674674278363839266836) (lf 9887797121271134789636)) (node (lf 855780147877691534) (lf 1144024269602144328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162629) (lf 9297978760649094119464) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 82467935707158) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836371475) (lf 3211639) (lf 8707800041680603316260) (lf 47830836371475)) (node (lf 93696104703966975552176150) (lf 10603839518) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327672045637) (lf 9298077843139431333934) (lf 64327672045637) (lf 64327672045637)) (node (lf 139654017663150) (lf 138001057873976) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 15101075613) (lf 15033172035) (lf 8707800060372300988486) (lf 15101075613)) (node (lf 1400987) (lf 116561118134336) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 85221278965768) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 1071975468972752984) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 6789140486433576091660) (lf 2483134469)) (node (lf 128104447385737) (lf 954870335063883822) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453701) (lf 7895981169550786134046) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 891797947900542990) (lf 843877) (lf 843877))) (node (node (lf 43432789794823) (lf 3342663) (lf 9076861015148939018260) (lf 43432789794823)) (node (lf 1369129474180087848) (lf 117660831105102) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 44535523139599) (lf 783720898397323308) (lf 44535523139599) (lf 44535523139599)) (node (lf 15638257865) (lf 1130537656955863062) (lf 15638257865) (lf 15638257865))) (node (node (lf 5972877333) (lf 3383707) (lf 891803990382641190) (lf 5972877333)) (node (lf 9076653869361651925158) (lf 123156577386536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269854716052) (lf 7822338320538517733428) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16443662547) (lf 108856349327387) (lf 16443662547) (lf 16443662547))) (node (node (lf 29140078370853) (lf 864780749122306076) (lf 9003056057440805912656) (lf 29140078370853)) (node (lf 12953559213) (lf 138552156323916) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1130485978969063432) (lf 1826971) (lf 1826971)) (node (lf 16443449529) (lf 1130537662727225452) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 9076861010750892507148) (lf 1543626759)) (node (lf 1417261) (lf 1144021519816441908) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 9298059819944828796958) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 698140415546802196) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3277145) (lf 7969885235038023893014) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 1144031961552699459) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750412361) (lf 900814488709169196) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 972867689868099620) (lf 1941613) (lf 1941613))) (node (node (lf 221203) (lf 13087604776) (lf 7969885253729721565240) (lf 221203)) (node (lf 11511056563710617616424) (lf 100067235512366) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 118211661586583) (lf 7822338327135587500096) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 135250333057092) (lf 16980549861) (lf 16980549861))) (node (node (lf 8412490009117514285188) (lf 819744752982736926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 139654889193596) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 972852294557827080) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347548) (lf 7969660047360073564168) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1006739467) (lf 3260711) (lf 8781623034677966864398) (lf 1006739467)) (node (lf 1062944631225090188) (lf 1008911880586788928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044949476249747592) (lf 9297933724652820332584) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443580645) (lf 1130522263658627092) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136283283) (lf 3195235) (lf 8560118002699601379364) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 109961632350236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 9371756733043346669614) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413930401964) (lf 1130512369261789222) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 121506572181645) (lf 13423108168) (lf 972891874627551300) (lf 121506572181645)) (node (lf 516147) (lf 117659824472116) (lf 516147) (lf 516147)) (node (lf 53332287332425) (lf 7896161336625625464904) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086116386390070) (lf 972891879123910736) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1035923583082487970) (lf 783718705078321192) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12953559225) (lf 7379481341585722294300) (lf 12953559225) (lf 12953559225)) (node (lf 8523620447) (lf 738675560435449868) (lf 8523620447) (lf 8523620447)) (node (lf 17114718431) (lf 7674674271766769500168) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 1204363) (lf 3326211) (lf 9076734907762302648328) (lf 1204363)) (node (lf 3825541129) (lf 918828892922937388) (lf 3825541129) (lf 3825541129)) (node (lf 47834058006599) (lf 7896125283639350624284) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457315920) (lf 1130537656284774412) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293049477) (lf 3547567) (lf 936830091722784788) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 954875284275494988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947140) (lf 7822320299542938452008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 1130512368188047382) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517546408279781031942) (lf 3342711) (lf 8560262117887677497380) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 138549069316126) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 9298113871936450363438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449976913) (lf 1130517868027969592) (lf 7449976913) (lf 7449976913))) (node (node (lf 123158188507292) (lf 16913031292) (lf 8781623065464292442182) (lf 123158188507292)) (node (lf 1548349) (lf 139650862661696) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 138003205521435) (lf 778315) (lf 778315)) (node (lf 16577896633) (lf 1130538760896692312) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 7969732107153134878732) (lf 4630814725)) (node (lf 1044928033423917192) (lf 864790088998453300) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852103) (lf 7527055295275178770462) (lf 48933703852103) (lf 48933703852103)) (node (lf 843811) (lf 972862741193359374) (lf 843811) (lf 843811))) (node (node (lf 9961593105863866925062) (lf 3359055) (lf 7305649325995941199894) (lf 9961593105863866925062)) (node (lf 12282405043) (lf 139646433083459) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806735) (lf 7822230229749414133804) (lf 61028331806735) (lf 61028331806735)) (node (lf 15638241449) (lf 828752501791981604) (lf 15638241449) (lf 15638241449))) (node (node (lf 3825377289) (lf 3506559) (lf 8560181054193896308774) (lf 3825377289)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 9298113875234985246772) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 138002668585028) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274414894044026257412) (lf 85767142006812) (lf 9076861048134287851600) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 15033172046) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 1130494775062216712) (lf 2056395) (lf 2056395)) (node (lf 15638143161) (lf 1130538762238869612) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 6789140487533087719438) (lf 4764917767)) (node (lf 3020201997) (lf 918834384642531382) (lf 3020201997) (lf 3020201997)) (node (lf 119311039013063) (lf 9371864810638310735902) (lf 119311039013063) (lf 119311039013063)) (node (lf 8929278100447367282850) (lf 747682760227078164) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161207443) (lf 3473755) (lf 8560262110191096102934) (lf 14161207443)) (node (lf 101716973740197) (lf 1144037459110920259) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 7896125292435443646508) (lf 5436448841) (lf 5436448841)) (node (lf 7315497005) (lf 1062939682415673380) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269907) (lf 11678277678) (lf 8560262128882793775160) (lf 1269907)) (node (lf 106115288719529) (lf 11677581358) (lf 106115288719529) (lf 106115288719529)) (node (lf 8191327264458147414166) (lf 954868679756595264) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 972886381565771846) (lf 16443547829) (lf 16443547829))) (node (node (lf 30239724216359) (lf 900827138461597726) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575599) (lf 9297870667660967264284) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 1062934733338279944) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 7969669054559328321544) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597722763) (lf 3309867) (lf 7969669061156398088212) (lf 9597722763)) (node (lf 1433647) (lf 1135014321366990912) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 7527055300772736909352) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1130533258775068692) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136283269) (lf 3178857) (lf 972867685371641892) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 117658213859356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 7896026214343152943150) (lf 16309215443) (lf 16309215443)) (node (lf 8523735147) (lf 1130522264866586662) (lf 8523735147) (lf 8523735147))) (node (node (lf 10551960982613777399830) (lf 13690830915) (lf 1098992666072973380) (lf 10551960982613777399830)) (node (lf 1564861) (lf 105565330604086) (lf 1564861) (lf 1564861)) (node (lf 12691792317210438565960) (lf 954875276826361932) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 113039213249465437307715638) (lf 1062963871671484496) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 2751782949) (lf 819747502097350696) (lf 2751782949) (lf 2751782949)) (node (lf 565315) (lf 7084360458003596869660) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 828747552983023628) (lf 6376054815) (lf 6376054815)) (node (lf 17114833089) (lf 891787497708224520) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 9002983960264349253640) (lf 1597587)) (node (lf 101716168335525) (lf 954857689941966892) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821732469624815622) (lf 7896161312436369653788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321425) (lf 738675560569667598) (lf 15101321425) (lf 15101321425))) (node (node (lf 774704907278172292) (lf 3260741) (lf 7969885233938512265236) (lf 774704907278172292)) (node (lf 385069) (lf 1008918479804039244) (lf 385069) (lf 385069)) (node (lf 130305886871693) (lf 9371846801737359360040) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781959) (lf 1130522263792844822) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782210711) (lf 3375485) (lf 9076770951952484466724) (lf 118209782210711)) (node (lf 100617327796375) (lf 98967321215016) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 7527091336166825705524) (lf 134704470319253) (lf 134704470319253)) (node (lf 909393) (lf 1130531062167699512) (lf 909393) (lf 909393))) (node (node (lf 319523) (lf 17047249022) (lf 9076861042636729712710) (lf 319523)) (node (lf 8389140541) (lf 117661166649416) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 138005219033115) (lf 1827037) (lf 1827037)) (node (lf 16577798361) (lf 1130534363923857512) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 10000375941) (lf 3293455) (lf 7674674273965792755724) (lf 10000375941)) (node (lf 1400875) (lf 954862082686738484) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 9297969747952281223198) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925349) (lf 1062934733740933134) (lf 1925349) (lf 1925349))) (node (node (lf 95668115988618) (lf 3391829) (lf 9002749780780306956310) (lf 95668115988618)) (node (lf 16308953267) (lf 1008922877850550356) (lf 16308953267) (lf 16308953267)) (node (lf 100949364581849158054887438) (lf 7379517379178834346028) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449976939) (lf 891802890870751259) (lf 7449976939) (lf 7449976939))) (node (node (lf 1261038683465875464) (lf 139651063988259) (lf 8560262118987189125158) (lf 1261038683465875464)) (node (lf 3825655861) (lf 112161729380396) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 7822320307239519846454) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329300533) (lf 127553751547972) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99517145063557) (lf 1135014318951071772) (lf 9076861052532334362712) (lf 99517145063557)) (node (lf 16980091037) (lf 123159530176596) (lf 16980091037) (lf 16980091037)) (node (lf 6510321749) (lf 85221278515208) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 1130538762373087342) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9740205152082650513412) (lf 3195173) (lf 7969732108252646506510) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 1144014371850010678) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 9371900839435329765406) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258149) (lf 81368424079380) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004465171) (lf 3375457) (lf 747687702660694052) (lf 29139004465171)) (node (lf 134702322573461) (lf 1144052856904466556) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 9372080991117006307372) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307900154029) (lf 1130537657895387172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478164980977407000588) (lf 12215148598) (lf 9076861034940148318264) (lf 10478164980977407000588)) (node (lf 12953526453) (lf 138550143057966) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 9371909865326282195008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298262528114529304756) (lf 1062958374113345606) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88859811084653856798556166) (lf 963857187447791646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325175) (lf 7379454319987958022172) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 1098963530357309448) (lf 14832803997) (lf 14832803997)) (node (lf 16980484285) (lf 7969732104954111623176) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 7453250302387237781643) (lf 3359031) (lf 7305649324896429572116) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 918844288233209928) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302214667) (lf 6715425583125804515368) (lf 5302214667) (lf 5302214667)) (node (lf 7986815079) (lf 1130537656821645332) (lf 7986815079) (lf 7986815079))) (node (node (lf 954862087049461892) (lf 3285391) (lf 7969885242734605287460) (lf 954862087049461892)) (node (lf 65424767508519) (lf 92369580261406) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 9298023799943902789678) (lf 1744981) (lf 1744981)) (node (lf 7449731119) (lf 1130533259983028262) (lf 7449731119) (lf 7449731119))) (node (node (lf 12819095703) (lf 1597518) (lf 1098997064119550020) (lf 12819095703)) (node (lf 2056381) (lf 116560447045686) (lf 2056381) (lf 2056381)) (node (lf 123709622509769) (lf 9371900864724097204300) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783959) (lf 1098992668690514000) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825541159) (lf 954870334661230632) (lf 3825541159) (lf 3825541159)) (node (lf 1630403) (lf 9297969746852769595420) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 1130512367516958732) (lf 15101321431) (lf 15101321431)) (node (lf 2072801) (lf 1107960283043233800) (lf 2072801) (lf 2072801)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 8781541966586139164680) (lf 90119)) (node (lf 57727112241161) (lf 1135014319756378152) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412128261) (lf 7527136358968959959068) (lf 46734412128261) (lf 46734412128261)) (node (lf 1144037465621446814) (lf 1044920335097200652) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 42334217805837) (lf 3473723) (lf 9076536755975767752724) (lf 42334217805837)) (node (lf 131404458746023) (lf 1135017065582231619) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053954476615417994) (lf 7084369471799921393704) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 1130494776001740822) (lf 7449927719) (lf 7449927719))) (node (node (lf 3691241495) (lf 3277173) (lf 9076689887159191650340) (lf 3691241495)) (node (lf 65424633159703) (lf 105563719991326) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 9371846805035894243374) (lf 64327403610181) (lf 64327403610181)) (node (lf 139654017663206) (lf 1107976778201088038) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12953313437) (lf 14362001475) (lf 1108015258624950340) (lf 12953313437)) (node (lf 1466539) (lf 109964048269376) (lf 1466539) (lf 1466539)) (node (lf 14564368585) (lf 9298122900026426048596) (lf 14564368585) (lf 14564368585)) (node (lf 135805995245751) (lf 1130531064315183192) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 6051198665889813790732) (lf 2483101701)) (node (lf 128104447402121) (lf 918829992434565166) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575462789314) (lf 9371702681051725103134) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101272273) (lf 1130504671069667342) (lf 15101272273) (lf 15101272273))) (node (node (lf 918828892453707908) (lf 3227975) (lf 8707836061681529323540) (lf 918828892453707908)) (node (lf 368681) (lf 116553870327875) (lf 368681) (lf 368681)) (node (lf 8707854109071898132620) (lf 6641611587432091074604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047258153) (lf 1071941933532561430) (lf 7047258153) (lf 7047258153))) (node (node (lf 963870386419851410) (lf 3506557) (lf 9076861023945032040484) (lf 963870386419851410)) (node (lf 135802505322647) (lf 11274928168) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002018649834406036) (lf 900818886755680308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657385143260479568) (lf 1130537659237564472) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1400995) (lf 810737553593761820) (lf 9076770976141740277840) (lf 1400995)) (node (lf 8389107757) (lf 116561923440716) (lf 8389107757) (lf 8389107757)) (node (lf 1827027) (lf 698139315229851656) (lf 1827027) (lf 1827027)) (node (lf 2007225) (lf 1071986464089030764) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1543577607) (lf 3391773) (lf 8781587004781436207116) (lf 1543577607)) (node (lf 11745452171) (lf 1135014320561684532) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 7527136360068471586846) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 1130537656418992142) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3490135) (lf 9076626829067826954262) (lf 1204243)) (node (lf 64325255864357) (lf 1008923977362178134) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523156041) (lf 9371765739143089799212) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943819) (lf 936838892849070116) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269787) (lf 13087522846) (lf 972878680487919672) (lf 1269787)) (node (lf 4362543157) (lf 138550008840236) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415303) (lf 9372080996614564446262) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549875) (lf 138004682096708) (lf 16980549875) (lf 16980549875))) (node (node (lf 125906229436549) (lf 878296495940796446) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309039) (lf 139652339056726) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1130517864806744072) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 666607516205088776) (lf 2056435) (lf 2056435)))) (node (node (node (lf 109962438189188) (lf 3162407) (lf 7969930266636251168782) (lf 109962438189188)) (node (lf 130303739076749) (lf 963875884313002048) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 7527046293573482151976) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564517) (lf 936833944576983060) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801187861) (lf 3514795) (lf 7305739405685070168100) (lf 46732801187861)) (node (lf 134702591025301) (lf 98966515908636) (lf 134702591025301) (lf 134702591025301)) (node (lf 15034097864) (lf 7822230230848925761582) (lf 15034097864) (lf 15034097864)) (node (lf 1135037413930598604) (lf 91269867536422) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12684861589) (lf 12885450816) (lf 1071965570347876420) (lf 12684861589)) (node (lf 499763) (lf 112162266251316) (lf 499763) (lf 499763)) (node (lf 53332287348809) (lf 963880277192065096) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 1130537660177088582) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 127005875314855) (lf 1144001175226966046) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592313) (lf 9371720694350722990108) (lf 4362592313) (lf 4362592313)) (node (lf 1826911) (lf 698139315498287116) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 7969741112153366380552) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 8560226073697495678984) (lf 1204357)) (node (lf 31338833158153) (lf 810742501865848876) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115941660810297348) (lf 9371846795140289593372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 1071941932861472780) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049483) (lf 3440961) (lf 7969822183543728963604) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 112155421147203) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388872717) (lf 7379562412976084877352) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 85222218039318) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832446984211) (lf 3252619) (lf 8781587017975575740452) (lf 47832446984211)) (node (lf 93696104730989123407757334) (lf 116558836432926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995510293) (lf 954858784151945262) (lf 51132995510293) (lf 51132995510293)) (node (lf 139654017630382) (lf 891813891691561016) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12886196380) (lf 15033983072) (lf 9002947965552190685254) (lf 12886196380)) (node (lf 2056363) (lf 117660629778496) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 85221547401228) (lf 761939) (lf 761939)) (node (lf 2023669) (lf 1130534362850115672) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630618117) (lf 3457291) (lf 738667309266403340) (lf 4630618117)) (node (lf 128105521160329) (lf 1144021519413788718) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 9371720695450234617886) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 1130512367651176462) (lf 942181) (lf 942181))) (node (node (lf 43433863667727) (lf 3293515) (lf 6125057705276382412822) (lf 43433863667727)) (node (lf 1466419) (lf 123158389325902) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 7822203208151649861676) (lf 61028331806791) (lf 61028331806791)) (node (lf 15638257833) (lf 1130538756467507222) (lf 15638257833) (lf 15638257833))) (node (node (lf 3825393673) (lf 3408255) (lf 936839987327434790) (lf 3825393673)) (node (lf 9076653869361651925142) (lf 138549740404776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 9298077846437966217268) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 108862053597252) (lf 16443662515) (lf 16443662515))) (node (node (lf 88253503491431971867082756) (lf 878307490923020316) (lf 9076843033735778336848) (lf 88253503491431971867082756)) (node (lf 12953559197) (lf 139651667968076) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 738675560167014408) (lf 1728715) (lf 1728715)) (node (lf 1908953) (lf 1108015258624950299) (lf 1908953) (lf 1908953)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 6051198666989325418510) (lf 2617368583)) (node (lf 3020251173) (lf 864791194952532022) (lf 3020251173) (lf 3020251173)) (node (lf 48933703852041) (lf 918821190637289502) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925315) (lf 1130485979774369812) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3359067) (lf 8560181045397803286550) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1144031966183538774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 7822320301741961707564) (lf 5436465225) (lf 5436465225)) (node (lf 8389501035) (lf 1130522264732368932) (lf 8389501035) (lf 8389501035))) (node (node (lf 221195) (lf 11544059948) (lf 9076689898154307928120) (lf 221195)) (node (lf 106115288719541) (lf 105564793733166) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 7896125303430559924288) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549845) (lf 138005219033156) (lf 16980549845) (lf 16980549845))) (node (node (lf 8412526037914533249156) (lf 819741998096760862) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 6420178592157042720796) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 1130522262853320712) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347516) (lf 6789077433839769534472) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2885804043) (lf 3309863) (lf 9076861011850404134926) (lf 2885804043)) (node (lf 1062952877763674252) (lf 1008911876090257472) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296258696) (lf 6641611585233067819048) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638241445) (lf 1044920335634071572) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626117) (lf 3260771) (lf 8707691955289546227748) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 112160655638556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 7379517380278345973806) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 936839992360697894) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8117414155484147122316) (lf 13422362691) (lf 1044949469739221060) (lf 8117414155484147122316)) (node (lf 516123) (lf 123157382692916) (lf 516123) (lf 516123)) (node (lf 6510288981) (lf 9371900862525073948744) (lf 6510288981) (lf 6510288981)) (node (lf 13798732086116386258998) (lf 1130522267685158992) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1035927981128999074) (lf 878297596123529256) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1581245) (lf 7527055294175667142684) (lf 1581245) (lf 1581245)) (node (lf 6510338079) (lf 1130493675819008012) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 7969822176946659196936) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 8560262102494514708488) (lf 1335435)) (node (lf 7046897705) (lf 918841537910636588) (lf 7046897705) (lf 7046897705)) (node (lf 56630151028807) (lf 9298077833243826683932) (lf 56630151028807) (lf 56630151028807)) (node (lf 1585320401323098192) (lf 1107970729880502284) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 112710479093893) (lf 3178821) (lf 972858889278619668) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 963882476215304259) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 7896107275837910876200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 936833944711200790) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985488019) (lf 3449251) (lf 8707836070477622345764) (lf 100615985488019)) (node (lf 101717107859607) (lf 139648580960286) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 9372080992216517935150) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 909421) (lf 972878684984377400) (lf 909421) (lf 909421))) (node (node (lf 15033958558) (lf 17046683683) (lf 9002983994349209714758) (lf 15033958558)) (node (lf 4362575925) (lf 112163608428616) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 129752774959212) (lf 680011) (lf 680011)) (node (lf 2023657) (lf 1062977065811017832) (lf 2023657) (lf 2023657)))) (node (node (node (lf 9463472261) (lf 3162383) (lf 8560027917512914272268) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 900827139937992756) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874311) (lf 6715425577628246376478) (lf 57729796874311) (lf 57729796874311)) (node (lf 942115) (lf 1130522263255973902) (lf 942115) (lf 942115))) (node (node (lf 9961593105864873598986) (lf 3408207) (lf 7674584207470803320854) (lf 9961593105864873598986)) (node (lf 12148170899) (lf 139651063988302) (lf 12148170899) (lf 12148170899)) (node (lf 43435743043599) (lf 8264952087519248678956) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638012073) (lf 1130504672546062372) (lf 15638012073) (lf 15638012073))) (node (node (lf 5972860937) (lf 3539327) (lf 7969930279830390702118) (lf 5972860937)) (node (lf 1515577) (lf 100067101294636) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 9371900851529957670964) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 118753161936923) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517413531813) (lf 954852741669879836) (lf 9003056061838852423768) (lf 99517413531813)) (node (lf 16980091061) (lf 16912449614) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 828747552714588168) (lf 1663131) (lf 1663131)) (node (lf 1108019664322756792) (lf 1099009161364930670) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 738668408778031118) (lf 4765048839)) (node (lf 7315234853) (lf 954863182198366262) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035271) (lf 1134993975838097438) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 1130494775867523092) (lf 1876069) (lf 1876069))) (node (node (lf 14161436819) (lf 3490139) (lf 9076843001849941131286) (lf 14161436819)) (node (lf 101716973740181) (lf 1144037463741677664) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 9298077842039919706156) (lf 6510223437) (lf 6510223437)) (node (lf 68726792233005) (lf 1130533259848810532) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1269899) (lf 13087653934) (lf 9002983986652628320312) (lf 1269899)) (node (lf 12953526455) (lf 116559910174766) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 7896161332227578953792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443416757) (lf 1130522267014070342) (lf 16443416757) (lf 16443416757))) (node (node (lf 30239724199943) (lf 86866653634590) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 9371657643955939688476) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 1130533257969762312) (lf 15101304989) (lf 15101304989)) (node (lf 16980549869) (lf 6125057697579801018376) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11476770955) (lf 3244337) (lf 6125057704176870785044) (lf 11476770955)) (node (lf 3154436111) (lf 1144019869408149568) (lf 3154436111) (lf 3154436111)) (node (lf 5302231115) (lf 783718699374067752) (lf 5302231115) (lf 5302231115)) (node (lf 1099008067021611172) (lf 1071941933398343700) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 810733704834072708) (lf 3211625) (lf 1044925280483311652) (lf 810733704834072708)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 9371765740242601426990) (lf 14430134419) (lf 14430134419)) (node (lf 7449960527) (lf 1044926383417786406) (lf 7449960527) (lf 7449960527))) (node (node (lf 10551960982613777399822) (lf 13691805772) (lf 1107999865461932100) (lf 10551960982613777399822)) (node (lf 1548467) (lf 109963377180726) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 963882476215320652) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783987) (lf 1130533262801600592) (lf 17114783987) (lf 17114783987))) (node (node (lf 31338833174565) (lf 900827139132686376) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 7527082315773431414812) (lf 581699) (lf 581699)) (node (lf 8523604047) (lf 85221546950668) (lf 8523604047) (lf 8523604047)) (node (lf 2089185) (lf 936823494653018120) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 873787397950750852) (lf 3514795) (lf 9076770936559321677832) (lf 873787397950750852)) (node (lf 92919941079177) (lf 954857684640227372) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 9298113862040845713436) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843423) (lf 1130493675953225742) (lf 1843423) (lf 1843423))) (node (node (lf 918820095354028164) (lf 3293509) (lf 9076689878363098628116) (lf 918820095354028164)) (node (lf 4362461225) (lf 1135019264605519939) (lf 4362461225) (lf 4362461225)) (node (lf 130306155323533) (lf 7822338313941447966760) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 1044920335768289302) (lf 16577781927) (lf 16577781927))) (node (node (lf 100066162565266) (lf 3391869) (lf 8707908128071660404772) (lf 100066162565266)) (node (lf 135801968418983) (lf 100066832859176) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771093) (lf 9371765743541136310324) (lf 134704738771093) (lf 134704738771093)) (node (lf 7315726417) (lf 1062950677531951160) (lf 7315726417) (lf 7315726417))) (node (node (lf 352291) (lf 711654507528044572) (lf 8560262142076933308496) (lf 352291)) (node (lf 4094074925) (lf 123158724870216) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 698134917183275016) (lf 1810643) (lf 1810643)) (node (lf 16577798329) (lf 1099005862830047336) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11074117765) (lf 3522835) (lf 972854491232108556) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 963869287243235380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 9371756724247253647390) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990885) (lf 1130533258372415502) (lf 1990885) (lf 1990885))) (node (node (lf 10604372106) (lf 3424597) (lf 9076536757075279380502) (lf 10604372106)) (node (lf 16308920467) (lf 1135023665269669972) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644900102929465358) (lf 7527091331768779194412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 891802896575283236) (lf 7315742795) (lf 7315742795))) (node (node (lf 1261056275651919880) (lf 10940022812) (lf 8781623047872106397734) (lf 1261056275651919880)) (node (lf 35737953558569) (lf 11543363628) (lf 35737953558569) (lf 35737953558569)) (node (lf 103366625961301253300994070) (lf 9298059833138968330294) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329169461) (lf 138004279394372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229469349) (lf 1144003926019784732) (lf 9076861061328427384936) (lf 125906229469349)) (node (lf 4362592311) (lf 138552693194836) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 137997836648456) (lf 6510321741) (lf 6510321741)) (node (lf 1007731) (lf 1108019659154571380) (lf 1007731) (lf 1007731)))) (node (node (node (lf 110512261111941) (lf 3227941) (lf 8560027918612425900046) (lf 110512261111941)) (node (lf 95119232770189) (lf 1144014369366499382) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 9372080983420424912926) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852630117) (lf 85222083821588) (lf 7852630117) (lf 7852630117))) (node (node (lf 46731190509587) (lf 3408225) (lf 7305658340891777351716) (lf 46731190509587)) (node (lf 103916265447589) (lf 86871887822876) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 6715425586424339398702) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590605) (lf 1107975678689460260) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164998020038606868) (lf 12214362166) (lf 936857579513495620) (lf 10478164998020038606868)) (node (lf 12416622761) (lf 139649654702126) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 918844280381472840) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 1130533262130511942) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 1008893184392585246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 7527028272577902870556) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 1130537656016338952) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 8560027915313891016712) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1155085) (lf 3424567) (lf 7674584206371291693076) (lf 1155085)) (node (lf 96218744414351) (lf 109956397858883) (lf 96218744414351) (lf 96218744414351)) (node (lf 99740291179273090748661770) (lf 7084360464600666636328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 1107970730417373204) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957683957892) (lf 3375473) (lf 8560181053094384680996) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 94568603549726) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972369477) (lf 7527172397661583638574) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438291535) (lf 1071947981182058534) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14966579351) (lf 14228414548) (lf 1108004263508508740) (lf 14966579351)) (node (lf 1564851) (lf 117659958689846) (lf 1564851) (lf 1564851)) (node (lf 15101272279) (lf 9298122895628379537484) (lf 15101272279) (lf 15101272279)) (node (lf 17114783927) (lf 1130537660848177232) (lf 17114783927) (lf 17114783927))) (node (node (lf 2751782921) (lf 963877533915988008) (lf 2751782921) (lf 2751782921)) (node (lf 1663171) (lf 9371756723147742019612) (lf 1663171) (lf 1663171)) (node (lf 17114603743) (lf 936833944040112140) (lf 17114603743) (lf 17114603743)) (node (lf 2072769) (lf 7674737322161552801800) (lf 2072769) (lf 2072769)))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 9002902895471056437256) (lf 548871)) (node (lf 3825541157) (lf 1144006675268616232) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115943860034904130) (lf 7822284264148849655836) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843297) (lf 1130531059214909452) (lf 1843297) (lf 1843297))) (node (node (lf 9887797112474035109892) (lf 3350935) (lf 8560036929110215540756) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 1135017070347386952) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 7379517376979811090472) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 828747553654112278) (lf 7986798663) (lf 7986798663))) (node (node (lf 5838725143) (lf 3309941) (lf 7969930278730879074340) (lf 5838725143)) (node (lf 93694038668630720082395158) (lf 109961766567966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972254741) (lf 7822338317239982850094) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712696983726) (lf 1130538757541249062) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15100797085) (lf 14362894422) (lf 7969930297422576746566) (lf 15100797085)) (node (lf 1466523) (lf 112163071557696) (lf 1466523) (lf 1466523)) (node (lf 15101272265) (lf 9371909876321398472788) (lf 15101272265) (lf 15101272265)) (node (lf 140204310192311) (lf 1062968269717995608) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 6051207673089068548108) (lf 4630585349)) (node (lf 101716168319113) (lf 918841538044854318) (lf 101716168319113) (lf 101716168319113)) (node (lf 126458200121538) (lf 6420241643651337650206) (lf 126458200121538) (lf 126458200121538)) (node (lf 1843417) (lf 85221681168398) (lf 1843417) (lf 1843417))) (node (node (lf 1171471) (lf 3260743) (lf 9003056024455457079316) (lf 1171471)) (node (lf 532525) (lf 116561319460942) (lf 532525) (lf 532525)) (node (lf 1062970472097464460) (lf 6715398563727063498796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7047028777) (lf 1130534358420930582) (lf 7047028777) (lf 7047028777))) (node (node (lf 1543675913) (lf 3539325) (lf 7674674288259443916838) (lf 1543675913)) (node (lf 135801968320663) (lf 116559507521576) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098997070630109332) (lf 9371846808334429126708) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1990771) (lf 1107986673805738040) (lf 1990771) (lf 1990771))) (node (node (lf 1466531) (lf 819744752848519196) (lf 8707908152260916215888) (lf 1466531)) (node (lf 8389107741) (lf 117661435084876) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 1130484879457419272) (lf 1827019) (lf 1827019)) (node (lf 16443580633) (lf 1130534364192292972) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 8707836057283482812428) (lf 2617319431)) (node (lf 15772016811) (lf 1144013272338382900) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 7822284265248361283614) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 1107970730014720014) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3539287) (lf 972859988790247446) (lf 1543675923)) (node (lf 64325255864341) (lf 1135024762163740739) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412365) (lf 7527136367765052981292) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943787) (lf 936838890701586468) (lf 16040943787) (lf 16040943787))) (node (node (lf 237595) (lf 11275624488) (lf 1107986671322300472) (lf 237595)) (node (lf 3825639465) (lf 139649520484396) (lf 3825639465) (lf 3825639465)) (node (lf 119311441649815) (lf 7527172407557188288576) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662549) (lf 134150821412932) (lf 16443662549) (lf 16443662549))) (node (node (lf 6641602578041397330052) (lf 783715955963707422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 138553498501216) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 972852292208517128) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 7305577260705321746440) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13423149193) (lf 3211559) (lf 8707800029585975410702) (lf 13423149193)) (node (lf 846771849111306380) (lf 963875879145463872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874766045382) (lf 7822194198753371848744) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 6778560549) (lf 1130517865612050452) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339626131) (lf 3539297) (lf 7674674287159932289060) (lf 99516339626131)) (node (lf 103915996881045) (lf 100066027552796) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 7896017207143898185774) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135037413930598572) (lf 137999849914406) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14832345237) (lf 13087801408) (lf 1098987168514752580) (lf 14832345237)) (node (lf 499739) (lf 12080234548) (lf 499739) (lf 499739)) (node (lf 6510288983) (lf 1135017065582280776) (lf 6510288983) (lf 6510288983)) (node (lf 65427854778423) (lf 1107994370387132486) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 127005875364007) (lf 774711505823563816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 6641611578635998052380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 1130484879725854732) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 8560036922513145774088) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 8707800026287440527368) (lf 1335429)) (node (lf 57728185999397) (lf 819749701120606252) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943859833552900) (lf 918820091125661724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 1130534357749841932) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112710479093899) (lf 3506497) (lf 9002839851673342902292) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 112163272900684) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162573) (lf 7527172394363048755240) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 137998776172566) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238650327047) (lf 3277175) (lf 9002947946860493013028) (lf 30238650327047)) (node (lf 101717107957927) (lf 117658348077086) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 1135002771931119662) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696983726) (lf 1130512370469748792) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15033680028) (lf 16912769148) (lf 9076734941847163109446) (lf 15033680028)) (node (lf 2056347) (lf 123158187999296) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 137998641618964) (lf 761931) (lf 761931)) (node (lf 16577896681) (lf 1130537661385048152) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 7305649320498383061004) (lf 2483200005)) (node (lf 828755251310133384) (lf 819754099167117364) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 6641611579735509680158) (lf 57729259987013) (lf 57729259987013)) (node (lf 827427) (lf 936833944174329870) (lf 827427) (lf 827427))) (node (node (lf 9961448981879698046982) (lf 3457357) (lf 6789140491931134230550) (lf 9961448981879698046982)) (node (lf 3691421747) (lf 138546787237955) (lf 3691421747) (lf 3691421747)) (node (lf 44535523106831) (lf 7379508371979579588652) (lf 44535523106831) (lf 44535523106831)) (node (lf 128108608430249) (lf 747687708499165220) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5972877321) (lf 3441023) (lf 972868784883269670) (lf 5972877321)) (node (lf 9076626847213796245654) (lf 139649252048936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 9371864822732938641460) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 138001997414468) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274378863047984037892) (lf 900827138327379996) (lf 8781713142954398154832) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 14227767374) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 1130493675550572552) (lf 2056403) (lf 2056403)) (node (lf 1908921) (lf 1108015261108060268) (lf 1908921) (lf 1908921)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 6051207674188580175886) (lf 4764852231)) (node (lf 7315234859) (lf 864791188510081078) (lf 7315234859) (lf 7315234859)) (node (lf 57729796874249) (lf 7822338308443889827870) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 738675560972320788) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 3391835) (lf 7969930271034297679894) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 1135030259721961539) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223439) (lf 918828887218683948) (lf 6510223439) (lf 6510223439)) (node (lf 8389501005) (lf 1044925283906158628) (lf 8389501005) (lf 8389501005))) (node (node (lf 1286299) (lf 11543273516) (lf 7969930289725995352120) (lf 1286299)) (node (lf 101717107974313) (lf 109962840309806) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 9298077853035035983936) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 936857584546742342) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412526040113556504708) (lf 878301993499017246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 7379409283991684235292) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 1044920334828765192) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675216444) (lf 7305586267904576503816) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 5033287691) (lf 3326247) (lf 6789077440436839301140) (lf 5033287691)) (node (lf 8707709974640019669132) (lf 1135012670153392192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769480) (lf 6715398561528040243240) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 1130531059751780372) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670533) (lf 3309923) (lf 891802890871013412) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 10469621788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 7527091332868290822190) (lf 16309199059) (lf 16309199059)) (node (lf 1135037413527748780) (lf 1130517866820010022) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1302559) (lf 13423370312) (lf 1062963868517138500) (lf 1302559)) (node (lf 1007679) (lf 138550545711156) (lf 1007679) (lf 1007679)) (node (lf 5973385289) (lf 9298122893429356281928) (lf 5973385289) (lf 5973385289)) (node (lf 13798700558169410289718) (lf 1044949473161969744) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1035927981531652258) (lf 810740302842593320) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1581241) (lf 9297942725255005323292) (lf 1581241) (lf 1581241)) (node (lf 6376054863) (lf 747682759690207244) (lf 6376054863) (lf 6376054863)) (node (lf 2089213) (lf 8560117987306438590472) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 8707836055084459556872) (lf 1597579)) (node (lf 7046766601) (lf 94568939372588) (lf 7046766601) (lf 7046766601)) (node (lf 98530627489893313900199942) (lf 9371864809538799108124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321433) (lf 698139315632504846) (lf 15101321433) (lf 15101321433))) (node (node (lf 112711552835717) (lf 3195205) (lf 1107966880113000468) (lf 112711552835717)) (node (lf 3154485289) (lf 963882483530252364) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323595) (lf 8265042157312772997160) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911047) (lf 1130517865746268182) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171532435) (lf 3187075) (lf 8781623046772594769956) (lf 118208171532435)) (node (lf 135802102669479) (lf 94569274638376) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974708232082422267924) (lf 7084369478396991160372) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449944145) (lf 1130522266074546232) (lf 7449944145) (lf 7449944145))) (node (node (lf 15033958556) (lf 17046986878) (lf 9076770970644182138950) (lf 15033958556)) (node (lf 4362575917) (lf 13422411848) (lf 4362575917) (lf 4362575917)) (node (lf 614427) (lf 130852286586990) (lf 614427) (lf 614427)) (node (lf 2023641) (lf 1130533264412213352) (lf 2023641) (lf 2023641)))) (node (node (node (lf 10000343173) (lf 3211535) (lf 9002749775282748817420) (lf 10000343173)) (node (lf 1044936279962468488) (lf 918833285130903604) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453641) (lf 7379508364282998194206) (lf 44535120453641) (lf 44535120453641)) (node (lf 106994141370981130044981282) (lf 1044920335231418382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961593105864873598982) (lf 3457359) (lf 7969732112650693017622) (lf 9961593105864873598982)) (node (lf 16308936883) (lf 963886874261880899) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 9297969755648862617644) (lf 61028197523471) (lf 61028197523471)) (node (lf 1049465172316979368) (lf 90170355908644) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5973155861) (lf 13086867491) (lf 8560226090190170095654) (lf 5973155861)) (node (lf 35737953558581) (lf 105564659515436) (lf 35737953558581) (lf 35737953558581)) (node (lf 65427317907527) (lf 7527136373262611120182) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007157) (lf 118757658394692) (lf 2007157) (lf 2007157))) (node (node (lf 95119098552453) (lf 1008892084880957468) (lf 9076843038133824847960) (lf 95119098552453)) (node (lf 12684992669) (lf 17046683726) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956932425629850) (lf 1130504670667014152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056315) (lf 1130537662861443182) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122313) (lf 3522847) (lf 7305649321597894688782) (lf 1122313)) (node (lf 4094009357) (lf 1135007172595253302) (lf 4094009357) (lf 4094009357)) (node (lf 114912455614601) (lf 1144001175227056158) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852597349) (lf 828747553519894548) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 9076861016248450646038) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1144052854756982908) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 9298113870836938735660) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639757) (lf 1071946881670430756) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1286173) (lf 12080930868) (lf 9076770962947600744504) (lf 1286173)) (node (lf 12416639145) (lf 117659421818926) (lf 12416639145) (lf 12416639145)) (node (lf 9076770979996205891734) (lf 9298113881832055013440) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461525) (lf 1044943975603830854) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88858040197222780681601030) (lf 107212987547678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 6346436651858344083484) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1071941932593037320) (lf 14832804045) (lf 14832804045)) (node (lf 16980549821) (lf 6789140484234552836104) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13624254603) (lf 3391797) (lf 6789140490831622602772) (lf 13624254603)) (node (lf 7449468967) (lf 1144019866924638272) (lf 7449468967) (lf 7449468967)) (node (lf 7181279307) (lf 7822203205952626606120) (lf 7181279307) (lf 7181279307)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455))) (node (node (lf 954848892909928580) (lf 3309929) (lf 1107975676206022692) (lf 954848892909928580)) (node (lf 1499191) (lf 138548935098396) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 7527136368864564609070) (lf 16309182611) (lf 16309182611)) (node (lf 8523735119) (lf 1130531060959739942) (lf 8523735119) (lf 8523735119))) (node (node (lf 86441664369572064459407374) (lf 639011) (lf 1044953867785797700) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 112162400469046) (lf 1548459) (lf 1548459)) (node (lf 119311441764553) (lf 1135019264605536332) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880279) (lf 1071971070926241872) (lf 16577880279) (lf 16577880279))) (node (node (lf 22542605918217) (lf 918826688060915747) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 7822230220953321111580) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 137998105083916) (lf 6375989279) (lf 6375989279)) (node (lf 2089153) (lf 972852292208853000) (lf 2089153) (lf 2089153))))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 9076842994153359736840) (lf 1089541)) (node (lf 128104447402149) (lf 1135014320024813612) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575462789314) (lf 9371900838335818137628) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101305041) (lf 747682759824424974) (lf 15101305041) (lf 15101305041))) (node (node (lf 918828891447050372) (lf 3342661) (lf 7969930269934786052116) (lf 918828891447050372)) (node (lf 385065) (lf 1135019269370642508) (lf 385065) (lf 385065)) (node (lf 1062970472298815690) (lf 9298077839840896450600) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15503777959) (lf 1130531059885998102) (lf 15503777959) (lf 15503777959))) (node (node (lf 117658348609682) (lf 3416479) (lf 8781695104366632828964) (lf 117658348609682)) (node (lf 135801968418967) (lf 105564391079976) (lf 135801968418967) (lf 135801968418967)) (node (lf 134705007206549) (lf 7527136372163099492404) (lf 134705007206549) (lf 134705007206549)) (node (lf 893033) (lf 1130533261190987832) (lf 893033) (lf 893033))) (node (node (lf 417827) (lf 878294296783290396) (lf 8707836094666878156880) (lf 417827)) (node (lf 4094074909) (lf 138551887888456) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 1130480481410842632) (lf 1810635) (lf 1810635)) (node (lf 16577667257) (lf 1130537662458789992) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 11074183301) (lf 3277079) (lf 1107962482066489356) (lf 11074183301)) (node (lf 11745468587) (lf 1008905279020490804) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 7527091324072197799966) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876163) (lf 1071941932995690510) (lf 1876163) (lf 1876163))) (node (node (lf 11678113930) (lf 3359063) (lf 7305739397988488773654) (lf 11678113930)) (node (lf 8929043885775664726162) (lf 1135023667417153620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 819749695416352812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 891802894427799588) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261056277933637652) (lf 10469531676) (lf 9076861025044543668262) (lf 1261056277933637652)) (node (lf 4362543159) (lf 116559775957036) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 9298077847537477845046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101522781798452) (lf 129752774836292) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 125905424130181) (lf 1144000075715338268) (lf 9076870070726705397868) (lf 125905424130181)) (node (lf 4362592303) (lf 139652204838996) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 891797947497889800) (lf 8389402717) (lf 8389402717)) (node (lf 1007723) (lf 1130538762775740532) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11275411588) (lf 3260709) (lf 8781388847497343172622) (lf 11275411588)) (node (lf 130303739125925) (lf 1144021519950659638) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 6420241649148895789096) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 137998641954836) (lf 7315693637) (lf 7315693637))) (node (node (lf 3557007381) (lf 3440993) (lf 7674593222366639472676) (lf 3557007381)) (node (lf 103916265447573) (lf 92369446043676) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329734856) (lf 7084360467899201519662) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590573) (lf 1130538757407031332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478164998020038606860) (lf 13087719478) (lf 972886377069330500) (lf 10478164998020038606860)) (node (lf 12953526441) (lf 100067638165556) (lf 12953526441) (lf 12953526441)) (node (lf 53332287348821) (lf 7822338331533634011208) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260759) (lf 1071965573368102982) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88859811120685952352403462) (lf 1134993975838007326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325167) (lf 6420241642551826022428) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 1107970729612066824) (lf 14832738461) (lf 14832738461)) (node (lf 2089087) (lf 8707601867903835865096) (lf 2089087) (lf 2089087)))) (node (node (node (lf 24740957888523) (lf 3277113) (lf 7969732111551181389844) (lf 24740957888523)) (node (lf 131403384971431) (lf 109964249645128) (lf 131403384971431) (lf 131403384971431)) (node (lf 15772262603) (lf 7379508369780556333096) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 1130538756333289492) (lf 7047274535) (lf 7047274535))) (node (node (lf 954862087519248516) (lf 3457393) (lf 8707755005684329529380) (lf 954862087519248516)) (node (lf 30239992635415) (lf 95668115193886) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158341) (lf 900815588220796974) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826438094895) (lf 1130534359494672422) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14966579343) (lf 14227767363) (lf 1071984262045827140) (lf 14966579343)) (node (lf 1564843) (lf 123157516910646) (lf 1564843) (lf 1564843)) (node (lf 14564384969) (lf 9372081008709192351820) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 1107999867945271376) (lf 16577781975) (lf 16577781975))) (node (node (lf 7046766631) (lf 1008898686447255592) (lf 7046766631) (lf 7046766631)) (node (lf 1728707) (lf 7379517370382741323804) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 1130517865075179532) (lf 17114587351) (lf 17114587351)) (node (lf 16980385985) (lf 7969885227341442498568) (lf 16980385985) (lf 16980385985)))))))
set_option maxRecDepth 524288 in
private def p41486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4da617280faa6cf236443653658d2a1e2c325870ea6c71aa497488f2a6c309dc0ed535f87e6198c282840ca6bb41642acc1790245155e2ab85a50ab14d6e2768554a6b3141c2065357860a4d3a9aac025004240c298ec6870a72106a03ac03b002601d498e839086632364414432f865e0df41985353806a4cb29a8c04b00d6002296bc19925ad4d3e0cd93448d4b2444436819b0c5a1a943b481db0fbe09cc385534d833609d40ed80af269721a441cc90d10714d262a38424a68f003408e53458cfe01440ee441f87f6107a9a1c8fb107d4d06116846500cd0bd60dd80f305e30bd41ba82f0a67f18042aa48eb8c6e1da4475891912151bbe06580f48dd71bbc31d86eaa67b136c2e884a8a67719f43545339864e0c64118533780e6026a99ac3d706514cce065811e835f0664015825b035d4cc606580faa65f03c4177532d80e6027a995c1a303df1a740f7524d87a64932994c6010aa14c9e184892f10fb245443e532580e60272991c155029e0272990c91912054c7e03980bca63b0b5407a531b834a090400e52ff80924bfa98cc2fb03b94c5e1398708a62b1a2c989c3f508314c461fa805508351d0e33281b30e864c3e42f890591f62412986c2b307214c2e0d186990ca544ce023804922654c263868822a60f088434c81eaa60b09d45a9485b80b6216c981c919104921d64868874a6031c3447952ff87ea106497ec05b1142245c41152fb889e10d46e052f9847e0a2a97bc4cf16494bd679282c31cf54bce2888921117b245445e491d8ca61f1439785b6902f247440b92f191ba183a977c39b0f994bb62df87caa5d70fcc20552e9922e2282973c5a30b6a1282972c2fb190d4b8e0cc81ae8f9b1ee43e652e185161c22395c7c50e554b7e1f986590882102a96ec83310b94b6e38492d9847e0e42395c72b0b6d4b5e161865b005e06c296ac659088a1aa2052c0cb01ed0286050800b01494b4e2eb84a0a5a305241e3810502e54b3e0a483cb015a05d2966c3a50daa1f42965c8e311ca223a964c5bb0ad6182a963c7c10bb21d343ee52c58a7e4b0e40c88508a13051c307850902b903e607c800d01fd4b060d080390ce60b8c11381cc901700244058808a57f1b1424252bd8c221f9495dd1cd11b5210648a8840a5730fec2a7869b084d4ade1ef87eca56b19b410f86b6a567068c18a822303d94ac632d81aea4f30fec93c52af8e121afc13752ad8a8a1092955c76f0c5a1aa2954c179254f047c952c013017949c60ca85d50319001e003800124e14a8e15d8390a543175c252529f8eaa1ed294ec3fb08aa1a44212529b85660caa94cc1790176004c08f5297922e23ca94ac627032949b60a7926ca527032c09047ed8f861fb243fc8fb10fd49fe1fd927ea52313b42db4907a51a1aa2408c811120d4a3e7208e3f0b6d4a3694188f4a517236444e528982f24a1e08e9285802602ea941c91910b54a060bc80c0a4ff151c2298420a4fb115493dc69124cd49e62a38453084949de0668390a4eb032c8eec03f05d203ea431c17923b9205640a8862a4e7055403d52718cb21aa490d840c919723ec465526f80f202f2936c5b706f605b2935c3fb084149a6921846ca4cf0fec21152658d3e0a32924c1a32491495e1fd9256a4c70b64339872d0eb549860db801ca49307b4349869f08d92136924884ca4bf1bc414848539036214a410c8211099497633886e88f971ee43e551dd817a004c08e48b7a3ba22da92dc6bf0e0949663e181ef0d321a743f652578d3e108a92ac69d03d9494e0d181eea4a3034408e524f81960472926c23f0521492e0ab8196916722cc924c92b11b5491e07780e9003949162eb8522a4870fec2135241a452184291fc3fb247b1a7c213523b83461a7c0f752398ba2136c2505237913220ce4868832a46b24ac45952338ba21282918c919112d48be34f81eca45b236c45fc92b117d48ae42288dc9037206c45b48219042236c3085229a3ae2372462c8e51189206640c88c2a44f227446c8860a44b17742535223875647f2910c6b508e1232644b89191191487e43c8915108d487611f91f4a437225c48c88f4a43305440aa80bca42f1afc373521590f2245449052138d2a1c12908c23f0519483e11f86e1037209a2906c6450c961c12905c6390c761c12904c81d1249481e03e86cb23f924a6494892b11f94816079852a91ff206c47f51eb874647aa901d1cd123548063dd85f50dee1f828ffc1a5034e0e428fdc7bb0bea0f0c37b91fb07cd47f611f826ca3f721243f251f98f820ee437187dca3bf1ee48ef51f7a3c20f9a438c88b108b247c4224807900e21c411e51f5836a47ce1d8826690ef247c43b51f187fa0ffc2db496b92de25ac00e4499893216da8f7c4eb0a7d47b606c87370a4947ae2e686d10fa147a615991e7847e0ec41c851e5828e17340ae51e3854e2ce28f0d1d71115477e2e687ce91232164386c91710c91c2e38586430e19207e40f889091d3201c4748636a3bb240449851db819600728ecc4ed0a49475e48f891ca3a31eec8e851d59112474e495884ca3a317dc0a486f7079e1f940ba91cf926621564728854a39b24ac49451cb87660bb28e4c3b104d12126494892b1111207640e8848a38f133c2f48610a38b051c2e0839902b9470e0a485ed078205ca30ac47f093d184e30a858b0c25) (q (ReplayFast.packedGroup 6 0x4c7429690b5062a4dea9b9d0f921ce04a409b90b5220e505492a937321e1505688890e70a56085409b91070a5643e43d1910f058e501c39488f51232240c9f890f0a82308849b5540f910e21baa05c3dd03294eee0cd83f510ca22840ee938f08354eae873910721f2032c9d588a911b223dc295867d042a4e929d5c52b087219f41fa841b26ea14b488893a1864e04820f6c1ed061f0c3c1c84913a72e14ac33e82030d5223cc48b8865122642d406593aaa72f14ac32c90f0a6fb002c05f535d90ca22840ee81db08360bdc13a852d26b918b63168768a6f701d409092b7801a017a286c5ff256d140601892d524364d52205c03107ea219c4378919110e225c455840a883300c41fa88f511e6246448b88971142102e205840d0836106428685010bde11d4461c599118614fa9bcc20326324c0698086a8a4ab068c1939254a6e707c4018852b0cb219f41fa86a911ea246444b840d0a1e1e4488740ff85be059407f536b83464e5a956c69b25594d6646e88bb923e22ea9aac3f30cb24d62955c3f5281d48f61f9840c9fb3066c0ee4913833619fc9dd482983364f6413d937c8d4b1a549c941ef83460c9c0f740759fb214ac10b936b08a248f4296937321f24de403a940b26aa437c33f812f216a153c88886a5026a41f441482f7249e05bc0bc9059269a000c02d48298cfe066c0ee886f110e23e448992aa8d4b14ac33f8217105620a444388d911f21aa438c86a522194d56917937a80eb4de47ec936b247a14b49b990f907f614ac22882170d463b247628233034604bc85a854f062a444433d813520fa032c927817b02f2416402193a100b6007c9aa801d02c601d416f86eea74314aca08882aa6e714ac228821707ea19f4024841b1152228446c891711ee208ca0393a1221d4dc60b180f4a47b14ac7ec936b042e4dc49bc923d281604bc85a922f21be19fc9b9941390de504644388f9274b4b54878522f834648ba9b9c52b0cfe0fec10b93a5084d48f69b883fb0a561a8c91e8232a6e314ac7ec936b0aba1a8c87c846f26f24dc4119852b042e114464a852f26e54dc69b8812f216a0c54949540f8a62106a9bccfd926f24dae88387b126d54e9634f869721be44349b0c19b26c14dae9d291071fb2439c9b593a507f6109c2958697281b1c64886540b808e502c0d190de9187230c48a88d0a817011c02290df216a48be18a922ea81319fc9c0536b8a8e4daaa00c0770b6d4e968838fd921f24e94024852b087a085c3d5910f280e500487853a59fb2439c09991071fb243e4873812d216a0124295843d042e41f49d2937726aa016c415888711f2501c3d1910ea74b0124295843d042e4e9487894012675501e32b933aa72f1a749cb510b8a561c7c38c910b221a501635f87e90e09500e36085b6a803009c295821727ff23dc46c882900b54ff690d933aa7f71afc9e848f190de18dc44388f0a7f31a44884c3fb221110961fd854f08494fb62eb8524a21310a421149118402011c34489108a574fb4295842924f6442295ec5eb25794fde34686b6a7e70f8c0c653eda1f24fcc9f6852aa7eb089403253f38f5a44229f8c6630a1e1d029f7c16f023d4fb6883842d21e120d648b8834a50f066c9c181db05ee09cc94353eb885201829f4c03700c94f9e0bc811ea75701549d553e580164ec29f1d3d320f92206495888106e14f863598652a7bf0ec41795381833607f49c053dd83e2019a9edc66927314f6634184b726254f5e3258708a7ab0be49c153d3806e01829e8c7d50dc94e2e35a80608a574e2c7ec91090a564f3e1fd869108ba108a9e6c1a3245d244698c87290ede244443753898f060cba295d38b1fb244243d790e727121ad49e745278a4e16742955389a1f2439c3d6910727a2437c9e690e70f5a441c0f89389277301549dc53d1a20e08949e6c065006e04dc83e53518f06155a409c12b27992026345805503360fd4035827526a2204c4078809110e236448c88ab10da20dc20d81df022202ba9e7c465220e04dc9e6d07d279700dc02f53aba7064c6417b93ab22214f2698993c781664f1641c88a4a78718ec38453c18b5a169c2a853bf806a017a9dec03500c14eee17c81dca74b14749d290f085ab0b7c16a8390a7734dd49b3931983364c629dbc40b0922442a9dac2e501f14ece0b1818ca6931a441fd845926914ec60bc80bca75f191c324801ca75b0fd4182931d27064d9e9b388a8a757152409053a984e602fa9d3c3fb0d1e1164956417f82fe02f29d2c663221d0c8e0249374863b0c741918390a74705e499953a180b604e40978135003e4d5487390b520fa058c17286eea7174e2c8844911910e244a3b9c68707ea4c7429c88a90ee62364488489d834607b2408c81111394e7e48b8908a7171eb4883813927154e7603980bea737066c02393198d124c629ccc6bf0dd14e5e18b81eca72b0fcc013840ca7271afc38453918d1a1c229c7c52d271b0bdc090538b8f5e439a9c4c79522214c0e422884e8ee3091c1c8476da606225a318c7710c621db29c3c02726bd4e1634883fb08b2108a9c1c19b0d160772959c69325654e0613a81daa6ff09cc061537d91524d9c0ed537b825e42d29bcc13921cd4dde0b1803b01494dd61fa86870a5e106a9b9c79922214dc609a907ca6df042420d536da462228a9b5c12d2169) (ReplayFast.packedGroup 6 0x68c92c48fb8872501a477c043281123b617d891091cb011c9c048e380aa4eb246cc3f52639235e02a93d491ab066495848d38f724b32468c5d7240905760a3815c82eb05240ba47d38f721f4a0d9c199036506b60cc81ac836306640d8415f828e057a0b0c14702c105660a3815882b7051c0ad440787e6101a204c3f30811103e1f9840e82ef05240bb4173829205ca0b8c14902e1077e0cd81de83af066c0eb441b87ea106a0edc19b03b507660cd81d88fcf1eec3f347e38f761f8a3f0c7bb0fc1233e3dc91ea8f9f1ee43e7441787ea105a3e8c7b90fa11f963dd87e4912711149cb40c99126032242bc89310ad212e449884a907b239441e48b191ca238a443c8e5116120ae443882a88fb236423e480f91b2203a454c8d9115120ee46c883a80e3240403848af920222ba43cc91510f120b648f882c901b247c4064873925621ca43dc92b10f5233647d890e9173243445c4831923220c2402c917100918de4778636915b23b431b459991ae1662442c8d10b31220e469859890e723342cc483d91aa1662416c8cf0b3111f6456847c86e322141b8480d91060dc211ec8730479032641e80c880e320b40384009901a0022402c8050011203e40780089d8b1a2c02a84af2625244e02793d8921301549c1432388760c8a0d7c661035d240e02a9314912f0ff495f48658bee4b3a409c20f25ad1f7634992b481af054c06b47358f8a1cd20f5c1a303d512161fe848482db053c0b641cf8342073a0e6c1a1039907260d081c8839706840e541e9834607a2364c7c70d910afe0d382be89f30ffc27c41c78342071a0c1c15103051c9e3e087dc8a570e9c8ef44258d36109228fc5dd23f1109e027805520a109c61c2837f065501ee03d90f9122601d41388427009e41649f2805e884f01ec87c891300aa437c027905904e2109c431850182360784060442780f643e4489804f20b24aa4138440d89da154203dc07504e214ac206881321ce085403a8271081a204c873925708b6441c09b907d006e14ac95c91110cf61a7c1fd84270a9a152c29680cb03460074878865908521aa447a88f31232245c44b8903121214043b7876905ee0cec3ef923b249e0f7428f8863048a3b14148807b09061c1228fc2711d8a3b249bb807709f616dc3a0851f221d1406138840d0d3e0fec03a84270a9a152c95c91111026439c92b845b220e04dc83e80cb034600dc00e852b21e219641f984291d8a3b243938729221e14042db848300ee194c818866f005a4eda280c1670a3e0292206c52b21be07fc2064423906a2252210c7290e8110362958075084243c422d91070852437c33f819b0a024b5483e88f511e6246448b889710ca108c873840d0002076c139827520b24d3c05f44238a5643c432c84290cfe066c13892b922220bec9bc81d9009a09cc94090588843437c1fd807504e2108421185470c921a5c883910d2216439c9ee852b0cfe0fec03a8271216a4164878844525aa140447a907d123200dc0658897269e0072885c075026e4f8a85ac52b0cfe066c026827b2826076a47cc16f016d21be2228500907f1d344014813844248ba206c271019601d401b852b0cb20fcc20641dd8cfe066c98081dc84e301d485a881321ce04a483e93d31026439c85a8131220e01d422d936f00a643e2135c26b06ee09c2409c075107e204c88388f910de244a47cc0751026441c41f90b500a643e4437c69f08b6499a409c075107e088440990b4907f42d429590df03364eec41f910703fe442c9a2886f110e23e429581ff0cfe4e92885c051060a4444489869b22154d3e03a80370a5619641f9801300e640c4016840d881a4d7c27d9369221d4a562229354907f01d402889130a56116c94b9111060a07fc9a7886b11f620fca0693e3018e044c0b783ef2529503603a845b07f614b421053bba16a437c028936f220e42d409890e6a75701ac059539780624d529b9c16301ea004c04d536f80ea244c295940d08b64d7634b9266a52f116c1fd92aca3d31afc37251cba6da4c4a192c32502f60472763c67d27764a5c99d49138a5643e448991070872472c0ff91e920fa04dc8738ec7122e23cca0387a5221d3b1e4899107239614ac0ff8ec7216a43e421c819b0cfa0fd49ae51e9a39614ac0ff8ec7216a43e433e8913220e10e406593bb122e23cc9d24ec78a5643e448991070872472c09888a1275a439c32b91110f26443a489c7b1122522860cd867d07ea4cec479891710ca22849b781dc9d870f5c8f44913a1f214ac9b9852b2396439c10193970aba43e433e8ec71d86244c9bc933b20fa04a420c90f0a39714ac87c91cb26e710bc87851cb80ea437c9b9907d006e472c983c22100bd07b611081a3260e1a6413f828503d9472e83e90e72396441c09893ab2169472e3cb91caa743032c9d051cba39644429bdc2c101f5472e87c83f520fa4e5c29590e7042a4cec479891711424c7485a867d083614b403a80cb02420c6c17b8909006e1e8c88787290ed64dec9f48585014a472c07d537b8a5643e433e83f520fa4e5c10a933b11e6245c450841b0a5a42d4065812103c21f7c85a852b21f219f41fa841b0a5a4aa482c93d90e1644329b9c07521be14ac9b9822126f6228c48c88970f62441c9df903100524d54878537b80ea504488882210a5643e433e83f50836))) (q (ReplayFast.packedGroup 6 0x12bc058813121722ec4297813722464e848405029a796447248fc07b0f26247a05bd0b1205a012c9d540b5848e194a002c0b7000a02d2495d23f220123e618a81e9024609cc47c49198c861b923c9d23f0161077e0ef90fd08ca43ea0efc45b08ba444a058c0b100f6235c0ef905b0633119495f41df8162414403d88d703be415c214872320ba1ebc3ca905320c607ec9dc41df88ba4afa058c8d700f6077c05890e108ca24aa058c07b03be0c64257879311ae02c488f90ac8c671d5429040b188524efc814804f095e436c966802d23f205bc99990750a0e02c420486332395077e18c804f00f612bc46b84290d163b1445288ab1072503c81a846504ea02dc0ef8919215e041485b50af8632013c46b842900f63b14455940f0d1609d40ef84af114a20e405b81050632013c46b842900f63b14455940f0d1609d425788a5107202cc0018919206a228c91890af21624d7c3d490baa1bb12bc5d8503591ae10a418c807b1d8a22aca0788a510721a2c02784af082209d405b81df123204149bc50238c0e065248cc919016d0c6646b807b0632437422e892b8e46438a41bc65f00d600b412c8089246e4baa18cc07b11ae1e4c41b891f21de119487d8275009a066c21493bf063242cc098936e863340bc246802d00d60fcc18c907b0a0e102444a8835100a24ac0574319a666032c0b78319024120de214845d277e1c8c13a804d204643d481a806b005a12340598837246220c497580890c560a9483e53978a4203ea48cc16f1232077a96fc48b25bd4e0e2838408a6df1ebc872536d87b60e429b1c607031d496642291c4a23f14c45d851198d2e490a874c2e50a4102c61f9806b091a02c487450f190e6210a874c895081102c641a8805016224ae06293ee8f27235c35a88d700f641e421481f120ba438c87390fd21ea116c8899023046224ac85c87930d121e648914793809a07c49d6925920fa219c001923126be44848748793224543a618283572705439e02690e6925724ac82e902321c608c40f8925902de0d5c09150798e4601ea83bc67d262619649b150618cb21aa282ad2e911e64cea811c4b324861a5c88f492b8cee490a46bc07b21e224ac46b891720f2413c82b805320fe019400f8035006e4154811904d091a43a482e907702521e9c82990612822198c2879063081e4db446c50e980a64dbc29c906326d64e5a83fc225257d41e646b9111276d108e0598423081141de83c907728221ea429390e920fe446c88c85390a1e35aa874c531025635ac2829082a0ef4e9483b812b21d14e0685990b1204e12bc027806b091a21a643480b2a0f341e409590f2a60303ac06b51eb8e461e5c891510d8cae1aa25cdc02d23d5235e49590f117364434033891520ae4144345904f00a207c4116905311ae21b4454841b0a624c02886cb9b125643c403d910d00cd443e331923ca21b07c41169381095e42bc88690d902621eb4887510d809e44329c0c22d122a42cc87287ad27012e6e03393b7046243c44958b9aa6cf3f649b3841a9737413c1ab8b9aa76f49ac495807b172e12bc48f5379a16612bc9bc4b9b973604245ba53ad84ea076a9d2c129026241fa9cbc12920a54446112806680130024059492b925649ac888807aa707041c5be507d84ea41f29c0c13121f542be02790af215a07ec8865379a15a013485990b903fe44329b9c2b501ad40c681890eb03fe4362004c83900114dbe016867d23d64db420d53698a464d562d684a09acb14c46b2534f8a6214cc882534da04e14c4819534b8cae0772880c4b3095e44029a2c60303054c762409272a62b3af476085b6a17b0be417d90bca1e343c403353018f5a416a967c4af009e4b3c8fc92550d2607ac13980b7106e20e491888a5262618ac34390f720724ad624692eaa3f3013c257902921b64b3403580b110d320dc41c9231114a4bac31593128633415c817806b05ee47e486e9301009a09d418c80af220a20e43448868a1e30184006812105ee047c0b79315256a245401b8035003e01ec0f88225045a4c748fc84af21e2408c82a905120a612344848867026e48c482d840909f603842c4818715d547e682b902f23f2437298ecb97262b4ad4495c91500f61eb44955301a1ba07ec87251f980d6013413a91f8a56b4ad403352d7900a2252967c04f1d8a229441c8275016d21a643481dea56b01ec95a92bf8e46417295ad26b00f6018401a800d02424ad401b92bf095e2e5a966d029091a436a95fc01f21fa40bc877907b00d612348f588991066021c06f80e116c62e641a7875505e94ad69359110a563013413a867f03b54446888891ea4b3013413a81db269602da902c7230e36447a481c90326ce24228fcc0af2696075a8f5c48d25bd477e09b904ca23b43ec09b907aa22310d421590f4a21f109c82d90e1221b1a2c13a9059a0b2240a885c7230e424472883c6b30f361e9c39a8652a1f31a3435b87f5241543c6213904d20ea439e762868b04ea416286fc92d216b475c467505f895e12b482f507d81664d2c0ed50599156503c0ed5031842a07ec8714ec98d3207aa495c92b21f610ac879492b887e10cc877491f8e4643f248cc2f70245245e34f841e922b1a4420f45098b821422488c04d26991d0e0cc8742921f00ec9b9490d8cfe4de2414c68310511dce02987729203) (q (ReplayFast.packedGroup 6 0x466c434892b224a0fac00f8037006a4614855904b085a141c129902687d74fac8dd81131012466c495912507d613f6333918487d713f48de912510d20fac8129185019600cc855902f113e20540d882c31d76017a1f5c4fd237a449416083eaa05f141c91e43eb90d2017c030822508c644fc8d9918500aa1a2c873803320da06c41f58858a04b21a481288671146017c112913f00aa1a2c484938f083540969189185006648f427d850701f642aa27ed12510d219f421c865b204a13f48ad86a911ea48c494188132156032c816c4a92309409600f8037006a4614855904b0a0e3b0612988ca89fb196c02f8221227e015421c867d10d23b1c8c280cb09f924ae404919b022646ec49591bd0072017c760821d227d3b0621c886900aa3b0485580cb1d8e19648c24ec18cfa21a4437918487d74ba41f5852d083524ae01c822b00bd21a60f888690fb64492434c20b03e6081c8de913f2566456a404d1bb1012007c01c8037006a461489290ab2096141c129886904a6232c93d91bc9197082c222902690d310a422e9027041646f2404cec100c112c638c88ca8227202482580350226466c25891bd08ba0182258c11323362024825803509620182089d0d7022641b40258809209600d48dd84110a62155c434892b227e4fd403191bd03e2087433e8439224a106c32d90549c3b23dc99d492b80961a2c49588ab281e4f749d6492b8a62106c216918490d310a486b853120da012c43491bd0cfa106c45488f7114648c48c2889321564f2c0f892d490d3435c298906d08c643748d941139012412c01a805f1012412c86b91bb03e221a48928e1d0852044c89f8225237a196c258919b00a614c433e90550835044e214902500a207c403985310d16106c455940f022521a611388689013435c8dd8809125540ae01c8060a05300e413550278cce4b8c913923c90132024812d19b1d83117422b8911895646f2404d1bb21ae20248368911082214c42ab8b29204a3b048de502580fa118c8c291b3084612345d34ec183fe44fc05b891f8e3246fa488c80920da46ec0f8842921ae3b0489f813122b6089c1169125237a00ac12988d510b201a4258919a9013435c8dd806b1c3a20240b7891f279607c4488913f1d830884434491192221a2c33f919b08ba46f248fc91f21ad3afe349866d113a07ac0e68ec30395202670e842900d6435c02591bb1d7e466c2ab853102622c3c8ad812b020642ac7608809227e08849e54ec1805a461275fc07d08ba115c8c291bd2366108c1f9802d091a2e6c4b88b09112a040c4024ebb845a456a70ed0d7237624ae0308037123f04ac855490b86fe09b247cc46100cd235e0d8912491974d748df489ba50606c2434c13122b51f6e01c805e8f2707b444a4503802603ea27ec86f215512c622b84ab8e4646ca254c033247a06c427d937a894719fc10281da8847128c2cf84a887d71c340f6890900264e32034c68b00aa066c1fa870d25d207b4484841b00d2043440243198d16015413b84ad20b1095e018938283db1a2c02a81df8e1a044e9d481da81ff0a1c062c69924a502de1438ec881630f6419640878f1613dc39880d6800b014c9554003800602c446b842900f61e4c82b8087209e014c83f80b720b614c40ef941120c6236445393431196001470e8e1b0d3207b444e82f70256413401b82df07d603fc0b284fb01ea15cc0628607022605bc0c841df8006021c82780b720b604c482940b78006235c23280b6810f000c05888d700f6021c18c905b03be4acc12b9052882f1ca49af876f119a226a12bd3cb23bd077e00180b7a57e01ea043c003016241fc03d400580f6417c5d84003816223e411293bf0d2607ac13988d708ba1194214807b010e12bc0278005016e000c819806b091a00b44344003844a1a4c0f58273277e12bc05b804f03be4d3481384171146229491888390166000c9af903702621ea481541df809e12bc035802d01664e0441c8531114a105a05bc04f123e02dc9e28416800b021c027807b095e02c447c8225277e1a4c0f5827311ae119421492b324aa0014819911b00d61a1c9e44005809e12bc12b81df266605bc00292cf107200b445293752071077e0ef804f095e01ac01680b3084620e428388a526ea421212bc04f205a43dc03593c726e9077e81581372049021e05888f9044a4efc349889d05ee07ac46b845d0d4610a403d81df1d763afc877902f00d612340169029095612c4495827f106e43fc35f87050fbe1df488287db21664d3c0958631121648c441884090112021c28184fd04ae43c40ae47db8cd208949df902f1d823af434981eb113a0f5c18d83910fb6059401b86ef1d860ed4373502988ba43bc11293bf205e00b403d86a303be1a4c0f58273085240a4859804b084614143d09102a053089422e846520511f6e016848d20f6141c204889910661f6c044824b0dcd40a6959902921c9247e8798531216123e605888d7085201ec48f84af009e40d4110941120f2448c3439313114a20e447c90b90a722ec2211c06b091a108a82ec60f105a237281ad03500f6235c21480b1123e1c8c31392050d32442c87a804f095e41d445188a5246220e49c98bb304e61354059800320b941d6989868723d5417697586630f464482828c04f122609e49e35035a0f243ac889891f00f6) (ReplayFast.packedGroup 6 0x408487e802b2042084c46b9125004a05ac8de906d00860774412928321ca470409c8133237642ac28e918526ee199c827904a9d7f4614254c6670951235e015902102d646f47d98faf043e42cc75f472d843e0732142c72d057d05ae0b5802b2042247c34c82852156235c3eb91ea91af00ac810828521091f5e18a889c850b235c0b5802b2042085c836891f0d32010c7d98faf0fae032c0f5889d050a09fc18d839123ba4494012865b1d82016c4129231250640b28eec03f05ce071c1db86ee8faf00ac81087d7121f009c8c247d780564084836804311ae435c3eb91dd042e016c4129283246e449495a88d5121e412a91bc8d7005640848368043042e016c412923102d6435c3eb91dd2382195c48f8699007e071c8c2923d09f603e41db81eb02c647f28eed1c10cae00ac810821705824a544129283246e06c48ee5237805648dc81052958056408402d9237804a477682d912491af247c34c802b246e40823ebd0d7005640843eb82e5025a456a3ebd06d02d61fac8928ec10fae235a760c02b2042085c01d904b230a4ad42248861066247e246bc02b2042009407d80f509f614740b1918523763b0482547eb807e19cc17481cc8faf05ac48f8699019a07ac44e82850f4a0cb20b5c02b2042085c836891f0d32010c7d98faf259a466c8849185004e016c4129231250605ac921926708a646ec94a935f2156470446b80cb019e03342aa87eb0c321c2c142827f07221f5c1f6880291af19640159021004e48f427d821723ba449495a84a90076412a0b5c02b20424614013891f0d324b348cd91090cb241b4021821700b6209491892eb090e48f427d92830d463ecc7d791b3091a412c9219267112e11c42a0854721ae049c46b816b2155235e0159021024e04b4855915b01f2086c16088d6a59b46140159021087a085c8368043257f009c70ec65900b60cc470e52b58cb6413a44bc077112d42ce01f90b2a557203444583e6a51b435c015812d204148de214843d24ce466a83ac02b2042490c933857f20e9481621e933aa3f30084021805aa3d704cc8ad51df81960b8407d50b7843648ba2a1d0b7237a00ac8108449230915062a185410b6d472e24392eaa37f0cc447b86a8923f42dc48f91bc87d700ec0b193770dde13ec16083eb247942c60159021024e42c2891c6591105448691888f525a9447e1d6816c910748f497585c309d612544578882a23b087c75f511b8d0a4d82885c163266d4206296924283bf44140ef919b210242ac01d9103224a46140ef919b210242ac33381b125c60b04487c24b121d44160159021003e009401191252156440e114866d22030b840e650ff8d0a2392872c2c521c90776015902100b604e409691bb21ae4d240ee919aa1fb04b486b50f7890e43c633392eaa15f1a1401090aea1cb19940d850dd8cce4ad286dc683004212b497f46c988fe1b2285dc2b3065942e60158133204142de01590210f5e456c3d69074a16704cc85550b182f2435a857c27b20af016c98481da8227415c08950ad8f66111c8dd5057a0ae46f4015902103fa084c104913f22b64494959803f210b01a486b44ab805612ac810508180564084093813521ae4d248dd507f80564084959934920f7456c83ac1392375418e09390d6a0bf1a4435b44ab826a12aa82dc02b204204b4093915b05c242aa82bc02b042e408282ad27d2365414e34f81ea822700ac8108113224a08440fb820d237a44fc8ad92b321ae00ac810812f09571ecc8dd41df805640840eec4312309044e015902103ba456c08981fd227d077601582132041044e0f8802b2042085c8de866d2566073486b82e100d3049c855402b822607748ad802b268246f2015c02b006a01848298112805707748ad81132096077c86b84ab03e2089c1168221224a46f489f8253005619fc02888d510b21c349d6906d20aa10a422d80692335415625581f103ba456c110913f03be435c028822d237a19fc1139125209600ac12988d510b21c349d6906d03b609cc47cd37d00c112ae08984ab11f246ca255c4ab00cd2446402882f011112ae08984650955077e08981df08c2119448844ab8e4646f20efd04b00ce07748ad81f1044e08b41109125237a44fc32d867f209e216438692b120da12ac089846103be49fc8cd504f8056094c97141dd83ba413c8de41df80aa0184005801f007200d4892904b04a64b8c0ef88588963014417c8fd883bb044c0ee919b08b612c244dc54724d5106631184e483bb461444d913f00aa19fc0fd81130aba3eb47d88659085e4cec0ee82f921ae106476380cb2155226e089904f237a226c829c461095540e645e8884913740e410e912511360b0c9e990aa9137413c8de82151136018281cd03927d242ac82982c70586470489280390ce60732829d04f237a0854032889b8072461444d9124a09f1eb408950398226413c81c87a7237940e68c282c1042a226c81c912491371964826889b20a5413e1608335238240e489282f10cca413a829d2572335413e8928207279608948de889b27a54136019842f03624a3499d489b822610a422d919b230a4cec019889b11e940e601c821d00bd40de15983d7065940d62cd8554a04b18e49334ebb80720192495c639039521a61d891fc901300cc333902f05860fae44f88150361044e8dd81131012)))) (q (q (ReplayFast.packedGroup 6 0x208c941870d25d24b8c484931308360944126830305fe04341b8880b08f601c2255d063104a4a0c91884ab2156032c27e8543024a243c0ef81130056408416e904b00763afa27ec4fd0249418e2a1890f03be418a255c181217212ac8ad4125a24a247c0b5828926ba466c0c08069043e44fc345822922b6243c0ef8113005640848c2843120c60494411490f8056243c8104fb3819e0072363c68b03b50b7642d904e824b1c3497484b103b63f6420d90d704e60bdc29681248513060435a806883bf06040159021008a011c02490d7227e41fc8cd41818056408416e912503020114023804921ae44fc8cd90b7051106067d9919b0d8e42ac48f86970056408492181810d8e077c85546c79f66466c48f8697221200ac81086c720960084836833120c541b68de91850cb23ecc8cd891f0d2e442416e912500d2044c47b86a90cfe44fc10d82898512456a363d18505ba449401f81a107f605ac039801d0196435c48f91bd0d2e44240159021004e1964363833111ee41b283ac0cd057d41b616e9125237a247c34b910900d2044c354867f227e086c83a915a9f6700ac810890f005640848de843d0cfa418c411870d25d23ecc20d412582f24a140924fb38a5a0b74892806902d600ac810906d21ae3ecc10d915b02664e8c8554fb3822605ac89f890905ee048c9498fb2a0db01a4089802b204204b4084915b1212086c89f5063822600ac02d9020a0b7033c07a4fb3a16242aa16ec02b204246f416e919b087a01240898fb320964156012885b25693ece01581a900d205ac7d9891e85bb06a4034816b123e00ac16e904b1f6701cc1198287017d1e4e07f82870236030a363c11300564084205c04500b50b768de891f0d2e05ac884802b204200940d4806902264ad411c823310c203fc198831500b6011486b4289923e1a5c83a40698a8600ac810891f02d602dc89f8047022601a4892802500b620949418289209613f4827428985124e740b542898a8600ac810891f02d602dc89f8047022601a4892802500b6208c3868825250648c4144935d04e6128c0ed91bd0c56413c22c92e3209646ec8c2824b00e63b0497590ab090e00ec04f4289a3360a2448f816b016e44fc3458543005640840349125004a011c089805b104a208c941870d25c60a6c0ed428980d213f489241dda1f21392034c91f00564084034842926ba466c21e91bd0d1a19b435b4069923e01a48cd869726ba490c2bf81dd21561fac8e0802b2042247c0b580b7227e01a48cd935d051246f432b867f022646ec35488f524624e1c8c24289807e00ac8108459220641ea0eec0692336247c34b92430056408409a91bb0303151c8314069923e05ac05b913f0056408420590ab004641540c0806921ae077417191c1051222848c24289805640843458047022605ac44a870d25d2242420d82f70a5a42c409241dda0aa00ac810840b2156008c0ee91bd0cda247c0b580b7227e044c0e6800b230a1ea48e08793114101a60159021081601a20c0d0550056408420590ab03ba46f4336891f0d1a05ac0d08fb31f5e00340e682d305c60b74831801b0026034c39a86530d8e0e441448181018541560159021081647ac85548a18a1e443a205c1dd237a247c0b580b7227e00fc88190b301961a2c0159021008e044c0b5817927ce493c29682f726cd07760159021123e05ac05b913f008e044c0ee915b216604cc85587eb02f2493c8e082f72695077648f816b016e44fc345802b2042011c08981dd20b60b8417190d72156470485881350cae4a1c0159021123e05ac05b913f0d16011c7d68fb1081646120eec16b005640840ee90d7114242ac8588135237641543d591c0a0ab435c48f816b016e44fc345802b2042011c0898fad1f62195c82a81cd268e461417b840b1fb1415632b802b20421a2c0238113123e3eb47d886390c7646142059084914300ac810891f02d602dc89f8047022600fc06581cd0caa3b1a0eec02b2042247c0b580b7227e011c0898127215600fc0e68655114105ae015902102d644fc0ee905503ee42b401f9124a0ab150c015902120da010c8c2802700b60cc447b91b320aa41848de50558056408483680430a864614013805b20aa20949189104a36741542a1802b204241b40219185004e016c412923102d644fc33f91bd220b00ac81080270f661ea48dd935f238141562a1802b204241b40219185004e016c412923103ba05ac89f90b3220a18ac345867f247a4bac8cd91bd09f64ddc825848d20a944162a1802b204241b40219185004e016c411870d02d64eb489f50fd8cfe4b52859d28d22b523be411870d11dd42b60ee816b227e00ac81081f704020814892915b220646f2842d31703b540b632293d683bb00ac81090ab03ba47aa760c023088e40ba0d6c2c3035907760ee90aa83bf46ec01581352041077625591bd02d644fc0159021040a008c8368043123e4ac4436833100b6049c09a844f087a435c8dd91b323361a5c93c416b805640840b591bd03ba456c95990d700d205ac8de81dd22b600ac81088d7224a08240ef918491af00fc88141df82d646f40ee915b220a00ac810906d0086077c4308331215a016a0efc16b237a07748ad87a923821994882802b204241b4021904f0362412c16081df00b6058c41280f9246213ec91e41dd8056) (q (ReplayFast.packedGroup 6 0x2242488eb6a87b50f410f82231d6550f60d7868d06f20e2c13680b7113a50f40ef87dd06a210a47118f09106f124441b543d9d664acc74087b3025e3b2aa1dc3870b624daca048734a87302f414854378a1e0b24659543589222cea0d7c38b070206bca19d219052150c618a9346a85f39840998f0c938b054c0a88133024e3acc7408315023906be05d8379071609b44e28715035d50b62f6938ca857007c2da85ab0b4616c46f4805b0092011409c93151d024d247654de9827204b47658e8126923adc2188ebc938737940938de8835f504c2da85a31c1a3b5c0d784a71e861244632820b03e6270a207c49118c906be3308e0d03e206bc430928b081d5056061928e881f383400f85b5029e168c2538f4309222f8c975840f282a375c01b80e11ce95056218844308923d7c7bb927d1f31271605d8379071609b42da814f0b4600e401f84a70e2a3d0c7068dd71cea124412c8be3138a06ec06f8cb0938b31940fe821713873bf47cc89a38d2607aa05dc379071609b40a98155138602ec0d08a0b003a27144d182592829268e2d185b5094e0e2c0a783811c123e94a15828d1df209dc5138085134550ae10f94298e323e524e2c379071609b405d815502a606844a8801c8177270c1bc838b04da054c1c08155285602ec14681a3138a0072a0ac7151c192716a0989508177504c0aa8151282a27147d28279017638ea4e2d41502aa0544061815302aa509c0d189c50039504ea1494131c1150ae2da85a3094d50a612982591da5509ea13827904ea3bf2a13c5b50b56168c2d88e1f04ee4a3aa0dc15502a2030a970cee504ea389a505c15302aa509a4e1ca0b06f20e2c136941b02a605544e1825504b237ac0d092e10039503e257940ea5c34864326864707160e049705309a612016aa13c1cb034218fc00e49c386f20e2c136941b1416168c2da84a72432270a50bc3c107cd284e509848f091637d2509cdfd09223cc24e1c38b02a60e040aa8151051650544e2801d142e270ca138a12938b054450c8a15138a509e0568e270922378aa12d42503e608246d854259d5e07f46d65423a846082c0ff8eaea8473b3c0f98ef4a83f1c246cad2190515282e0a98155141600741bc838b04da06847698e0904a62532505c379071609b4a0d8ef91c121bc40aa815107f63cfc7ad802d0d1601545058ed304a6199c0f992e31b2a2162505cef907f63d6c02a868b1e7e00b431f815502a2072c0f88a0b1f2a08ac6e9843100b6208c6cac70d275a4dfa505c1f11df20fec7ad80550d163cfc0168d95071605140a78381085e1964a0f928b115248f49758b9b2626106c2e1848909d617bc41688b5097a029c13a828b13460214505541f80aa1a2c0aa815110da4ac49bfc1db26fe38eaa0dc15302aa068c00e83fb0c7e506c7048f3f1eb600b4a0f8ed3039607c410e821f1ba63e54224942180923872a0fc25312a1506e2d185b5094e506c12a8a15284250642d185b5094e095450a8379283d508612a83790b46124438f8f3b283f1b3c50f941d8f421c9aa0dc63f283609644a8541b9bd6072c10f94198e3e3812a0bc7191c1950560a981551416282400e541384aa37aaa07d2191bc550360838170a8130b8c0e453ef810a057a9f5c66f0a414f8e30087830236155243ec87d11191b163e386c50b6d4f662e0905aa7af03cc3aa8526a7ab045c00e53c78bd61eec0a385c110594eee27685770a454ede1748292a757091414853a987fa127a6adc5e70bd6356a9d2c47108d21a4492153a3909a184a9cec09502d94e3e2d685a70aa94e360ba9383909a183a9c0c4e508454dee8b6900d0862462289fc7b9227d4de627585630a294dbe44b85b6a0ff19bc373864b0eb50a4e33981ce851f0a4c1bf828e91a716f483f88d2a6cf078419753618eba0caa89fd13f0fa14d3e0f0934d84e20a329a5c5c310594d0e27a80d6a3bb477449053418df24b3e1e785f90fc94a1633881caa15b036485641618746058439e884b124e4a12966c5c90fa14a5618a924ea51b1cc483a525f814e497a943c6730ce21c9a942c6d50b921f4a91bd1cd220548562e488d2a3d71cf4825449588ea12528eec8bd0a2947061e187e2a20717d488151bd87421cf43e7453f918a14fa8ddc4110aa146ce2fb83cf2205466e37c87e4a30b0acc177515b8b4e129289fc83d124944962a18492a21f11d4249492992521c92825c3a120961f3a882d1cd0fc9440e37b87e4a1af099c85cc671039942ce0da82eca16313b42a950ad8e6e0bba855c4750979421606c82f0a0ff2494458860aa0f7473c0ba48b7916e12e2836c6cb04d9418e37f87e4a0b7037c0ae504ba42a0b32810c7e5116e12f27d8c38504d13eb649684e910593afe41e8932923f1d943f1490f855e22020b0c39d0b8602140728160918b231449948878d36499a2a1c887124913f624285b68957248c457849486e3099c181c2430dc90bfe01f905a8513192c372425182021d74196424d83c20a2a0efc66d03910606333904e82d7081c03441258cda044e01c81ca821b081c827407188ba2452034c03321ca489c9af402b923e01a40c0828926ba466c015868b227e088c25590b2805713f42a18125121e247c0b5828926ba466c0ef818100d2044c053802b20423eb47d884ab21ae0b748598223227e016c0cc83f5104a) (ReplayFast.packedGroup 6 0x4ae4a02812f1d493aa679094051e4d0b9610b80270cb20554449923d26be13ec1728df323f204bc71193b11d0d0b9602d82e5008e053c78093b51ca50b9602d8049025e054c0aa81a31d52086c1728e6100825182172c14f02a20b92754c14f02a2016c097804928c60b9694a80f905ca3aa2a31ce61245e392aa2fc153029e00fc07b53fb8cf236746da802d27f607c410581ff1b5a36c4a2f889326be36943f58ddaa8bf4dac6ef867b0aba16ac2d8889525d21c646eb86990fae36a42aa8005248636fa9fdd3fb0cf619fc6ef8db126d6086c6d692b510c24a2c7de53fb805a19640a9814f0d5221bc47a8da524624a0c91e935f030213ec6ed8dad05ca00fc07e46798cb2054c0a782150cf21aa443788f524624a0c09c8d9d1b4a00b40c0923d26be36b427d8ddb007e0ba407e46798cee19e433d945f02724feaa30c3fb0039517e09c8dd69f7b19ec33c86770cb23ef46eb93fba80a377a7dec027270e4bac24393fb1f6a50147de53fb8cde1e349fd8fb8a8bb1afc985545b9ece1e347b154558c52063aa28c3fb08d943a60a9814f0b4616c407b90e901e9513e32186e8a86f054c0a88547023d50d633d86a8a827128437453af85f629427d4c15302aa4eba465c507193920de3ea86ea83930bec63d41af82a6054408f40bb8176007c1bc838b04da16d42d181af1c12129c79f81c91ba600e401b94131da639c441b8fa926fe3dcc23184611f2a3e1c28388caa6ff123459d4fa99f523d6c9bf8b39085a50a6a0c8f86a6ff3d6c7b9842b095e332a41bc1af06f20e2c13680bb1e7e07246e980392826168c2da84a71c1220dc9ae8457167612347b94837835e3e9441b94289f53486471d4837835e02ec0e48dd300723b4c79f8e091f52007ca0980371ce24fe441b4fa983e6082c77c8f950d26117493348378302409c430850725163e1c86e8661a8323dca0e4d219035e0de41c5826d01763cfc00f8e090cc23b4c01f81c91f2a112410b86591ce238ec8fc8135104a208c1988f8724621c3447b8b9b25623dcc77c88370d51284e229935c906f19ec33e8faf1eb61514229891683933cfc3308ed3039220dc214843124f63d6a0e4c66d03e207f410981c91df23c743498351113920de79f86611da619b47388837104a208c918870d11423ea4a1a94371eb64dfc77c821f2812284a9bfc15502a21a2c472937ea86f1e9c7388f3f029e168c2d88f870a46095c283848d1ee611546668085181550d60248047008a3d6c77c8ea10d22087c3eb8a1382663c7241bc135024e016c7c38ea100924d247ad4661841206044308331106e3e543308f5b009210c402d4837841206044308331089247e402d87191c76011c7d2941b050e3be2330c2090302218494593f921ba49f47b9440f826a3e1a0d7c0bb06f20e2c13685b50b4606bc207866104b250dc41b84a7142650d4a27846328a1284e2d885a3006e148c2da84a70cc20964509849119a2516c734945526ba3982a2dc14f01c22f8a509c5b10b4600dc29182591e6e13845098cc90ade334241bc379071609b405d840f0cc220dc2488dba906f103c0d780bb06f20e2c1368661286e20dc9ae8dbf1b920964a2a8dbaa8af01ac04454558b6a168c21684a7199120de21480bb081e0de41c5826d0cc248646d088371b7550de1bc838b04da02ec20786610b6a168c25394372833053c0a89418a86f0964a27543584b250d2a0cc625031d379601c80371bca053c5f180df01c232c43aa8cd09bcb053c5f183790b460e1c2d882f30a5232c40728cd08cc3367401c803728261c7c70287a11bca37ac6fa83790b460e1c2d88e1105e614a4a1b440f881e506420786611bf249f43908dfc8cc3103c0d780bb0e3e381434694570cc210ec3d68e008cc3007c38f8e050092016c41292312506516c6f5866128a9516e00f803f1bea379432f8ec1114238043d38e10a8af38141bc838b04da07c40fe8209042637bc6f58df3113a19b41a881c8a8ab504c9718dea881f06bc1bc838b04da103ca2a94570e3e516690c8e36a8af1c7c79d8431106d5156a2a871f1ead51562da85a30d2e499c21484a728aa486412c94351c4d515641b94518e3e3cea207c40f28a1514e21b8f30a8a316d42d184a504b20de41c5826d289f284c59d440f881e0824330904f10c20cc40d780bb003e05540a8927d28920b748fc8049008e50fe715943f1dd15126a248431289b10ec3d68f36a8971ebc78a54498f5a511e7a984471e595116a228f4f089a3d4aa22c43708763daa6f4d35d1e9d103e12c80bb06f20e2c1368de9081e511401f81bb04521e842d185b5094e0de40a785b10e4e14a4a238cb117c633546688e798e7a039473c544789223c247a38e5d058e1b3c65b544580ae50f63d7822ea8571db402d440f9bd2096402b8379071609b42079425162d103e12c80bb06f20e2c13685b50b4616c401f866d03be129ca15840f28121c9c294943d03fa3b947298f010922143c668543d98ca1b3c635440f84b23b8478481fd081d50ae1bc8387066a51126f4c1af01760de41c5826d070e50f419a8de9285600fc0ef94458f420bbaa15c0b71c3601aca154de9835e087c6f4944382aa0544a1fc287018537a6a1e82590176007c70d806b287e010c109801f1bd2016aa20c62909b950ae1098259003e50aca1fc8251062))) (q (ReplayFast.packedGroup 6 0x3a721f2c6310206008447d8f8302aa054c79d81a10b4616c47d081af1eae0fec00e803f036e148c7368507164d06be02492fd0645040e0108f3b14263d5c02481030cee3ea434c803f1dea39b40fe812700b63a7441181af25d214b433c410394263d5c02483f300421afc3cb8fa107ca07c40fe82131dea3c6405b81eb113a1f5c71b827305ee3a7403588d91146229441c8705015e1f7c08187730c6a202a1f2c6870092054c0a8805b10464ba446c86791e0a3a7207ece1901fe0de41c582670c62092c07e879524fa02ec35f84c30d961eb43468e011ea63e4401080490d0e3c0497f805b1046209c38692e9106a21d446c86790bde4c5c74c86f103b60aac7788725043e02dc95988fd1c663c548e9806b015e0f940b94f018426512a73cc68d0e0903f607f86310f2a16c42ae868d06f20e2c13380bb0ce2068435f85a3070e1e8429087350ca61c1400887a101760de41c582670ce21fbc3fb80fd23ea252c1548966946b0e2c1c0941e81fb054c0a781cd01fa1ad45408a87146a39e44d74e1981fe02ec1bc838b04ce18c40aa81530342168c2d88dbb1b9e49f470c8dc91e02007401f81c11b4a148c28387951b9236fc0a785ab0b62377c2a8852f1a62037c60d4f019c3249f4346867100223c046d8821f113a1cb41a8879502a616ac1c083870b6205442a88f27823e0cb2780c0111c3237246df86710b5616c478081cd1e4e377c2a8852f13fa0aa40fd8a6906b636d2793cdc91b76168c2d8879d0f1e36d42908ddb03f614144fd4f019c3237240f882291b6a4ee447d8dde9c331a3433881a10d7e0e041c385b108be1e6c3d986b70fba377c6da832b220e4ebc6d8463188524d743188dbf1b76373c681c42d0f5a3722318c6310862111c7ab87ad1ea518c6796944d1e7503fe07f86311a0637a6214935d1bd21144224843d1e8d37a66df842f1b75340e31880ff0852340c6e1843526ba36fa681c0ff0c6210a4227843d1bd130c66188449089e3cc2618cdc3088236ea318c0ff1d4a11242a2c7191e850b961c5838102aa0544061926524cd03fe1728631042e3c9c2a2802101fe30c4477867d0092016c19888f70e3241847a14c3181fe0b947938e1907f6130c1c5814f0b560e040aa815108a64ab493387ed0d3e0a3406194270c4a33fc6828d0318622fac3dd86f7079e170495e4e198e323e2a6c6c043008a38cc93c8e1891df1c647af40ff85ca3c9c6c68f470c62151401080bb042e03fc5098f010d323ba4023921900b623bc7154f018cb21afc38494051ece19ec8df802123f2016c7158047050e3ba207fc2e50c6203fc6c6815502a606843518f5307f64d7400e8f01007e3c540998e689e8f3cdc5098f2c9b1b18c41728f270a8a008410b804900b60cc447b8d8d1e6e4cec32b87a31e8d363631882e51e4e151410b80212841151610b80bb0d9638046fa80270e32383450985451bf219f402492fd0cf1151601384c3142615146fc40ff9e4e130c318821705ca02ec365871901fe38046f58e0d004a284c6fc867d0092016c41192e90cf237d42a2c0490cfa363410b814525fe016c2f78825243248c46f184b5224503fe7938631042e0b94010854501fe19f4024905500b60cc447b90611d6d151610b85451f7a3b2a2a2ca130a893c9e79387231bf93c9e318821700423c9c3918f4f28423cc2793c5b50b464a5425080bb0ce218c4010821705ca0fec95a86bf0dca4b54793882524623d2c3918f3111421f547bd53b184e6506a96ac7231ed54ad639187191eed4a56318821705ca4a5407f9079256a1c647de886106621c8c7938f76a52b008410b867d00924bfc82a807b095e414690c8e1a81ff085c35185b50b56168c2d8931520aa1c640238043008a3d7c7748e2b1d2202dc07f83150471391e2578e469f7b085c82a8719008e010c7c58ef1288638ca7dcce5d1d1b50dc0938e8c9e97054c0aa81a1003a00fc7328b9b1cb93c9e01091f900b6011c02294371d06510c70c4545a432114c1c5837907020e1c1488b21169e509c34f9253122e49e42a2832d04360d4c1338b8505322ce2318c6311d4b1c646eb48a780d612dc828463185ca372405d86bf1d4a07c40ff82151b6236d434c889d016e4dac3eb82f71b42377c6d4804b0c5a284c6df853911b2229c38288cd0fbe18c2752c0bb1b760b946e48d9d0c5a1afc0aa8151142636fc33e88fb1bbe3a947a580c31b42013c7934f4b9e4e01540278db1050e3682793c15302a2236420d8da91e0b14b408f4ea5805a196445188a924624a0c47b92eb0f26501c2438dad1bb619c49e848fb8d2a50123c9c20b256918b63918dc285cb0b946dd80bb042e37d43c987191e861afc752882325d24e7c47d8f2d0d2e490ca0287050a5a3d2c3ef867b0c5a50d247dc32311f63d2c3c68f469e0302ec33881a10d7e0e1c2d8945108da1a5c32994050f4a1cd2754c55d027204d47848e5d007e43a2752d1f91c8f486471347938042085c47a88f725060cc495a805b1d6e04e40978049008e3c247468f2d216e3b92172c2e5017519e6024841a85cb4fec10b82e5104a0cc491888f71f7a4b52172d3fb042e19e432c82e5246223d438c92d5286a4cec33b867f1d521e4c6fc8f5f1ece3ba48fc831701fe38aa3c9c55d0b5616c40aa92431d4a3c142aa8fb91c2a1e4c8fc8e469d4b) (q (ReplayFast.packedGroup 6 0x1a4405d866907f616d41c583790b460e1c2d884a104ae1afc37486e504ce068432987450f2a1cd212bc02107f6054c0aa82e50342007401f8891008e016c412882324621c3488d8f771e8639d42468257270a3e2a448c2e502aa054c1fd81a1003a00fc43ace53024e04d474193491de10b9601082e51dda3b9475781811073489c86e42e58042011c02d882510464a0c386911b1dae06047a141039dda3b94757848d04a6332207ec08901fe38146e78f6f1dea3cec02381fd00421234221805b104a208c918870d25d618ac47281db276238da044c0ff01fa02247028f991b9e0084081883911223bd40fe80472236219c43692830662016c21482e51c6e21d47d4803f1e7618c4767489187f6054c0aa81a30d3e007401f8f3b1d9e08240c088610662516443ad10923f120e607f80891b9e040c1c580fd070220e4172829110ea381471b8f991cda3cec44892571de922461f9806b008600840cd90af2236111c4338f83101649fc0638e9c90eb07c40fe90531de920e67368453026a3e0a081c0ff011203f41c583811eae50cc08142b1a8623a72081c0ff0112373c07e8f991c0a05540a88f3b0862229c0618e36811303f405d838b06f20e04334808904ce040c6ce8dd71b7621d441c8dbf0562087c1468d03114e506c6d042b19bae1a0c6dd802d07160e0435b842908be229c6e48da128360a3444e82f705621adc214852f082e376c3d487eb1b6a04dc6d248759bae0e2c1c086930d221a3c7d48db1051a00fc13b87ad1b4a377c6df8dbb0b56168c2d88dc90aa2148c283852f1a21040e3d6887524320e2c07e838105221ae42da85ab0b4616c447e86770d261a443479427146a22443f681fd020631e463a86f7251d23f643a9219071603f41c0829102aa054c1bc808904ce1ae40d080bb0cd2053c2d185b1107222440f5942711fa00740e0803f0a4628d40fe804717b231b402d8c77104603943868e7521fe385a51acdef1dfa3ba44538e1e91fb509c4f68a2903fa3bf477484b71c3d224607e921907160e04148815502a60de40448267034206dc10f801d284e255241cc1a102a605541fd8455107121d60aa815306f20e2c0448267034202ec33484290f5a209c1fd8691107300740db86b68faf0a34a0d46b98042009c6fa408981fa0e2c1c0943301121ae40ef880109c91ae62da92390d09077e0ef82a105362cda342c14f02a2063a044c7af0111077e59882a7169902263eb80890d0a07c40ef88368d0b02ec37587d702aa054c33486e90c9a193c00e801f011203f41c5838110ea1ae401f828d10721eb43fe8684907310a422f8455283620e4412882324624ba447e88911d523cda47ecf631f6a244c721483980b620e40248f0c912322849c38e6890eb0de41c387d705da02ec0aa81530cd21ba4326864f003a01042d1814f0b621eb429080f890bb1a0c97f483980b6012409c8f52906f08241098eb28faf20dc05d4685a4fa209c8f18b848207010c472886d066249f4413805a811303f46eb8d9d017619a41c581530702055408186e70c9a193c321801d0fae02246d8828d0d0a506c6d0806b009a20d483e81f103f65094a048db4906b12dc93e8dbe811303f405d86691b3a040c37586e70c8636ec1c583812866121c01681eb2836087c1118da11b5a36d403582530cce043496e80888faf375c1c583810fae48646d0829104f2376c1bc838703d6087c1118dad1b6a0bb412982c519491f5e6dd8ddb0cc6375c1c583811b620a3413b941b1b4201343eb8db11b5a5094827889122351f5e6ed8dbb0b4616c401f8da50a52143c5aa41039b76375c334838b0702168c2d881030d7236c414682770fae08a4a0488d71bb63694294850f195a0a9463b47d78d7236c413b87d51b6a06846dd85a30b62376c0ef87d7007e06ec6d285290a1e201e1638ce48faf054c0aa874392aa00720efc379070e077c505803f05dd1ae61bc83870d26087c0ef8a0b113a1d3c01f82ab86a20bba081cdd70cd236b408184870dd21ae415587430ee7081c3b947438cd236b441a8103090e1ba435c866704a606643e4802d07e60de41c3818110b21f5c6da87d5100e376c17688e9058a1a0c3a18dbf0802115465747d78b5616c4111936b0fae1ecc6ef8da90aaa37242998c68900f1f546ed872905631e546ef42ab9b5a199c129819907e6375c6c5838b028a053c1c081511b620a34a1282770d0a06046138c5f17be216442e822f01021c344748875066a0aac40381d905620f041cc92aa906b36b433b86930d2236c4a128dbf04ee01540c0889103b5040e3338103021a1dce3d78db48207199c016886125164bac93e8d031b7d03f605d86bf01fa1dcc0814827a88e10ec2188f368ee719a4373868d0fde1c12318c2090301040e05d80fd01fe38146e78f3b0042040c3188ecf0302199c43083310ee60b748fc80471c6e510c77a4773885210c49ae8f568c63373c08186310ee619dc34b869922663bd41f2c05b104648641f247738d7e28d43b98043288638da3b9c6712732121c35f86e702063cec02d882524624bac33187d51f3918d601f93b687cb1c344728e3682071afc0f881fd0412084c77a8ecf1e32068c34c8671141650ec008865281fb02ec07f838b06f2099c3188e1901fa38140818f8307ca07c40fe82131dea3c6434c87d7025e) (ReplayFast.packedGroup 6 0x3cb203fc07f10161ae426488a489b313646fc48a5901603f44528df9086e022405d80ff082e22ac33b86830d0e3834a028e1491574bfc0fe8209042637bc6f58df311ae4acc4e148a581fe022407e841700fe123424380bb0cd21c6c7a186bf0d1a20e638287ef0dc9202e03f8d9d091a36ea03fc0bb01fe022407e84170b6a168c03f880b1b5a12845ec868d034219a441c86bf0e0a1b941c385b1099e1f54a0287f10e6a2a6c32948399b7e36ec2158d5d10631eb4234480b86f20e2c0d4826700fe367412980bb01fe022407e841718d236fc6eb84ad25ce333a318c7d51bb5022ea1e86b680ff03fc04480fd082e01fc3d6944480ff022407f80fd082e01fc6fc808b03fa08241098def1bd6309c6f944d9895a3832045c0490d7237d402d882524624bac315940f25fd01fe07f808901fa105c05d85b507160de42d1802100fe06a4104863104ce128479693db21b63d0a03fc07f011203fc07e8417017616d41c583790b56168c2d8808b04ce4c5426c81f1284a20dc959936b1d02156c76e853925ce334a26cd0db18d9022e03f8021011202ec07f80fd082e16d42d184a1011613640f8821f1dd2011c02d8825104620c438694572236317a26cc15502a606840a784d918ca2f744fc801d007e070473080df190113660fe821310723ba2045c5b50112168c250807f004203fc07e8417009229e445188a5115648c441888b91056515c045805b03e207f410984d9095a2f7c20484fb01c2517c4054bdf9e862f7c713480b9016394c05b8e1689b305540a981a102a213642e08ccf1aba313454784690bda00742ae860f03824e3446e8d2906c6211482d4a79809216d404485a3094201fc01080ff01fa105c05d8a790426016c86d88251062515c63a8c5f843e06840a9815518be4f6c0db801d0d6a29ea63ac5b50112168c2508b2297bf02dc7724a7994f21ebc5ef4c5f8b6a0e2c2d583810b4616c40aa8151051a5052613c7dd0f6611a25efc04900422f7c0fe8ee1184e226441994571c4602dc38d8f20984f054c784815125d6102431584fb0cf2517c2968e57023e049c7434bdf82aa054c78481a1029e016c6328bdd13f2209400e9231007e07042048e5701ca320253cc21f04523b8476292191c4501fe0108089017603fc07e84170cd216d42d1824b04a629e4412882324624ba403f8bdf09424f6c62f81f10452309c7864c5f8e363d0c4058f21114250247da4bdf8b6a16ac2d185b1262a3acc0248c5f04464acc9b58e8111b23b7203fca7910461c3441282530496008404480bb01fe03f420b821317be309c03f4c6d9dae31a697393da98bf3abc7629050984f436c918824b004216d42d585a30b6212849ed8f4325d618ac97f84af0c5f4864947407fa462094c12585b5029e168c75e84a11e5a4f6c1f992eb1ebe18bc331911b1ec63ba431a821f1cc22f7403f80dc97bf022407f80fd082e01240238ee91d7a087c505803f17bd29e6129824b011203fc07e841714f2012402380451dd23af4748821f14164acc01f942e97bf04cc7304a7980420a9402d48399e1a4acc46b8e91024e3982405ced71e42235c73a44178b6a054c0a785a302aa05447028dcf1ede3d5c010843707ea012420b883904a63b3c0d084a108d63cec6048a7914f601fc00e803f1cda0374412805b03fa084c0938ef505623c6206ed2311016037420448399c0a373c7b78f57082e10dc2da8153029e168c0aa88391d9e0684250846b1812332453d801d007e070473680df1a4528d63b684089073105c02484370042082402d88251062515ca2c4417891a3cea07ec0ff0112105c7b78dcf1c0a05540a983fb01fa068c00e801f1e7618c4767803f1cda20e40aa815307f6068c00e801f1c0a3dbc3188ecf007e39b485b81331e3120e60938e9c8c63110c41c8630882f03f404480bb07160de433484170d7e28d410f826725ce1ba251ac66907f61afc98585b50b460e1c2d893cd0ef2128439a87450dc923f60d188fc882f03f404485ab0b62105c111922f0f664dac2aa93a51229105e9fc84169197232c79b84431ed5232e223844d1e61105e20b927b08b202244658f1102723daa465c41724f61164465871b1f15232e38d81391e41105e93d80fd1bae105c6dd489184ce1baa20bc4591b9205540a983fb0346007400f86b50f2a1e849e6923f1bbe376c17b852d0d02105a12bce690272395a07eca350112095c6e18d9d01fa1a4405d866907f616d40a985a30b6205545ef86bf184e068400e84a11b7600fc44886e9091a369422c81b71b92148c4654c27817603f45ef86bf011219a42da838b06f2168c133941297bf095c0448dc317b31c6c6eb4a3584ae36c40448dc31b3a03f434880bb07f616d41c583810b4616c40fd94251b6a068446b87b3094236ec6d285231b92123428388fd051a375c13b8d0691fb19a41c385b10d7e194c3d4879d0e69095e07e825703fa084ca128ee111ae1ecc72981351de1095e04480fd0d2202ec33483fb0b6a0e2c1bc85a304ae37bc02388fd09421ae46fa805b104a208c918870d2236383435f88910dd21b9422c82671c0206849af86530e8a384247ec257011237f42218df484af03f49fc825691cb1c6c79848a79cca04cc7884891817619a41c5815306f2055435f86e90d6e099c0db82e58342007212bc08901fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2f7c79f848701ba3e540ee93bd1ba5077632c8217004e07749754bdf87160de40a78155013a028401e826883bb009c024942a81bb289c7b98153029e05540a88c2724fa2f7c7ad8dd307ea01240ee81f101763cfc2188027243238ec270848712d2016c4b58aeb160e209401d80a901ba39c20eeca271ee6309c93e8f5b243238ec25b81dd1f4931a6218931298bf3cfc3338027029e055404d80a10076121c73890f11d8210c47c393a71eb5309e5138f7317be374c93e8f5b1e7e10c45cb4bdf8b6a168c5ef8c27094e1382613c03500c52f7e1c58379029e0554115807f04d200d404d4bd982a605540d1801c967300d404e4a798cce00cc42dc85b25c5289e53c8a271c12130c1c5837904d216d40a785a3093e028253cca271c12130c2da85a3007a127c9914a2780fa01fa512c12f1d41282e2fc817493833be41028f9493433ddc88d8eec933f17341d387d091fb47541f348e58892114479b48ab907212cc2578f5e914f17343e848398b6a16ac2d185b11c5e4a3c2568e2a8faf053c26cc1510319131621b90da85bb1a5c9c942218d324e4a0c0c6690d6d03fe3bd855081fb00cc33388a7030101fe03f814f02a25152044c0fd011210bc2228f5281fb3cb479d84391e6d02260448f56818712dc5144089885a3e0a03fc0bb0b6a168c04484a105ba03f403f84c51edd01fe03f8089034603f479882dd0d3202ec0a981550d46088444e80c30ce200e40e6801d07f63d3c21780ff042a0d4478840ff87f6054c0a78151133e27044fa846701fe27ec2bb811f13fa041c74a40ff89f60384a2f8e64818703f46fe82dd044201fc79880bb0d7e16d42d184a107160de40a785b104ce03fc03d820b0186319401b87d718c610043748c670cde14a2110c07f0112068c07e80bb05ba1afc2da85a309420e2c0a9837902aa088410e826701fe136400e863f0dd1136603d8f1106f20e1c01b8e6505d60b0c59940fd8b6a168c03f8089034612841c5815306f2053c1c3815509b220e40f882250442087413388ab07f6007401b805d05d62294472844101fa397457080df1665239679d88fd1d9d22ae3918f3b1d9e3d5c246802d04a6199c971842b114f489c97548398e4602ec04485b50b4601fc0d184a105ba131405b84d90716054c1bc81551e76123441c83fb003a00e401b82671d9e39b41298de4907338dc7ab84af1745131634c86bf0989136604482dd0d3202ec35f85b50b4612843918e05098b19a441c42dd898a0b74a0b8e0485bb01fc04484c505ba087445588a70b6a01fc04485a30942131416e83790716087413388ab11ca136459e48e58346054c0aa83fb0d3e007402e926685bb131416e88ab9eee1c647b742dd80fe02241c5838102aa054445580391f520b72455c07f098a22ac2da85a309420e2c1bc826713424dfc4728f4289b313649bf8f2d095a3d0a4e1c63f0c9a1ba2455c24b138622ac07f49c38072282a4d0c7231c0922ae4538e050e2e3832453c2530e363b5a262c07f01120e2c1c0815502a2089434982dda87207aa07fcdfd04a601ea07ec2dd1be9022690c838b01fe022405d83810516229c07e94270206109c262879310c24a2c5cd92e0898b38dc13a8ef4884f3abc13a8e1a82071afc9c840fd914e0e041c5828b06f203fc133814f01fa28244d0808525ce289207ec089114e0e041c5828b084e0de407f826700fe16d40a985a302aa128408180fd085200742628b3104a63adc2208ece898b16d42d585a30b62131493d89c282070224453838b084e0de407f826700fe16d40a9814f0b56168c2d88155094203f400e88ab2846040c22e89c393863ba2081d4230b6a16ac2d185b124f6040c4e1c1f3262922ae3eb88a4914f0e041c5828b084e03fc044807f1bf237bc6f18deb03e609d41fd815302aa13144a9801c898b16d42d184a116a22d4c58c84c500ba2d3a213c08907160e0490c828b084e37bc6f184af2609109e1c0838b24320a2c2da837901fe099c04485a311561284453842711fb094c9bf44279d5e109c70d868b095e01ac13a93c8915710ac453ceb71c4e3b9412984af04ea32aa452cb9515d6021459c47d780ba2b7c5918085162d105e1c583810fad0b761298eb681ff022403f80bb0b6a0e2c0a983810b4605540d0803909423ea400e80fd24320a2c07f82dd2726509a16eca27145212342578e2681ff37bc6f184af04ea28a207ec3fb1bf23cb424689748187054c0aa89e713d20072044d2191dda37f403f838b02a60de41c08155051638bc13a895512a6007401c826700f6094c598407f87160e040aa8151011203f403f8f4f114a3ddc07f828d1dda030c13b8e2f096e2d4a07fc08900fe370c07e8f4f00921ae46fe80ff082e229c455807b05ba10c479848b9858a318216ec2dd0cce3cc2455c08901fe03f420b807f1b863d3c35c88a70d2622947bb86830092087c798889d0862016c41192e90cf214b445588b924aa3a54002879b1ed522e60a98381070e054479348aba5664dac74a88d91efd229e104821300f63c4446b92b31cca049c74a48a5811201fc6e180ff01fa105c45281fd0412084c776807b184e3c42452c0bb0d7e03fc04480fd082e1a34384838b0702365405d80ff011203f420b807f07160de46348267043e252c34688fd02aa054c0d1801d1b8600fc453480b9c8e) (q (ReplayFast.packedGroup 6 0x4e141f282b1026a04cc78a454581c6038457242b18b6216ac15843e5804601fc12b803b270a16ac2d88e690272395c158c22325664dac2aa923e84af008c03f803b10e90516348807f007a054c2d585b102a2115494e8181045e1e741ab87b3023a1552022c1351d1a3cda011c05700fe008c022843d089230c44728f2d0c5e00ec7dc4045804601fc05d8f3b08863dbc10684471f0610c47ab803b1cda049ca1b8e9c804707740118f3b004e011477a81451eae1a2c02383e4828b0fec011807f02a605540a28ecf0333068401e801c828b01fc02280231dea07740238f3b004e016c41292832462199c0a2923d036200ec0718e6c808b008c03f815104ae0fec5ec803b1cda04cc0cc8f19008a0ac20ccc02300fe3cec12b83fb17b200f47678667007639b401381dd00b620949189283033248f212bc0bb029e05547ab82571d9e099401e809a84af012479d8145007639b43338049004e077402d8133104a3c6491888a1205e3e743d58f82828b3cec333802703ba053c0aa805b14f2209412592312396028a011c07f00ae02ec0a283fb04ae007c013802500462f6440a42578e46051403f82570a8a22941fd841117b200ec7988e5d026a3d1a2a2c54504af095c0a285b5114b02ec16ec38b0702365416e45b584ae07742da462f841a02ea2dad219284e16d4021805b10461c3425188a484af01fc0a283fb17b200f401d869f0cb2077405d82570c5e1c6473a9435280a39f2317c1dd028a01fc32c87230c5e20949189283247a0fec5ec803d0cb20662317c69f00b6010c09a862f288616d638c85b48c5f010c6c68e2e8b6b16d42d585a30b6218ba12bc15111ea23dc9189283066248f402d80450332392ca18943704ad06660cc89c49107054498f48159d6e3974338840f04ca073c1708236828b01fc4778145003e009c3918bdf0175051602b81dd0176053c0aa81450e460274106809b1106092c132889f102a01d2441c48712d6289a3dec2650135051605d81dd028a1ef42438883246225ac3918a26828b00f403e81dd0b6a16ac2d185b10496220c918928311aa4c540a28eb691071efc412805a8f7f05540a88049008e010ca1f47bd829e02820ccc0e30361051632c83f303ba0514024867d00b64bfc41192e90836220c3de87bf1b2206644744815902a2352477c07f144a23bc03e81dd028a012433e92ff00b62094411923125d2106c38c8d9711063d0a605c24b0145220e2f786590e464bac23a888297bf4c8c513c49d1e61289601385448fd31fa44e0c3870b621f5439a496b8cb24baa3f4c6bf0fd125a670d89131dad235e25b92fe914b3bd438c8efc8fd31fa438348a3a4821f4241bd2290fa11dce34b870883bb02ec0f8877303ba20dc10b82091d9d07763b981dd03e201fc6e7840f041636b23b9c1f10ee620de03f840f807a103a3b9c1dd106e1dcc6d648378f5e20da330c81127e1103e3388265039509ee01a807e83bb07c40ee420d893a4c8a0eed3bf00fd0376334905e81b7054c0aa864d0c9e007205dc151144e3dcc06d84291e7e037476980330cce02ec6e9846108c6115c7c38f951eb619f40ee81f103f2083c77c8f1d041a3a8400288a3246240bc738803721d10836a18805e83bb036c5138f730176374c22b8f5b08c63e5479f80dd1da6199c21493fd01b6289c7b980bb1ba611847c38f3f01ba3b4c33380330852054c0a7923d205e13ec73881af806e03da05dc14f02a202ec7c3818f144e18947b940bb944a036c02b80bb0aba11b47ad80491e7e03747698033085207740d7805b14f23ebc412824b2462317c03f41dd81ba3b4c0fb820d1df24acc78e40bb9e7e037476986670066036c2148a271ee6114c22a8f871f2a08440ee8e71025e3a841f580ba83bb289c7b9827b01b5037606d8a271ee6037401c803f1ba639c40ee8f5b04f7114c20741dd81ba00e46e980db0852289c7b981dd1f0e117c7ca867d0cc2208c97486790a5a037401f8e710072374c0a9815104f5198606d8a271ee607747c3845f1f2a037401c8dd3009200fc738801f0852054402d89c10432049c78e94311d4109ee093811f1d41077606e80391ba600fc0ee40dd81b6289c7b9827b1f2a118c22f8dd31f0e198446b80dc8cc3036c13d8f95144e3dcc22f8f8708c607746e9427b81b6289c7b985a30b6209ec6e984610cc21484a2f8a271ee6036c13d8dd308c23e1c3308f3f08ae3d6c33e8659034210a40a98379070e05540a88e71006240bc437889503e24ba40028ea1003a18fc0e682ef06a20472330c0db144e3dcc13d8dd308c23e1c9608f1d0cc204dc738466182a6053c17480f484f706840a9815504f651847ad427b81b6015c35184110cc211b20eec1351ce1037609c8f1c81b7289c7b980dd1f2a3cfc06d84452851036e0ee8e0901ba3e5479f827b243238ec0358659005a0fcc2d185b5094e0e2c1bc814f12d6374c4528aeb12d209bc01f81c11ce22d8c07280db247a010c96b496b84f63cfc2d185b503ba129c7048a271ee60e2c1bc814f0b62506401b80391f0e148c738826f0a0e302c6af8085199909ee90c8f3f01ba3e540a9815512d610bc7ad83fb26ba09ec00e496b82a605544b5427b9c76068c77c838b07023e9414a827b12a51986513866083bb03747ca81dd1eb64d7438c8fa483bb03747ca8f3f085e) (ReplayFast.packedGroup 6 0xa2c03f8dbb1b92168c2d8803b041b369429185071a19051606d8023011237240458dc3014201fc05d80a31b7e36ec21f83fb03ba2f643ce803b1b5a369440482b11b69028e05080890046022c6e192191b42036c6e4807f03ba02ec257843321ce36c43ce8dad1b7637246e18433082216ac2d88667006611a464882231b6a20246d283eb1b52154c6b240a18112008c3f4808ba432036c01180891b9201fc0ee80bb0716053c1c0849d01160a2c14881451b9e028c6df83fb17b2007c01d803d1b7637a46d28dad0142141c12590268147008c04481451b9e036c6e4807f087219f40514145817648641c5838101160a4435f828b0046022403f849d01b637240ee86690f3a49f49ed86e51b5a36ec6df824b006610b481385050c61022e90c80db0046022403f81dd0176022c0a286930f3a08842da820c84431a4c0f582231b6a01fc6dd8dad034636846e4815302aa375c13c8835044236fc2168a291012007401d8da4844336d46dd8dc906f2168c1c385b107f62f6401d87a11b4a148c1758ddb0a0e201a0a2c0230112373c752808b044202ea045c023011248646d080db1b92077405d8db104ea01340458dbf0d8e21b445481451b9e10e441493751bae1a946ef41458046022405d80db1b9248646d08db1009a022c6df81dd1b7610b441481031bad022e16e8dd70e32373c22a83fb02a605543348691028a00740d0808a84f709ec7a98f4f087e3cb213dc27b1e6e10cc798427b885a10ac7b5408984f6077405d815302aa01fc1068427034600741fd8089044a252a213c07f02a24c7c03f827b017618ac0aa838b02a60e04145862d084e254c3a1462d83ba1efc21480bb04f601fc1069323090e05540a7809b049618b420b845d0d063cea316c155029e026c1259323090e077420b87bc81134c8c05d8155029e026c12584870c56036c0ee80890d723b3c79d84178cce105a06dc62d01b6116c3df462d81b6008c316845308b21fa66e187231b9d18b601180db0c5a49ec6e7462d8046506431640dba832036c011862d0f5a008c6e780db81b61efe9de807e81b71eb40ee815302aa10a406d846104f61efc7ab8f6f0fd23bd40d1801d243238dc257897a8fd3439ca2c47bf81761efc315807e8f7f01fc21481dd0d711ef67968f311dca439c71346b9829e055404e84870136092c3418659082e41e2341c7231e6118be02a88a4882f00cc20b425780aa20a206dc7ad004636fc6e7846b0cfa008c03f8429014736ec32c80bb093a07740a7820d014200f41258dad120e01d6019866725c501160a9815513d627b400e402380460114a248045085249ec0114045808a01d4317807e80eb01d406d8f4f0d06036c03a80bb004601fc051879d1d7a01140ee8f2d0f7e095a051c07501b601fc02280bb004607740a781551dd2011c35c840f04ca3cb411480a3004e3c34243805b104a208c918870d25d64c64331945a8d73036c03a8ee9008e01fc02281dd1d7a3cb412bc02500b62094918814f02aa29e412b90f081b701fc44183fb008a2f6406d80470086387a06dc38107f601145ec838b051605540a9801d0342036c03f80230d22077438486b90e363cc44d0802726111ae60a781551dae3d0c0128a7900b6092c41280a3246243da341c71b1ebd01d603a86b900ea00940138eb701760114315c14f02aa1ef203ac045017601fc106807500fe012420880450046077405d862b0f3a220c02d882325d225a434188391156244c7bb46838092077402d88252462053c0aa92ff10ba1a0c12580a3090e43c47a1479d843e103a315c38b0702054414680c10f3a104497f883911561fa4776407580fe02ec011866903ba1afc34688750dca1b9c243849d0496099403a80bb093a202a03ac04900ae01d475b805b104a208c918870d25d618ac97f84af0e12386c13982870d8e3aba43ac0bb00fe011443a480b8092077402d8825250610449718a790c563cc440592fe90eb053c0aa809d0dc6026a3cec6830d163bf220bd2eb244e4b8a12bc4871815011603f803b003e008c0ee80bb07160e0402282570d26105c3ce9219052207ac111942f119604cc03f803b003e39d443a8e1691973c8471188758d06235a42ec82510464a0c97493130c561a0c9718ed6902b12b442e44178046095c349807f002202ec33486bf10ea4c2a12bc257008a01fc00780110176008c33481dd11963b947748431003e3bf420b868311ae387a12bc0450046077405d81d1008e095c4138815082e509c47288230e1a446c0ed868b1ebd239600f805a902b01fc00780110cd2232a12bc04500fe003c00880bb004619a40ee879d04ae2054465c6bf0d1a194c43ac87507c92296345905890eb50144e0481583a2007c20b87e91c5638bc18c8e3e8fd3011c0e8805b10461c34974911b13423b147af425780fe117c12b479d80fe10a412b879d0862110c7a7479da8a63cb212bc49d09c1011603f802300ae02ec12b81d1028a4e140238691007a00ec00f80bb03ba232c022879d1c9e016c53c88251046092c918870d21e2446c24393db1ce91e764658047007a007c0ee80bb00b6209441192310e1a446c3ce8ec125d63b2c7c5848714f2092c9ed479d807a077405d862b0cce076c76b82730b6b003c00886690d7e194c3f483e58dca025c3734045808a397212bc02304ae))) (q (ReplayFast.packedGroup 6 0x1f146d44fb5807600f41784fb18bae4a42701c5df0766380a7d7d3cb277e05b27d4c4f50b6d37d63ac8df49f4b21447d0c841027d3e766ed82ed037a1b9a7ccc7f703293e5639b80d926f13a1e1ec8e8695332a6454d801c9f2317c43b286310ac613ac084853e9f171d546fa4f7b8eaa176c7bd4f8792361f42128c5f9079e474c8e682509f070bac33982ee9eff0f641954c77856631da5ecc0f11bea0bc415b8bd8894717cc2b184a29ef703c47b547d38b921b3c3e94ddb85da19c46ed4f73a4a608c27b7c1bd05d93dae2bc91d89ecf18040c14f638efa0cb27add1e10a553d5e2eb849e9e9f210409e4f4b8c02046c0c14f47903a24ca772c84b1dc93d0e2d785a10a453cfe046801c9e77180c8f84f3790e20f9a790c23f04d136862e38f2082fb05f408a8da09e5b17d48104f278b8e0e64790c0e102b93c761c282d904d13c661d881c11d213c56323864d0e093c461d881c11d6d3c3634c87069c7f1d740808e3e9e13084c10b81fd22513c1637892ce9e030e9c8f24efd89e61ddc3a48dde9df31ec42ab44a389d6128a77ac7991b2138ee1e785f91c764b3a778c46300cd3bb61e492369dd310bc7fe4eb3879e3aca73ac3a71ce93b1603e8ec49c4f0e9c2e68e269dcb249c3e94ee19b6e08546e84edd841e270276bc7a105e13b4e1c2826698bf176c62f41118be60f3c31881111c753b3e16b83909d97249440e86a49d8b20741584ec18762070407682ea9d7b0acc3be832a9c3f0e9c70f4eb7806a099a759c23f0516484405386f11d3a282a757c1c305b93aa6148828b0d322272752d3d305e13a8601b82f09d3b473c967470387be1c0a74cc5f112d13a561ee91e69d23024c1334e8d8ac647ba743c78302360cb26c6c5db1b193a0e2fc92d09d03172424787d09cbb0acc70b8ec30f8a397273ec3bd067e0f9a73ad1e50a5636c606c8db09ce34c3c3a04e6d8c060f844804e6987361f3a732c7870fd9398610e828a9cbb0acc76183d70f8e2f7a381c7030e02374a72bc6dd0e4d394e3ea82f09c9f1bc43ae8d909c9717d48314e4783c20caa721cd11126938fe3a18e3ba39e05ca128c74304a205ca71bc59d0b5a129a719c1a71bad38561e18e149c5f4b3c92f8a0a9c5712448a14e278fa248241584e238b36456a70fd1d7108a0ec42e686b905621f4470dc38500fa41b270cc7c704860e4270bc3b103861d4c1764e159236249c3168d109b8702646e14e1180fa4a82706d1d70fa138260a982b523cd38062e683a71c020572702c6b10ea61ed2701c0ed27393806904852a9bfb1ca4330416982d202649b74df981ce03b400e4df587664cba6f9c6bf04d137be1d8838505ae099a6f5c639278537a61c28377071602d26f2c38506ee0bb26f1c0b90039377e15b87348cc3198443a4ddb85da0bbc01f81ca8a1b1dec2864dd7856a00726e9c3b123ce47fc15b86529b9f175c63685209b87177c0b64db5881e0bca6d8c73705e536b644e828c816b47fc05a83909b530adc1c84a27944e0bca6d2c8fd25a136868f8931a9b3b004c090472f8e5e194a6cbc49d09c53656921846698d3175c6344d918c060f843f64d8d81e205b26c5c39b18613596381865285a70b4c1374d5f84861b226aec5850a4d344640f83e69a0714ac06c87370a4d334e1e0817499930edc04c826c995f0edc63cc09923f931de1ec839098eb04442f9817298db16b424f4c69832e317e1d880f1013205b2618c6cf2599309e2c280f10a4d302e0de823897bf194c51281e706552f660de865294530acc4654a27870a09ba512c7790f02194a058c2b3016127b60da823893d71eec95e420d885e08324e2c46327e92706333904c934310bc83b42ab8eaa0aaa4b4c3cd233516d62ed85b4861b179c186491f8cae50d2477c04918d123962f9940c91b30e7c82d48d7840643f2465c3b1216506b601781ac915701349d640c98296032211ec19d047911f61fb847c8fd30e8c3f447438bf21d0a318c3c90c610ac61d382b0914b00cc87846c780aa1b1a450c5c52379220e223938690eb00c4450472d8cda1cb242ec1ff256120e602988d881b70b6c06d412584560492405c3cf23a647344054835a36620a695d91c6901717e43a181730eba04042aa48078b7a135430847e98b964fba3dfc0ef02d90aae15980f105551ef62fc891b23a647340ba879d84f24b3a3a1c3cf0fc51ae61d385cd108a475c0ae90ad0a551a962e280e1074e0572341c1e1266918c62f8891e8c5b17e48e991cd02e60bf43f1462b8bd6183a2dac0f10eaa14922d1c5e70b82183a254ce031c0216da251d2c502e5109e2f9810702e50fae2b386128703183c95d87e2861b157c8f7424d87ae0932185c38506ea06d413442e5852201cc00e42dd87623ec417642b18b9a057a110c3e12689083633e86592676009c47a88f324624ba491e81998ac619e20a2c30d06d60c2a06dc0cd050902ee02384a2814748c494184a88143054c0aa819881171afc044c6970e0901163038802804702ec1c583810046022490c8da10116370c05080a31b7e1a440a2828b008a12cc9c98dd6808b008c0449219028a028c6df83fb01b6054c0aa822105ca008c06d8089070248641c58145051636846d88275044208340ee838107160a2c02290e9045d08366dd8dc90b4616c410642219b4236c413a83810716) (q (ReplayFast.packedGroup 6 0xe0c2db4fb38eaa448c9eb86331f66149a9b6d47126da52c67fb8441202952be1d287cea95b0e8c0af54ab8bd617b46124e0d87363832a54c5650ad62ae2a53cf3702bd529642286a4a9474b445c154a18bd617b458a52f18bda4bc2a4fd209242952761e08426a937485459b549991ba1842a4bc84d0c21525634f8652a87315c4a1c54938ada2c9a108d2550aa107de10881f7226d51cea388ff728e64052292c5ad0b3e1492a48c3b50e4d441688288daa91f17ac8e0548d86fa0dcc176548b8026003404f548983e608247f15477834251daa43c5e10e4d52161e189eaa90716fc2e08af6a9030e141598dac9b1b0ecc6c6530189e24c02a3fc5c10b7a2bb2a3ec44922d531de0a88c76a8f725d4268896e9dc33b8410982171e3551e61cc815ea8e351c48bb8431232151de0d28268a8eb51c47fb9473885e3ffaa38c43d0892457aa37c5bf0b762afa996cfb5265951b62b68b8a81af0ecc6fc8e3301ad51ae3658022a8d316f42dd8ba4a8cf09541299042a87f50fc57e5153a2a6084c10a9014a2a73fb410b9152a8cb512c5c354638ada159c6c254618b8216f42dd8c109e3b0ec478e4fef8ada2c321c0c5eb07013c267848fef03fe08547f04fef9e123f9c0fd8feea8bf0ecc71982ef05da06846fc54518bbe127a410c1a128a105c62f6882102e1516e4a9829912994c0615a9300822719c408954598b7e16f45d5545596422e1414e8b4ea8a716fc2e085bb183938ae7159150a8a3068c1175383908a1fa29b6d187233a10f4805484d909a05ca7f2c5ed270605ca7edc7c305664db20fcd4511fb607e41088fe49fb73f6c10290e0a8a3444c80a81f7227551363038196a8972d4414c8b3aa89316fc2de8c50a88f0ecc0a78dd7a3fe375c1c8513d84f209d489e544595fe2c1414e8afaa88718444268174a87f4854589543d8b7e16f42dd8d7881af05b400e859d01ad50ee1a4833f163950e62b68b98a86f0e5c1cd8b44a867179c29d515b8e8e456a18fc151063e060a453c3a7108a475c15888a700fa4e1aa18c8551d0550be4b49203186150a6276880aa84f480c3e854258ce61d6a18fc31f07213a460db8e90a82f176c291431f863e505aa11c0352649507e00580bc8e5f47c439785b6a837069c00c811f0665506615f8390a82f0344398c731057d50562ec8520a82719bc3ad4dc3876e370aa07c11b26a11efe2ed83b701261efaa06c1f92019413e1e4904ea81318049ad525f87ae497a8cdc2af233550161ca82cca7f70f8c0ca53f9807e099a478c2b90d05066e0cd88f103b14fd69ed875aa7df0e6c3e853db8eee13cc2a8491d8d3624729e8c6390ce23dca9e4c55b0b111a0e1ab8682a7870cec16645038016140a9dbc09302d938fe1eb81e1079e17e43418e3f06551c1e90b86bf0e0d4ed690591e8a70b06dc9c253b187720e429d7c35706554eb62eb84a6a74f099c35f93998ce21b928cdc39f233648629c8c013017d4b363bd92cca71b23343b5430986760c229c5c5d70a514e1e365826a921f0f144875385812e099a9bfc73309ea0afa920c3d3075649029b7c3c325cd42b61e790aca6d70aec195534d83c20f5c759534983c20f5c908506d878641b227bc4f70e694d161ee86490c9e1c14831532f84624e2c11753278f8a0af41c853178c92193c38253058026003404e4e2fa3a6473471752ad8e7a1714071904aa09f17c482751e5a3ca14ac06c92aca5ff0e8461852fda432482445052e1874e4b82973c3451e6e2362970c92d126a46fc68852dd8342068c118519b81ca466a96bc1b7012e09aa383c6390e0d4a76084929ca5ab0ae419652cd8af24d6a962c6f1052939961ed8e64a57b1a443294f4b87b23d2a95ac6b5046d4ac61eb81e106a64ac442a89330e864b3c3ae86f126994ac61a983cf0bf2282c0b980a702024aae955824ca55b1cdc7b552ab870a1a0a7d0cfa1108d46fe1d391be89df13c427782bea5430784138936702f2093294ec3c90eca4c9c318526584ce19c49325295847e47f4134803d252319b40e652658072073292fd1d3239a09441c28e2ea48308fc8f7892d109e38ba91bd2450b5a4b4a917c7510e8e359290fc5cd11b148661cf85c701ca05728f5c5cd01ca47aa903c845111647e61de83e6a3df0e9c2e6884523ae47ba717c3cf1c5d31d61e38c74a3df0ac490387d0a3970f2488151bf908a475c8f282c70a5546f615785cd01be23648cdd21f0599456e3a886529dcb17341d38ee5056144ce10582091fdd448e1ff8520a21300f401d82eaa1ff0f0c8814d658e02359287ec6990e0943de0529054a1e30bbc01f82eca1d300dc11750e7802e004404d462d879218b442150dd8bf20f3c0b950db876a1d642ec872694170f3c50550b78bae129c2d6852895ab2b5437b8aaca167415401c82eaa15f10a445250ad87ce47547415085848a023c98e507d8e6e421283dc6f1014e0a3a83cc57709da491283bc66f0dcd071607681c505e141b672187e4a0c706940d1828ca0b74b3c1e785f920f5416698f8290a0ab0bac7c181ca9d3b3a7474150518ce21b9a827c7650fcd413615987530e922f7a3b8c7c70ee140be2768577204f175c29050218c861b9a782d1cd1e0a1eec1e3814923a647345058301014e220411d82909f7b045400e4fb98bae3daa180c3c90bf21d0c18081729b53) (ReplayFast.packedGroup 6 0x4a24724425780020874113819b25d20e0c1c482571dd6106c2968d9d14560cac5cd4a2b8f8e0e341c187c30d2a28ac3874d9da9ee4aa47104b9b843a4a4c72a8eeb044e07c40cd94f911ea48c497480391e0e4dd47798d9d205611847738eef00622e6c96f896b1be23bec2438265013d095e10e822703e253e447a923100720e0c1c48e350656391494c8e551dce21bc12b8ef2a5334a4c20e80609c8b0e241c1821d044e38d419583fb00721f1c3e285a10b5e06843298ee70ce606f478188751caa4a4c0658547272d38d61fd87c70b660e3c2d485a103424a5c212891d1de6115c33886731dce3bbc77d876f1e0500060f8821d044e066ca7c88f524621c343e385b30f8a0e3c2d485a10f860684000932d2a0e0fec34d92970a9e24743c5867305ee38d47798ee726be3c0a71ac85d03b209cc94c8e351c524d7c7225507a65a00040f8821d044e066ca7c88f524621c343e387c32a0e0154a8695112a2609dc6798f60aa2707c40ec82f7251154461c687c507061f0c139828d03b21a5417b878b1e5e152432c923d1eaa13ec449935f1cc649d47b25507843a4cb41c683832a0e0a3434a87c72a1f1f0c38255079dd6013c9408e20a65b0874113819b0e1a4cb4a83950d1dd6013c710550d90ba0154716550787120e0ca83550b8afe1542996d32d2a130e241c1821d044e541e1958862a65b4cb410e822703361c3401c950710ba392417d8e24aa0f1c8c777845700c14cb61c48383043a089c195800103361c343e3838d0f864cb41458b4b2a0e217413b94fd1c81541e3e387c31c4209e4a7e8efea65b0fec1c48383043a089c19581f1033653e447a92310e1a1f1c1c687c503424cb40ec9289051a1a5c9ae865308ae3b9c3388eef25be3beaa7ec6970e1d4cb6139838907060874113832b2511095e22d889a833723cc44a8227043a08ac01c81f107060e24a7c8f1b1dee066c7ac805504ae1d749dc88e305f64c641958f851d3e240c43688a9262214b409181791c7212bc7b88d0188c20182203c7c70f8a06843298f3d0ce621d47cf4257845608740f8822711e653e444a819b1eb200e40d08fa31a02095c34a8f3d29fa101a12bcef70d1601540ed886d11524c4478d838d07060e241468f9b04ae0c6471c8f71018205e41948e9f0a620be47c2846119d9101e44a87c70f8a194c3cb878d080e3e7a515d2a90515101e7c2801b071a0e0c2d083890e6e198c43a850526be448c7378407005a28ac07d84871c0e0a2c465932ca9fb08ac0f8821d044e23cca7c8f3d1dee22540cd8f590d16015468081db10da22a4988852d1f4600e43e283830b421f0c1c485af0c7219cc0de878b1f3e0ca443a8e6f019603ec3cb85209a0308ac7d1821d1dee1f1c3e1827304ee3e6c679c6950e1d1dbe32e85050916101a0cdc22b043a3bdc3e3838d0b660e3c2d483830b4216bc0d083fb1e7a066c7d1891d252e1954338867303723e142908f971f3e14149af8407005a121c2458e071ee24d4c22b828b1c7209d4680419b845608741138f3d07e60fec77b8f1b03e21f1c3e283830f860e240d0875d0d120bec1958cf30ca6195433886731f2e3e7c394819b1f361dbc840c2730e1d1dbe77b82fb0d1207c40ec886b119a42043b7419b84ee1aec0cd4cf39dee0bec1c683830d2e0a347cd827719da107422d8cf31f0a14cc09b8e9f252639baa7cd4f920c30fec3e387c5034253f432986770d2e4184a82c7191e89540e38c8fa6a9fb19c433994fd0cfe540638f8efaa9fb1c7c8868faaa9f353e4a7f950129fa4434a818f2f1eca235c3d18f54aa074434a748f490f8e1f0c38286950f463d349dc8f38aa033c3ca748f0aa9ff19f433f8eeaa9fb3baca748ee6a9f353e4a7dc7191ec153e633e87191e463bfc8868fb71e8a235c3d18f8c8c5f09dc31754f7a5d21c3442e8eff12263baaa7acf591e7a10c46e854f38cb2195c7a454f1844e019a819c255206553be01c821d00c553b626a86cf114553ae36986d1175553a632c842f2675539e28286630e81539629786870edd538e16b9074a9c319fc35454df858e19829aac5d726aa14a2a6ed2cb23f13e860708fa11b41536e37c89eaa9b30e9436888a28e071f0c38154438bda16fca2154d7875647baa6ac10525a20cec7d254d38762479c70c8708894b11fc25254cf8f060472010c021299d534602394cf83fa016a988c68b26214c3e98781b0a99b452c8a084471fd106ce01981b2a997475c4cf4e439c864702a64c5cf0a41531e2d6859f0a4153162fd90b0a987135c5ca54c1820a0f1c7f254bf8baa05b28ecc5cf0aea4762513c3b1036a289a169c3b1070a0b4aa01d3eb0dca1f1ca0153039e024c0c0b9549191b24c0c213529d855e4a72a41c74f292151fe2e0947f290616ec57894bf15d21d3428f82a715c152fe3fe9482a97b0f8ca2654bba576184aa5cc6ab08cd52de36b86c88eaf1b743ab8726a3bb228439e91dc82ef0f3c0bb54b5879a0e029ecc35325413af61a88ebc984f1d546134e4b879a392a155c3b3055513de1cf93d8857b0af427b43798716008c365837904d93b1e02a8ec685cb418c172513f873644fa883c6ad220d228e2df88a2a94f0ecc6fc8e3305e54c9e1cc94a6a26f082c0f991369d5f054c993466b8cd63abaa59c7830aa11ef61df87bca20b17ac882860ea7af)))) (q (q (ReplayFast.packedGroup 6 0x19c4a80404d8892196401387c50f8219eca1a886f11ea395491882e110da4d7c27d94251e05008601388751caa00fc17080fb0196102c7424007800200846de8021000218bc11481ed11e61c340f880071b82015488d8dd90d8e09cc02686951bc24d5c6d592e911ea48c432c842f26ea3b1c6e680cb0f56369c4718ddc809b1f1c3e1870e800f0084000822903da23cc386867f03e21f1c3e281a107f601440ec8dcd10ba1a5c026865304e636f433981db000e14146ee485d804200046ec87190451076601080010c5e08a40f688f30e1a21746d181f10cfe076417b879f1bc24d5c6d585470ab101460108001045207b4479870d03e210a49ae8dd9223601446d58a1311363732509c4451b79238e217887483b30764484827304ee37040268dd883db00840008dbd00020084114867f03e21964a7486a91b8210a438c935d1bb1008631787a5045253cc11481ed0e1a23cc0f8920503da1c3447982290c5e07c401087a529e65384455c45108923ce2436c65908924e52229c7191ef100860f6886d066208a40f8802108a6113c2248f3288a7114c32ac7231e65114e023802700b5008631787ab03da1c34479886d0662219c9188047045219fc3e387c10caa10a42298f2f00421c7c013896b1bf63d74243867104ca1bb232ad4f303e23674797935d2a0907b6023822903e207b42148449087a446c797935d1e8907b631787a504521954455804703e208a447b8331004223cc88d885d017609cc7a28e291bee01cc02681ed1e5d22ae114865511ee0cc401394d08cab53cc0f894e0880f1f0c38542298c5e08a477b8001080e3a7c32a8f3d2532374232ac2290002374402381f10f8e1f140d08f3d004e016c412882324621c3488d8f9b11563d641fd86970ca619543388673272a4bac7cb8f9f0a0a122c7c28a131ee122ae471812f1f461e7c7c244078c5e0d5c1ae82291dee00046e881f11e7a009c45592a9257253441fd80011ba2011c0f887c70f8a0684412882324621c3488d8f9b0d2e194c2038655037e39bc6f89394a573110c2238f711f0a151c93c81210c7200340e752a983e20004317822906ae374445583fb1e7a009c77b80470f8e1f140d081b90ca61a5c7cd911b10da0cc4a689299888e4a5a455cdd11e7a009c77b8f5929ea1a2c4318e39115621b419894d0a52f1ec47c24fd98e2a3e5a317c0010c5e08da756c1351cdd37c627d9330973700040f894f500b5288e09c8f848c5f1ab40d0866d1d2e2e6c31780010f8e1f143298a231e5e009c75681f10f2a3bac0238f6926124e6a511c5a907061f0c1c485af1be210c43ca832b14461ad45458a510eca2a0c3d6855094473c1c1c683830d6a38d41468fbb04ee288a6f8cdf10f2a3d326f8cee703e24e6c43688a906461eb479c4b9b9be200040d08dd10cda1ab474b87c70f8a2e6c3294e258f2a37825cdcdb30f8e1f0c7568e2517353ab63d681d69d2f1f1c3e283fb257939261fd891c9c8b04e47c74e21827204cc7354a2d826639da317cf0b000208dc0008db71c423c3c2188ee303e20e341c187c3034219b451686af0d1a0a3479182770c5e341637b8d04945b3b8c0f887c7071a1f141c187c30ca638d41468f2304ee18bc37b8a2c9c6b1f0c78a4e25871a0e0c3788277051a1ad45114e218f8e1f140d083fb1be23c6c33692bc9be3000435182369b3b11243544d018f8e33ce3e1808897371c146ec4a2b825a3a7a3b7c43d08923cba258c2fb060a3a2213acee31d123c3c4718f2884af1d947948f0705f23ab20ebc1d71b9a3d542188f3883af075c6de843b1e5d075e21684471b81066e0cd843508823cba0cdcf51085e3cca029c053085e10e479c40539eaa1114797404d8f8e1f0ca7e4001800210a4815400184560004029804d1eb1014e000822b03e2066c38682271e36087477b80531d3e4ba43e180550d161b1c4849311223622ac13982f7145614b49b28f9a809b000411581f103361c341138f1b043a3bdc0298e9f0f8a1f0c12b8e3904ea013445581d7263219dc17b8d9d1f45095e115821d044e00040f8819b0e1a3c6c77b80531d3e4ae4a8440538f8e1f0c02884b105f2446c33b81d721023e6a000c19b25d21c34113821d03e21f1c1c187c3071253e447a923100020ca4029867f1736095c3e285a90f8616bc7448e9b19e63ab43b78e930aa601543c5911b0d2a3a9a3b7c7c70b660e3c2d485a103420fec34d891d0ce219cc7478ea31d561dbc74b845724cd33ce74d85a90b5e1d7417d93b90aaa0764749827722323a9a5cdc67f17363a246798ead05f624240ec8e9304ee116c9ae8ea699e71f0c94b8e9300aa1b1c988911b04e614b49b28ea6973719fc3e387c304af0144258935703b6446c7918f2904e633ca029c21d07120e0c11380010652066c97480390f8a1f0c742825729fe3bac002805310723bcc20d93131e0e14b43c586951dfe12b46808eee84af000410e8e85044e3b8c01c825708b6018212bc1311de500060f8821d044e53e447a9231000219dc33f8e4529fd00060f8819b0e1a1f143e1800104ae21740ed8fd904e60bdc5158b9b0d3636762a7878a97374ba40f8870d22363f6417b81db04e621742d987c50b5216843e185af17361e2c34a9289251d2e6e296841b251238b2515c2f7044e28ac9448e24945707c40cd870d2632) (q (ReplayFast.packedGroup 6 0x1edc0ec88f511e648c497485590f463c946cc8f490cc220ac6ee46618cfa009c9ca812d0cf223bc97584eb0bde11d42e188c283b300840ec85599f261e347c741d98cfa140402681d90d52140401085590f223ca22acc21904061e446f04203800220aa0ecc04d1e4a1aa410c82031bba076478145018f6200843cc8f92880f3264649873d18fd081601c82e1256e03ea0a6c7db08d9052e0a5814d1009076623094ee804301343e387c30a0207640108f391e8a1e8c3d894f321fa0812010c02101771f043e183ef0c52200a010c1d90176140441c84c3009a00042a48021121a188c3e187c11dc2326c64c8c970b7e17ac4f583630e3e228a010c659009a3e3479186230f46227c0108efe83b302ec2808839009a00047c28f9b0f6220ac78d875d07060e246e881d91dee0806195820125c902ee280875d107200041c187c10f860e2433086230f46118440187b10b0a0f8c05d8f9b1f3e374478d81d91dee0cac10089a105f621ac6458c8910fe1cf41a540bb8cc21ec43e1862308c21e8c28087c70176008487e8f4480431f1c3e190fd009a3edc6ec8f23004e08640108b9b12d502ee33087a329e615fc3d884610a02013410280bb080e3c8c44f8efe840b3b9c44f8f0a817709cc1c483830eba0cac1c680bb1b663b8c0968e850ab20a2a05dc89f1b6e02ec102870d11e653a2330c5011072104402680010f863e1479c8f8d08da00e448692c11f1e1ca49058875039a39ac1608660921b196402687c70f863c5c44f90fd1de5227e02a890c90eb00fc88045018e321402415c0391ad114063ae883910ea18e402680010f8e1f0479e8f850f461ec47cf8f1b0cc6140401f8fd9081e1b947038487005a4bac44f882b1ad23744770804900b521d643a8c6f0f4606843e287c70ca620e438c800100220734160804d1e7a3e7c39486611cde0b846b48ee1129535a6230806498df19c438a88390e323e5a5cdc48709c521d641c87191f0920e643a845f10722e6c33680010f8e1f140d086ab0ca616a420885af0eba15444c3852f0a723a6c4a581fd04263bcc9598f16973721d422f88390cda00043e387c503421aac329801125221e547c98b9b113a0d4409c8f2897373c1c0fe894a934308049cd49139f6e1fac73b487590ea000433693f7009a0e341c187dd051a2d3c3e1886c9137326c37c8c7090eb000433693f71072013400087dd1dfe07f4590486d8df61be46b4483980023bc441c8e251bba36f43368411009a1f1c3e285a90b4216bc0d0875d0f5a14846e685510a0a14bc6b58ab910bb1aac329483980021fac3d38da71b9a1ea409b8db68f3f00042d985a10942103c24f404d8f3e01340eb87ad10721e7c02694f48edf1dbc42e4839809a1e7c41c885d9b8210bc6de4839809a1dba412d2fb1b8a10f47a8479f88521522387cf591e7a10ac7b84305860a1c3c7aa842b1ed91c3e21f842d1ea10c167978f3308663ce20e3c001071a0dec0e381cd0ce209b2026c04d037e0c1479e462f8fd63ab2182c04d1a025412114cf390f4653ca026c04d0892068411483310852111422085491b661f143e383fb0ca61a5c2d485a10b660e3c48e8de11b8a37340008383071249fc6d58333060a001e6ec8db3071a0e0c14681ff000d15260008eba845310a4812421b80020192026c001037e01346e884291d7506fe0d0866d1d2d0136223844308523dc420c8f84800f09dc6374001809a0004003821f1eb21f1c3e1871921fa3d82000c1a1000e0cc4338869f0f8e1f0c3178007043e086c000822903420cc433886730d3e06fc0de854914563c6a2a4c5491ee21c7c7ba45498f8e16843e185af24f214842a4862f8e3e1c643828fa68a933c6c9988e208a3b1c8c7ac45019f3e3cf47d18e6f0e52537a198c7c70f8a0feca4a42298e421c8c0268007043e1f147ac8f970e360fec338945d1f3500060268007043e00043e387c5034237446e083fb0d3e194c338871f1ba90136000804d000e087c6e887c70f861c6487e8dd880a31524028404d8822001c10f8001009a53d4003821f009a086c02484111e7a009c114882325d214040ec8f9b12260cc471c4501882201240268007043e3cf4013822910464ba441292311f0a220c1918f9f0f1a3e8a198c3311d3e20e4205c7971f450cc678d81331cde032c0bc93e70a02493a114c007043e2e6a0ecc7c70f8643f2026c43d0092001c10d81f1009a4afc785404d809a10f433e804903e21edc0ec8027041a08a46cc8133066108a60f8822905d20834013843d0cfa01243db81331b1e0cc6a7489a111ea23cc91892e910da25ac33c85c309d6145423a85ef207108a633987c50f821d6c27d81eda9d2076e90d886c83b301347a48139026604b479c8e5f1d1e147493a40518f8a1f0c34e83270f15013621e867d0092001c10d81f1009a443447992e90cf24c4c2968f0b0f8e1f0c099812d1cbe3a3c9d080cb266604849f392a103ca38a438784b71e8901360f8843d0092009c9ff94068043195c21e93fc800f00040f8862f0452001c6d98ee700423bac1068ef3009a1e7c783404d841a3bcc3d58f030892247c47a88f324624ba44368875107213ec72a8e85007e477a010c449009a3bcc3d58f030f3e3c1c48f88f511ee48c4198886d09f60082026c3fb0f8e16cc1c785a90b4206840268f07123a) (ReplayFast.packedGroup 6 0xb046fe41ed891a2a3a0ccc0210f3e1f1c3e081ed1e7a19b40cc81ed1e7a008479987c70f861c4c73c8f4483db008432a41998dca3d020a6cf330e463cf2018c02100621e7c3e387c1029a4e647a0414d804200c4799814d0e3a3cf20a6c66d004200c479987c70f8a06843898f450d1a38d4329403180421e7c02680010f8e1f140d08199006219b40a6848b0c5e323a0a6c0310cda06640a680210f3e013400081a103da1e9c3d48f6d026e3c4a0f6c0d90f8e1f142d087c10b5e14a47be85590a1e18bc3678ca2806306640a680d900421e7c00085a10f8216bc01886730a5207b438e8f7d0a1e102a0f6cf711f3e122c2878c9c8063066432f814d006200843cf83f5009a00043e387c50f821f0c0d081ed1ee2122c64f89f913ee328497586cd0ca6225438986770e1a3e6c474930b0d2a3bdc7d18761121107b638f819980421e7c3e387c10332076e9cc8f748333053406c80210f3e104402680010f8e1f140d081db1e8607b433982050a0e324c4fd8198840b1f1c3e086e51f1107b60a680d903b63d0c010879f0822013400081ed0cf2143c649846908ce0b8c18c41db829a00843cf81db0f461c8c0f686790cc6143c1718f970632188a0f6c0d900020dec2d0807d091a05b464e80e117b9076e010879f009a00042628001009a07b426381da83db16142c18c9683b71614648414d80421e7c02680010b4216bc0a687eb040a148417081db091a13120edc2e1000205343f585af0b42081429080210f3e013433080010fd619e419184fb03b616142a441db83b637540f68f9683b70134000840f1b3e076c703467980023eac2078e12864713ec00087eb0cf21a2c1918623081e198c7d5468b800211949f44623809a0004191840f0c46375233cc04d0002198624584c485c300040a687eb040a13ec010804d1efa198c1708dc50c470124013942b272913162c28c8e83b7076ca034205829a00843cf804d040a13146e28049004e188c6ff86611c3a3dc2330c0010fd63df402687c70f8a068433686571eea124431785588caf19b43e387c10dc918be4fc885c8c4700043f580211efa1044026840f1eea14044188559992614143d68f6c8a031c7c7b844c585c20532205cca30d9e3272171c7c70f824e62102c001029a1fac010879f0f8e1f04171848b091a0814336840b0dca0c66336804d00021f1c3e281a11f56131432986930d1a3bec18c8fa6898b27d44fd84650a0a3e22205c0010cda01343e387c503420c8c2078dd5004e20547d3868d1296194a191c66d0f8e1f043728e0a840b12342458001009a08141918c93080a15242058e072842367a205c001081e3c7c6ea812d26ee3a8a191c021082211ac170c001007e017a102c0010fd60084208804d0f8221d417086711f56101c102846a85c700843cf800116450536010879f082201340008e670646323c171814d193a1ec473584690a0a4b0473d42e38042399c3cf85a10b5e14a47a186730f4e0b8c73743238002122c2468e73081e379a171c7c70f821c743728e7284331c7c739414d80421e7c7338219029a39ac3d180211cce104402680010f8e1f141bd87c10712068473d82ef080e07340088039007a194c6d3846b1bce13143468e76843300041bd85a10f820e242d786710ce63e0c7398e7b0a52122c64e8c9f0e7a32020a6ce5900421044026800106f61f041c481a10aba3d0c0a686730cda3e0c73d8467080d05362ae84110f8e1f142d485af029a154473f852f13fa32540ccd4b90ca505360cc8531029a393434592551ca906662ae8f4308221f1c3e285a90b5e06642a992551caa08649888e6f115223dc46b42198f8e1f14347865313f61e3c2828e7a833327f464a86530d1e119a0a6c7c50f8614b42988e4d24aa395402a814d2626240c45482f711ee1e2c46b868f1cdd053673387c70f8612b49098e76804300040108219029a19f40cc87eb05c6083443787db1b4d0b8e0cc802100021fac72f87db026a36f20ccc14d0cfa0864010883908220134a7983230d5223cc97482e303b206646de42e38aba16bc2d0852105c50c8e0a6821900420834191850503b23772191c0210aba16bc2d08521043220e420882e3809a0004171414d843200842ae88390822013400085a10b5e3cf40a685211f3e1414171cc9303b211b20a6c8391e7a0864010855d0822013400087eb1e8639bc283814d1925086601088390002076410c8dd10c5e20e410c8f3d03b237440108f9f1106225497483231f4604e43cc8f1a8433076410c82171b79086641c80210aba076400087c50f823b8410c86730fd608a61718f430eb5086641c802103b21574208846d009a1f142d085af0a42086433882171bba14140ff8a811b66517438c8dd88433076438f8203842e37520ecc0390002017a010c04d0002008428081d90452080c79c8f17042a3c5c6c986570cfa1edc88688f511e648c497488e30cc239ac9e58dcc8407086423081d90452195c2808021009a1edc3cb8d9b1e9a3ca41018de129d223d4479923125d2198210cc2290a020084261804d00021f043e1862308161e5c101cf290432080c6f0440b9932326c64b85bf0bd6182c46d88dd239a475c3f187e106c61c443e84229804220e42058f8483b3008441c81d91f0a3e7c3c88fa283b3076432c822883b31404010804d0002))) (q (ReplayFast.packedGroup 6 0x67c4064549898612a44c6856b0f4e184a254c623131a118e31386210022055c00b896f0d1602743b086cd0a92118c25489750ec21244765899e8a9315244c044a987fa0ffc2548619208115264b787910b0215223c8c62313191db61d482b3069a1ae232cc3ff248a15643d540ff87f60ffc07f46238d9a25bc2e6876d0f2219643b088dd108a475c3118f01056214ac4cf80d900fa1cdc36587b7a16e26023c8c7610f2223743d4c84523ae0ac4248899e8f231b344b785cd0edb18442f2876c8cb31b342e686590c2217943c846598ec225bc46e86230cb22a4a3c8c3fb07fe184c308855d0bce17ac54b80ff15451d86366876112de17343c887a90cb223743db898c8f531ea44c047b78eda18423d5c5d722451ea63c886cd0ec225bc2e6898d0eda18443d3d4a511b91e4636685cd0bca1e4430888dd108a1a942f286cd0b9a1e4430888dd12de19644c047918d9a1d844c6476d87f60ffc2f385e90bd62aac3b68ab48cb3161432c476d8afe03fa3b0c6291e663cc433c468b89b61a2a366c96f074e173436687610eda15742bf85870b0a2b1455d84eb1b42038442388bd0a251db6366855d0b9a1e44330876c8f231b342ae85cd0f4e1db646e857f0ce51d864b786cd0caa130c3b0876d0a0217343c888dd0f4f130c42282b100fa475c4cf879f8d96108c4ba47918aba183c33985e90aee2a9a3b6c6cd098616043458a928a032aec54d85d70a011d864b786cd0aba173431188dd0ec215fc4c686738ce6183a3b0c5870d991c761e183e68d9b130c1fd84670d5311a4008868f8d6a017a345c5d10a0119e630e862123e119ce2f485e7155519861d3884523ae3a04158465f899e13545474659908a475c6818f008caf471c5534655891a122c713462fa412267a311c84523ae3c04287852a8a930ffc2e785490a46156639b80d91c0115261ff94c88a3b1f0c2fe91f08a030ff49d484a10d96131603e8e2688c714142838e0088170ff41ff85d70a423d5c25087370d9601f477243318ace2a0a189c3fb089a10ec8ae430f86260c3a18cc6bf0d860a42171c639289d0b863328033261e539a114c049004a216a10dd09502664512102d24907ae268a100c3a50da216fc3e841dba23e065207ec48d01f90766019923c837f1a743da4005800a3a22089c3a723ee267a044c1ff042a3b8a026c71b1f35001e6f082fb000d008625784ad1c81000604484c30226015c00081bf00421a7c92b92430afe11c2010c021000206fc0898089009a1c7479e8ef7004e197c245820525d5071e3918f968043076400081bf1f2e1c8c04440018226015c04484c30f3e008402680011e5e071c7ac846b04023d742078dfb091a076a100c0211e5e071c7ac80890986044c02b846b0f3e0134000848b03b7085c64741c78226008479780570112130c3cf804d0f8e1f140d0866d038e3d7424587131ec21a34329883114f5071e04484c30f3e195a089c021022606fc04484c30f3e1c841718f5c8227044c04480210a3906662598e2c8227044c0cc81c703b21f1c6798fa683b30224261879f05c5071e38b80888333044c1fd808909861e7c02680010f8e0e343e283830b4216bc0d08f971e7a374420786711c0e0cc4329848d1dee1a5c7cd828d04ee33f4639845b083a07ec7c28d091e36158c0cc85211a0d044e04481d90e3a3742044c021038e076c04482011eb2044c6e84201837e370423185488113076c0e3802104363d643d7802104021aac01080890f8e1f0c38a87051ec10806787866d009a00043e387c503420804329821313e90806787838307121a3c3498f6904023baa10dc1bf03b634047cd81c70e2a02220edc1c70e3e02220ccc0010f8a1f0433987eb0331044e01c845704350226010800101123cbc7ae840f1bf600b40ed8f5929f600041148dc10226092c2078dfb005a076c7ac8659009a0b8c243896b113248c441988f528ae38b405b8eeb03fe5382114c001081e37ec01681db1eb201343e387c30e323d8417190fd090e3bac4b582058eda53420edc671009a1f1c3e287c30342076c6e082051dd61a4c3298f1512f6266c37b8f60840b1f1c3e181fd008e5344411870d223639e47b041db809a00041c683830f8600e423189c527ee3bac7b0828d113607ec3d78f0e8113013400087c70f8a06841fd81bf01123cf47cb840f0ce2381c1988653005a3bdc33b86971f3609dc0ed82051ba1076e0fe804720ad02263e387c30112076a101d12126bd076e0d081db04520cc4338925708ae080a114c00103fe085c6d9820588ae3aea0edd505009a06840ed95030ce20cc483041db91e61c3447a923107f6013400087c70b660e3c2d485a103421c647d3840f0ce2383c198891d005a3bfc7dd93571d4e49fc7c6889326be244a0e3c7c70f821e7c0ed80211ea206fc28041998f5608a2018c7991f010086010803103320b8418c8f7108163df4262804d0002103c3388217042a07fc6e28f131dde00e4a088875038e3e041028e66898b0b840108f7506321402205c217042a37149608f1286330b84010803106321ebc7894319842607646e242e18f8e1f0c1708e7900421e7c17183190e423e5a18cc2e106320c8e3e3838d07061f0c382870b0d320a2a18cc031000202dc18c82170fb636ca18cc1ff00610b8638d80210f3e0b8c3908fa6840b) (q (ReplayFast.packedGroup 6 0x94c823417789222852037c4290c8e18fc1fd806f08fa1adc1fd806f08fa137c27f87a10f2a086c3ef8177043e07c407f82f70a6d05de0bb806f07f60d2c8cb919522621ca44d082fb0d120c4a1a5c43122fa45ec89786870e52268417d8313a71a21aa17bc3130fbe13fc0bb806f003637941a5843122fa45ec87986870e5200948728859273e1da43b5853905ee0484863434b86260b040bb83fb00de209c00d801122be465c8ca90fb004e198c39490e510be24143a084fb01ee0ecc7ed8121025a142a10dc3fb00de11f43ca87a109be13fc0f881770996006c008821b004e10c48cb91950cc61ca435e9131043e43ec87282c50aca217c3e4887f120a200c9f8874107c6426c27d834b01ee04b417b86550a151af61fd91950e52268417d813310ce21ac84d932110fe0c4c160873f06961f241f188028627006c00883ff0625086e1fd806f08fa1e543d084ff02ee209c0eb801b00220ffc8af917d22f6086c879911d225e23b4099852d0a7242548638121023e0f6494d8313862603ea10dc17707f601bc23e879522fa1e848bd872909fe132c00d8011004a439433282c50aca217c3e4887f120a200c3a083e309f60d2c096821b05ee431c07b8655830a0472311d3590a25159601290e50cca0b1442f89050e7d14de03784ff026605dc1fd821b0862426a285c17700de0fec8658431218d13fe0bb806f07f6452c218914482ef0fec037847d099610a432686470c7e10ec22386b709be53343ca87a122d2459c27f850b101a0fc43d586e502ee458a285c64d0c8e0fec07f8ad50e0a459227fc72903e2111c21d83fb0aca15ac476912b043e43bc012866521ca0b1473844df87f601bc3d7847da8e210ec228844722c1105621684391ff10fc63a683f0862714842ed80f480df0fec037831328ea1e8480a431380de0c4c1fd842d088a1e84800417795361b3c568406f8626132c326863f07f601bc2968177085a159440687ab07e22a6c3728ad10d9e400a0bbc3fb1ffe01bc0bb8413082a1eac55344158852195426584dc87e30ffca0a4177a0360c4c28783fb28ea40540378fff0826195426184cb0f2a407429c8537155a4b247a788de80df0c4c26583fb0c463ffc80d86630f5201bc5628ab909fe05dc55585e9082a1f7c2658ac50b7624e432a84c307f651d480a8dc71b960fc43ca92c90fee1fbc80e88db11ba29a4564872911d621cc8eb839b0d7a1f420bbcacd0c9a191c55587050ec101be3d486470c460fec32a84c320363ffc6e38dcb0626132c32683ff09be121c40a901d0aa2155c2f285ff0c020404382901915aa01bc55386f7158501be39486870cc613fc28583f100de24ec47586f5156901be1f886f70de64b2449b89d70c6e236c8e9887302ee01bc23e48158c460feca3a879520291ea631f862307f651d480a864d07fe1eac290859b0bb21b9480b88150f51188e18984cb0c9a18fc1fd83ff085a188c40687ab0a42176437287a92005188e1fd8313085a1114800900707fe188c290859b102b1e542a84623862614142658622901b52a4562856115751ea654b86cf1591188e2b88aba81ff17fc07f431388523fdc18984e509970fec0eb862306261ea4216843b1b76132a3f5c44520011ea6311831307f6075c3d48dbf09951ea6311831307f6075c41384ca8f23264c36889508c470fec0eb86230caa132e1fe83ff09951d8637b90188cab0fec32a8ff71ffe10ac805465587f6195421b844322bd19561fd916b0862461a311c3fb104e372230fc5ed078e525a2a4c8b1100d140607f87f70fde15742bf89ad137626bc26b833f0736537430944af87f60ffca5944a9951629fc4e984af095a416a170c5d1275109ee25482e10c4e0fec28086790c5209ea280c3fb0c520c12265c61f0817186c2db42e1895215243b0840b09960b8426b898c85c30c4c1fd81f122ba11148c4822d0456452403d83fb22ba11148c487a10f2a46348c782c50e520b82265c4a9062607c4219842d087245b41168225228644b402a87a10f2a45cc8ba872926320bec43588cd29c90c4e18983fb1019102e25483fb0c461e44221842b0882102c36687ea881712a43c8840b099625ea205c62309521e441fd842b0caa15240ab801b0022005c54c8501081603dc070909a8f23188c2a4879113191e7e2248ee88f23184c46e884523ae1ea4158899f00fa1e7a311c549095210a41fd879122d645743118ff5087a1eb48b64791895210a41fd8791102a458422786231fe520561fd87910f5a457a3c8c4a9086a10dc21487910c463fe23c8c4a90f5a10dc3668ff68ec312a4214801100ca152425483fb0f221d84406c7b71fe610cc7fa47b7887e10b47fe476187f61edc8058ff51ffa10bc3b047b787f61edc21584411ffe1fae3d690008f6f0fec7fb8ff3086a1eb47fc47918a9212a41fd87b70f2223741898613088610dc227915f0f5a4582189c44706251e46254884523ae1e44158899f00fa1b2c211805913f11ede254805914011e4625483fb0cc21ea4189915d087a45ac3b0c7ad26f518be3178f008d9b10a431145498a92263232cd49f0fd1152626185490d9a196446e8845056201f48eb899f0d963c0406c852b0e6e1eda32cc4a90b9a184c308855d0aca17942f58659157203fc56146cd8952137e21484de8c4700440304619833a) (ReplayFast.packedGroup 6 0x44a2086c9e92956536450240c38bd6179c566409f9152250202ac0550c9a18fc1fe84dd28a21ff437340638746368202ac2e1131a027ca3d809f07f600440bb89c3231645bc02a8063096d01561af8177138645bc1fd918b0696027c02a8225096d01560bb89c322a245bc092807b0cce07c427f91af07f6462c89c80550aca09dc88d886725060434821935320ce0a3c061456582ee270c8b783fb2316027c25b412582ee270c1fd918b22de0d2c04f8125096f403c218896e8697193431f86e902ee027c1fd918b22de469c217896e82ef1ff41a5409f8c9a18fc008801702ee1ba425b809f0e221c5427f904504b21592388c4ff0ddb46bc38c91a68acb13fc8b88011002e2854248809f208912de326863f0dd205dc21483fb0f5a11a4092807b0ffa0d2c8b7919f0f5e1e848a8816b236105de170865f13190086170898d004216843e0864d0c7e1b9c9d488e280430b8427183fd0f82193431f86e70b42129c17084c3004226341ff88c302ee06140b1885d0a4626042dd845f8c22236c8e9856482ef05dc1c6838309fe0a420bbc7c10c9a18fc37385a102ee0b84271419980023b3475c85051db505de00b8198804300840bb85a10f82193431f80170dce066605e8185118505de32687c10c7e1bb400083fb06963d7476a8f410f5a1ec43d18f971e3e3eac1628edc80430fec01082e1033205dc7ae83fb09fe3d84272845f0e223d620ccc5a907fa13fc2d087c10c9a18fc1ff8199251e1b9c71e87ad0e2238e20ccc021098615743e087c305c226340cc8ab5156228642f585bf0c162374256d1d70401066600084ff096e00841bd838905c2006c00884e508c21ec43d18dd91e460bb42c280fb145905de3e0864d0c7e1b9a010c55d0b421f043e182e1131a13fc1fd83fd02ee127c36580211ef23d440cc8e31096e2ad45588a190bd616fc1d288370c1506660bb85a107fa128400b8198804316841fe81770942005c25680210333244c873402189fe00840cc44ad8f8216841fe8177093e1b2c2ae87c305c2263455a8ab1143217ac2df83a503db205c3e8417789fe0fec3e082e1131a193431f8011002e1bb404f81771eba3e9c7a08f751c1612b40f641778022005c04f80010f8226b44ba807b1e6605dc6ff4975898e25d24d6cab1151e1b5450c48e38c9a1f0431f86ed0b42238c1a58f748edf0e343b749a9886a113c7f9419989fe0fec7b081991ea126864aa80ad128925aea44807a927708240f9820b1fcd24e686c81fd1fad24de4c682e18c4e0b8248ec0fb02d9244e0c280bc921b17ac3f0490995b6292c4508ac292070f244f548f7a84e4b3a1a5c34b143e1b4c54f48c380220ff400b88998136129a413c6e51e4113fe78a84ff00de189c4c6476f800209a2339c3cf220919563b794f48b730e8c12c815e8a0300041c6837b04d113fe170898d00de3c5226fc3fd0bbe026425044dd8c9a18fc1fe90e70942108c2ee86e68663176c891406f8fee01bc4b340ff826641ca037c4dd01fe181c0cb88d700de238430187c30c0e193431f86cd10661b9427184df06622a1c53d86cf233d137e32383fb002213fc6ca44dd91c2209c2dc80ff0aba19cc46e91d7289a1f0c470860310661b344ba8993118630c207fc8e10c060fec1ff80ff0ef615e42bf855b0aba1fbc08d84dd09be135c30988dd108a195428089a88cab19548e244dd91c203fc2bf87c30c0620cc32f83ff07f61dec2ad811b0fde1eb42ae86070022184c473881f09ba23dc030889891ef29443478a8691df0e541a291f890b7170442d48eda93a475450b48eb86ae4d9a474c5bf2981238e1fe84c3093e197a470c6071f31235e267897a919b181c9fd48c387361fbc4c948a984f6264a44fc7971b21226e26a94c291330fec44c937b085e10f621e8ff491330fec8ae879f2311225645788e09127159c0838fe490ff4b2c1f34875a7062372438c4c70c21209e0a8882690d7206c470860c90bb17a42f689d690b7183441cd22b09ed20ce0a785df23e120c61ff938a9057132423a84aa904f1f0c79d4823a93a041c7d24815868a0f9a406d04b124e0dac68847ab8eba42ea24ac4c909291ea61ff94168ed70eec0b646a987521aa23b4c74f0ec30ed417746f585660f6c7b146cd8f82053c2f091f08d7b21c40ae46a985660d34177468f873639f2345c2b3069a0f44194468986ba06d41784679a456184a32ac27b01c22afa319c3cd2209174e1e183808b6b04043ae85568acb25144bd886512a914de46e91d7114114761ed8ebc8a1729cc285856d157d142e1fd83ff0eaa18cc2da85270b3626ec06c91c51086159c8e68ac901fe154456d875d291d136695d860a899708ac0e64463873e4dba170c7fb05c2118c3e187f909b219e2231c14f0baa1472170c64d0c8e1c14037862905c2118c53f8a8b14f61bdc2648f790995118e231862907f61aa227fc68f08d10b86037862905c218fc32686e70ba20ff4250809909be2504345899288c70fec23184a98c52119a231c62900de12a454584ff0a3a053c3f889af08c62a1a27fc5d30baa137e543827b135d12a653f864d0c8e1f7c37b8705095219e47bc87231f35132e33c84a987f605447bb84a91ebd0d2e36786d114290c4e10581f322750bee2fd855285ef0f4c97c417784b605da0bfc01702fd01be366806e8437)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e247a08fab088e05aa257cc6318c20b147a484471f1d013624780011b6e36bc02688b91bb9123e000848f1b6e081c6d741d78f8a1f1c16181d70c921ada0ebc0110f8a1f1c1618e970ca61a4c0eb448f800208241098eb483af0e341c193f7051a1e8400087c303ae123c7918ed91f1a3edc0b58f448587004441082c288933c5c78584471b6d10863e387c10cd21b92182c33f21590b1e00083051d6a3b6c1638e50860b4bd416282c91cb101c6023911100e105866b88c0d1a4e4bf46b64071804e01c43d68383071205843ca832a84eb312c5e78c3725fa31220b0c5a90b5e1e5493d85510242003403040718f5a1e54013838307120cb40388693044a2272038c5af0b521554038838d06f6000401393bd04ce1f1c2d985a10f82019c03081f1006e0584a2084a70d661b9a0b0c5af0b42148c2d485b324da00041c4837b05d60e0c19687c109420c140b08275084242f4758442188420be417e8f0682c334645ff8cbb1a7234ec0b08d3c88433a6c72688091d1d105e10381f31dc50b0e35693e084a700041bd8389035b1e8417640519002063a023c02700020dec1c48f1b008e105c11882c308920bac9de8e6f00023b44103838d0b660dec2d485a10f821f0c2d78e0704ce49b412981ad196e32e45f0885f026e04a407085cd120a3e1474f862700a232d47d185eb0c1e23748eb852b0cca1082224d3d3008d0b0e02380011da23c6c16193d31cdd105e033804780023b4478d820706f60e246e88239004a11241768f9f058a439463f88590e1a011c92b8654808f37440008ed11e36081c3e387c31dee011c98c911b1f463e6c20b86951eb2420436344499ba23c6c3d18a22882f3c6c2128a2a84071c647c684451e8902ee000820b03fe3ac2013c0bb004d066e01292e2829b066c38740fd841607cc77b404d800236bc12a8dd480871ec42aa4031800200c42578ed4806309541298e0a804f1ebc00080311da23dc479e8667004e092c0218dd10886082453c8229008e3d6492b8ef680870e341bd8001277a099a013c7af00623cf47b884b70f5e00c401387b100023b441048dd103e24fa47378f3d0b4216bc7c285230a0e333412993bd1c0d009e3d780311e7a3dc40a6804d1ee21ec47c280011da203f470387c70b421f043e185af242e1c1c375907727d6121c7cf93bd0a0a37446498233004e0a1c0218e3880630534000872300f6082c799800100f61f1c3e082031b8a112420b824b0dd641dc2438f7d114a48c447a891f0061105e224800100f600cc3e387c1082e235424388610dca4a2c3378f7d11061ec47b64203a77a00041c685b306f616843e084a1112105363d7814d0f5e080c38f87211ee112de21f9296840700047ba8ed51f2e082c22087a500223e5c00087c70f8a19d47d582030cee19fc32981a31df5080e0008ed50066080c3d88f88895f09646f6448f90da341467f448d868a23b2245c4ed0aea148222fc0e102b50ffe008826d04d201cc93043fd80220f5c1598ec31c1205541bc910900390fee1c2837705d50fc6008867128b9016e00880a100fd009e0138a3500b50cc6006811e84f709ec1989041091640f2198c48f092245aa13dd19f208e12348bc40c39c96473c432406f8f46147a008c93708be250425b855d00220cc42b68980802301bc39b84ff096e1574008874f0eaa142ca378e69124a22c41fe406f896e15742b3856d00de1b341f880c3157101be39b806e8187181c008856480df01bc27f84b70aba0fec1ff85670186291456d8ac9072a0d142f583c307ce22248e6827b238227843ae9328818701bc27f84b70aba16fc7348925124e22c440f868f0aee17942f580c3095e297a2bbc8d70c2115963008194896f12dc27fc01112cd12de25b806f1335137e3ae830c896f0f0c25b89930b7e0e6c315910509bb23748eb87150fa112de22f89410bd613fc36682a1054e0aa44aa8951129612dc9a4861312be236c8e991cd25a218c44a28601130d12de26184df0cbd117e303801124950ff62b68656875b2374315434ba4b22372170c395102909ee8e991cd238616d48e0409f8f0623aa00bc3990e3900460088185128209ec3fe899280230044170898d09fe0ff400b894511ae25ec05e924d12aa268437d83cb20d2138c04f85df0132129ca2186e3132505fe1e784270ace4e8a00dc3d1003504362f58968813f0b840c74055879a536a010c3d3242100463fe8011013d006e1a690ba80231ff4170898d0c9a18fc373834b28de0eb402a84c3004213fc1fd83fd00de12dc2ef8833094e1794272845f07a606140b1817f0c22181446d88dd0afe47348eb9059051e0e14008835f0d6a0784236801b043a1d7417589090e861f8c1e489ce8023117c1708055131a01bc25b8021106613fc326863f0dce0614261817f051e191c00881cb00be043444e83550f22137222fc4b700aa0b841a5898d004220cc2f2946f0986061422f44dd89ba43b41098fde89bb081c1048ff086970d2c25bc2e109c601521d1c3cf084d0d2e02a82e109ca0d2c0c2814f0042176c8f882e107fa0ffc1d186050aee4eec29081630faa48921d1c7f30697176c02a84c305c22634326863f07fa1b9c253816310621ea439b855d0c2623748eb8951132616fca57401b87f6006c08e85570c0905de1f78238824b40c4103820b03e6) (q (ReplayFast.packedGroup 6 0x23f40b9465f8dc6332232bc7b90b8a20b232ac247296d194e35682348c9b159c30746478bce123a322c4f5022e155231fc013080d18162b385a28bcb0eec2f080ef273916d62f585bb102e2282131d37904c6109a28ad3590a2915de1e182e087e308fc14591fd07e2099a2b2c3990d7a005a285c84523ae479227fd1d32385124e30888950925132e1e184b7872a173497344b1908a475c78091ed0f9d12be79b8da08947041c2514263917a214212fc25f04c60e420e4c64306a20acc32286390391129e35f869700a5123e2dd860e88a74784347444989d6179c29e440d8bf6103220cc5ed109a183203bc6c100ee1212008c01123b5101e008945e875b0044a534329802238ca06bc01101ad0c8e0088dd685fb0044a2342e5802237e2162c01122b50b0e0088fbc84af0044826425580223592129c011245d08a60088bd88433004479f420f8022378a106c0110e05080e0088dd2816b004405a41f5802237a20f6c0111cb9076600882e48143004405041d7802251720e4c01117bd05ae0088a24829b00449ea40898022491a03ac011220d01c6008931a80d3004498540538022194a00ec011003901361a8929a808f00e42654027896201c4771400780023ca476f82c51f7d0016002879700a6009c023804d0d460004118806900ea019c412935d000e113c229400780021a8c118838907060cac0038db680eb3bbc22780671b6501a620c800480a7013402386a3004e00041188027008e01340448005029a1f0c0138047009a022464d87c1193200142ae800106f60e0c1c485bf0bd6183c46d88dd239a475c034875d0656321c3188c950f4615e4176805280d31f0c0138047009a022464d85eb000a15743e08c990b7e183c46d91cd00d20e341c194b50fc24b1463840698f86009c023804d01121a8c0008075046a326c3e08c99000a15741c6837b00d2099c6318031074a1b2c072814d8c4e325a072c5bf0bd607b2034c069004e011c02680890d46000403a82350f86326c3e08c99000a157431381630146325c5ed88a70b7e0eb2051c03b221501a602386a3009a009c0008075046a0224002837b071201a203ac027008e013404480050d4600041bd838904624fa4034c2eb18fe1e8c163404d808e1a8c013800100d208e402681eb0d32001403a87c31dc2326c3e08c9918e2495c64886ff1c963d8476c8dd9125a189c32d91d7192e0804114406980ea0134023806924ae019c0f880010e323d8476c865b277a4cec70788f525061e4a03ac0050c4e011c92b86a309ca0532034c7c70f863c32032c5c523b901360268065016e0c8a032c0470d46009c2d785a10b5216cc00292570f2e1e8c313838d07060a440328ee1009a10644128b20809b00143d18797004e011c92b86a300020e342d985a9070616842d78239009a0a443138065a7a64ef4936818f0a5205e49e4404d80221f143e381a303c6194c3e1920a8067032c9b8400580ca01340238027000a3ce492b80011d9a3c5c107865b0f8a1f047aa89c126760b040b588f524624a0c0ec88a500ea13ec3ad866f0da63e22002c065008e009c07281c90cb600147858f2f041e4cec47a9283102604e472f93d31b7900160198f0f041619f432d820d267621bc6db88f511e6396405192e9000900ce32d820f00d2075c0fa820d1eca080c019865b0f8a1f04918928303b2229403a81b109f60b043ad866f0da63d720fac65b0f8a16a43e085af1b8237744e0933b058223d4918928303b2229403a84fb0eb619bc3c68dd50aa2378436a852f1add075e10780690cb6075c7b281f5040723d4a1a878d1ed107d64048e63014604c474941d7841e2024034865b0f8a1f044e0933b058223d491881d909f64f4c73d875b0cde0862051c0cb006e028a0e4c0010b6616a42d085af1d724c5433e80011d6a0854106886f1b5e4f4c72840e5a4ae0132029cc7f1142324a026c047009a014c4558a131b99014e02386a3004e0004026823501120dec2d087c1071216bc02982ed01ca148420340e59e4a39146ee4053808e1a8c0138001009a08d43e1808919360e241c1878d0656321c1e487370f82014c4018c8d0f8232641cd85b30c5203944938199903e39f2072c52b0fa61f345ed8c8f0d965142029c7c319361f0464c804706f6200464b85bf00a608049768c630d961dba029c5eb123624948e688b10fca1c5c308404d804e011c02680010d4608c404480e50f1a014c3e18c9b07060e241948c870b5216bc2aa82571929039601383830712011c026832900021a8c118808906f616843e085af05da14840328c87080e3c9478182f91d550196023805380a63404101404d80021a8c118808906f616841c485af27d20bac2918065058e31fc6418053084a0132032d3e90b5e1684291800107120dec175838d0b661f142d487c10eb619bc1348065006a00c4253926d18c2319c6328c6317ae10040728e5e82d73c5c1628f8e80e30bf4742404d87120e0c195800106f60bb40cc807102d614147928f03009a3efa0b5c38907060cac78b8ef3009a3e4a038c38907060cac7858ee71e9a01360fa81c8808f011c03887ad0f8a009c12987a100021f1c1c6837b0586075c33482690b5e168429080010f82123c026825502d63b3476d8eb9088e101a12ac5af0b4214843e08f250892101a0b5c4af04aa) (ReplayFast.packedGroup 6 0x1552257c5ab06d64ab220bc5ed25a10fb62df8e6886f73d6c1f34339873212ba163ca0b20f64b3a0e3c5bf0c1d06b606c91d881fb17ac3f240bb800e00c203fc56d091d00ce2f0876a8063258c153894c804f009c50482a71441009e14d82a11421001e1f483ef01fa059403f87c10f86193c32086e7000e02ec96e83ed1406281c4ff85eb0da2071ca6c40078c9e19043e086e7000a068c00781a70f421e5435a832b035a00c415289ef13e60b1c0038033004d06b60d181a1141a279c5078339082e3ad207ec07f06f6069c0d080fd06b606b207ec07f0176251c1ac92dc8177068c0d080bb01fa3b421f6c1a3034219f203fc3ed034a069c03f839083ff42240ff90a68d8f43840ff911280ff003c00a814f013601fa242c1a5034e0eaca3b946b07210f9637183b928ed0b361a291fa823f068c00c81a7023e3dfc090420d82de06320b2c80112ae0f9410687fb001e00644b18395068a05940c3870f01ea1fd424285cf1ed61cdc16689bd15ae46f452d42cd8b9e3dac39b8345072a15f436389b914ae037c15782cd10ee222c00b46c7878613b41a2839509960f9c44591d71cd2172492289b0890b2af44da84cb15810596106897d07ca49c42be84ed0a460f942fd92710afa1fec4b1818d0dd605943fa864924ce0d141ca86c707ce223442084ed01b2122c3c687a10aaa11c4080805702750596276814f0bf6193c3248641034606940d080150a46058c0b280bd24ce136c372848504de16dc3e18383262e0a54a2d46eb8afa17ec00c90b1299e1032374d24502c64b4a1f2c3e5030e1fd44ab896313061b1c1ca834507ce22248e681a3091a278c94e85f11d32272c8e089c70eba0f5ca0d46c787820f0c4f143e58ff6263c49e89570b9a236442191cd07ca1fd4532818d14ea3a649a28a2087cb132c3fa8996841b1fec32081a3001e006432881a709f61d6c07d86eb0e060634363820d07b21fd4387898f0b8a0f944d28a3d148e3c9c2f888430aca473419a936123810f9639e86e9127908363fd86eb0e060634363820d0e3a0e6c39e89a5145e3c9c1f292068e3b1fec3758703031a1b1c52089b914ae171c1de86b6841b1c7452089b9041a295a38ec71d1c02269238ec71d1c02269a38ec3450e2f0abc95646c789f628c44d58a6f0d8e171c39e8847117a4de4532870f149a0f94388c2af23d51c3e0d181a707b2046c3c183328e071fec0c389570e06258a386c3570d6a1ed2381c98f0e061fd44f18707878616aa381c3c10b5716ac45046eb81c6255a374c1a3211206848418345211e0d5c0f98a030996281a366c6cd0dd2426422190908dd310c421b90928d9b3f1c7e2842b1f911b1e4d5921914c51af63a68f6a8d6f0e7c97345ab924e207c170449d8bfe4b321f2c33b067e28c21c3c00f0032069c0d082ed05d61d5407b430b829e1f041dd91fe8613499c2ab4217855e0c22106c3372335080e26490aa83b3135c2678b96837f078494d40a1a9d62cec3678b4480a306fc1bc83a9070e014405082ea838316ac2d885510c4e1a120dfc49d07a608fc1d481bf0382472401e81d901220c8a0ecc23f093a3b0c0df83d323ce070418591c9007a3c7410b808d080d075e0eb8fd1218204cc83841d783ae3f24096908a83af04a40938fea8383070430381bf07a612748f3823f075236a40288e0904ca0bc433781c303ae076404b8f110cde0f4c3ea87a10dca27b4321948083af0994178866f0faa47fc70486bf07ca1b941078099031d070e14881d7051507060df80510382070c1328e5283870f4c1d481c1037e127476191e7047e47241858f1d0e4e00f428f85e1042d07060df83d3093a3b0c704823f038247240e1803d03b208344008b7f1792080c5d991cb030a24cca188b10842f4c947544203978e2dfc5e48bb315ea472ca6b892c838306fc1e9823f075212740e08091012e0c8a0e0c051037e0994178866f07a612748f3823f1c121b9432186bf2902076478887a113d906fe24e8ec3047e47d41e98ea9042e227432188690752099c33891ff040606fc31381c11c12083c028818f1b8605b42f086e4842f0f4c1d4823f23ea099c0e0849d1d863aa48ff8869040606fc704820f00421afc10b4203838219c41e9911d00421afc3468202837f12741e983a9047e099c8fa8ec323ce0b6435b81bf11391ade24e83d3075208fc13391e705b221a401088fb0f69085e1d4805110d208fc13386710c4e085c37287d902da063a10bc6271b86063a028c23f093a0ea41e980511bde0de41c84051893a0f4c11f83a902c6085c8e482d707220544028467788fa4db43db82f7882a3fca10bc2f707a608fc01d849d1c1207643fb920a842b19dc10b821504263f7210bc67721d6085c7eb4677840e44ca17bc3d3093a1b2c01191e705b608fc1d48da923fe00ec70481d90d7e058c10180690d2a1a3417b820f0f6a189c0c7449d87520e243e0838d0f8e000400282ed05d61adc3b782670cde1e8c3d086e50d7a127433b46b787520e2400082eb05da1f1c1c687c507a61adc051829105161d4c03446b787120ea400082ed0e6e0bac3e387c10f4241dc3a980310d7a1adc07686bd00be3b8458b46bd80021f1c3e2823125ba078c02946b781b21f0435b93cb1dc11ade6358e0117ad19fe1489063041d19f6118812513cd19de9e584708ceb))) (q (ReplayFast.packedGroup 6 0x22dc1f183f307ee25cc43f89990fe226441cd85c910cd21fe4bc85f510fd083610687fb132122461598e8690cf1b3c8928c309043208439b8dcf298e1b2c26292d2841b08344a18587118225fc0c3893f0b9a051c45b87f513320f0c43385f1130a2244276833f27c62572460c20d1286161c0c3893f0b9a051c45b87f513320f0c3dc83f907ee038479383391c02210c1a4833f0e6e21cc4a4895d0e1a1e0c2f88984916f25940c488b69173132479648339066230429e48b7841a250a454c157031921b62fc83cf084e158c436487f87ea0fdc4bc896510fe220e87f86f7116d08363fd820c8caf17cc0a483f907ee158c32b8882841b08344c8486d90a2206443045ab942e22248e983c10cea4b4408085ab14b108363fa886d10021fd410681490f72259446188330b920fdc1fc865707820e6c45c88950cea21541a48345115122e630e814911860fdc1fc86570c4e041c45c88a5111226644c2942912fd22e608381050202189c45c48a992662664454897e91870f04313884f11164b440b98427114a040445cc131025a18a41f988b922d63fdc22e872322ed22e64c2935112b922ae1538a1c91534b3c1f98c2713e228dc35a871b0e32136c8b648a58736285a44ad0dd02e60f0453b4891874e0dec1f381130e6e222c36588451b9e3c0406c91d90d9e2a52441c8c110c121fe4bc84c912e521be75f910290db17dc2fc8ab290d31b3c4cf48678f720fe41fb883d227e24cc38a87e490c30fe41fa81070a79217e30090b08a330ea498645178a2e163428c46c782c64fe407d431386261b1a42ec73723ae0fb2426c20f03050c5e86d87591b690c5618a8317271d20de3a685268ec30acc3b0483387ee0fe4416483187ae4d3a412c3a7114520862eb8e010a5603644928ec526d1164636b805280cb15b44508065124a1644458807e85bb33446588be325fa335205dc6ad036a472405d82dd04861d2402946798d4a15b433c481587de0142409c5330a5e42fa404c03f25211c9e26490ff0dee24a2164d0bf218a14bc861420b8416241c39341b1859239c40d847d98cde1b040294727841606c2003c0070e4d1dbe003876e894f001c25341c9800e07221fec00707f90ffe00383fe8023001c00847d3800e3a5a3e6c0071f650eb600383ac81af001c06b472f800e1cba172c00705c90b1600382c48f6f001c72442c3800e0b0a0d3c007034d0956003825484a7001c1294229800e08a20f6c00703d9083e003820e82cb001c0b2416b800e05aa0a6c00702990226003808880eb001c03a4053800e014a00ec00700391ea61059086840f07ec1038fd48f3f17ec921479d8ef636423c9c5bd0c3d1e4627685750aa91c9e2ed80891ed508469e682108bbb1774393476f8172007416188f0864308dc18dc03904610686190831b072101ae0d0801d048a01c449581ea8013012c03580088ed70ae49a142bb8ef20aec19647578776521a390c00d0241047e08f84f68e3b040471d46f5909e474c8eb88db27de1c8430846bd8732222444591d3108a470c095815c8cd742340938fec8ccf05bc46641a786a2069a224c55f0891097e000825e891b0e54246445f8b8e117a327c1511d29105621d84148c9311043cf464586764a72320c5d90d7910362ba840c8c7f1804322448b801a18fa1dcc5cf09150e2e1a886f484af17743ab41b38cce06ca018c37f006101de24d8076808f19b402342198db6357a0fac45726b907b6049821882fb0e2c0be4169829e05a20d3c3d704ad06961be9480834719a49e8416586a207b205dc6690cd500c61c681f4804f0aec39a40198b7e2cb200ac87f0c1d001e05d81a5034e001c1d594770d96008c00a83e9001d00561d59477034a0684133876b131e06940d083ab04ce01f4a3b86cb1c4e24f2003c00712c60a844a9400f8f824ec2003c0270176003c0d28019034200540188157000e068c53788a711ba0ee44258927133e14ac365873704d6472404e8a3101ea4bf453185d702ca3dac535860514c90ee62e681a503420ac446c807d23e628c20d1c1a300420ee43e19316800f1f041dc8006806302ec32087c1077200c2320c0bb0c9e19240d186410042543c1dc4641804e02ec3278641034a068438e89aa804f009c05d476b8132193c32086e4804f0f8c3b58157000e1dac0ab83e3004e065a3b5c3e30c9e19040d281a1006224f438ec3b728ee099c04c86e4806300c449e470f87be0e42381c3c302251bae3ce8a0a8cfb172c9934485927207cc1048fe087cb0cdc157940487730f4c242430b8a4e13e2018c7fb28160c2a003c00f002a001c01883e50139001e0d281a1000e00c41dc8266800f06940d083af04ce001a1c3c3990b96057216fc6f91c75047e42288dd0c09009e0b2811f070e0ec41b983e30fea009a08fc11f127a263c3d287f502ca0d7416f41ad8e6e06b216fc2df0552281a16fc33507861c0c00b833907620b7c44591d923ae233c50d41bf869e06fa08fc7f502ca047c19a86ea804f068c0d28027262e0a32328c2ed0ab20baa08fc1650c92194408f878b06a2265c0d0893d02ca263c1e183990b9a19f2381c3c30e05047e0b2811f127a260c4cb83c307320f9c44491cd0c62256a381c399034e06842e6837b1b621592375c387076202ea33ec37b20fa159208fc1a306a2047c19745ab8f0e) (q (ReplayFast.packedGroup 6 0x51c2f5905d0ada12bc42588d90a8216641e783c90c4627641f98a3b14aa046c3c1801a8c47049c47185c1095e212c1b1815f00fa057406c85410bd60fe41fb93c711ba184426187bb028e41742ae883d124a1ff491b86230982290c7408a368c47049c47185c1095e212c1b1815f079217ac1fc83f7278e237430881470f7620f44928a591d02294a2ccc3f907ee238c09393c7125a17ac3f285c10f76051c46e86050a82184441e89250e26267c2cc87fd158d166609388e30b82051c1fc83f7095e212c46c87bb0bd641742b685990fe215c44198aa50eaa28e22d5c755205d166647185eb024e0fe41fb93c711ba201a2a0c96511c617ac09385c107f20fdc9e387bb028e4174257884b11160e641e183e7026e4712260c7550d5112be09388e30b82051c1fc83f70f7617ac2cc449b8efe1ddc029420d868a12ba093c20d024e262a249c5f120d9071e300814d0305049e49f81c7024e15b44bf43f38ada159c55b408f811e025400e41c7838e049c24983f315b21f0c2ed814f0aba15c42b38a85158e1fb42768f7b0ef617fc52185b7155e0e541a285e9099e16ac4ef849b1b22120437884c115390fce1dd87ef0e9a4b1c36585710ace2a24565902f15422acc2f483f28927071c093854113210fce1f983f70b7a135424945418ace15743a687fd0bb615042c4c4ed0a4113062de84c08a83299c2c48aa889bb531c250449b8bb602249dd41c7838e16fc3dc812707f20fdc24d886b0ada159c26e89e513b2276c7bd87f7139227444ea85e90c22236c4738873103e0db417044dd824e071c2b3886b0b7e26644c2877b1b2213744bc4511873616fc40683ec89bb1bc4260d1c71166230224dc16f041a06543fb8998838f21ac2f585bf0c22236c1fb83f90f7221cc1b689eb06ce1372093c1c711c6049c2df83f90bd60fdc3dd905d06ce03941b683f58e2a4412093c127130a13041fa448fa97646ca1fac991038e238c2f5893f07ea03644b2848f12fe14a424d8889239a43fc4bc449b878622da1fac965127e238c0e387df041a195c1fa883f11090fd66e180330bc21f042f587bb029e0fcc1fc83f70c46183c82e88dd11760fd43ab87370a2222aa1fac3f307ea126c79a85411e55195e0e388e30bd61eec1f983f907ea0fdc320886d20ba195c79a8f2b1cb6151c0948e8a8c4716ec4bf448f87e60fe42dd8623091d14a627685db0eb203c429448858bc23daa430c3bd002920ce5468aa5205e29f20e3c93f024e08344308999038e1fb441987f714d920ce3dc85bf1066299c44a88d690671fdc2df87b907f20fdc419888513a120ce3fb877b0b7e364437888f114c11fb63fb8a70838f2644106898b038e16fc4c288f313aa17a43f683db139a0cfc32b47ed8bd21dec2ff87ed0de220ca479c77b1b221bc42df897911e317a4419c4cf106523061fa83f70bd212e244ac3f907ee22160a485ed20b9220e27a811701ce4dca43fc4ed0e9a15e429041c78bda071a437c20d032d21b62dd85bd1521071e0a483f707f21ee42df882d11ba071a435c4cf12f120ce1fa83f710d612e2093c127127d195e1fc83f70c1e20cc46d836906ce21ca2c4c4cf1105049e09388e30b12195c4b2810910de21b42df897f13220eec96389730dc60a9c4a7486d8bce21b44bf486f8bce25fc2de896510db25741558959072a0d14419c3f907ee00541b6836f20b9195e08386568b13238c419858910da250c0c2896490db238c1fa83f90bce14f440c88df0c1e16fc43687ef132121b647185e707ea0fe429e881911be184c49784cf15660f0c38d87e49067179c1fa83f90a7a206446f83eb099e26ca2c4c3f507f2179c29e88c710ae0524437817306de20cc2df90dd0b1222543fe8ad88b1313043f78a7089831ff44c8412791c613042f884fb0a5a08341f983f50b7621b479a8f2b0b12116c6dc860f07e60fe41fa88db11ba22fc45d853d024e144a3b0c3510ec121b62dd85f10f760fe41fb905c8caf06144a144c18cae08341fc83f507ee21b44db89bf133a179c46086470eba236c6c89235117e1bc429e81010442029c26089b290db2184436888513ca083456985e70b8a0fe41fa887f1182191c524875d11b622fc29e8101021229741ec8351217522162e2820d07f20fd444289dd0bce21fc32389c911b622fc29e810102120e2c4e648c187f20fd4a19922d0c8d22160c285c507e60fe444285131176237432388e2910b171443f87b9041a0fe41fa83f7110a28cc51f839b0bce123c82e88db11ce0db445f881f1181221647185e7110a123a471c20d131522161fc83f507ee236c47388bf10e6207c29e836d06ce0404084812907ce0e2c527486d841a0fe41fa83f7159e2b644ef85e7091e236c91a88bf0a7a14ec080875d0442364405386f109822aba0a2c1d3028921863f789988caf08341fc83f7029221bc2f9810710c2195c463881910ae21b40b9836f110a16ec5698a6d0fe62b3a46bc18513b5235696784b314150836106880112c920ce1fc83f51065230e29d8e4f097106b68eb88451e0206b429547918bf61e42460c53d02520f9a106c20d12da25e426688830fea2662441c5f507ea0fdc44146b78b961ada45bc2e112b121fe1f983f911421cf4979486f8be62184961949c90cf132425c47f18f760fe41fb85f510dd083610684db0986) (ReplayFast.packedGroup 6 0x1ba4abcb2f163615dc58f495582f206524a9c23f04cd2546022894f8e9e147a350c7890d4121ae1ae886a929b1e8c3d882ee92971e343cc82ee92930004767443da6f6192421e915c829b05340389272923f023448f491d8b3a13d448e4947806e11b24a2c6ab0d62014a47ac7770f1a23d24a1c5710ada35b2426c3dd109925062798554927f0cfc1a28d1c927b038c032493989da500a49bc2bf1c3101be03780448d8b1b1410c492989da0b1481348fd82f205340bdc071263901be04c819502f601ba3a2c6010e8901be28f86e30c0201bc3c687459c6e15520bdcdc3032a24a428f86e30132177c1db814f0236045c0bd80db11fa38644839381283a01bc3a2874b08da24ae20e805292531f046e185df0c02053c27685b70902022248fc0930299244e2d7950b000924462ad89110aa923c611f88f0922315fc484d25726ba4842483c093120b00dc01948fd81f60074046803291eb22143ab48f386ae08ba39ac4f30e6913f600984f509f923c61db8e9091c716ec2de8c4e83a7074c183430384ce09ac334830291af2ddc5b2871786761c5a460c56d1b0d22de37b8f2c9167026437188ad8c52108a455c221114f421416148958b8216f460948858dbe1b6402940e7869e06d415980e718ed21d61ab874f145121c62de805481cf0fec760824101ce0072437c6cb1c6d203e2db873309f118de407863690db16fc3089229242921ae0da8ed70469214e26d85811b9d20fe6618305185520f62fa906c907719743a0c741120a20ea169c7c52545049e16994d28013049c004414b824e052a402c127100918de09386369077049c456480f824e203a419c2410585203606f80e11a611fc61ee8182878f0f1c08287ed81c24c0a37ec2b9041d1a1e37e87e10d0e12e23f1ce0307660d448c2848b05ca083c842471386b227b2379c3a129d919f642291d70d720ac470d899e8caf0cfc6d246518572023a316d1ef11b9166615986b881670d3405944af8132488a163c75d047b4ccc00d410f8bee1bec056886510a6080a036c06d0fea043a036cbc500da17d45d8416f876206d41598650821f01b45e085e9176101b60878bc10ff601b4587810f178216645e1810f178205bc5c6823d054e2d041e18bb122060aa449692e116522dac0da88a6847b1fd45e2416f80da2c3c257810f82de043c11e8b41058e2e3430387df17620d0c2dd85bd17722e9c284c83f0a3d03460688120858f1fbc5e2423d82de0a9c5c6410f821e2f0c5d8816f171a0e6c19e84cf29da2d0415088a3174e0edc5ab86cb18f105be087806d030a2c3a087c10f0fde043ca3f8bc517620d0c163410fa8fe2bcc5e1823d1682043c5d88509238e133c5b588dd104a21148eb86cb1e020ac429580d900fa1cdc5138b290fee0aa45c6410f847a2d045798bc3074e181c5e2880329da2e9c0878b5702de20545b5423d847a2f0a284caf3074e53b40b78ba6898f131c37f94848687133c37b9484821f2bcc1d3810f17610cf626794d882df2bcc97e8bb928fe13dc42288dd0c22183c261855d1041043ea3f8af3079a392c37f892d126627ac882884523ae22c4261855d0a561424087406d82de2f043fa806c82df05bc30381950fee01b20c9c84523ae064a19bc3cb099e02b4a214301a45221c211ec6d1074a228c2678bb080db2f140368b5701862ec20c9c127074e1734780815f1862031c014891081670ea415986b90a8101b65e28193060201b45b580b30cae2e341ca823c80db01b4180cb41054e0b1e3fe8b8c80db1f04059814f1d8620545be8b8d067e01b20c9cbc51786064c5a083a5054e0a945c68b2907a64ac45be8f051236080433e424f85660d3c71f419397862f14059819316d60e841278b8d047b08f4036833716f9093e11f83d31c5e246c6188ba70c5a062c2df8bc0847b08fc1e783d7269a38bc594888906860f9a0c9c815171a0e6c059814f02ca0c145be40b381662f0c11e816f0ff6064a059caf3047a2e341cc85f9079e093c5a0823f01662dac97087e50de20b1c8f791bf06e6005c7178888858f0f3c427888b14160f9c053833705220f5c5be424f95e608f45c68399079e1eec0a482a30b722ca48e991cd058e07845be8e150602267c127888081670e642fc83cf076202cc8f78b29125a213c44587e321ba0f9c3ae8101066a0cf481b8b7c847b2bcc3798bc30ffe08f45e046f387a60e9c9208b410b723c145be835524bd16e62e68843123616e44cf467d90022f0232fc23f0cbd195e3ff8bc107a617e411f865f1c5e2e9c46d88068c5b0f4c11f8cc91c5e1b2c7c3462390ea201a11ec16f26c5043e4108bb881670ec411f934d036a47d45be8f2100fa1b2c7138bc30dc62e9c0598b8d06b20142059c5cb079e19f4316947880db09cc1e082a9054e2ca45a0934d047e2df40368b6b036a47d403e80b307623c8457986cb0cfa044c5d386e3178502ce1538b41047e0aa45948273269a2df40368b6b23ea17e404c8ba7060a4b441cd91d31786236c3fd8807178101b62fc87bb078205241ca82af20da285c33a86f30dee222408791d31102282c03680b3107608f22ccc18715e51506427892d0e8643743ae8101003512be0c48bc087f31a6c92143f3873239f2093c12707e6055c43743f38fee0fcc4cc43f78bd253b21f9c8e3024e17041fc83f70f76)))) (q (q (ReplayFast.packedGroup 6 0x15424d5c3ab06be0f540bc860102a227b411b80bf24ae09042a9935113350b1616280e9134d07ee0fd8fe2934f090c00e8483132d22d61e9823f1d5119c66128055184112f6136867104cd0b3e4d3858f0b7e317462a8c3b1e5a12f41b188b510ee0b3a4d3c61111ba21dc8eb87cb18ba30ec4f58363059d2696169895a93432684a24899881b70f4c11f814f0756008482c826704da05b4396825f01b64a343da49a198a6317461e8c570bd21bca4cec23f017a4c7c005826704da42e433886e50d7e4d3a4cdc5af26fe0e424ccc5eb13d6240c1b18c3f29da31024cbc01d03da49ca4c9c55b0f2e154a4c8c4f326fe3864029498f8e324672398c49b0e623862184c231045e1eb43ca86b50d5a01849a38308931b046403881a093174fd43da49878d26494a4c2c2af01be4f0a4c1c451088a3fd24bfc4d500a91e9e3d3807e92db133c5c4495f8e9e1da487880a492b316746364955823205ea49bc05312531c2c10c491f87860ef4621482fa05e156483c4805900a20ba483c4ed0af24f8a47ec5790635235e2bc877f12511d1601e93248e1f2d845c58ae925fa2e4231dcbbf15f22dc497e8bca8c130e6c1cc8af68a8b2efc02a8b5489a32d3c02a8ba0894f054c7d4449189e6256a020c041289905ee0bd809100390c6e2a28af101be2da217cc4cf09aa2e8a16dc5ed0bd22c2a16acb4d10ca2e220b3d13505f2453a093c7c3047e1c3a037cfeb03fa449a020c60700de260c3038195008201bc2ff86070ef6049c0b3857f0f5a076440386130ab6236c27a923503da17fc403855b0b5a167430384e503b236443788221014e0edc4ac84a127a610f45cb8b95046b17a410141678ef61d1449b4127808201bc303855d0e8a50e2076c26d04d600fc03840418c0e065403783b7029e181c1f08117123e049c2bf87ad0f620764272804102ce03b4038894904cd059e9e985470236045c1f080fb02f2059c21e803f1cda08d2020c06f024e1ec43d685470afe046c48f81170c0e257c2cf8863029a076430384e507c2059c73680410636019a020c43d008206dca2a4167847e23c4754412780de1dec6c8811b123e045c1f087ef0bfe1f0c1db814f0c0e049c0b3890711fa152c34b82d505b61ad42ef86c50422255497c870882cf25440378d91123e045c303943903b213949e9935d2016184c820918712aa059c9e088dd029a12848eb80ed12da13448b593ef086212445ca412780de1fbc3bd8d910236247c08b83e10bfe1f0c0a786071b86257c271859d0b3e218c2a8814d26ba1a5c09386090d2e1dec3e183b7029e18ec253845d12fe192c372827b1756235c5d2412780de1dec6c885ff0c0e257c2ce85510d2e045c2cf891f0236218c0a683e10f86053c0938609a9a60e1478c4127a8da01bc3f789730ef636442ff860712be16742a8869726ba045c2cf891f02360edc431814d1b86138c1f087c3029e18ec09384a70d6a11744bf864b0dca2614304856d16d21bcc5d24985a876422c81d91430a0e38ac5d2463b8c7a18ec15f92da894f0edc0a78127094e1ed24c1c49d0af217fc276814f0f86176c2db87bf076e1fbc4af80e9011201c40f68481280609b24afc3b712be05b24acc5ff02da167493888070ab508d611a9454926f201c2ab44a78eb60a1496c902c824f1a5c1db814f024e0d84478902d126e1c22093c6971dfa129c09342db8ef618fc6c883e10f860b5435a86b108ba25fc3258efd0dca202413542d588e200dc03880fb05aa0e4416d87b4920f046c48f863f076e053c2a893c10b3a05b40bc814d01da241a47ec11b123e1dec31f8d9107c217fc3e183b7029e138c2ef8dc311fa380c483854b0d2e1b142db8709092e32ba483d3db128e0afc4ac47458ef618fc6c885ff076e25942aa855709e61a5c0f6816d0e8a138c483897f88e21ac44a284a712af090c136490783da0edc9e58037123a01c442681b5255d1d162aa84f312b61d1247ad1ad235642848b6850f0cc61ca40d84807a6ba364236cc119003914a62f68c4c80df01142f0887f0a5225d42948bbf204601bc2948bad008a135430988e7103e237c42088f517261b645b88395068a038c17091f9027e0efc5c182a902022d7447589568db30edc44182a905422cbc5ae81b503da254a294c06f008a201c36c85290bd6241c2de8b6512c72e8c1ca86f7068a41b236cc06f008a201c36c898291eb1dfc47a46d98db251a4483c5eb12fe258c2a4c549111d1b662ae85e129061d3c77e86df0db250e4442849b0d5610743da846d06ba241c02f49839306201c03794690c56239c40f896387860d0c4b14983900e01bca348607032a220c1e191050de2260c11f83dd1e3219fa4c1c3430df22d4a4bfc3431745201e0378b870b7a201c58288351711201e0378b870bd6201c46d91cd246a25fc5b98f4b014e2e2437b820293032dcc4bfd1cb171115ae3478b8289a32ef45d58b9f080215ac268916a91230d44448497d96b6030c5da430196ee2dec5af8b79060222824bdcb0d11422c024bcc2e116bd25d62b68bbe92e715b45de496f85c22dba4b6cb8b172222845b049678bd22eda4b2c59d2069258e1708b6692bf247c0ca495d976a2d9c49e8bae80cb2efc5b880e317962efc0328b7092b71b8436d805282f705ec00e49599c3225124a8c5bf0b762ef2037c60712a2) (q (ReplayFast.packedGroup 6 0x7bc3d188fd11ea1c64851405b813a261c04e8047008205dc0db804107d248ec30387fd03b213940bd8991087a016a04ec04700820eac04e8353063e08bc11b81b70f2a2554197409d935a011c0208607013a053435689ad017e02720b3cb1326822f2a0a6c3ab017e08ac3d0879513921cd205fc9c300c102764d682370d5a01044d687f70e1608dc11781b90f2a06d430384e503b2011c3fe87ad03f652840c78dc301b2016c04e8571029902762b881a280b72d3c5cb8b07066e2e7a023c09d018201041d580bf06a60f4404e860700b6090c02e8685031e272c1388047043a099c1c2838d131a1e0c196404787560d4c1e889cb02ce0cac0dc81b5008e09b438586a100a509c670c82b9134d09b61d587f30f0e0a1413886430dca09b2195c23104d60c0c35788848487016c02083ab017e0cac0f2821d0486277c04e889b00821ff4a2c810f858a0154087432b80b6010405f835307560c7e3c1827113ba01820b3c78526d5016e02080bf06a602743038167063e016c35a82388487090c384405b83ca0eac1a983d1000206e40db805b131a275c4f3839100a60ae44d3818e863f02fc0b380410756027430384e711360c7c92b843d0fba1ff44e5830282cf010405f8353013a08bc11b81b9036e059a142c5ff1cca272c4ab416780820eac1e886070f2a0cac13882b91396063c13689a70ffa1b9205fc09d018226b40208607050a02fc062821d044a3dcc31c864309c60be43fe8166858b2bfc144cb53106a2d72087cbb7162a043c5d641678dca1bb205fc6070a8e138c05f857f0d6a119a05fc4fd013a0a142a389ad00ba117422d8231000206d402083ab0c0e138c17c83e90d0a178c20e870b031e1ff4a2c80bf02ce0a242ed93bb058a1482144c56d0a8902fe16d94590c22236c02083ab0202153414480bf0bb6068c7f7880b00c9151e14289ad00820eac3fe89e900c113f63fb804082cf068c867816716950a1614284fd0c0e138c91d898708d513f61428371935a4ad2144c54d24a213f408e428585f2181c271828905090c7e5ca8b4f172e043c5834289a47601043fb87fd130e516421e84d0850b01041f489ad046e08bc0dc8795036a0be430384e3013a0eac3fb87ad0f421ab438585b1050a49ec2ab4285820249ec05f85510b361484a1c81a3a27a41920a6cb4915fe53545a540bf96a22bfc3c98b4a813b01041d5860706be061404e8179017e1e0c0588e8727120e1415c84e305f24df499280f504ce08740eb40bf8c0e010404e83ab07aa06143fe8151017e26449be932504da099c25e91f50512097a05fc09d048202fa04ec3ab07aa0d7c0c287fd0c0205440c18f4b022e0dc40a6809d03461b9432586431c320afc0da9253265d02763008183022e01c47a581510a0209b41348391036a4dfc18f8579013905361ea86010306045c7a583ab06be06140a8854f0a8e0a140d186e50c96190c3608e1924ce053415f86b5253e273a142c3d50c02060c2a58547022e01c47a583ab030a0544280826d04d20e4404e81b5050a03d429343718ffa0d7c1d581b713d2261c92981770c7200d41b849e9836e08bc4e180350d660dc24ccce2f1331090e1218df293cf0f44169491d8aae15449a384ed12390a2614482be8dfb025c1e9823f07561a144e4818f0dfa0e421f8c3d3075649344e583f08f13079c3c44731847e0eac39849ab87a608fc1d5924d139226ac75449e59e96046c4f1c287065d255e9c9895693c34f2c3ed82f093bf17fc73249dd836e3ada3c4c789065d24464ad891093b70614060452389da148c03046a1883a1a82291c0370a45255e4ab870893a725544e949d5836e27524ecc185249e370a4ebc38504860cb43c28052938b13cc4e249d582ee08bc357925293a70cb415c817a916b22d46bd49d1a4ae221c19749cf883a152c7b980010139272604b89c8863f0c7c4cd855089fb386427e49cd87d20eac4dc818f048249cc30091f50b660c7c9e049cb9e96063c3b5c1ed02c604643b549c9812202644dc49c58f0a009a488c07107fd22d6697893d1afd178e27a8071133502762f1809d264650023a2c86312211cc6911874504d1022e1d5823f102a0f4c0a8899b0c021fdc45a88631222154c3bf8dad2416022c3988269001a07324c8c013001a4e440e341fb8756054430083d513222712037c06f042607ea4e3c7c512b614022d8c5b11321271693d8550916b3d2c45a49c3836e08c24e0c23f0756435c91149bd800205da248c23f0756488c25e86db0936155c2aa841d092126c63d086ab0e691d6e30380410ffa1d6c02e83ab06be26f435a89af046206d40dc805b01824e4430083d500e21cc44cd85548eb70d7c4de86b513da08dc11c81b9135e1e0c1e8870d057626c43ad49198c7224624dfcf4b031d26f60bc818e92d725ac0f4905326a125ae784896b0f2a19b482f8556935b0fbc02049ab847e254c1f8931d036e3abc00e46ed8dda1c5438f91a88e6b09ac133895b070a1cd24c5c18f07d23d9a0f7c35f07564f4c03081b725ae08c413386e103de0fec0c7860124ae26b4276898a926f1fdc4d587950d661ab449b84f3031e05e499f49ab9356063a4ddc15324ed26e60c783e9038d0dc61b8826a936f16dc4dac6c10dc926ce0da8de523e926c60c78179281126be91d932b0aad26b630081ef24ae) (ReplayFast.packedGroup 6 0x2fe1388b510b6202fc0b845e380fe48ac03145b184e205c417c80550fee2eb2138c2f904e113f60c28b14858b16f416242718b62010427e81710fee09c22d8c17110e201043fb829a8b530614a1f427184e22d6a2d0cb3d10da2ed22a3c61311ba21142a345198a8a17ac72585188a9b2cd44698b808a8f1fa44698af68a8b2f2c90a8b468a332cf44698bb48a171ae45ea44fd8ffa05c20e7c1cf15c5021657c8085168d0a6e14d8b4684f3468413c906489cf0e5c1cd8cd489a304a41a544c780e2265a073c3b701cd12ae2de84c6862f0ed418b40bb86ba02ea248c5c10d7908561f78214873f0e7c4c242e785ce252222ec5a91225115e2af8646867b17a419e445587a21462202c3c1123d100e020806c87fb08fc12641bf87ae06fa0e4c3d703910fc61d3850a86f70e641bd438d878219d20bec38d02f90fa61ee867e86e30ec41fe4337877e0f0c5ae432b80822cea18fc5bf063d0c6e2b685bb06350c7e1cd801486370d141ca80148613037c98143038afe10749a843018686338a121c04104850b6e20284030c6d0b3e06380088487090c5c3427196622d441388b5c858b21b490a86d50b2612aa142c2a7199d09c62f5886c84db0e5c73e4243972221b459b42198e521d020fdc0e11a4107be5a986f9176d073e3f48b3083473bf43a9805282e301040ef403d839e00fc01e803282b700d4482414d8f323be206dc231205608da021c7990085022e5c091ef15cd011e2ff8e650f0e278a020c041008e205404584ed0082011c1e9823f0756181c3fb87fd0af2036c1aa878327c61a140c782db05a6176c3df83f1014e4c7c4ce926f244627040b682670d96256c0f0934911d603640d4825f0d5a1bc408082ad0f6a1cdc25084c3059e3acc0b885bf1795036e045857900821fdc0238607029a056c2eb83d3047e0eac1f78685031e1efc6e180991992036c133920d29c6097a0adc14d011615e402087f7008e0b6c05f82f90c22236c8e987fd07a608fc30383ef031e176c3df80db0de226844cc94a2829b18040a8808b09da010402383d30c0e05342eb86c51356235c3a2414d8082011c04585790c0206140a887fd0fee13b41e9823f0756053492687450e621e3449c85a107224a34293414da41648348f483d3047e0eac9118501260a5062045c041008e2054020804707a608fc3fb87fd12a201944ae808b0346471a045c0410ffa25743fb8065008e0f4c303808b06aa3a1c08d82bb0f0606143c4838913ca0c6c07c84cf0dee428c271895b0dfa488a045c60102a201043fb87fd00ca254402383d3047e0eac303899b030a0c6c0a689ab10c61d144c9875d0f2e24240458491241e01f424d82190de224344968933108a22c40ad91c715dd05362f5895105f20534308890311ba1bdc4228bb51e022bba0d1c8db11ba38bc8eb81a283d32d240618b6683832d7458a80ad176d06e658a94c11705068e4bd8b12829b25441808b80821f44dc03d40c596322c8c59785bd12fd011e062857909da011c02083ab0c0e1a14087905303d21e0c9a893e30aa2063c2d4814c821f043c02083ef008e1fdc3fe81a3018a0eac0dc93bf27961f6c83c8303024906e63038f090f4240bc27182f900dd068e58c8b2f00324bdc02a410f8c0e1a1402083ef018a15e43fe87f7008e0eac03381d909ca0014087806f12d607a494089bf029b1efc4c6410f80320532062c0470c0e03140c7810f0afe068c829940f03d1068e0878607018a063c300804107de011c3fb87fd12a2068c1d581b9277e1f6c09283030f2a26c20dcc57f008e01043fb895103461c2c3038f09037201bc271845504324f6c4a241b9808e01043fb89510346133c14f8b52821f01041f780470fee1ff44a881a30c0e019ca1c81d909ca13440379257021e1eb421e410f9346454a062c04107de011c3fb87fd12a2068c1d581850182043c06285df1b8602640dc857f038207bc82981e926a2251c4aa41ef9f5e3c220e0c795128a26c477e88088373254416282db28720764309805b11b6474c8e6886512d22eda0d1cb19165e524c0a9c6f90c6505365908b19165e135c02a410f9252031605f82f9021d02fe3fe9458813b07b40b1934280b72bfc02a8b14808f0104023805b017e027402d80410afe276c3ad409d80b6011c020809d017f0eac1e8835301821e0c0bc8e87065e0aec1c282b903ca4e14488409d813a23e402d409d80820fa402d83ab013a48ec9958987038205dc38981b70bc602fc30080c0817f4a244c9409d80820fbc02d80470c0e08dc3d689db126d016e023804100b602741e88353017e01743c189d2817f011c02d809d00820d4c1e886b50f0605dc0db89d2813b016c02380410c0e027402e80bf02f6004c1f489b91322370c927857f135d02fe02d809d008e0104303805d02f613d40a9801307560fbc1f489c9137226446e1924f019a38642bf83090372097c24d85570aaa115c711409d808e016c0208607013a02fc385821907de275491d89870afe05dc0dc89c9093627344ec8556817f0fa42ff8900813b0dc402dc0470082181c04e805b1e9602fc030818f006e370a05fc3ab06a60f440f2878313a6025c0db82390f421cd202dc09d008e01040f883ab0c0e26b402d821d044a031499580611392007c9c292d7006e076427283850dc6370c175807b1316))) (q (ReplayFast.packedGroup 6 0x16c2de8007018a01b42b385d30eca0d0c5bc40c584ba1f040e4805b0b7a001c03680bf04e6053c761838701ce0aa406243878b7a0aa426a88750ce109ce2de806d0ace18ac46e8845055221d404580d9070e2b7a12ec5eb00b616f4003825d00da159c2e987650d422e0212ec05b039216f4003806d297a053c12e816509aa0e3a12ec5670c5623748eb80bf078617ac139825c87db20cc058425d8566159c31588dd23ae0f0c88286f1017e0ec42f5839b07da005439b833506921514465848b21e20bb412e8b1907d22bea139c27305660ec41f1839b07da1f4400a87370d960cd42a288cb05da140412e8c77288915161d8839b07da1f4400a87370d960cd48c2848b01d9072602d83c30b7a001c0e4806d0ace174c88287650de22d7c2a284d500aa0aa45a49349163515161e191050de2174c3ae85eb1666188c14c801516920a8c19a8831163507262f585490aed016e02d81c9172514fe63b83510d8649746f241c9800e016c03685671ab60722294c8f10ede0ff2286d33125aa03ea0e4c5bd09aa182c46d88dd239a48d40e48b8889cf26ec07d44d18dee2e22244c05b2899022e3a7876080b7016c045800700da159c2f385bd0ffa205c2a2408b8b7a001c244806d09a2022a0e9c34103a513462f386f30371022e5b88185011512260038af900da181446e91d710d206e63fe8bca8117159c58a81b9010a13645ae405b81161ff402d43718eca14fa02dc4d50b7a17ac003806d0ace183c46e91d7017e16a4003806d0b7a17ac2b3860f11b6473431880bf06e2001c03685bd017e17ac0c285bd1626016c37984d916010dc60c28b0281171ff4045432b8912144a045c08b050e159c2f585bd0c1e23748eb832b06da2b8490a8af686db211433087e916890cae14385bd0bd6159c30788db239a18c404585bd0c1e2374422854d0a8e1af4570876d1689022e3fe84d5050e17ac2b385bd0c16236c8e6863111ba0eac195808b0b7a01545a5432b850e17ac2b385bd0c1623741d5836d09b20cac57b86f315c90db62f585670b7a182c46e836d06e20e3e02a8b5a86e3475c434436d80aa2b8a195c85b23de2dba143c00700d90a161a8874f1c2e43c40b582c3217507263dd84750dee480488184b90a6a0db441640bf879e224a042c3cb1125011e0b2838f06e1001e04280bf0dfa010400385ff0fde14343bd84e70de20be40238b77067e0ef48fc888f1162184c0e4855d0b1e50f414284ed23750a1627383e71112223c91a88b10392162c2df84b91aed072630885e90509011e05f80070c0e138c02086fd09a2021429480471e95001e37e84d1010a0a1c38480070c820cac1cb8bad0bd651a40e446418bc221fa0e4c7350cfd001e04280410dfa139c1438007287a1c245d686410bd60722003c6d5010a1bf414380070e130f0c1de8d40800f02141438bad0dfa02142688f7b038a010427383e71116475c44491cd017e17aca4787e50eba1bc4003873707da2eaa33fc0150c830cfc5bb428780821bf42688287010a02fc30381190cfe06547a580b90c821c241e18bac8e131cc45d646418112190233fc719010a1bf402080bf09a20464384943d116a17ac1e186d50c6619fc0e447358ada2e9238cc2870c0e13b42bc93e3032914a629487ef02321cd438c83c118a2313c1068c388e3350f42738719068a0722294c5e90a511cd628684ed0bb615e412985208e6317ac3848719068a07242dd82a719a11c661538cb083930f9c00a888f0ada22c40e4467f86920d1464041c9a38e35ca0e2c3450cfd04663c183d7029e0ecc1a881c905663bf427f877100a604640d38f83038a1c5e00e82ed048a0b9a389c6f71c751c261cb839519611bf61438085170d1bb637b8d48800f0f742ed85791ed618fc0778007041e4eaa36ac607050e0652268c287289912461cc85c10bda0f04248860f002a13447f2468b91b2347a2f1cc051aa2331c6a585eb0bc519fe19f8d1a850f1fdc0428bad010a0be42f5832b29b21ff45d54243837e31920a6caed11b22d92042c2f9010a1fbc3fb8243029a0a9c121414d8fde19fa023c50d050e1dec3fb860107ba046c02386330666065c021814d0f621ebc1ba859d100e3ebc238467f80820fdea1b8b3d07ee2d12121cb890bd2090a042c2f9010a19fc153868a8d8b0aa4597468b80822d1a33fc085054e02142de85eb0c22236c8e683e3008219fa311c397072a2cca2d0c33f1701021617c85a10c460212319c11b013d188e0c285bd172617ac30888db239a48d44c08f4b0c662e22042c08508ab181c3fe8196858b115413e868a810b02143038803030a1682042c04101421b1431185eb010a0b145e5462390da188c57b46c595c22d145a385eb10491af657088d916651a861cd94ec8b43238426a85a1162a01042de85eb0c2223748eb8afd287e1ff41538b048b430be42d080410bda16f430888dd23ae15145a382a70d0b1ff45c945a18c0e16840ca467f966e43fc59e45a1808217b42de861111b647348d987fd0b4118ce37b86328ceb01fc5864659a9362e42323c3d72619190e9e590b28c6f196458944ff86a240da1b8c35106e112461cc86370922285c421813109fd18de8e28399092204dc50b45b18b623312319c0a7046916c641a8cbe89b30d340284271968a2cd45998717167d05c62f584d90fc1) (q (ReplayFast.packedGroup 6 0x45b48ce84472019097ea39847d05ed097634b9257051d090e20e846c8483053c1db8126811b04043c8400f81161fbc0078bab001e0234003806d02822ddc2df82db11ce207c3478b868363022c3f7800700da159c2f3808d001e05041208d1b1a5a347c2df839b036109060368b77170e23bc44788b1054507ae30381c58fee065a0d8c1c510c1053633281b0811b022c3f7800701160904175808d00da0ecc3e18c770556003ca1e82db11ba475c12e877d0a3a05346c8827f0d3207ac12f93ef0da2090a12ec24105d60234155943d000e0504045806d05b623748eb800f1a9e053412e408d81161fbc04641c9829e049c15c81c8811b050417582410116003c003806d0546237447391d7103e2e1c0468bab0b7e4fba046c34b0d960284301814f076e049c8fe82b901190d2e1a582a119c10d2e17083bf16a10bae0a090228547516416d428781be0384695425f8efa05340df836c84870a84154877d048632a212ec201198d09060a0944c829b1df46c8851d0d320acc0a883db0f86534a0a0c7f70117022c0078bac8117022c007800700da2ddc058c5670bd60f243b283710b1a0e02045c2a3029a1f0404585e107760a1c0a0824101620972120c2a3001e09045b285eb12c509060078b868283159c00782410786097c0a0866711c6174c882875d0df230cc15481bf1845097e007825f1872041c71d86f71a51097e2f5800f091a0e541a2906d0dee3132120cc45020e1bb471d408b870e159c151814d0f82003c045815107b209041da82b318ee0d44058825f0bc651844af87ab0ba509062f5800f048217046028bf5072a0d1483686f7181d090616d88db11ba239c8e68845103e0bac2bb83c3220634a2045c38f0116036412085c117a2199c6024241848202fc16d834b18890e3e1c785c117a230142468bf4871f090405f8c4508c630e21c3c2a3001e001c6a68895068635d212fd0db0eb21b0c176825f24b90a8e3fe814c83a3480c100414da8b2181c401814d030a0e1a0a6c007001e0e1c03682db11b6473431888dd23ae21142b3814d054607441c78d36854730546a78f2711b2471415382a91af234b406c8cd50546327a0e8d1d7108a05440868201071e30141758cf7198e0acc76183b1000207420a6c007001e01b416d88db239a18c446e91d7108a05346008d3f0562233c4cf810d00fa32f4365922319dd05360078007070e01b45d5800f05b623748eb88db239a05440868201029a0ea412a8be302ca2fb20a6c00f108a05321c3c00f000e0e1c2df94491afa041c71d86f71aed0e1e1c38286871f0f0c1fa93ee870f02fc0078b0886e318c4084837086db335414c8d0a86cf0b9c1b2c24500390bae3458c0484ab0d442cc4241982e02fc5e8423585ca05b2064c1090eca3a32024c3b102a20f641a882b3230a43c41768e191c2e0b9c0b583ec801f003c02480c90fde0a9c1fb40c9800e003c024824101921fbc1db814f0b7a181c03685e70ace183c46d923509c60be417581270d42095413980a7176a08d43788d91113e1e544c74255876e053c093823f0c060f843be82d30572364404684bd04a90236049808d05862132175c7ef05422d6c2f386a081cf1f0c3be80e70a3a3b246c842db8bce1932151c7550d110a161df82e084e703441104141856603c46c68df5069e0c5a02dcaf10fd22cfa024c049001e001c02d806d0fde05020c8c0d901de03a409f8101109905062de85e70ace183c46e91d70cb1032602d902280d720345fc80e31835012600785bd000e0644035805b048201b45b985e70ace042430788db11ba237c473887b1176475c42087ef17221b3c61887cb06c60d941b3873700921a2458f8341028207f418340498f7222fc08485670bce25842de80d901e204f45c584eb08920c3439c851310e60324024876708ee11e416d41d3878a074a0c8c00f0f86181c03582b304e61364761864f029e0642139c06b001e1f0c2de800700b609040368b4d010a2c14073826d853e2c7a120c05b289907468eb88451ce901ae007800700b601b42f38b610fde1bcc5c8405b8fee003a02bc2450c8d003e035805b0b7a001c007805700da179c2b3860f11ce207c5a3826d170503162b3801480af16f4062824100da2e0c2f38567067e0424307801511b6237c1b2887b10820c1c0a0813f0552074402b80d910d62cba120c0c5127e16f403685e70ace00541ca8b70801f001c02d806b0912003c0e7c2a7168d003e2de83b700da179c2b3860f11ba22ec00782ab177e1b1408ac2b3069e06d41758f951195003e03685bd0bce159c30788db23a6527446e91d7029e04541eb823f162a2dc497f8bcb001e0ae41548b2f039323c410783fc822b01b42de85e70ace183c473881f16e20cdc17040c5877a2e0a058c2b307b20544007824107623864142406b8392016c2de80c5050e159c2e98765039e01ac1538b3480d70a9c15983b3029e16f42b385d30eba02fc57e835107b202c494d811504e62cc40df8771034e0bb48c290f100d60b9a139c4ab1679073e2de85670c56237442285d30eca073c59a87e915cd073e2de85670c56237442285d30eba09cc14c87e9039e0a8c0df8ade84e716f42b3862b11ce207c46e91d7108a236c8e685d30eba2b8400b91c50692036458b808b037e0db428c81ce84bb1d3c29f9482818b) (ReplayFast.packedGroup 6 0x10642248e9917a91126159835b1c2e0f441d4814f1b8638640b5823c88330b6c46e91d707aa080461643d585b6236c8e68e9882a7003c0e880bb015209b43fe835b0fee10642df82db11ba475c2b383a907aa054c1008c2d18be19f45ea4419988202c462e43d58ace0bfc1ea43f1840230a2136c06d07e2074405480bb0ffa181c0c787f71ef609b420c8975018615b45d74419879650b405681c103de19ca1f8c1d1015202ec3fe87f707e2181c0c78f7b08323fbc0a9441998b615b41ea43f185fe3dec1b643d582a62c521c0c15318b909b62df85bb04da030c6c4436f815a2ed21b6c5bf0b822f4a180c2a716790bfe2df85bb18b10afe36883a506d909de43284cf274509b62df85bb1b0506c62678b0a82832014a2b40ed89d6041c2b685bb0bda0524267860d0832236c46e836f23a622fc416844911c902a60a080a9017630bc3fb8ceb036233a42df80ec83631ff405440ed906a338a054c141036202ec6178cdf078202a467388930b7e16ec6748ce5054e1d3428f8ca48153050466f81b1015233ac0768ce90b7e0c02076c14119c60a9c1a18ca50b76147c3a68ce4815305040d880bb185e12445f383c10bda1dec3f78ce90b7e0e6c15386f50cae32940ba8cdd076e370c04c80a701520f6c6728ce30ada133c18f88a3066a1b2c286800d01d9050605d81d10ffa1fdc57f82bf04ee15b42b8856702821ff415f826d0752100c0368b5d05fe12242a0825515c50bfe2b68571082e213c2a287550bae0fc48178bea84ef09b42df85ed0c1e530417f8cf504ee02fc20142ff91ba236c1ad83a907a20acc12a825117e109b668a8bef0b8209b215fc279057e159c2b6806d1ef62d5215fc5bf298217b42df860f11b6474c5ae83cf070243743ae810100362d2a13cc7fd16b509de2df85ed2982183c13b8ca7216a237213bcbcd17de23a45f4426d906a343a0e8d023017702ec5a4826d017609dc04587fd07522d745ad85bf03a22cc4020818500da2b8c16d80b111ba09545a541d18ffa2d6c2df8201074a249440e88b1030a2b8c0ae82db03a2036424e806c84ef1fdc136c0bb09622d320e8cb550a8e2d72081c733057d02ee08187f7017612c414b944c821b0cf45b34103817612c45b081030ffa100c5b785bf05b6236c8e6810c820712c405d8b610ffa040a086c10d16e1040e05d84b116c20fbc05d847916de022c2588b6107aa09b413b82ff0ba607440bb805d04f208c40818467247e48ec30087831e96046c9f187b5266e4d6c83f8e368207130c30988db11ba473442291d70bc619e40818f0116d2036492245e3821a2ff213cc0bb04f1174e2df860703b213945b185710c2623748eb8177277a108c36587d1133e0e945f042ff88f202ec5b7826d04ee16fc04585d303a20bfc2f1803905261ed46ae875d16d215b4a5a8b708bc711b411b923f247641e4743878324c61c3217fc0f90c6a0bfc81345d38c0e07642728b63205610f492b823684f315b42b38b6900da264407a907883a316142bf806d16e20744572427781761c2c30386b503b213945b185710f5a468413c827727224df40bc913501ea08940eb4479817612c414bc18516c109b605d8b1b052e2cca0a2c3f922323642081c2b1133e01f443740bb828a1fdc05d40e7a8a60b6c08488db11ba22fc8eb830d15e22cfc4678bbc817705141368607032e077c0738e6d036a0d741188479020602ea136c4b104d912d620181de889312d422445bd967a233c5da41d1879a170437c8055220a133c2af8bae828b05140e845a982f24c020e8c5a90ffa07422d4c00f03a2253c0ef41d1808a06142d485bd008207422dec5a9079a01b42b38aef0dfe51fc88245a9830a2be20e8caf715c20744086455995ee08045704063908a475c2ac8d8900c6336a2acc5c1074e1e9c3e886d119b1051625881450ab116664ba85670b3105160a285c10d0a20a47254145828a022a2ccc06d0ae216ac5d04145828a392c49988b10b82471a0a2c5e90b82051c5e58b930f720e9c3d3833d0df6133c8e388a3177e2d1c46d88dd0d96100c91a887b108a475c2b382b11e021f3c03e80d90e6e4eb451386a908e62cbc5c1905d09720d040848535028915660458bb7079a15642b685670ae201b45d785ab172d15662e081ef220915363aa80488a9315c430745478bd61e9a2a2cd0d1a260cf465640eba60203ac06993ec8a7f133c60c451d8eaa13c4075894d27d914662f5896689c7133c5da44b1801e12c41508b49129e0a9c59844d5899e2eda258c4ab0b7e0a845a482a71662100c06282db1696237442e804889570a845ad449d8eaa3ee2244ccf10b5633b2062c33f0bce0ef41cd85bf0189064e3658e1081531efc4aa849c809702a4025819288c711dc23144798f2a364223bc47713060a8a23bc43f089611347fc4463a962402a064c0c9118a413a064c5f101910fde496884f0dd50fd61a5805287db041c71d43d98ac63e8201ec3bb0bc24a1c01e43c586fa0ade1c2819f856e070a063c7d51bb500260a4800881073d1c87f40098bf20e641e187bb002e41b444586f70c3217e41cc85cb0786005c993838d0aca222404180c723a600240ba419d833a067c440438f8dee23da1c3c4750dee22e21b6c6f911ed0d2e1eb81e106ae05ac9b542f7874e12c2175c1b523ea26cc2ac83fa8547))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc32780188063380c1d987c307ba02e417282fd0652252c1408d9080330b040428607001a1fdc0cb8167028a09cc842806d1c060ecc3f7856700320d74018805100c213940ec914f201604cc172909e80a3059c1108145076605443e186030d6a0484233403184e60884949894c8033159c1108101058202141ee83b302a21f0c1c887f70c0e017c01887b10f4a1ebc77a827f00324a1423684e503b2467c38f919c8033159c1d981f905e6036400c403187660b9482a40198ace2c7c00c82db11be2104a1d813e801b0b04042860700a206142ef8e0310061d3ca41894f0dba01743038051030a200c2ef94830dba00344a7874f1c0601bc160808507ba4214018835d080d00c61608085056e0ecc01881cb066a0bcc0b185670066036403184570c26135c5cc406391b6237c8e68841091204fc0a1810900b22dd202ec0b900ba101a006c06f0a5a0b040428607001a02e40bc8051076606142ef8e0305ca200c06b83292906365c3b4894d274a0d749df40518582021403785670c0e065c24e88150ffa23748eb80510ab2133c2de40518ace127446e91d7108a179c2ac80630b7a1bdc1c0400d85820214303800d030a177c701908510061d3ca41894f0dba014402ec35d03960eb2028c74f080d00c60e580c71bca067a006c06f058202143038197102a1ff4006875d28a60b6c46e91d701ce2e041008b34801b0b04042806f0c0e065c40a87fd006201f40e8945305b623748eb884511b647341ad83a90ace179c1ee8151001a1ad402887b51c0a1cdc3a4824300ba0ca43b8805303c60a3c3788117016244141b1836d0ab1045e8eb94531796018ca578be480a31ff41ad83a9102a1e8c028846100ba0ca421187711f39014635a835b075211240bb8c0b000206ec194801d057a02d2018d45304fa0b6a006c19706b60ea440a852d07ba01440c1859b0b4e00347028031022e4f2c7548385216500c62d287a10d56377c0188ea8822f454c244400d8f463aa41058385048a00346ed889880df181c160808500da059c0cb87fd06b60ea4300840303ea00140e3877f0f2e1e5408b817924ce01bc2728553047216742d693bd0941045e0fa81c70f2a1e5c3c682c1010a01b40b38607032e1ff4a29835b0752100c1ee8f67022e12c406d81711d4a05da0b8c2c1010a0f747b384250efe1d7477e8607037a087424d803106321b2437884e503b219dc0b889430ada240c69d417182e22e820e3c607058202140368167032e1ff41ad8403038e05e40eb855724ae49ec06d806e83af0b0404280050c0e065c1ad83a90f461eb40378359047101be160808503b2181c2728179000a065c1ad83a900ce0c8c0eb806f05ae08520e3c0050c0e0b04042806d02ce065c3fe835b07523bf4300840307ba05447b38117038e12c413687b50d5a1acc018805305160a4423f87dd26ba1394178855126ee1674250426d8ffa0d6c1d48efd0ea61e8413680db03c6068c01880b50d920b649ae81770aa24ef471b44b19d5212c4105838504da44249c041c780da0b0404283dd1ece045c3038167032e0d6c1d4855d0f461eb410581c706b3018401c8ea0838f01b4160808507ba181c0b381970ffa100c0bb81bb038e074403e81d90981082e75484b1070a43c20fac607058202140368167032e0d6c1d483dd02a215fc0fa86b5041602e41ac805d041e0ca431f87710f1a3dbc24d420b83ea1ad4036857f0c0e0b040428167032e0d6c1ee8f67022e082c3c6854f08da01740e380f7048a3984178420b80da0b0404283dd1ece045c0fa86b50afe10a40b38607032e1ff4a29835b07523bf42018e050f6a1cdc121805d038e03dc12281d127560a2c03e86f1043a1504105856d0a1a135429f850b1086212c8e6892701fa14ac1e48b808a1b15b4a29850c8417082c26a85eb04fa183a2a0c6f1058202140b394530806130c260856d0a1b16644818b7a8a1752b41588cd68983184c13ec27d11b9090e1ee815102ee11240009263016907d60368607058202140b381970ffa0d6c1d4840303ea1dfc3c6879513c2227478492f7064507d62bf8efd02ce18041ee81511c0a090c0bc85550aae25942d7841d279a02d40d28053242e1854261927d03ea3c2419142438afe381477e83dd1d520e1412380310c86251412144b186ca3aa224cd0cf0a72461a17ece0305f904862ef9293024205b4069849888330d3c95542ffa47e0bfc147427da3ae2114a3f84190ab101be1ee81510722190c13e806e84e70acc139449d88ae168c29f86128923133c5d743fb837643a41fd4489963a18c45974479a2fa14e4863444983c61abc11b405180a20ea40c2872101a243da1acc359075226f411c4419856252b45a243cb8902071a191cb2d164e19e456f423981720f740a88239064608da105d1a500f6467484f867b005e196c1054381a8fe27ac481836315ce0db66d08b7a864709f40dd832285ff0a2c906920b0d2e00c2136c31920ed0746122931c82cf0f744418e03041e42140e341538c7a18e43c540ff81fe3f4a042c26d03a202a405d8153079602142138855126616fc3fe87f702cd054e0e880bb015209b40a987f705661ff41ad8567075214b417f84c1055608f41b6875d05b60e04a5a850b11b90bfe3fb82b3001e1ff41ad8567075214b417f82db0702236c46e86b9239a) (q (ReplayFast.packedGroup 6 0x2e4c5df83bf063507ae0428b1480ab0214a50805515fe2c544b4892d23ae07ac2018afd04020a9c58987fd160907ae02a808529422bfc58a8969126622c42b381b10c2501560068054815302a467d893d19f1015602a824508062cc40f585bf054e08a2122c0a903d616fc246822984f22d320f5c085051101560f580c316ce07ac0618229048a01542df8bb480ab100c02a808509c60afc09042458bda25a4499893510aa207c2bb87fd05a908a60f586f907d907ae04281eb08060a6a0f5c0850ace09dc5db4085801a0212068d1c7171102160f587ef010a043411487f70c0e0104007819501a20962114c0850176238210ac60302a21f0c3bd879d1f6215e423f87732781021604281ea818b16ec22b84eb0abe1452042c215018a2384042800f068a094c114806d09da15e41224229810a031410a88e104a6003c2df83950fee181c16d88dd23ae1f44365822903bd094e1538240842b03143f78085054e2d120c8c4e307d503162018085018a05e62df85e7072a003c1a2856705b6370c04c831f11ba03641b5887723ae0b2c3e881a9270d0316062840311c21fbc3018085001e0d142b38dc309c60fac46f88e71082207c0c882e1077e2d6a062c25311c2021420181790bce159c062821516f62d5429482a9164d094e47087ef0082518c20185e7010a0e541608951001e0d1400a83bf04b22d6a120c93d167d02163f7825300821fdc042422981e608a40b1938b1aba16b4272945081a3180c6e182410f7e03a4107884d11560342129c2530fee1fbc03685e7001e2e440428b890742133c45186cb195d094e3fb81df0fee1fbc036800f04a602642f3860717222e242df83a1099e471c45188dd0d96475c3e787370451094e03687ef0fee094a12cc3e10f860edc6e1823f1376075a129cb9102f22e2a10bc87d042d091e1538b3e848b05442ff87c31f62531c92280d90e6e1442086cb33021a2dba121c23f0756488c1bc89a484730dbc5ad4229a75a4e042c294c683570e740d5834705a107ee0fd822181be038c603421b8b2a12e210ac345077e0c7a0e4c3b70391082e2f8837082e30d5c0b841f98aba11da0fac63d0695040e06a810283af1b1c07c414d8bea1a1a017c02f0299045e2f68bb5022e2f2a0e8c4c310420be20e5d46700f504ce589882f026504860908b46838f17b448d892523a647344588a0b259e18442598bae834b069412c9032834b086c88a419fa2f2429428791b8830745148aa850f211905e629b845682ef2edc19e8bca82e30f7c3be8e46828b0dd40b641338c6e2c2208bc843108a045ca4c4121906a2cf208bd1d3239a235207bc3db066503ce3c682531b21021659b8085172103c686891a50a62463a076c6f703dd03ae318884911dd039e776891a816f0aec9b3832f065a02dc0f383750caa014c3a58e5681af133c59e4085867a2e2202bc15500ad018ea0f829480b7016c5d2400d801a181c0ca806305822054042409b8ace2302031c063001d01be23f894480c70034811806f013601b42b38063001a035c2df80bf11260b6ca60836311b6237445f91d704021f3c39b80e705562cd2073c10701ce1fdc3548cd909be08f2073ccc101da32fa06bc06f013601b42b3806301ae039c1558c2701d6184c46d91d3082e2e02075c4d7173d039e4a881070ace0b0404283d30766053c00680bf05b6530446d88bf01ce0acc3fb87711b12069c18682c70d51039e3fb8d44813701bc03180d7058202143fb8f7b0232039c2df80eb013616c2075c1052982187c2b6849081cf25440738d45106a350a073c9732981018e303800d032a01bc70180d7001a0b0404280e70b7e03ac03682db11b623748e691d70402018c1f886310fee30b2031c3d306b60ecc0a782b30ee2018a075c00d0fee3dec57e94a104022494458867481cf00345894063834e018c245836481af1ff4303800d0329031e9e084a08163185438240a59702026e19e8b7880df00349b140638566191c00082ec801b003400740458d9e1252006c2c1010a011440a800d0c0e31a202ec585204d0146a39825f08fa10543f54045801e0034160808500ba380c02285a9041d011630382c1010a0034028805d184e13940318f7b01e206141d985d70eaa011477a827327161c0417985ad20a2127a031ce031ef606143aa848b1f16083c139880280bb181c0cb800d0eaa0b0404283a906b602c402e800d07520b04042835b0162181c031806f00da1fdc028809b014a0e142d383e92416485c9d6807d0bce159c13e947f0c1d02c615a851c814b018c04d80d11099026e031875507ba054438b82ee80df1d541ee81510c0215e42d580eb000a083c1e58fb080c71d5446880f31f6a1614272935480bb0ea41ee815105661aa417690f106cd014600687ef21b61d54160808508aa3634078805105c6522c92d805d06ba0bd4114824707d101760d2831680a303c486d83b50eaa0f7412b8e03106e017415b894c8063176443f400d801a003a009d01d1fa614e47ff400d85820214303800d00261fdc1c5819702f2380c4554013802606143f1874f1005004e1a88891056605440b283dd032e0ea43fe8771034e1aa417690f1014a03dc000905109fe0b1420c801305fe1e5c3ca92b7013611b49c040199aa61bdc6ac400d85820214303800d0f861fdc0cb81670062) (ReplayFast.packedGroup 6 0x9a010c6d10d9e334200cc8a1177500563688b46801b1e0c7234007801a001a007c50100fd001e00a8019001e1f24003802102190056003801515c90086201856700a9003e003802116dd001e01e8007004200c400780410bd615742b384030b8213dc422884b11ba249c308899f03a21b4412040418b82157404285670ada15c427b840300da2ef45cf8847168a13b481788790e6e045c1cf813327c62e0201ec0070042022c00a856708062b8419e8aee8063001c010800f011e024400a80850c76159c2b8806d105e2e82003c0310bd600f401885eb0042022c2df860f11ba475c00384030129001e01080070062022c2df85eb0c1e236c8e680150c622b9a018c041004200541398090800f01942e080310082008403285c10122047c036800709da15e42eb93e305ee4bc40f5405580aa100c1d5862d0b4500c62f58030812302145e54065803202441d08021011e039403285bf0bd6183c46e91d7012b00542ac40658d96005402a860700ca003a048c0210115023e00a808515f1019628080648117005457b406580fe063a020c0150042514c02085eb0c1e237442284f7002a0084020806515e101fe0a883d7047e0eac9118391012e024415c801c80cb00542da8af6808300840428064807b1704018c8390c1d00863fe8019a89a005600a800d003200845994019854e0062010c015001a008400c80850116015432f8b6f16ce16fc1a14021802a00340428b708033006400a800d052d006600c85bf002a00340428b7101522c0200cc60727f600540068b610ffa2dba00ac021002a00642bb8889239a43fc0208300802b008400a852d02ed005601080310029008600c834500da179c2b38021078615dc18f888f1162064400c806d0042179c2bb8889239a47043ae888f11620fac322801507c60214045805504da00f4042808b0aee22248e690ff01ae2de4152808f25ed00f646680188043008400c8085179605e40e74021803200541f18085011609b40e74015802a17ac00c8577111e22c403f8889239a43fc5d74015810a00545df893d1795005600a8019004207ac02a8041072a0214045803d012a026c44788b10c2615b4123409b9cfa029200ac019072a0d14042806d0136179c12285bb127a038c03f80c5002a237446f873706d621dc42083bd059604fc0a1810104122cbc5e58085011601543ab80a50dae1b740b588ea814b02145c14095810a1352010c6670033006401085eb016e159c2018185017e16fc04a80a503625362052c019010a022c05b856700da061420180bf0b7e00842ae856d01a2025427687c90bd6003402a94d904020cf426181d91236248483c902f23a6202c43c80d901de1cdc14984170b4e06ac05281b9164903462df8241161a071c10040bf8032021404580b70ace01b40c284030ae2008402a80bf0ffa2e7c5a28b13176a41e481786f72366036439b8e3b125a041443b8b8103564ac459640bf803202dc2b687fd177902de00c8021010a022c02a80b70742039436584af030a17ac2df860f11ba475c1008094816f00640c2801900421ff458984e3091e2ed204ac08502422bf200cc607010a00643e48802811f0f5c2ef81e101a24ebc04a80ef028900f67a5811b07ae177c3038783016e1ec49f193510c7e4e3c279808f1c6e128436e86d71256139200cc01904a600f40108b7317160f242dd856d09a2441201ec01900aa408c042808b1722197c59b806d0c6602fa00cc0210c8a2dcc042808b00aa006401e8b910cbe2cdc1dd85e504ae4b1c36b816b01a202fe1528b1e807b0084582896d02fd006600680850116015400c8b8b018a1cdc5c8865f007a1d5c59b86dd0dae0a940b58b1f03c203441ab83f502b6194a00cc021010a02fc6238107003238ea05fc0210b7602fc58240218042097c07e85bf0f9202145c18177010a159ca6084fc8043097c07e87c902ee16fc00680850116015429682db004223742568b4683730d4c0f0822f0462119437440fd810a06e45c9402187ae0edc0a7823f05a6370c04c92230486099c25e81e7000200fc0e181cd004226ec9f3835311f64d9a068c3570ede229c9b340bb82222dca054c83516cd015612c85c1045217ac02a80bb09ee211446e860f0ae2047c05480850116034407e8b5b00da20bc5a7425984b2034457140a98ffa02a212cc055030a02a625a81df045202140458607015209b440140a9810a022c068805501762d5422b80c511ce1cdc40f851f0aee02a2114c08501a22d7207ec0d100aa02ec5ad893d16a9034613e80d104520f3402a80bb010a09e412c840301fa24b442291d709ee1ff42ac427d80aa0614068c08504520f342f580550176096407e8933126a22c440f85771712133c03f80d10c2609dc2df856704a7094c5c84279a8fe0f5213bc2a1171509b604286070a11096637f81ee8453015405d822904da0964139c5bf010a022c28c8af9023e13dc0368845105e23742a48ba084b3015412c80ba84db01540c282290b7e1f2402a80bb04be0a1444788b105b605de042817708062d1a12fc0851725096649e8245810a2efa062c0e3018908a6114808500aa02ec57c947f09ee211446e91c7176d08a6114818500a908a6114808517962e4c1228253806201b2122c05501760a1444788b1010a13541f54229810a015405d8519010a))) (q (ReplayFast.packedGroup 6 0xe540a7812701e602941208d9102da03a40b1820f109a040404788ab022e13bc8fc80330aba1482047c00f076e023a0b6c00f076e370c0b680e5008b01f4022424181e6053c1db81270c061f0c2ed87750efa13bc83a85b71b8605b42928897113d08d61f381c5911247340e241db811206520e3c0b9011208220c9c56908261334461408981ce0f440078185018a02fc1aa81930bb61ff404d87f7012e02dc086925f12364bfc07280a50dee474471d80a70202041c842806d0f060cb432880888327039c1aa800f030a03143fb87fd012e17e400c891b239a497c0e3415f876608d2044c08903b502562eb85cd074e21148eb82f702be267c2d68192802f025400b8b848453046c42f888728110256400809480970a9c444888b23a6012a0b0c3990451012e2fb83c10096334a00bc01702c22e820b7c34f02dd08ce1e182e1111247341a285f9091a1d0c120838c802f0aa459083c3048a2bac00b8889239a440c11982a7199508ce57582430786005c44491cd2206222c8eb88451ace0ac4780899f0a5601f406c86cb0e6e289c2658d24802f025400b91e3066a2e5c87f8233125a0f0c9708e1f16c5091604a8245030e2c1a122c2a1169e2e5c87f91e312664d3442a8e8316e9090e3fd8094831f0cfc1e1839b096e0ce4089837b0322063c836424182021d743c8806c84671fec5cf422982120cfc1ec42218b06149a032c065163d086e1a383411a2d07f636084a6832f039c0ca417781a604720b8cb7317162e44574871116c105863fa809481cf058400740b781860292007c19701ce02dc00780bf0fee025c0fe8171102a04341ad89691c3e24b2007c00f022e02dc0b8921f108647340bb418f8e521aec3b1883a801f065c073818f016e1fdc1aa809703fa1ff404d821b125a25a408684d9017e037c31786cb001e04fa10dc8451c3e487c05f40e781ce026c3fe821a81cf02e405b80e7021a08243fb809703fa437c4b441c5a1fe0292073c18f0172039c05b81c5012e0294467891b239a43fc90080fd0eba0a949ec80a881cf02dc05c8117043602943fb809701ce05c210dc209017105d61de83c902ea03f2104c2a701f908062e588bb108a3684070856309d60da4195882c808b172402285431b1506762e6819c83fb17d4052419b8596066c09d41f98f7e075a0fbc25d24cd02d603880b483d707ec1108bf283b34ef481441d183a2432c8a5812d1ffd07460e890bf025e3fa20e8c13102723f3a0e6c3b7276d071e4b4810c8387043415080fc837f03f4086829d015106ae36e8590828b0e9c0d5814480130a8400441458bf21eec2e586cf074e0e3c0a241bb8dc24cf20dcc07b03ee50347f1404da91a01320dbc813229906c6297853121a906660cc843d0c9226a20d5c5f9285d0676367882b10d1066621e8199088610ac80041999ff210dc8b041918786390a0c0c4ed09ea03ea0bfc7650115039e07388ce828b051c36781448123024405c87fb168902460488ae102fe1f243ef83e3030e200a0bfcafd00da04441f181df02fe093c59a409187c602440c08afd03be093c0bf4181873620fc0c08c29020e527471d884f0e2a532a0c0c39b030102461cd809100da2cd40c0c631033224d2048c3c30122440c0368e990be247043ae8cab037e05fe1548b1681230d44159892d108a475c12a8f010a560ddc15080d90e6e0aa41788b31162e06ec34180910499038e2b180e282f3040c2db40e3868a038c41140218042335a050c6cb01720284368809b075e17720bbc0a5239605d63fb809682e718e481040ff82e603fc09c81371f8105ce7e690c3026a41ba058d25b0161028605087ff01ca1b4c05c41718ffa026a0b0c185018a045c08287f7012e1c4c052413f81361b3c0724033911622348eb8841027e03646e1803301ca362c04d415b87f6092400e4145874e21a43178e27123600a48e9819d02e60b3c0ba414392320602099d0e303fa3f72090c3751da5047e2f981070fd9001e0038988822f001c5bf410d800e2d6207ec007171d03960038ba881af001c2b940d1800e2eea062c007162102fe0038b6c8173001c5a140b7800e2bd2054c007165502960038bb28137001c5e34097800e2f2204ac007173902361e785f9035a24b4427874302e61d74046409181720b0a006d34901220034047837507fa07841ab86b506421dbc04b400d81224d2404783b707560dd411f91f507fa07841eb935d09c2026c05286a300fe09ac0b883570ede1a0c9d7800d0f361e3c11586ef0a4e025405480b70d99025611f91f504f602fc0628569012903166c08d871aaa36143678726817f15bc04a40a58136029205bc287182e301460a8bf50e0e3042054cc091ac6351c69184cb1ac1029603081e106ae08da04dc3fd269202440478375036e09ac0f0891924b64f9447d80f6812f078499a83d7001a4a9a04ac275269a0582048c0910a524c7c1fe409187fa024413081e1284623ca048d34907fa078411f8073260a4c9459c83ff036e47a43348232811f08fc9d391fc811717bc3f3892f1262206440d821b0a75021638e855480ff19a48f440718f8a1f1c0294065a8760d045b9405586e6242a025c04b02e5010623181f900820a8c22191768083113ca3e403d800e2e3c5a1829916b100c61db807103da099a00cc00716da00645e340278ef2) (q (ReplayFast.packedGroup 6 0x41c1e783a32922128c131884f10a21d7c42288bb1082206422f8513027a14f41008663005a04ec0cd88110e7d047e1e7811e84631eb400d4065a87601920e3c187000d042608481c684370aa40d14017a286453c00b8fea842b45ec8ca813b20350846108916b1fea059c8ae42118422005c09d918684233ff4097900a826b04d41088ff524f604bc7fe4211827e03f493d8ff2841f17ec2a88795006508262c3846883f717ec9e6821105f507d61cc839715c107ce60e80df1a6603845fd4045808a2b8209ac135002e05d484941ef898a0baa0f2c23f07ae3b0c273411786ae0ff408b81e10ede4b5c19086ad12b5076e2eb84dc83ab17ec2be94b283a718a402040f181e21264299852f2191058e0b180968393218c04b41c78436321419d8c7c838b245c00d41c38386056c0979182838746dc098917c8343402480e812f1ff5035e06b88c9034106fe2fd8fb082ff05ac028817e836f0b240db914b0a72455a0dbc531036d004e0b68012837b062c00341b180be01020d7c41f003501561bf926500a906a68c080fd2369069e23c915e83472c7c14f8b4c834310a4204419b88524baa06bc42901ad0666214841a802f111c00b41978d4e005a0cac445002d064e2668016830b110c00b417d8882005a0bac44d002d05b62b4801682d7158400b41678876005a0adc439002d055621b8016829710d400b413f8866005a09dc431002d04c62178016825f10b400b412d8856005a094c451002d039e225801681cb039c072408f82ae07ea02bc057011d045e32581f4822b1fec003410d80e21cba084c349068a0cfc63d40ff84722c4a07ec43f002d03de25f8593097503ce3fa800681db15bc00b40e98eee2502073c1b121a614e48db40e5a19a46442999198803b00742c3862908e1009e3148032803b032c2c380372796009c0d780f506ba1d5494f8325003a0ee4949401da7960d7494f80cb006e00740aa832706ba032c99c81bd05ce056c0b540d1819604743c19332804f4f2c065802706ae0342013c0cb004e03460c3811c804f009c3c181872665009e0c385870f6a17540658037003a055499985fb01ca03ec0c08027081a1d4420e807101a2014a072d3330bf6161c3da85d52796032c01b801d07660ba4072845d046205540f281a10492068a072c75302aa10742a581a300e2034624185b6818b2c9437b8b2e817f27143c2872b271e120436c40b98ba2001a054c5cf000d025e0548096816f1a7c3cf40a980ae03fa052c7131609028607681ef0df62d7204dc1070e25025e07f808f8cd604ac0978fc281131a7c349801a80830104238801680d307cc3d4405989a6005a02bc129026204b47e540518826005a022c0df01c232ca013c747004d00f602c8016806711bc33b8016804b1ca4017401b88d6066400b401980a2005a007c401002d001e00d80fd004a001c0078019055603441d98195112201b401987370e9e026c2e2839b0f9e00f40df8921117a0452019c01b01fa009408680070032012414c80b8804b001c00c83510566003c1d9814f07ae1dc40d390f1000e00641a8800f07660acc176800100ae101a00dc00f030a0314012806d0fee025c00380190f06046400d810d02020b7a012c00f030a031408385f30a5a001c00c834d07660aac06887f7012e0f3c86e84a3109e21543ae91d7126608f48c28737000e003c3fe809b00320aac06885c512d252bc0868815017100660078117008a01b401988c710ae006407e818518ea031200cc04500da00cc463881f0032009404d404581121fdc07e8197054e02e403480a501121e7400c809b0fee03f4003800f02ce0394022808e8067045c00381750112006404d800f01ce03f4019839b067e034447680c507ce2224445923523ae02849f7858f0b161634613801703260292019c5630032026c08b80fd054e02e401980e508a6362a019c117001e03f419f801901360e6c0848175013200cc1f340a18136001c00786d1027e317c05c4089812e022400c809b001e001c08b8185018a02a406885c51d06213c8eb80b701720e94a5787d10e6e028205bc00f030a03140038815016e0432054cf7b022201b2044c09701fa071400c809b01fa009634781168033045c3f787fd001e17840039483012e082405c83c9032a001c3a7851f01ca1b7c3e080a5070e029c0e183c50c9d001e04480fd017e0d141ca8007012e0f0c1f38007012e02240e280fc800f001c012888b23ae1fbc00c4025811203f4012806985420432012c08903b6003c0e380fd017e0d141ca91f90552045c0e480a8800f02240ca808901fa001c04b83c3017e0d141ca8234800f003c0e3808901fa02fc3f7809b01d20434142888b23ae001c6e18024800f022407e80bf038e03a40868285111a210444591d710ee22243f7809b000e009697f80e4800f04341f087ef0136085403680250f861dd43be8006804b003c10a806d076e0f840b180d9021a1fbc04d87c30f7e176c04480fd017e0d141ca814f1b2237ac8168007004a0ab41c282cb0352099a012cd9107c21f0c70c839100d205f407b400781b221ec04480fd077e1ee400783b7049602fc1a28395029e001c08b9075055e0f94084839103a60b2c39d8307027608ec0cd81d5004a243c0a5885881d3003c0e383b70c061fbc04d87bf0bb6022407e80bf068a) (ReplayFast.packedGroup 6 0x3bc07d80e900ae18a40058237256a0a3c3d083b90de238ec09a927b042a2efc5b8873d1795002e003801100fe033407486291b8603ec068800b037a0424063811d00b2005a08ec007076e18a404b94bf0bf61ac435580710412152c0b4828e81f7001c06880cd002201fc00583b7047e061c0e480fb023a033c27681d6823b001c2fd85d5029e49bc2db40fb800e002c0c3807f0022033406881c9249e17ec08a823f0baa053c2d785b30f8e000400282fb0aaa1edc98f941f254a06ec10080fa81df001c0798187162a001c0748dc3076e52fc06880cd002201fc08a800b037a061c0778237256a08bc3d0826507722c34076819f03062c4c08e833f0e0e30d208ec6cf188903be6e1810916262c14079840507360f9c444888b239a475c8818d8b189903a600380e9037a061c9d980d10bf60334008807f022a0edc11f85d5029e18a40778005023a23c411b86b3030226dc8fe411d827a09bc0a1804081df08fc95a813d04cd03a600381bd030e4ecc06885fb002201fc00585d50c5203a425085ad041e493c443855481d3001c06885fb019a004403f800b076e08fc0c392b5037604f413786db0936247420e895b249e03a2068c007001606f40c380f300da0344077811107460f3c8e9888912f22dca077c0d101d72dc42468b9281a32c0c58a8b0501d62c02066c007002201fc31480bd8f5e010203ac61d0b6d00fe003823f0b0e15f42c183b70baa026466484a104ce075c36d85ad24d600fc066801b00ea067203fc011000e0edc2ea8faf01a20edc47880bd00fe3c841159119000e0396254806080ff001c05e8115076e08fc0c3807f12a6026498f828b07be4ed203fc007017a0344036800b00fe08ac077926b11f60394314872301e103be003822b017a034488c84a8817b001c47880d1076e08fc0c3828f051a4c7c1c194bf04ce089c115861d000e02f4281806124de17540a785b70a3612a41fc87b481a3001c005807f076e08fc0c385d5029e17ec068803703021554946809d04ce47f400088fb0b6e49bc14740d1800e0edca5f8187263e002c03f823f05160df404e407f800e0edc11f8187024605dc08e85fb01964a94a5f828f05160e0c0b440798c4a001a009c55703a201b40b680130276069a005c0070ff6002a008c627000d002e1db800b1b86003411f83d700224a5403f828c80b3016402340118016001c1db94bf1b8617540e6801100c718a40034011800e00340d8858707ae0edc11f814f03da0ae400283908017001c0a7823f07ae0edc16981870baa00440778093007e00dc1379413001601e403187af018e18942c3926b0035018e00383d70afa1e0c2ab80c70d22018a063c1d3000d01e60038331062215f41c885af03aa074c33487d28017001c01b83d700160cc4068857d0f6a18a403189190d22031a031c23f12b6018a005c00b07ae08fc19793890f02069403c81af800e18943cd8587035d01e600c806380fe018a008c00704064cc4103800d07fa026400880790c524b4a103c2032662081c00387a1030e0ee49994207800e160c10342038406053c11f83d7076e0b4c19787970f021e54109800d040e001a100c007076e17540a7820104dd084e003809912b622b2103c6290361080e0038357037a0edc0c393b303390066934841f0031080630e940283df001c2ea814f092e102a0d2c23f12b602f434a829483330664003419d847e435c8fe41998c4e009e013800683171eb43d7809683131ebc2428213040d01361a887950f4201320a6c6cb03dd051e1cd83c307ce41b4445858b1c1904f6404804082270254445407380f201cc91c40b3834a09ec16e40af80f6039c07e90f4811b46ac8b98195234502060ba813f01fa3fca027c3a71862248c47f88af123648d48e686cf0f72172c0a384752366132437b85f5033a48040a68e4b0406443c4398725097202040988535009e02bc9e28198808f001c0238b87011a1fe45d6408d822a2eac0598b77008e2e1c0038113161217e40de8aed022201b404683c7174902ce0c58b65008e2e1c0de8aed022602cc58440478402044c58481890bf204f45768971008e063c5bb4047831204f457681131612062c5b283510432387c02383f716a1086609e8aed02262c240c4818b16ca0d4459d944b24be16e209ec0070432062c5b2811517560e6c0898b09060a2ddc1598351046a474c1288a0b07ae04f211ac18b16ca04545d5811316120e6c1828b7705562e942e2835105660f8c444891b114a1f3c1a487371646093c465946483170804003818b04331fd45d6418b8742044c584800703162e1c10682331749062e0898b09000e0864036818b15da023497e8ba48433044c58485f9079e001c083830903162bb2089c113031303cc5d64113800e1fec0038189170e08d45bb818715da2eac2658b6502260d24591816f054e2cea089cbab0b9a132c1e1839912e2001c089856506720dec32e80d9174a1cdc8ec806d0be2124c0c886bb0d02086211ac007030e2bb40c48b8712e20ef4079833f175a04545d5868f031e0ce444585f1174a06b40364201822a2eaa0cdc19b096e0d245b88b2f02de073a0cdc339000e2efc1cd83e71112222c8e981ad00da073ca4e84b7162a15345b840ad96f202b45a5413d974602b45a84117822e0032016c5630b8e038427585f1028e)))) (q (q (ReplayFast.packedGroup 6 0xae07c81c72665009e0138b24804342bc91381b280371574046801b0042070c8cc402182b606548b4401b811a039c086808d0aba03b408493bd00c200e408e801b03b200ac03d8063015e045412d802080f7018c211401b821a036c08a855d011a4f4c093813700f60184084808f00360734091408f8d9603c40c68807011d01ee046807b032a4562047c335025603b41ae835703e607ac0478bf7183e300c1e1821705c1023e04780df0e0634d2093d0a9032a425a06dc0f106be495c078808d01b5048e0b99266823b41240ca903e821b05b403640f1811a019c073c06301ce46b4094901281cf039c0ba901e811b1ebc93d808d02ce04e48a6408d811a15740d0408d80ce08b49e7807b025e453409b93d3213901ee8a3813727a6425a039c1f520d901561cc906c8067424c0ca90a0805f1c6c8bf402585422c62011c37300a9006600880250046018c02c803f0031008e008802500c60204012804d0cd21e54018803300c600443658005022a1e84372864b0d82008c2db805900da03c49e980d30615009601287d51232499a012d27b00c600440208059110e49ec031801100ce01840f8808d003e00e401b807b004a469484f916b0e52143c017402581da23d40ca9175004a424a026c063002201ca00cc047010201cc0338109045a08941158019001e2e2c1a2833f16d201345bd400f801e03b48b541098152148a07dc16d00a2461a039c0fb00e5040e9de80818422020410881031fee04b47ff4103842205540c2915e81fb0a8457f40fb81fa039c07d40fd820604fc07e9160820745b4097918881f701cc0ad819522b903be4be8bca811b02340d480e702fa45ea00cc0ef01f604fc00c40fba28604bc8a440efa296453c096914480e701cc8b5915f029645da039c073230e04c48ce4073825a05f48c8400780e6001a074c853000d0396a62800681a3088400340cf837e001a05bc0b7000d03361198006803b007400340cb9166001a05dd233000d02d60dd8006813b06b400340978f22001a049c3b9000d02268ec8006810f43e4003407fa67a001a03cd239000d01de2fd800680eb15d400340718b02001a02fc57b000d015e26d8006807f200400340338c42001a018c61d000d006e2ea8006803303f48a04017800e174434680b0802702ec5c9400b80be1b9a000c0070baa053c0c3823f076e06f40058013002e3ebc00094bf03da00641eb82d303ce0ae405a8391003618a491f80050d6200ca00dc0070b0e001200cc007113a0d84091807102c5000600385d500260edc7d78017001606f400c83610002161c3d980568003001c1db823f029e0c3c0f38187276600040a7823f07ae0edc169826f12b610840634019800e061c00b93330baa004c1db8faf001606f411f801b02120f5c00c803f0061017e334866f0f6900fe1c4832d0f2a033200cc007001606f4009801b0212079c1eb8187002e4ccc2ea83b71f5e160c00c8389035e0cb200cc3d7076e08fc0a781e51376024c00c401b800e175400983b71f5e005c005801b0b0e245c02f803f113a01c6312808880bf3c3c6db813b1e1500fe1eb83b7047e00c64dd80308037001c0c380172666004c1db806d001608fc0a7923f036e1a7444e831d1e1e3c5c2988e88802f001c009800b076e175400b94bf039a017c003803f03da1dac27a889d03f61a4c312801a807f1dac9e64017802e00c60f68018804f0d245c4401980260edc11f81f90339005e009800b09ea032c00b889d0f06001c2fd857d0aa9005e00385fb0d3a1a7c2ad4013800e002c0f181e1076e17540a78013004e005c018878b02a6192c00c810d12a602dc30d8617043e08740194019800e002c0f181e1004e004c00b80310f16192c0a987fb037a0edc04c803f003208744134031800e0edc2ea814f0f8617f40bc81268033001c0c381e10246078c0188223003100fe003800b004e004c0f188f10b0e01840d74017800e061c00581e1004e048c00981e3037a005c0f687f52766021a018d3b3012d005e00385b30b5a002c3fd83b7047e254c8fe84bd043e087436086e5002e07bc0204027800e004c00581e30ff623c41db823f0afa03cc3bb8031004e01c401f91fd097a256c4da403f800e002c0798031013218a401f402783c60edc00089530a02271c2108389013a153c0134071800e17ec1db85d5029e16dc253818103da52fa018c0070bf6078c47883b7047e061c2ea814f043a254c790803109ea496c03b93d720b1004e003800b03c61fec0f088f1076e061c2ea814f002617ec2be807900ea4c1c112821d0f6a3c84018866f09ea01c44db4079800e17ec2ea814f1b86271c9278181271e16da03ac01300c600fe003857d2442001c2be85fb0baa002c3fd88f1076e0014020872d0d663c8401881fd0dc9004e003800b11e2004c2c3891700c201e41184017800e370c312803e802701fc005801700c6004a00bc00700fe005c00581e30ff60edc2ea814f044a08743da89531e4219bc04c86e500e21b0403a4013800e061c0f081230082488448a801280ff002c4789307044601fc066d23f004d01fe03f8006802f001c0c3800b03c2048c47883b7047e053c2d685af02060e4414184c7019e005c9838223018e01fe2c380578c4a071200bc0070022025c112923f01c9002e003801100fe045406680d101e6) (q (ReplayFast.packedGroup 6 0x36457d8b0105660d3c90e81b511961c2c88b87370042145a014c01500474fcc00b401b802a01b45df8b150022005c1f1818d01d60a9c2b18b4700360264154921d165d006600c8bbf176e0044036816b00a2064c935806a80370304050870b038241aa00cc06d0022006c02886f700321c2c935816d2325006600d806d0be21bdc0c98051002e43fc498881b097211ec2cb85950b1e11cc4978819007224b43dd83e3002a00bc00880b9090e008c1cc861900522c340b58053011614f4581875d02020f5c9358019065a3d4c15c806080530e6487f892d108a02ac153871328f2057408580290281008e018806d0be2006c37b819300a2005c87f8931103612e42ca8473126621541f18005002a00bc00880b902da082ca4e808b16062b743ae83d724d6053c8c985b700324834011401b802e0f8c002801500da2c2c5d78081003618c45bc802d15de053c246808d1d862d9a00dcb0b003601b2040c06d0142006c967406b80c6461a01cc05121fe1bdc498881b01ed00560a8806d002e071c08a806b007200545778af915e22bdc15386f701920834570808315cd00560a88399002a17c48e08191125a211419f8f27010201da00acbbf179618ec070808502ca0054317406b866e028403c808f00d60212047c5f10fca0a844968b5b294a2d5203cc2a115c500e60a8807915e22bdc01c82a7041a2b84041c16515c901e63ae8079010a1d945bc808300ed02165df8161170501e60a882a9054e020403c863b02ca2d1a040c2a9048e045c593407987860ce4793833510864a848e690ff164900ae0e38af08037036c49940178022006c00b803f00da2e24013d26b0326018c07d401b807e04545c8801700da03cc5c98027169a1be474c801b125a2c1442281c715d2013403c4027810200fc08a8b91004e05440e38ae9009a2e2c38780e102ca18bc3688b36804f00fc0798b93160a134400dc01700da00fc07983ed1725005e040803f01e62e4c00b805f004e2c145c486f70186006c0428b4d0006027c58f4027810200fc0e381151122241c387401780c6005a00dc1010236009a00bc011010200fc0798b9317121bdc0c980190f06006c8d080170e16065c4f28b1f160a023c475401b8f0603b400d8b8b120e00ac0524017a33a005c8d04085806213cc3c28084810300fc040807181e62e4a026c0710099023e0808712810300fc5b98b890bea1bdc00883c9022a1f945c8892d126621547418b050102071c574808780c60252040cb890bea0f2437b87e5126621547418b05125a21145c88b8b0d4a071c57440798d4a2e2a03bcae716f61a945c0407596061c4c5bc406f832622da035c0f315f2066c5e54069838e2c4a033c0310fe101860188389101d014e1e4817e809b015c410404581521f32021c075045101060089220807b01c4922403580224d42019c07501c900be01783cf07822e4a017cb0507862c52016c11f005900ae080875d0a66025c03640198f5e0064026402584ee2d5200fc103004a068a00cd26b003e0d741ab8063022a00ac01780e729e201849de80bb003201640ec81cb04e100be0088063017900ae03b8063022a007c1ab835d0f5e00442d680430056031c07394f100c24ef49e99347038e048c2118059016600cc0e58044805701dc2d6801100c6167c02187a5022a007c1ab835d06be03cc3d78335005e1b2c00c802b0082218c03093d303ee0734050863b02e2051c255402f80c61ebc07c81d900c100ae05c80110b11007e03180110f5e019c020400b88ea219a001c00b0022000c00f80570101009e71d8b04803f00fc008801f0006002c01e806303e2021c07980af0f5e00ac01383490dee2e4a015cfe9011e3faa011c0d309f1007e00580030331002e0f8801f27ba000c005801108cd002e005801f80ae019a005d3bf017611fc4a280668007037401a805301be002c34b869b083a1a7c008812500ae010403f81f107de0c4c00f84fb022a1e940b98121005e008c1b0921106664a0401580031b8613ec2b1806b00d100be09093cb27bd007e03c83ef0b5a007c08a87a500ba0aa46ab401f83e201e402b804107de01fc2d686cb090202e43e481730f4a017400f80232422040a00fc12102be4f7c06c862f0552301a005c0dd006a01e403f805301be06ac4ad87d900f211fc03f8057017207c400880f31b2a02c400f93cd062a1e0c005401f8a5a015c0088041090e043c189806f003e00dc01780d70a0e14140ff406f83e2015c0d8402f8e4600ba029c06f00f100d606e805701be014c01a80a300be48fc06a40a381ba015c0298041006b07c402b845b006a06c2029c0dd08b21a449e7810d01be015c05c81f10d621f4c029847f0c2a1b0c36586bf03ba047405b923f20a608142db82910a96028c0c5411da79e0622086c0dd00ae02e4086869112b618544a2410d83e24efc06e805701f1042605c805312b6129206fc1f101ba037c02b80110fb6010206fc05701721a44336805308fe185420780ba81bb004406e81f100ce031a06ec06303e2037406f410383e2086a07cc011008103560dc893b0e4604ca069c0d301aa0cb2040c469010103c60238b2d15be2bec0a28b2e81cf01d408440df8022108c93d810281b72154a4e40afa00a404409f9018811f04fc7f6408d86022e2203dc1c715c900e657c876515cd) (ReplayFast.packedGroup 5 0x1c0028115002a0544001801912ee2ed457782a7167a132c5b3801b16f205bc761801e80370fcc0c7888b0be202740364019802e00140a890ff054e00644968935014e207c00d82a9002e0a84008868f010e2b8456f8ae7022e2b8a00dc2a70bea1bdc5a28af700aa0aa459684ab07fa1682003c115002e0f0c00a80030022071c00e90ff003624d4003881f05420084170804516dd008600b90ff126a207c15381c7009a0aa45708adf15c61a3c08b8ae6803b2ed40268aee8037015c0018017022a004400a81c7078643fc153892d126a21148eb881f00361b2c00e8d5d012601740ed803b09e203d40bd8090803b1cdc3aa92ef12dd006e02b8003002e00540e380e900fe25643d0807d007a007406c806700f20e640ac401983260f0c01c806f00da11cc06740158046005400c80170006317c0e74019802e0a9c1508b4700022d7200ac003002e0054153801900020284016834503d22c0200cc62315fa03345994015802e317c1538f7b0121000e010801707c6000c00a818c8007005c00186230032006c59e82cd16650056001801707c6077c00180170032005408a8119286e0c0437b82a7107a0cfc59a40038052005c0108019002a0f8c0c687d70132000490e81651dfa000c57d80c51d3a2c72014c0290042005c00c80a101fa005c2fc905b054201548368ae30736032c07f402d805a17e4150906d072a2d22016cb0b16020e5441e40298042006400a8029006e028400b833f005a03f419a8e3b0202274401a4037800a005c1f1818d0fae02640008ec3243a50ea014c017067e0d141a4802107c606343eb8dc3013200dc0148001243a0594032403780ae380c01b8041163500a6018801900420054050802d018202d40088057017200a405f8303021100b658180ad20b500a6080895500e900860e3801700320f0c01080290dee17d4836805500e60e4c1ca839b15ca0aa457b8adf05421b8c0da8f2115c500a65d7833915dd008600a8017068a0cfc0108b7911222d9a010c1150032005c87f892d108a0cfc1a28349038e005403b811b054222443c18b1b11d62d2200cc115002e006400a81c7177e2be4793863b108a224444583f31705006600c8b4700370a9c00b4019822a00545df801915f22c5400b8bcb0c762edc1d8899505420aa40258b5d165e229411f81b5066a05341344019822a2f2c04c8017041a2dc477e8003165e48741508b5c802b01b400b80150032006c014814f00420444016808116f20a9c59e8baf01c605945b3402d813601b2010c011002e0f8c017848716162c3487f86f7054e3e442b1892d126a2bf458188bb103e370c04c82a905c2))) (q (q (ReplayFast.packedGroup 4 0x145de800f170203cc5e5800915ee0aac5b78069072a0332004c00f170203cc5e583c3000a2ef4001804702ae1adc1538b6f168a1d5415983510092232c58980f106920022007c005177a000c02383bd001e182457b85cb0d6e0fcc5b7888911161d548e6884502ba0364044806d0c6203cc5e5400f838e2c4c08280f317960cfc0028bbd0bf204441c6806d072a3dec5b740058006011c0028f271096249c6c5884511160a9c1f982a9168a2e04596800d0955001600280078006011c57b8d8b124e207c30482a9054e39f41508adf15c22b9c0068ae2800b03cc00b81c70032001400180471b16249c40f839b054e39f41548afd000e03f2002c003008e362c48d91cd21fe249c40f91d30736170c3de8305293a1d0c452800f00da1d7419a800524be2d4a00cc1c7002e053c5898bb501de0a9c3898b45020a00040b28b80801f0044001804700b2018c00740178006011c5e58d8b124e207c15482a705422cbc5a38b5d001a15aa00acae500022d22003c00315f600345814005806217e43dd81490006011c02f807516f2040423a90ff1f5a1552001c0f3022a001400a80031796001c0e3804d15f1001e0028bb7002a000c00880070086009c0364007800a00540e38af9002e2f2c001801117060fcc0318112800b00540e3801707c6) (ReplayFast.packedGroup 3 0xcc2a98b8b09d24d2a003c005007e01c2002c11507c600344548007000a00241cd8003008e362c48d91d3124e207c006800f0006011c6c58927103e246c8e9839b07c639f4150801701e600bc17082a7002a2cca00bc2ab1ef62c0ca4e806c801f0f8c5868af1078252741708e7d00da00945b4811916f50036002800f0056000c02380091b16249c40f8925103a00140ab83f3243e00345bd805b055205bc593400f8006011c00486cf002e003c31780d90eaa034200bc01700f6003600180470012362c493881f054e0fcc15482a116662d7c58d800d1691005e00180470012362c492881d243e003e0e380068013)) (q (ReplayFast.packedGroup 2 0x11c0278b888003071c01f87d70006002403680070fbe00140238b05005e06340098427020e045442782df23ae2d3432c81650001002601f8003000e00140238b8900122c140e38ae9009e002e08a8b90801300c400385f50dee000c0238475002200fc3dd8005029246cc389892d1262040440d800b0822) (ReplayFast.packedGroup 0 0x7e0014005803f000a000457480070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41486 : (runProg 6 (evenMask 217) (s41486,get4 s41486 0) p41486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h56 h64 h67 h72 h76 h80 h98 h103 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u124 Z3309 124) 128),Z6850,(R u1 Z3 1)⟩,⟨Z997,Z4296,Z997,Z997⟩,⟨Z1723,Z5129,Z1723,Z1723⟩,⟨(R u109 Z2421 109),Z6074,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z256,Z3589,Z7209,Z256⟩,⟨Z1190,Z4564,Z1190,Z1190⟩,⟨(R u109 Z1906 109),Z5343,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z6238,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z512,Z3830,Z7535,Z512⟩,⟨Z1376,(R (R Z4771 u8 8) u72 72),Z1376,Z1376⟩,⟨Z2145,Z5544,Z2145,Z2145⟩,⟨Z2828,Z6438,Z2828,Z2828⟩⟩,⟨⟨Z767,(R (R Z4024 u8 8) u72 72),(R Z7756 u98 98),Z767⟩,⟨(R u93 Z1491 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2279,(R Z5817 u103 103),Z2279,Z2279⟩,⟨(R u124 Z3034 124),Z6624,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,Z6876,(R u1 Z36 1)⟩,⟨Z1023,Z4378,Z1023,Z1023⟩,⟨(R (R Z1813 u67 67) u103 103),Z5194,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6120,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R Z297 u72 72),Z3642,Z7266,(R Z297 u72 72)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4619,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z1972 u98 98),Z5389,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2626,Z6274,Z2626,Z2626⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z3876,Z7554,(R (R Z562 u67 67) u76 76)⟩,⟨Z1403,(R (R Z4789 u8 8) u72 72),Z1403,Z1403⟩,⟨(R Z2183 u98 98),Z5601,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6518,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4134,Z7799,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z4867 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),Z5958,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6666,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3434,Z7009,(R Z87 u98 98)⟩,⟨(R u93 Z1076 93),Z4462,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5256,Z1830,Z1830⟩,⟨(R u113 Z2510 113),Z6156,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),Z3718,Z7345,(R (R (R Z351 u67 67) u72 72) u103 103)⟩,⟨Z1307,Z4670,Z1307,Z1307⟩,⟨Z2003,Z5447,Z2003,Z2003⟩,⟨(R u113 Z2713 113),Z6368,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z3980 u8 8) u72 72),(R Z7688 u98 98),(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1421 12),(R (R Z4807 u8 8) u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2217,Z5679,Z2217,Z2217⟩,⟨(R Z2970 u60 60),(R Z6552 u98 98),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z926,Z4192,Z7846,Z926⟩,⟨(R u29 Z1556 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z5996,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6748,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3495,Z7092,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1138,(R Z4523 u103 103),Z1138,Z1138⟩,⟨Z1862,Z5314,Z1862,Z1862⟩,⟨(R u49 Z2529 49),Z6198,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3761,Z7494,(R u12 Z472 12)⟩,⟨Z1347,(R (R Z4753 u8 8) u72 72),Z1347,Z1347⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5512,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2779,Z6406,Z2779,Z2779⟩⟩,⟨⟨Z696,(R (R Z4005 u8 8) u72 72),(R Z7735 u98 98),Z696⟩,⟨(R Z1460 u76 76),(R (R Z4827 u8 8) u72 72),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2244,Z5759,Z2244,Z2244⟩,⟨Z3012,Z6588,Z3012,Z3012⟩⟩,⟨⟨Z967,Z4248,Z967,Z967⟩,⟨(R u93 Z1595 93),Z5089,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2365 109),Z6024,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3232 u64 64),Z6807,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z6854,(R u1 Z18 1)⟩,⟨(R u24 Z1001 24),Z4314,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1734,Z5148,Z1734,Z1734⟩,⟨Z2440,Z6082,Z2440,Z2440⟩⟩,⟨⟨(R Z270 u8 8),Z3614,Z7224,(R Z270 u8 8)⟩,⟨Z1194,Z4587,Z1194,Z1194⟩,⟨Z1931,Z5356,Z1931,Z1931⟩,⟨(R u49 Z2590 49),Z6252,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3850,Z7540,(R u12 Z522 12)⟩,⟨Z1383,(R (R Z4775 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2152,Z5553,Z2152,Z2152⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6494 u98 98),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4029 u8 8) u72 72),Z7770,(R u80 Z813 80)⟩,⟨(R u93 Z1495 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2290 u76 76),Z5852,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3045,Z6636,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z6946,(R u1 Z40 1)⟩,⟨Z1030,(R Z4392 u103 103),Z1030,Z1030⟩,⟨Z1818,Z5210,Z1818,Z1818⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6132 u98 98),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z315,Z3649,Z7281,Z315⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4627 u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z1976 u98 98),Z5422,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2652 u60 60),Z6282,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u12 Z568 12),Z3880,Z7582,(R u12 Z568 12)⟩,⟨Z1407,(R (R Z4793 u8 8) u72 72),Z1407,Z1407⟩,⟨(R Z2187 u98 98),(R Z5617 u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u49 Z2895 49),Z6528,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z883,Z4144,Z7804,Z883⟩,⟨(R u93 Z1527 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),Z5966,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3093 124),Z6678,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,Z7025,(R u1 Z92 1)⟩,⟨(R u93 Z1088 93),Z4467,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,Z5270,Z1834,Z1834⟩,⟨(R u113 Z2514 113),Z6164,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z429,Z3726,Z7362,Z429⟩,⟨Z1327,Z4688,Z1327,Z1327⟩,⟨(R u56 Z2033 56),Z5464,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2731,Z6372,Z2731,Z2731⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3987 u8 8) u72 72),Z7697,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u12 Z1430 12),(R (R Z4813 u8 8) u72 72),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2225,(R Z5717 u103 103),Z2225,Z2225⟩,⟨(R u124 Z2976 124),(R Z6560 u98 98),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z931,Z4203,Z931,Z931⟩,⟨(R u29 Z1566 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z6002,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z6756,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z194,Z3501,Z7148,Z194⟩,⟨(R Z1143 u88 88),Z4532,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1866 u98 98),Z5321,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2549 113),Z6206,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z492,Z3765,Z7515,Z492⟩,⟨Z1353,(R (R Z4757 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2083,Z5519,Z2083,Z2083⟩,⟨(R Z2783 u120 120),Z6414,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4009 u8 8) u72 72),(R Z7739 u98 98),(R u80 Z712 80)⟩,⟨(R u29 Z1472 29),(R (R Z4831 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2251 12),(R Z5767 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3020 u60 60),Z6596,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z983 u67 67),Z4256,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5103,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2384 45),Z6038,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3242 128),Z6830,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z6859,(R u65 Z23 65)⟩,⟨Z1005,Z4326,Z1005,Z1005⟩,⟨Z1765,Z5158,Z1765,Z1765⟩,⟨(R (R Z2459 u16 16) u64 64),Z6090,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z283,Z3619,(R Z7248 u98 98),Z283⟩,⟨(R Z1198 u88 88),Z4595,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,(R Z5374 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z6258,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,Z3856,Z7544,Z531⟩,⟨Z1389,(R (R Z4779 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2157,Z5566,Z2157,Z2157⟩,⟨(R u56 Z2841 56),Z6502,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4043 u8 8) u72 72),Z7776,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1499 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),Z5899,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3081 124),Z6646,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,Z6951,(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),Z4426,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,Z5225,Z1822,Z1822⟩,⟨(R u49 Z2496 49),Z6140,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3677,(R Z7310 u98 98),(R Z322 u8 8)⟩,⟨(R u29 Z1267 29),(R Z4644 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1986,Z5434,Z1986,Z1986⟩,⟨(R u124 Z2668 124),Z6352,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u12 Z575 12),Z3884,Z7598,(R u12 Z575 12)⟩,⟨Z1411,(R (R Z4799 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2198,Z5632,Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R Z6538 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z907,Z4154,Z7809,Z907⟩,⟨(R u93 Z1531 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z5978,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6683,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,Z7082,(R u1 Z102 1)⟩,⟨(R u24 Z1106 24),Z4476,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1838,Z5283,Z1838,Z1838⟩,⟨(R u113 Z2519 113),Z6180,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3737,Z7375,(R u65 Z446 65)⟩,⟨Z1333,Z4704,Z1333,Z1333⟩,⟨Z2041,Z5474,Z2041,Z2041⟩,⟨(R u56 Z2749 56),Z6380,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z3992 u8 8) u72 72),Z7707,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1443 124),(R (R Z4817 u8 8) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2236,Z5724,Z2236,Z2236⟩,⟨(R u124 Z2986 124),Z6572,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z936,Z4211,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5064,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6008,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3182 u64 64),Z6771,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z218,Z3517,Z7180,Z218⟩,⟨(R Z1147 u88 88),Z4547,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1870 u98 98),Z5330,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2555 113),Z6214,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z504,Z3774,(R Z7523 u98 98),Z504⟩,⟨Z1357,(R (R Z4761 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z5525,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z6422,Z2787,Z2787⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4013 u8 8) u72 72),(R Z7744 u98 98),(R Z746 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z4837 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2260 12),Z5788,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3024 u60 60),Z6608,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z989,Z4263,Z989,Z989⟩,⟨Z1659,Z5114,Z1659,Z1659⟩,⟨(R u45 Z2394 45),Z6052,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3293 128),Z6834,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3333,Z6865,(R u65 Z31 65)⟩,⟨Z1009,(R Z4340 u103 103),Z1009,Z1009⟩,⟨Z1788,(R Z5165 u103 103),Z1788,Z1788⟩,⟨(R u128 Z2469 128),Z6106,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z293,Z3635,Z7257,Z293⟩,⟨(R u24 Z1203 24),Z4602,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1954,Z5380,Z1954,Z1954⟩,⟨(R u113 Z2614 113),Z6266,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z554,Z3868,Z7549,Z554⟩,⟨Z1396,(R (R Z4785 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2162,Z5588,Z2162,Z2162⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6510,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4047 u8 8) u72 72),Z7785,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2312 45),Z5942,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6658,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3385,Z6957,(R u65 Z64 65)⟩,⟨(R Z1041 u88 88),(R Z4439 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1826,Z5238,Z1826,Z1826⟩,⟨(R u113 Z2506 113),Z6148,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z340,Z3691,Z7314,Z340⟩,⟨(R u93 Z1292 93),Z4652,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1998,Z5442,Z1998,Z1998⟩,⟨Z2681,(R Z6364 u98 98),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z585 12),Z3950,Z7607,(R u12 Z585 12)⟩,⟨Z1415,(R (R Z4803 u8 8) u72 72),Z1415,Z1415⟩,⟨Z2209,Z5663,Z2209,Z2209⟩,⟨Z2952,(R Z6544 u98 98),Z2952,Z2952⟩⟩,⟨⟨Z922,Z4182,Z7824,Z922⟩,⟨(R u93 Z1535 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,(R Z5989 u98 98),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6694,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3488,Z7087,(R u12 Z161 12)⟩,⟨(R u24 Z1111 24),Z4507,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1852,Z5296,Z1852,Z1852⟩,⟨(R u49 Z2525 49),Z6192,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3756,Z7490,Z459⟩,⟨Z1342,Z4731,Z1342,Z1342⟩,⟨(R Z2052 u8 8),Z5493,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2769,Z6388,Z2769,Z2769⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z3999 u8 8) u72 72),Z7721,(R Z692 u16 16)⟩,⟨Z1450,(R (R Z4821 u8 8) u72 72),Z1450,Z1450⟩,⟨Z2240,Z5737,Z2240,Z2240⟩,⟨Z2991,Z6580,Z2991,Z2991⟩⟩,⟨⟨Z958,Z4227,Z958,Z958⟩,⟨(R u93 Z1591 93),Z5074,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),Z6016,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3198 128),Z6798,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3566,(R Z7205 u98 98),(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),Z4553,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1880 45),Z5339,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2576 49),Z6222,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3800,Z7531,(R Z508 u76 76)⟩,⟨Z1368,(R (R Z4767 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2133,Z5535,Z2133,Z2133⟩,⟨(R u56 Z2796 56),Z6430,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z7749 u98 98),(R u80 Z755 80)⟩,⟨(R u93 Z1487 93),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2271 124),Z5800,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3029 124),Z6616,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z993,Z4280,Z993,Z993⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5121,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2398 45),Z6066,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3300 128),(R Z6842 u98 98),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R Z3314 u120 120) 128),Z6851,(R u1 Z4 1)⟩,⟨Z998,Z4306,Z998,Z998⟩,⟨Z1729,Z5131,Z1729,Z1729⟩,⟨(R u109 Z2424 109),Z6076,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z265,Z3591,Z7212,Z265⟩,⟨Z1191,Z4568,Z1191,Z1191⟩,⟨(R u109 Z1917 109),Z5345,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2587 49),Z6242,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z513 12),Z3843,Z7536,(R u12 Z513 12)⟩,⟨Z1377,(R (R Z4772 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2147,Z5546,Z2147,Z2147⟩,⟨Z2831,Z6440,Z2831,Z2831⟩⟩,⟨⟨Z776,(R (R Z4026 u8 8) u72 72),(R Z7757 u98 98),Z776⟩,⟨(R u93 Z1492 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2280 124),(R Z5821 u103 103),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3035 124),Z6630,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z6887,(R u1 Z37 1)⟩,⟨Z1024,Z4384,Z1024,Z1024⟩,⟨(R (R Z1814 u67 67) u103 103),Z5199,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u128 Z2478 128),Z6126,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z298,Z3644,Z7268,Z298⟩,⟨(R u24 Z1212 24),Z4620,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1973 u98 98),Z5401,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2628,Z6276,Z2628,Z2628⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z3877,Z7555,(R (R Z563 u67 67) u76 76)⟩,⟨Z1404,(R (R Z4790 u8 8) u72 72),Z1404,Z1404⟩,⟨(R Z2184 u98 98),Z5608,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6520,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4136,Z7800,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z5960,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6668,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3451,Z7011,(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z4463,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5257,Z1831,Z1831⟩,⟨(R u113 Z2511 113),Z6158,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z3719,Z7346,(R (R Z352 u67 67) u103 103)⟩,⟨Z1321,Z4672,Z1321,Z1321⟩,⟨Z2030,Z5448,Z2030,Z2030⟩,⟨(R u113 Z2714 113),Z6369,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z3983 u8 8) u72 72),(R Z7689 u98 98),(R (R u12 Z591 12) u16 16)⟩,⟨Z1424,(R (R Z4808 u8 8) u72 72),Z1424,Z1424⟩,⟨Z2220,(R Z5685 u103 103),Z2220,Z2220⟩,⟨Z2971,(R Z6554 u98 98),Z2971,Z2971⟩⟩,⟨⟨Z927,Z4194,Z927,Z927⟩,⟨(R u29 Z1557 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z5998,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6753,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z3496,Z7093,(R (R Z190 u67 67) u72 72)⟩,⟨Z1139,Z4526,Z1139,Z1139⟩,⟨Z1863,Z5317,Z1863,Z1863⟩,⟨(R u49 Z2530 49),Z6200,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3762,Z7495,(R u12 Z475 12)⟩,⟨Z1348,(R (R Z4754 u8 8) u72 72),Z1348,Z1348⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5513 u103 103),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2780,Z6408,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4006 u8 8) u72 72),(R Z7736 u98 98),(R u80 Z708 80)⟩,⟨(R u29 Z1468 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2246 12),Z5760,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3017,Z6590,Z3017,Z3017⟩⟩,⟨⟨Z969,Z4250,Z969,Z969⟩,⟨Z1606,Z5093,Z1606,Z1606⟩,⟨Z2381,Z6030,Z2381,Z2381⟩,⟨(R Z3234 u64 64),Z6810,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,Z6856,(R u65 Z20 65)⟩,⟨(R u24 Z1002 24),Z4316,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1735,Z5150,Z1735,Z1735⟩,⟨(R Z2456 u64 64),Z6084,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z273 u8 8),Z3615,Z7240,(R Z273 u8 8)⟩,⟨(R Z1195 u88 88),Z4588,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1936,Z5361,Z1936,Z1936⟩,⟨(R u49 Z2591 49),(R Z6253 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z525,Z3852,Z7541,Z525⟩,⟨Z1384,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1384,Z1384⟩,⟨Z2153,Z5557,Z2153,Z2153⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6496 u98 98),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4031 u8 8) u72 72),Z7771,(R u80 Z819 80)⟩,⟨(R u93 Z1496 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z5875,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,Z6638,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z6948,(R u1 Z41 1)⟩,⟨Z1031,Z4396,Z1031,Z1031⟩,⟨Z1819,Z5216,Z1819,Z1819⟩,⟨(R u49 Z2490 49),Z6134,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z318,Z3651,Z7285,Z318⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4628 u103 103),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1981,(R Z5423 u103 103),Z1981,Z1981⟩,⟨(R u124 Z2662 124),Z6284,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u12 Z569 12),Z3881,(R Z7588 u98 98),(R u12 Z569 12)⟩,⟨Z1408,(R (R Z4794 u8 8) u72 72),Z1408,Z1408⟩,⟨(R Z2188 u98 98),Z5618,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u113 Z2927 113),(R Z6533 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z894,Z4146,Z7805,Z894⟩,⟨(R u93 Z1528 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z5968,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3094 124),Z6680,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,Z7029,(R u1 Z99 1)⟩,⟨Z1095,Z4468,Z1095,Z1095⟩,⟨Z1835,Z5275,Z1835,Z1835⟩,⟨(R u113 Z2515 113),Z6170,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3729,Z7363,(R u65 Z434 65)⟩,⟨Z1328,Z4691,Z1328,Z1328⟩,⟨Z2035,(R Z5465 u103 103),Z2035,Z2035⟩,⟨Z2734,Z6374,Z2734,Z2734⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z3988 u8 8) u72 72),Z7698,(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1435 u60 60),(R (R Z4814 u8 8) u72 72),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2230,Z5718,Z2230,Z2230⟩,⟨(R u124 Z2983 124),(R Z6562 u98 98),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z932,Z4206,Z932,Z932⟩,⟨(R u29 Z1567 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z6003,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3179 u64 64),Z6757,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3503,Z7154,(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z4534,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1867 u98 98),Z5325,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2550 113),Z6208,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z495,Z3767,Z7516,Z495⟩,⟨Z1354,(R (R Z4758 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z5520,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2784 u120 120),Z6416,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z715,(R (R Z4010 u8 8) u72 72),(R Z7741 u98 98),Z715⟩,⟨(R u29 Z1473 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2253,Z5768,Z2253,Z2253⟩,⟨(R Z3021 u60 60),Z6602,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z985 u67 67),Z4258,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u80 Z1644 80),Z5105,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2385 45),Z6046,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3245 128),Z6831,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3327,Z6861,(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),Z4334,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1770,Z5159,Z1770,Z1770⟩,⟨(R (R Z2460 u16 16) u64 64),Z6092,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z290,Z3620,(R Z7249 u98 98),Z290⟩,⟨(R Z1199 u88 88),Z4596,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1945,Z5375,Z1945,Z1945⟩,⟨(R u113 Z2605 113),Z6260,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z538,Z3857,Z7546,Z538⟩,⟨Z1391,(R (R Z4782 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2158,Z5570,Z2158,Z2158⟩,⟨(R u56 Z2843 56),Z6504,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4044 u8 8) u72 72),Z7778,(R u80 (R Z827 u72 72) 80)⟩,⟨Z1500,(R (R Z4858 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u45 Z2303 45),Z5926,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3082 124),Z6648,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,Z6952,(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),Z4427,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1823,Z5226,Z1823,Z1823⟩,⟨(R u49 Z2498 49),Z6142,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3680,Z7311,(R Z323 u8 8)⟩,⟨(R u93 Z1281 93),(R Z4647 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1987,Z5436,Z1987,Z1987⟩,⟨(R u124 Z2669 124),Z6358,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u12 Z579 12),Z3885,Z7599,(R u12 Z579 12)⟩,⟨Z1412,(R (R Z4800 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2199,Z5636,Z2199,Z2199⟩,⟨(R u113 Z2939 113),(R Z6540 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z908,(R Z4159 u103 103),Z7810,Z908⟩,⟨(R u93 Z1532 93),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),Z5980,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3098 124),Z6684,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,Z7084,(R u1 Z103 1)⟩,⟨(R u24 Z1107 24),Z4479,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1849,Z5284,Z1849,Z1849⟩,⟨(R u113 Z2521 113),Z6182,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3738,Z7377,(R u65 Z447 65)⟩,⟨Z1335,Z4707,Z1335,Z1335⟩,⟨(R u56 Z2042 56),Z5475,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2750 56),Z6382,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3994 u8 8) u72 72),Z7712,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1444,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1444,Z1444⟩,⟨Z2237,(R Z5725 u103 103),Z2237,Z2237⟩,⟨(R u124 Z2987 124),Z6574,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z941,Z4216,Z941,Z941⟩,⟨(R u93 Z1581 93),Z5071,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z6010,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,Z6772,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3524,Z7181,(R u65 Z221 65)⟩,⟨Z1148,Z4548,Z1148,Z1148⟩,⟨Z1871,Z5331,Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z6216,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z505,Z3793,(R Z7524 u98 98),Z505⟩,⟨Z1358,(R (R Z4762 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z5526,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2789 56),Z6424,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4015 u8 8) u72 72),(R Z7745 u98 98),(R Z747 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2263 u60 60),(R Z5789 u103 103),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3025,Z6610,Z3025,Z3025⟩⟩,⟨⟨(R u24 Z990 24),Z4266,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5116,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2395 45),Z6058,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3294 128),(R Z6839 u98 98),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3335,Z6866,(R u65 Z32 65)⟩,⟨Z1017,Z4342,Z1017,Z1017⟩,⟨Z1789,Z5172,Z1789,Z1789⟩,⟨(R u80 Z2470 80),Z6114,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R Z294 u72 72),Z3637,Z7258,(R Z294 u72 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4604,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1960,Z5381,Z1960,Z1960⟩,⟨(R u113 Z2615 113),Z6268,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z557,Z3873,Z7550,Z557⟩,⟨Z1400,(R (R Z4786 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2172,Z5589,Z2172,Z2172⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6512,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4048 u8 8) u72 72),Z7789,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2313 109),Z5946,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3086 124),Z6660,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3388,Z6984,(R u65 Z66 65)⟩,⟨Z1042,Z4443,Z1042,Z1042⟩,⟨Z1827,Z5245,Z1827,Z1827⟩,⟨(R u113 Z2507 113),Z6150,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z347 u67 67) u72 72),Z3708,Z7317,(R (R Z347 u67 67) u72 72)⟩,⟨(R u93 Z1293 93),Z4656,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2000,Z5444,Z2000,Z2000⟩,⟨(R u49 Z2682 49),Z6365,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3970,Z7612,(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1416 12),(R (R Z4804 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2210,Z5665,Z2210,Z2210⟩,⟨Z2964,(R Z6546 u98 98),Z2964,Z2964⟩⟩,⟨⟨Z923,Z4184,Z7825,Z923⟩,⟨(R u93 Z1536 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2330 45),(R Z5990 u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6696,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3489,Z7088,(R Z164 u8 8)⟩,⟨Z1114,Z4510,Z1114,Z1114⟩,⟨Z1853,Z5297,Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R Z6193 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z465,Z3758,(R Z7491 u98 98),Z465⟩,⟨Z1343,Z4732,Z1343,Z1343⟩,⟨Z2067,Z5508,Z2067,Z2067⟩,⟨Z2770,Z6392,Z2770,Z2770⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4002 u8 8) u72 72),Z7725,(R Z693 u16 16)⟩,⟨(R u124 Z1452 124),(R (R Z4824 u8 8) u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2241,Z5742,Z2241,Z2241⟩,⟨Z2997,Z6582,Z2997,Z2997⟩⟩,⟨⟨Z959,Z4231,Z959,Z959⟩,⟨(R u93 Z1592 93),Z5078,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2362 109),Z6018,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3199 128),Z6799,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨Z244,Z3572,Z7206,Z244⟩,⟨Z1167,Z4556,Z1167,Z1167⟩,⟨(R u45 Z1886 45),Z5340,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2577 49),Z6224,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3823,Z7532,(R Z509 u76 76)⟩,⟨Z1369,(R (R Z4768 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2136,Z5540,Z2136,Z2136⟩,⟨(R u56 Z2797 56),Z6432,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z7751 u98 98),(R u80 Z756 80)⟩,⟨(R u93 Z1488 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2273,Z5801,Z2273,Z2273⟩,⟨(R u124 Z3031 124),Z6618,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u24 Z994 24),Z4288,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5125,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z6068,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z6846 u98 98),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,Z6852,(R u1 Z8 1)⟩,⟨Z999,Z4308,Z999,Z999⟩,⟨Z1730,Z5139,Z1730,Z1730⟩,⟨(R Z2433 u103 103),Z6078,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z267,Z3594,Z7213,Z267⟩,⟨Z1192,Z4583,Z1192,Z1192⟩,⟨(R Z1920 u103 103),Z5352,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),Z6244,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3847,Z7537,(R u12 Z518 12)⟩,⟨Z1380,(R (R Z4773 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2150,Z5550,Z2150,Z2150⟩,⟨(R (R Z2834 u103 103) u120 120),Z6442,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4027 u8 8) u72 72),(R Z7761 u98 98),(R u80 Z806 80)⟩,⟨(R u93 Z1493 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2282 124),Z5841,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3041,Z6632,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z6903,(R u1 Z38 1)⟩,⟨Z1025,Z4386,Z1025,Z1025⟩,⟨(R Z1815 u67 67),Z5207,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u80 Z2479 80),Z6128,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z299 u72 72),Z3645,Z7273,(R Z299 u72 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4623 u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1974,Z5418,Z1974,Z1974⟩,⟨(R u56 Z2641 56),Z6278,(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R Z564 u67 67),Z3878,Z7559,(R Z564 u67 67)⟩,⟨Z1405,(R (R (R Z4791 u8 8) u72 72) u103 103),Z1405,Z1405⟩,⟨Z2185,(R Z5609 u103 103),Z2185,Z2185⟩,⟨(R (R u56 Z2861 56) u64 64),Z6524,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4138,Z7801,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z4869 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2318 109),Z5962,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6674,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3452,Z7012,(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z4464,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5259,Z1832,Z1832⟩,⟨(R u113 Z2512 113),Z6160,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z406,Z3722,Z7351,Z406⟩,⟨Z1322,Z4676,Z1322,Z1322⟩,⟨Z2031,Z5453,Z2031,Z2031⟩,⟨(R u113 Z2719 113),Z6370,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z618,(R (R Z3984 u8 8) u72 72),(R Z7690 u98 98),Z618⟩,⟨(R u12 Z1425 12),(R (R Z4811 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2223,Z5707,Z2223,Z2223⟩,⟨(R u124 Z2973 124),(R Z6556 u98 98),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z929,Z4196,Z929,Z929⟩,⟨(R u29 Z1564 29),(R (R Z4893 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z6000,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6754 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z3498,Z7145,(R (R Z191 u67 67) u76 76)⟩,⟨Z1140,Z4530,Z1140,Z1140⟩,⟨Z1864,Z5318,Z1864,Z1864⟩,⟨(R u49 Z2531 49),Z6202,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z478,Z3763,Z7513,Z478⟩,⟨Z1349,(R (R Z4755 u8 8) u72 72),Z1349,Z1349⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5514,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2781 u120 120),(R Z6410 u98 98),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4007 u8 8) u72 72),(R Z7737 u98 98),(R u80 Z709 80)⟩,⟨(R u29 Z1469 29),(R (R Z4829 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2247,(R Z5762 u103 103),Z2247,Z2247⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨Z971,Z4251,Z971,Z971⟩,⟨(R u24 Z1611 24),Z5101,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨Z2382,Z6034,Z2382,Z2382⟩,⟨(R Z3235 u64 64),Z6811,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,Z6857,(R u65 Z21 65)⟩,⟨Z1003,Z4318,Z1003,Z1003⟩,⟨Z1736,Z5156,Z1736,Z1736⟩,⟨(R Z2457 u16 16),Z6086,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z281,Z3616,Z7241,Z281⟩,⟨(R Z1196 u88 88),(R Z4591 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1937,Z5363,Z1937,Z1937⟩,⟨(R u113 Z2602 113),(R Z6254 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z528,Z3854,Z7542,Z528⟩,⟨Z1385,(R (R Z4777 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2154,(R Z5559 u103 103),Z2154,Z2154⟩,⟨(R (R Z2838 u103 103) u120 120),Z6498,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4032 u8 8) u72 72),Z7773,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z5879,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6640,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3366,(R Z6949 u98 98),(R u1 Z42 1)⟩,⟨Z1035,Z4420,Z1035,Z1035⟩,⟨Z1820,Z5221,Z1820,Z1820⟩,⟨(R u49 Z2492 49),Z6136,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z320,Z3668,Z7307,Z320⟩,⟨Z1254,(R Z4632 u103 103),Z1254,Z1254⟩,⟨Z1983,Z5424,Z1983,Z1983⟩,⟨(R u124 Z2663 124),Z6288,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u12 Z573 12),Z3882,(R Z7589 u98 98),(R u12 Z573 12)⟩,⟨Z1409,(R (R Z4797 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2189,Z5623,Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R Z6534 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z904,Z4148,Z7806,Z904⟩,⟨(R u93 Z1529 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z5974,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6681,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z7039,(R u1 Z100 1)⟩,⟨(R u24 Z1096 24),Z4470,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1836,(R Z5277 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2516 113),Z6172,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,Z7364,(R u65 Z440 65)⟩,⟨Z1330,Z4692,Z1330,Z1330⟩,⟨(R u56 Z2036 56),Z5466,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2736 56),Z6376,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z3990 u8 8) u72 72),Z7703,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1440,(R (R Z4815 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2233,Z5719,Z2233,Z2233⟩,⟨(R u124 Z2984 124),(R Z6564 u98 98),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z933,Z4207,Z933,Z933⟩,⟨(R u29 Z1568 29),Z5059,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),Z6004,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3180 u64 64),Z6768,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3505,Z7165,(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),Z4535,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1868 u98 98),Z5327,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2552 113),Z6210,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z502,Z3771,Z7517,Z502⟩,⟨Z1355,(R (R Z4759 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z5522,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z6418,Z2785,Z2785⟩⟩,⟨⟨Z722,(R (R Z4011 u8 8) u72 72),(R Z7742 u98 98),Z722⟩,⟨(R u29 Z1475 29),(R (R Z4833 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2255 12),Z5773,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3022 u60 60),Z6604,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z986 u67 67),Z4260,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5106,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2386 45),Z6048,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,Z6832,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3328,Z6863,(R u65 Z29 65)⟩,⟨(R u24 Z1007 24),Z4336,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1771,Z5163,Z1771,Z1771⟩,⟨(R (R Z2461 u16 16) u64 64),Z6094,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z291,Z3632,(R Z7250 u98 98),Z291⟩,⟨Z1200,Z4599,Z1200,Z1200⟩,⟨Z1948,Z5376,Z1948,Z1948⟩,⟨(R u113 Z2612 113),Z6262,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z550,Z3861,Z7547,Z550⟩,⟨Z1394,(R (R Z4783 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2159,Z5586,Z2159,Z2159⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6506,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4045 u8 8) u72 72),Z7779,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R (R Z4859 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),Z5935,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6654,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3382,Z6953,(R u65 Z62 65)⟩,⟨Z1039,Z4432,Z1039,Z1039⟩,⟨Z1824,Z5235,Z1824,Z1824⟩,⟨(R u49 Z2503 49),Z6144,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z324 u8 8),Z3682,Z7312,(R Z324 u8 8)⟩,⟨(R u93 Z1286 93),(R Z4648 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1990,Z5438,Z1990,Z1990⟩,⟨(R u124 Z2674 124),Z6360,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u12 Z580 12),Z3886,Z7605,(R u12 Z580 12)⟩,⟨Z1413,(R (R Z4801 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2203,Z5637,Z2203,Z2203⟩,⟨Z2942,(R Z6541 u98 98),Z2942,Z2942⟩⟩,⟨⟨Z920,Z4162,Z7820,Z920⟩,⟨(R u93 Z1533 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),Z5986,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3102 124),Z6690,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R Z7085 u98 98),(R u1 Z104 1)⟩,⟨(R u24 Z1108 24),Z4487,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1850,(R Z5290 u103 103),Z1850,Z1850⟩,⟨Z2522,Z6184,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z452 65),Z3739,Z7386,(R u65 Z452 65)⟩,⟨Z1336,Z4708,Z1336,Z1336⟩,⟨(R u56 Z2044 56),Z5479,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2754,Z6384,Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z3996 u8 8) u72 72),Z7715,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1446 124),(R (R Z4819 u8 8) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2238,Z5732,Z2238,Z2238⟩,⟨(R u124 Z2988 124),Z6576,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z953,(R Z4223 u103 103),Z953,Z953⟩,⟨(R u93 Z1582 93),Z5072,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z6012,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3195 128),Z6793,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3547,Z7202,(R u65 Z226 65)⟩,⟨(R u24 Z1154 24),Z4550,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z1873 45),(R Z5332 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2574 u98 98),Z6218,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R Z506 u76 76),Z3794,(R Z7525 u98 98),(R Z506 u76 76)⟩,⟨Z1359,(R (R Z4763 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z5531,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2790 56),Z6426,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4016 u8 8) u72 72),(R Z7746 u98 98),(R Z748 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,(R Z5790 u103 103),Z2269,Z2269⟩,⟨(R u124 Z3026 124),Z6612,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z991,Z4276,Z991,Z991⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5118,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2396 45),(R Z6062 u98 98),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z6840 u98 98),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3337,Z6867,(R (R u65 Z34 65) u67 67)⟩,⟨Z1018,Z4343,Z1018,Z1018⟩,⟨Z1799,Z5176,Z1799,Z1799⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6116,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R Z295 u72 72),Z3639,Z7263,(R Z295 u72 72)⟩,⟨(R u24 Z1206 24),Z4615,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1966,Z5383,Z1966,Z1966⟩,⟨(R u113 Z2616 113),Z6270,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z3874,Z7552,(R (R Z559 u67 67) u76 76)⟩,⟨Z1401,(R (R Z4787 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2178,Z5597,Z2178,Z2178⟩,⟨(R u56 Z2852 56),Z6514,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4123,Z7797,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z5954,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3087 124),Z6662,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3410,(R Z6994 u98 98),(R u65 Z67 65)⟩,⟨Z1065,Z4446,Z1065,Z1065⟩,⟨Z1828,Z5246,Z1828,Z1828⟩,⟨(R u113 Z2508 113),Z6152,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u103 103),Z3710,Z7318,(R (R (R Z348 u67 67) u72 72) u103 103)⟩,⟨(R u93 Z1299 93),Z4666,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2001,Z5445,Z2001,Z2001⟩,⟨(R u49 Z2687 49),Z6366,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z3978 u8 8) u72 72),Z7614,(R (R u12 Z587 12) u16 16)⟩,⟨Z1418,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1418,Z1418⟩,⟨Z2211,Z5670,Z2211,Z2211⟩,⟨Z2965,(R Z6548 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z924,Z4186,Z7835,Z924⟩,⟨(R u29 Z1554 29),(R (R Z4887 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),(R Z5992 u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6702,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z183,Z3491,Z7089,Z183⟩,⟨Z1127,Z4511,Z1127,Z1127⟩,⟨Z1854,Z5312,Z1854,Z1854⟩,⟨(R u49 Z2527 49),(R Z6194 u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z466,Z3759,Z7492,Z466⟩,⟨Z1344,(R (R Z4751 u8 8) u72 72),Z1344,Z1344⟩,⟨(R (R Z2077 u103 103) u120 120),Z5509,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2777,Z6394,Z2777,Z2777⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4003 u8 8) u72 72),(R Z7733 u98 98),(R Z694 u16 16)⟩,⟨(R u124 Z1454 124),(R (R Z4825 u8 8) u72 72),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2242,(R Z5753 u103 103),Z2242,Z2242⟩,⟨Z2999,Z6584,Z2999,Z2999⟩⟩,⟨⟨Z960,Z4235,Z960,Z960⟩,⟨(R u93 Z1593 93),Z5079,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2363 109),Z6020,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,Z6800,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z247,Z3575,Z7207,Z247⟩,⟨Z1186,(R Z4559 u103 103),Z1186,Z1186⟩,⟨Z1894,Z5341,Z1894,Z1894⟩,⟨(R u49 Z2578 49),Z6226,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z510,Z3826,Z7533,Z510⟩,⟨Z1370,(R (R Z4769 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2138,Z5542,Z2138,Z2138⟩,⟨Z2804,Z6434,Z2804,Z2804⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4022 u8 8) u72 72),(R Z7752 u98 98),(R u80 Z757 80)⟩,⟨(R u93 Z1489 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2274 124),Z5805,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3032 124),Z6620,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u24 Z995 24),Z4292,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5126,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2411 109),Z6070,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6848,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3318,Z6853,(R u1 Z11 1)⟩,⟨(R u24 Z1000 24),Z4310,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1733,Z5141,Z1733,Z1733⟩,⟨Z2435,Z6080,Z2435,Z2435⟩⟩,⟨⟨(R Z269 u8 8),Z3613,Z7221,(R Z269 u8 8)⟩,⟨Z1193,Z4584,Z1193,Z1193⟩,⟨Z1924,Z5353,Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z6250,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z519 12),Z3848,Z7539,(R u12 Z519 12)⟩,⟨Z1381,(R (R Z4774 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2151,Z5552,Z2151,Z2151⟩,⟨(R Z2835 u120 120),Z6444,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4028 u8 8) u72 72),Z7769,(R u80 Z807 80)⟩,⟨(R u93 Z1494 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2285 124),Z5842,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3044,Z6634,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,Z6918,(R u1 Z39 1)⟩,⟨Z1029,Z4388,Z1029,Z1029⟩,⟨(R (R Z1817 u67 67) u103 103),Z5208,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6130 u98 98),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z300,Z3647,Z7280,Z300⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4624 u103 103),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z1975 u98 98),Z5419,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 Z2647 56),Z6280,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u12 Z567 12),Z3879,Z7580,(R u12 Z567 12)⟩,⟨Z1406,(R (R Z4792 u8 8) u72 72),Z1406,Z1406⟩,⟨(R Z2186 u98 98),Z5616,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2893,Z6526,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4142,Z7803,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z4870 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2319 109),Z5964,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3092 124),Z6676,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,Z7017,(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z4466,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,Z5261,Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z6162,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3724,(R Z7355 u98 98),(R u1 Z408 1)⟩,⟨Z1323,Z4687,Z1323,Z1323⟩,⟨Z2032,Z5455,Z2032,Z2032⟩,⟨(R u113 Z2720 113),Z6371,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z3986 u8 8) u72 72),(R Z7695 u98 98),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1427 12),(R (R Z4812 u8 8) u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2224,Z5708,Z2224,Z2224⟩,⟨(R u124 Z2975 124),(R Z6558 u98 98),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z930,Z4198,Z930,Z930⟩,⟨(R u29 Z1565 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),Z6001,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6755,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u76 76),Z3500,Z7147,(R (R (R Z192 u67 67) u72 72) u76 76)⟩,⟨(R Z1142 u88 88),Z4531,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1865 u98 98),Z5320,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2532 49),Z6204,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z491,Z3764,Z7514,Z491⟩,⟨Z1350,(R (R Z4756 u8 8) u72 72),Z1350,Z1350⟩,⟨(R (R Z2082 u72 72) u120 120),Z5515,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2782 u120 120),(R Z6412 u98 98),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4008 u8 8) u72 72),(R Z7738 u98 98),(R u80 Z710 80)⟩,⟨(R u29 Z1471 29),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2249 12),(R Z5766 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3019,Z6594,Z3019,Z3019⟩⟩,⟨⟨Z980,Z4254,Z980,Z980⟩,⟨(R (R Z1629 u16 16) u64 64),Z5102,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2383 45),Z6036,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,Z6812,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z6858,(R u65 Z22 65)⟩,⟨Z1004,Z4322,Z1004,Z1004⟩,⟨Z1737,(R Z5157 u103 103),Z1737,Z1737⟩,⟨(R (R Z2458 u16 16) u64 64),Z6088,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z282,Z3618,Z7245,Z282⟩,⟨(R Z1197 u88 88),(R Z4592 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1940,Z5373,Z1940,Z1940⟩,⟨(R u113 Z2603 113),(R Z6256 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z529,Z3855,Z7543,Z529⟩,⟨Z1388,(R (R Z4778 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2156,(R Z5564 u103 103),Z2156,Z2156⟩,⟨(R Z2839 u103 103),Z6500,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4042 u8 8) u72 72),Z7774,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1498 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z5886,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3080 124),Z6644,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,Z6950,(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),Z4422,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,Z5222,Z1821,Z1821⟩,⟨(R u49 Z2494 49),Z6138,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3675,Z7309,(R Z321 u8 8)⟩,⟨(R u29 Z1255 29),(R Z4643 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1984,Z5433,Z1984,Z1984⟩,⟨Z2664,Z6350,Z2664,Z2664⟩⟩,⟨⟨(R u12 Z574 12),Z3883,(R Z7590 u98 98),(R u12 Z574 12)⟩,⟨Z1410,(R (R Z4798 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2197,Z5624,Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R Z6536 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z906,Z4152,Z7808,Z906⟩,⟨(R u93 Z1530 93),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),Z5976,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6682,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,Z7054,(R u1 Z101 1)⟩,⟨(R u24 Z1099 24),Z4471,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1837,Z5278,Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z6178,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3735,Z7370,(R u65 Z441 65)⟩,⟨Z1332,Z4703,Z1332,Z1332⟩,⟨(R u56 Z2038 56),(R Z5473 u103 103),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2748 56),Z6378,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z3991 u8 8) u72 72),Z7705,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1441,(R (R Z4816 u8 8) u72 72),Z1441,Z1441⟩,⟨Z2235,Z5723,Z2235,Z2235⟩,⟨(R u124 Z2985 124),Z6570,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z934,Z4208,Z934,Z934⟩,⟨(R u29 Z1569 29),Z5063,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z6006,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3181 u64 64),Z6770,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3506,Z7177,(R u1 Z207 1)⟩,⟨Z1146,Z4546,Z1146,Z1146⟩,⟨Z1869,Z5328,Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z6212,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z503,Z3773,(R Z7522 u98 98),Z503⟩,⟨Z1356,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z5523,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2786 u120 120),Z6420,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z724,(R (R Z4012 u8 8) u72 72),(R Z7743 u98 98),Z724⟩,⟨(R u29 Z1476 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2257 12),Z5777,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3023 u60 60),Z6606,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z988 u67 67),Z4262,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5113,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2393 45),Z6050,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6833,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3331,Z6864,(R u65 Z30 65)⟩,⟨(R u24 Z1008 24),(R Z4338 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1787,Z5164,Z1787,Z1787⟩,⟨(R u80 Z2468 80),Z6102,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z292,Z3633,(R Z7255 u98 98),Z292⟩,⟨(R u24 Z1202 24),Z4600,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1953,Z5377,Z1953,Z1953⟩,⟨(R u113 Z2613 113),Z6264,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z551,Z3866,Z7548,Z551⟩,⟨Z1395,(R (R Z4784 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2160,Z5587,Z2160,Z2160⟩,⟨(R u56 Z2846 56),Z6508,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4046 u8 8) u72 72),Z7780,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2310 45),Z5939,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6656,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3384,Z6956,(R u65 Z63 65)⟩,⟨(R Z1040 u88 88),Z4435,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1825,Z5237,Z1825,Z1825⟩,⟨(R u49 Z2505 49),Z6146,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3684,Z7313,(R Z325 u8 8)⟩,⟨(R u93 Z1287 93),Z4651,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,Z5441,Z1996,Z1996⟩,⟨(R Z2677 u120 120),(R Z6362 u98 98),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u12 Z581 12),(R Z3942 u103 103),Z7606,(R u12 Z581 12)⟩,⟨Z1414,(R (R Z4802 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2206,Z5654,Z2206,Z2206⟩,⟨Z2946,(R Z6542 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z921,Z4171,Z7821,Z921⟩,⟨(R u93 Z1534 93),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2328 109),Z5988,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3105,Z6692,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z141,Z3467,Z7086,Z141⟩,⟨(R u24 Z1109 24),Z4506,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1851,(R Z5291 u103 103),Z1851,Z1851⟩,⟨(R u49 Z2524 49),Z6190,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3741,Z7390,Z455⟩,⟨Z1341,Z4730,Z1341,Z1341⟩,⟨(R u56 Z2047 56),Z5492,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2768,Z6386,Z2768,Z2768⟩⟩,⟨⟨Z671,(R (R Z3998 u8 8) u72 72),Z7716,Z671⟩,⟨(R u124 Z1448 124),(R (R Z4820 u8 8) u72 72),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2239,Z5736,Z2239,Z2239⟩,⟨Z2989,Z6578,Z2989,Z2989⟩⟩,⟨⟨Z957,(R Z4224 u103 103),Z957,Z957⟩,⟨(R u93 Z1590 93),Z5073,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z6014,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3197 128),Z6795,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3564,Z7204,(R u65 Z227 65)⟩,⟨(R u24 Z1155 24),Z4551,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z1879 45),Z5333,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2575,Z6220,Z2575,Z2575⟩⟩,⟨⟨(R Z507 u76 76),Z3799,(R Z7529 u98 98),(R Z507 u76 76)⟩,⟨Z1360,(R (R Z4766 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u109 Z2128 109),Z5533,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2795 56),Z6428,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z750,(R (R (R Z4017 u8 8) u72 72) u103 103),(R Z7748 u98 98),Z750⟩,⟨(R u93 Z1486 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2270,(R Z5794 u103 103),Z2270,Z2270⟩,⟨(R u124 Z3028 124),Z6614,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z992,Z4277,Z992,Z992⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2397 45),(R Z6064 u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z6841 u98 98),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3339,Z6872,Z35⟩,⟨Z1019,Z4364,Z1019,Z1019⟩,⟨(R Z1812 u103 103),Z5177,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u80 Z2476 80),Z6118,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z296 u72 72),Z3641,Z7265,(R Z296 u72 72)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4616,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z1971 u98 98),Z5388,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2617 113),Z6272,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z3875,Z7553,(R (R Z560 u67 67) u76 76)⟩,⟨Z1402,(R (R Z4788 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2181,Z5599,Z2181,Z2181⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6516,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4128,Z7798,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),Z5956,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3088 124),Z6664,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3427,(R Z6999 u98 98),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z4451,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5249,Z1829,Z1829⟩,⟨(R u113 Z2509 113),Z6154,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u72 72) u103 103),Z3716,Z7344,(R (R (R Z349 u67 67) u72 72) u103 103)⟩,⟨Z1304,Z4668,Z1304,Z1304⟩,⟨Z2002,(R Z5446 u103 103),Z2002,Z2002⟩,⟨(R u113 Z2708 113),Z6367,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z3979 u8 8) u72 72),Z7625,(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1419 12),(R (R Z4806 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2212,Z5678,Z2212,Z2212⟩,⟨(R Z2968 u60 60),(R Z6550 u98 98),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z925,Z4187,Z7844,Z925⟩,⟨(R u29 Z1555 29),(R (R Z4888 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z5994,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6704,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z3493,Z7091,(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1128,Z4512,Z1128,Z1128⟩,⟨Z1861,Z5313,Z1861,Z1861⟩,⟨(R u49 Z2528 49),(R Z6196 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3760,Z7493,(R u12 Z471 12)⟩,⟨Z1345,(R (R Z4752 u8 8) u72 72),Z1345,Z1345⟩,⟨(R (R Z2078 u72 72) u103 103),Z5510,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2778,Z6396,Z2778,Z2778⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4004 u8 8) u72 72),(R Z7734 u98 98),(R Z695 u16 16)⟩,⟨(R u124 Z1457 124),(R (R Z4826 u8 8) u72 72),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2243,Z5754,Z2243,Z2243⟩,⟨Z3011,Z6586,Z3011,Z3011⟩⟩,⟨⟨Z962,Z4247,Z962,Z962⟩,⟨(R u93 Z1594 93),Z5088,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2364 109),Z6022,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3211,Z6801,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z255,Z3585,Z7208,Z255⟩,⟨Z1187,(R Z4560 u103 103),Z1187,Z1187⟩,⟨(R u109 Z1905 109),Z5342,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z6228,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3829,Z7534,(R Z511 u76 76)⟩,⟨Z1374,(R (R Z4770 u8 8) u72 72),Z1374,Z1374⟩,⟨Z2144,(R Z5543 u103 103),Z2144,Z2144⟩,⟨Z2807,Z6436,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4023 u8 8) u72 72),(R Z7755 u98 98),(R u80 Z759 80)⟩,⟨(R u93 Z1490 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2276 124),Z5816,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3033 124),Z6622,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u24 Z996 24),Z4294,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),Z6072,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3306 128),Z6849,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41486 ok41486)
