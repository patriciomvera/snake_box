import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s36681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 891803994274971686) (lf 57349)) (node (lf 1288081174635470862) (lf 963882476215304259) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 891787501600555016) (lf 1990887) (lf 1990887))) (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 2885984269) (lf 8264961079325340647440) (lf 2885984269) (lf 2885984269)) (node (lf 44535388921925) (lf 738675560435449868) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908905) (lf 8707691942095406694412) (lf 1908905) (lf 1908905))) (node (node (lf 87420906365063) (lf 810737553325326360) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857884217955877012) (lf 8265042148516679974936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 14496784472) (lf 16309215443) (lf 16309215443)) (node (lf 17114783975) (lf 130851816718356) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832446984211) (lf 864786796906020910) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548459) (lf 864791195288076342) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 972891879123910736) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 13959299120) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3211591) (lf 972891874627551280) (lf 1204363)) (node (lf 1351717) (lf 5829855753602429288464) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9371909859828724056118) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 8707502790911056789516) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (node (lf 91277957943850287122169894) (lf 9371954874934276915216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 698140415144149006) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941709) (lf 1062926486464200716) (lf 1941709) (lf 1941709))) (node (node (lf 44531361898505) (lf 1008889885857701912) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 1144006674933071902) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 1062939680268189732) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577667257) (lf 7969876226739257507860) (lf 16577667257) (lf 16577667257))) (node (node (lf 7895918115861830975622) (lf 878301994975412276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523358271) (lf 1008923975550238806) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 118760409858116) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 891820486949388356) (lf 4630814725)) (node (lf 127005338443943) (lf 7526983229984559317008) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125765) (lf 9371954905720602493000) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 90169349013516) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 107213659176976) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 918826693161484312) (lf 1466419) (lf 1466419)) (node (lf 7449862215) (lf 9933119508) (lf 7449862215) (lf 7449862215)) (node (lf 15906709713) (lf 130851414065166) (lf 15906709713) (lf 15906709713))) (node (node (lf 936828446616682632) (lf 878307491057238046) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558553) (lf 7084369466302363254814) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415303) (lf 108862053597232) (lf 135804250415303) (lf 135804250415303)) (node (lf 16376496316) (lf 118757322850326) (lf 16376496316) (lf 16376496316))) (node (node (lf 10330428896601853558792) (lf 864791188510081078) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325151) (lf 7379562416274619760686) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 675614719486377992) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 135253889826896) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 8560262136579375169606) (lf 4764803079)) (node (lf 128104447385737) (lf 7379481334988652527632) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013001) (lf 85221278351368) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 7305649320498383061004) (lf 15503777959) (lf 15503777959))) (node (node (lf 918813498284261508) (lf 918823943845543952) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864357) (lf 7896017195049270280216) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 882790749182656534) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007283) (lf 675621311187435540) (lf 2007283) (lf 2007283))) (node (node (lf 204821) (lf 107215269986368) (lf 204821) (lf 204821)) (node (lf 12953526453) (lf 8265105202209998159902) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 972885279906660420) (lf 53332287348761) (lf 53332287348761)) (node (lf 211114890608704) (lf 91270471270436) (lf 211114890608704) (lf 211114890608704))) (node (node (lf 972878684850667668) (lf 963877535526600768) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 614467) (lf 7379517383576880857140) (lf 614467) (lf 614467)) (node (lf 123709823844560) (lf 891787497708060680) (lf 123709823844560) (lf 123709823844560)) (node (lf 3522863) (lf 16509829238) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 936849882931986480) (lf 286739)) (node (lf 999886538786652302) (lf 1008918479804039244) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035945575462789314) (lf 7527136373262611120182) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 8560262102494514708488) (lf 1925315) (lf 1925315))) (node (node (lf 9739988966106397196292) (lf 3162487) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315169293) (lf 7896071233846752313360) (lf 7315169293) (lf 7315169293)) (node (lf 59928820162573) (lf 828747552983023628) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 8560172032700990390284) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 864774695634100248) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796951) (lf 9371864807339775852568) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973368901) (lf 15973179502) (lf 5973368901) (lf 5973368901)) (node (lf 16577781943) (lf 828743699055116308) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421443301523) (lf 900815587818102830) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 1144014372185554998) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1071975468972752984) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 15972810800) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3408201) (lf 118755846455344) (lf 1597587)) (node (lf 125906229436549) (lf 7084234350616960499728) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852101) (lf 8265042170506912530496) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 666609713886167052) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384938639) (lf 6715326495137909162008) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 85221681004558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538450182190) (lf 82472901722126) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 44533509398541) (lf 1144021517937393688) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669479) (lf 7379481342685233922078) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 828753601303609382) (lf 47834326425623) (lf 47834326425623)) (node (lf 15638143161) (lf 882786899415564308) (lf 15638143161) (lf 15638143161))) (node (node (lf 7896026205551422750854) (lf 900818892459933748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 7084360467899201519662) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 666607514862911496) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 135253084520516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 936856483223175236) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 783718703803252752) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035271) (lf 9371954913417183887446) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 107761535320076) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 878297594512916496) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 6641611576436974796824) (lf 12148170899) (lf 12148170899)) (node (lf 12322848423588385046542) (lf 882790749048438804) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15973843152) (lf 747675606690611214) (lf 15973843152) (lf 15973843152))) (node (node (lf 1204243) (lf 918841536971112478) (lf 1204243) (lf 1204243)) (node (lf 1405158271937314840) (lf 8264961087021922041886) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804116066455) (lf 130852286480432) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 10067378198) (lf 2089087) (lf 2089087))) (node (node (lf 84122774184073) (lf 918834390481076278) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047669808) (lf 9371810776238875213870) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 70925010280529) (lf 108860778528776) (lf 70925010280529) (lf 70925010280529)) (node (lf 3227943) (lf 135254426697816) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 8560262142076933308496) (lf 2617434119)) (node (lf 1044928033423917192) (lf 9371729694952907980816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7969930299079227113608) (lf 936833943771676680) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 197919140266084) (lf 7305658327697637818380) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112159850864772) (lf 963849490866397200) (lf 112159850864772) (lf 112159850864772)) (node (lf 11363716797751741530132) (lf 7379517368183718068248) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 114912724066449) (lf 1044920335768289302) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007221) (lf 8559964871516177481748) (lf 2007221) (lf 2007221))) (node (node (lf 99516071190661) (lf 112163273637964) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288604825) (lf 819750800967778350) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973286937) (lf 1107993270875504708) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 129753378816036) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 1144019866924638272) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 7379562419573154644020) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 7231952413996934955016) (lf 942183) (lf 942183)) (node (lf 3375413) (lf 8560172045895129923620) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 936856480001851440) (lf 1138821)) (node (lf 303139) (lf 1008923970718318627) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 7527172402059630149686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1071931486695702536) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143287027277830) (lf 3309943) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351139265060569100) (lf 7896107262643771342864) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 12249124497688531386380) (lf 936833944040112140) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1071986469458493610) (lf 7969885229540465754124) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 783713206245908618) (lf 900803493190197272) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424767508519) (lf 783718704742776862) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852302357) (lf 1048699) (lf 7852302357) (lf 7852302357)) (node (lf 140204310192311) (lf 1071938082557001748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171548823) (lf 963865983540813870) (lf 118208171548823) (lf 118208171548823)) (node (lf 855787295240175770) (lf 1008911880922333248) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827019) (lf 1099009161364930670) (lf 1827019) (lf 1827019)) (node (lf 3522833) (lf 108863999754296) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 7674737348549831868472) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 8264825971336519286800) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166948361) (lf 9371864829330008408128) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 7674512144379207122956) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261243017) (lf 734170311808974864) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176664260750) (lf 7895918115857467949080) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436432455) (lf 936833944174329870) (lf 5436432455) (lf 5436432455)) (node (lf 16040911023) (lf 91268994875406) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389090457605750796) (lf 783713201077731358) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076653869361651925158) (lf 9371729702649489375262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 972868789379727398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019664322756792) (lf 8560226080294565445652) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 48929945346069) (lf 963869287243235380) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575599) (lf 8264952088618760306734) (lf 12953575599) (lf 12953575599)) (node (lf 1040479) (lf 7969660047360073564168) (lf 1040479) (lf 1040479)) (node (lf 3522845) (lf 127556637229126) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3473751) (lf 972885280242204740) (lf 11074183301)) (node (lf 101716168335525) (lf 900812294115098640) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 130852286586990) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 127552744914956) (lf 16577798375) (lf 16577798375))) (node (node (lf 139277) (lf 819734301515366416) (lf 139277) (lf 139277)) (node (lf 16308920467) (lf 7527055291976643887128) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 972862741596012564) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 7674737325460087685134) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 1008913529518686238) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 8265006123018195828766) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076770979996205891734) (lf 891813891691561016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457138711704186097745982) (lf 7305793441184017317910) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119307280507017) (lf 1008913531129298998) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115624304824) (lf 9371846805035894243374) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585337444088922192) (lf 134149546344456) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3391789) (lf 135255500439656) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 9003056057440805912656) (lf 10134560903)) (node (lf 1400875) (lf 7527082309176361648144) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 1098963530357309448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 197919140249672) (lf 882782497342357516) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 25840603766799) (lf 1143993478645571600) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 9371765728147973521432) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 11006861348) (lf 15101206729) (lf 15101206729)) (node (lf 69826975031351) (lf 9932505108) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 810731505810817156) (lf 123158389915744) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7084382990303170461848) (lf 963865989043896366) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101272279) (lf 972886381565771846) (lf 15101272279) (lf 15101272279)) (node (lf 3482023) (lf 101166210285606) (lf 3482023) (lf 3482023))) (node (node (lf 19059081228) (lf 918844288233209928) (lf 19059081228) (lf 19059081228)) (node (lf 5167947781) (lf 9371810779537410097204) (lf 5167947781) (lf 5167947781)) (node (lf 942147) (lf 7305793433487435923464) (lf 942147) (lf 942147)) (node (lf 3408183) (lf 891802894763343908) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 936857579513495600) (lf 1138823)) (node (lf 1351843) (lf 1144031961552699459) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 7896125297933001785398) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 6051171644292049518604) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026184060967) (lf 8265060158517142978576) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 1098963530625744908) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 9002947933666353479692) (lf 15906726093) (lf 15906726093))) (node (node (lf 9346855575561) (lf 918841536568459288) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307581975) (lf 900812295054622750) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531287650483863572) (lf 882795697320525860) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 16577896665) (lf 8560117993903508357140) (lf 16577896665) (lf 16577896665))) (node (node (lf 118208171532435) (lf 1144009973803499566) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 1144024267790205000) (lf 1564735) (lf 1564735)) (node (lf 999920077649821850) (lf 76974940848136) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3211543) (lf 135252279214136) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 7674737355146901635140) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 6641539514444890226704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 8265060189303468556360) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 82472767504396) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793297612932) (lf 711647910458277904) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719377) (lf 810740302104395800) (lf 3288719377) (lf 3288719377)) (node (lf 7449747471) (lf 1098963530759962638) (lf 7449747471) (lf 7449747471)) (node (lf 1144045712696983726) (lf 114358739402766) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114908697059465) (lf 878300893987373086) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 7527082316872943042590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 1107976778201088038) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007731) (lf 10066722838) (lf 1007731) (lf 1007731))) (node (node (lf 31337759285257) (lf 1008913530995081268) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292319) (lf 7527091332868290822190) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 666607520231620616) (lf 17114603743) (lf 17114603743)) (node (lf 3473695) (lf 13288603718) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3391835) (lf 7969930297422576746566) (lf 1105927)) (node (lf 128105521160359) (lf 1144006673993547792) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 698140414741495816) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 135249326424076) (lf 16040911047) (lf 16040911047))) (node (node (lf 630797) (lf 900809545336029200) (lf 630797) (lf 630797)) (node (lf 31339638579221) (lf 6715425574329711493144) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223433) (lf 10067337238) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 972855593428254734) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 107214062026798) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 9371846796239801221150) (lf 12416639145) (lf 12416639145)) (node (lf 6510288983) (lf 891820488761327684) (lf 6510288983) (lf 6510288983)) (node (lf 140204243140798) (lf 7674737329858134196246) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 119309428007061) (lf 900827140743299136) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953551032) (lf 8265105211006091182126) (lf 12953551032) (lf 12953551032)) (node (lf 1013431976714764496) (lf 7969741112153366380552) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359023) (lf 135255903092846) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3228009) (lf 1062968267906056280) (lf 11208351879)) (node (lf 1053937981793255562) (lf 7084369458605781860368) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772262603) (lf 666609718919331852) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 1044912086343614476) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154370575) (lf 878288798956634136) (lf 3154370575) (lf 3154370575)) (node (lf 6936804533563976614036) (lf 8265006119719660945432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008921229187940496) (lf 12349300792) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13798732086115580952630) (lf 114359142055956) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 30238650343447) (lf 810743601377476654) (lf 30238650343447) (lf 30238650343447)) (node (lf 417835) (lf 900818892795478068) (lf 417835) (lf 417835)) (node (lf 15101272265) (lf 1071965573368102982) (lf 15101272265) (lf 15101272265)) (node (lf 3178761) (lf 11141120038) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 9371846808334429126708) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925349) (lf 882780302345797640) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 1107976775717486630) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 8560262118987189125158) (lf 548869)) (node (lf 10551960982613777367054) (lf 963882483530252364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5839069255) (lf 9371909858729212428340) (lf 5839069255) (lf 5839069255)) (node (lf 1892547) (lf 7969930263337716285448) (lf 1892547) (lf 1892547))) (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 3288637453) (lf 9371765723749927010320) (lf 3288637453) (lf 3288637453)) (node (lf 59928551710789) (lf 747682759690207244) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638012073) (lf 7305793435686459179020) (lf 15638012073) (lf 15638012073))) (node (node (lf 96216999387271) (lf 810731500307120152) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424645268) (lf 9371846792941266337816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 14496522328) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 134150351650836) (lf 17114783959) (lf 17114783959))) (node (node (lf 47832447049751) (lf 864786790463569966) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 918834390816620598) (lf 1548443) (lf 1548443)) (node (lf 1007699) (lf 1044949473161969744) (lf 1007699) (lf 1007699)) (node (lf 3326217) (lf 14496235568) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1044949469739221040) (lf 1335435)) (node (lf 10773348927598900822020) (lf 756688309945827344) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 9371954895824997842998) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 5534689831825006821388) (lf 6778560549) (lf 6778560549))) (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (node (lf 91277957943850287122169870) (lf 756691609017630744) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 10403037198) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 5534689832924518449166) (lf 15906676941) (lf 15906676941))) (node (node (lf 44533509398543) (lf 1008913529116033048) (lf 44533509398543) (lf 44533509398543)) (node (lf 101717107957911) (lf 6641611579735509680158) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 1071946881670430756) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580633) (lf 8560172037099036901396) (lf 16443580633) (lf 16443580633))) (node (node (lf 7896026205551489900690) (lf 864790095440904244) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309039) (lf 1144031964371599446) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 81372987424776) (lf 6510338135) (lf 6510338135)) (node (lf 3408153) (lf 127556503011396) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 7969930296323065118788) (lf 9463472261)) (node (lf 127005875314855) (lf 7895918111459421437968) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147973) (lf 8265105227498765598796) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 91268860657676) (lf 7986864231) (lf 7986864231))) (node (node (lf 9814001136676590682123) (lf 783705503086960656) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 3691421747) (lf 963862689435271192) (lf 3691421747) (lf 3691421747)) (node (lf 6375923727) (lf 747682760227078164) (lf 6375923727) (lf 6375923727)) (node (lf 130857723298000) (lf 135249460641806) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114358941237388) (lf 900806791725080606) (lf 114358941237388) (lf 114358941237388)) (node (lf 35737953542169) (lf 7379517371482252951582) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 114359611818032) (lf 119311441649815) (lf 119311441649815)) (node (lf 16376365244) (lf 130851950936086) (lf 16376365244) (lf 16376365244))) (node (node (lf 10330573011789929414664) (lf 878307492667850806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9371810785588483047582) (lf 7527136368864564609070) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621446814) (lf 9127198728) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3309861) (lf 13959692368) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 972886379753832518) (lf 1543626759)) (node (lf 128105521160329) (lf 7527055287578597376016) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 828747552714588168) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 8707601870102859120652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918813498284261508) (lf 918813493921603600) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864341) (lf 8264952076524132401176) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 891797948437413910) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662517) (lf 7231799298206673846292) (lf 16443662517) (lf 16443662517))) (node (node (lf 3556974613) (lf 109962438402120) (lf 3556974613) (lf 3556974613)) (node (lf 101716973658265) (lf 9371909846634584522782) (lf 101716973658265) (lf 101716973658265)) (node (lf 48934106505241) (lf 1044942876092203076) (lf 48934106505241) (lf 48934106505241)) (node (lf 211114890362944) (lf 11006246948) (lf 211114890362944) (lf 211114890362944))) (node (node (lf 7969822186296669536392) (lf 1008911880586788928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 680003) (lf 7527091336166825705524) (lf 680003) (lf 680003)) (node (lf 843877) (lf 972852292208689160) (lf 843877) (lf 843877)) (node (lf 3178801) (lf 972867685371478052) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 972878680487821360) (lf 548883)) (node (lf 999903581552459926) (lf 1144026466477916236) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 963880284776317062) (lf 7896071254737473241142) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 9076770936559321677832) (lf 1925283) (lf 1925283))) (node (node (lf 79791760533807327459983364) (lf 3211639) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279309082636) (lf 8265006115321614434320) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 59928551661581) (lf 828739305504964620) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 8707745985290935238668) (lf 15906726091) (lf 15906726091))) (node (node (lf 6420178585566483398790) (lf 864774695835664408) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508531) (lf 8265105198911463276568) (lf 65424767508531) (lf 65424767508531)) (node (lf 7852417093) (lf 16510050422) (lf 7852417093) (lf 7852417093)) (node (lf 16577650871) (lf 882786895388868628) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 900827139535339566) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 900825489865244736) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 118755846742104) (lf 1810635) (lf 1810635)) (node (lf 3375377) (lf 16509747248) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7305793459875714990136) (lf 7158066364012550996100)) (node (lf 810740302977712260) (lf 7379382255796850196496) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 57729796874309) (lf 9371846814931498893376) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 6789068428839538032652) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001391241) (lf 3178881) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780147877691534) (lf 7084261376612771282968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132620) (lf 828747553117241358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718443) (lf 675618012652552206) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398537) (lf 92369916772382) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505322647) (lf 7527055295275178770462) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003799) (lf 882796796832153638) (lf 65426781003799) (lf 65426781003799)) (node (lf 135256306680024) (lf 7674737328758622568468) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1253401) (lf 900818886352986164) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 7379508373079091216430) (lf 8523341871) (lf 8523341871)) (node (lf 778327) (lf 6789068426640514777096) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 13154385988) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 8560262135479863541828) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 810740301567524880) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614601) (lf 85221681618958) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 108861046964236) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 810737552788455440) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 6715398552731947221016) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407054862) (lf 891797948303196180) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15973810384) (lf 828740400520232974) (lf 15973810384) (lf 15973810384))) (node (node (lf 1543675923) (lf 963857187447791646) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 7379562407478526738462) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571270) (lf 134150821412912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70927023792239) (lf 747680004737122326) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 101715094462613) (lf 918841538581725238) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441222253865320504) (lf 7527172397661583638574) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 12987084341976450662480) (lf 114358336749576) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3309863) (lf 14496563288) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 8707836094666878156880) (lf 4764917767)) (node (lf 8560118005452542083208) (lf 6715425569931664982032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 972862740790706184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621353597059760200) (lf 8707610877302113878028) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1171471) (lf 963877532305375248) (lf 1171471) (lf 1171471)) (node (lf 11363716796102272647188) (lf 7527091320773662916632) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101206733) (lf 1071941933532561430) (lf 15101206733) (lf 15101206733)) (node (lf 16443547829) (lf 9076473705580984451092) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 117659019165763) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953526441) (lf 864786797241565230) (lf 12953526441) (lf 12953526441)) (node (lf 53332287234073) (lf 107762542444612) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 135250937036836) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 1144021520621748288) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 7527136372163099492404) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 7305739390291907379208) (lf 843843) (lf 843843)) (node (lf 3391797) (lf 882795695508586532) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 972885277557686320) (lf 1204357)) (node (lf 319523) (lf 1008923970718318659) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 7896107283534492270646) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1098953084459974664) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143287027277828) (lf 3342711) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433647) (lf 8265042144118633463824) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 972862741059141644) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941613) (lf 8707754992490189996044) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 900827138058944536) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424767508503) (lf 810740302507048990) (lf 65424767508503) (lf 65424767508503)) (node (lf 1531287650886631492) (lf 747687708499165220) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 135805189939383) (lf 1107966880112836628) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615582834823) (lf 1008901980485607470) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559221) (lf 1144019869743693888) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 1108016360619688046) (lf 1826971) (lf 1826971)) (node (lf 3490067) (lf 118759604551736) (lf 3490067) (lf 3490067)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 8560181064089500958776) (lf 2483101701)) (node (lf 1026919682161262724) (lf 9371630615761105649680) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 8265105220901695832128) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 7969660049559096819724) (lf 16443547845) (lf 16443547845))) (node (node (lf 6198790635083801870468) (lf 684626312694005776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176664227982) (lf 8264852997332330070040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449747531) (lf 972862741193359374) (lf 7449747531) (lf 7449747531)) (node (lf 17114718383) (lf 9529851918) (lf 17114718383) (lf 17114718383))) (node (node (lf 10035389090457605734408) (lf 878297595452440606) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9076653869361651925142) (lf 6715425577628246376478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 1044926383417786406) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135255501242552) (lf 8560262109091584475156) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 31337759301641) (lf 963869282075697204) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575583) (lf 9371756733043346669614) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 8559955857719852957704) (lf 778271) (lf 778271)) (node (lf 3359007) (lf 130855172161606) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 9076843027138708570180) (lf 13221666949)) (node (lf 92919941079177) (lf 918826692624613392) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013061) (lf 698134917183275016) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 129751768203276) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167521805) (lf 864780748316999696) (lf 5167521805) (lf 5167521805)) (node (lf 8929043885775664726162) (lf 7895990173451506008088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 1044920335634071572) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 7969930266636251168782) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 1144001175226966046) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 9371810767442782191646) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061472918) (lf 936849887965347896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457101795695841518534718) (lf 7674728322658879438870) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 119309428007063) (lf 1144014371850010678) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115624304824) (lf 7896125293534955274286) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585337444088873040) (lf 135249057988616) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3457325) (lf 15570305128) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 9076843033735778336848) (lf 11208302727)) (node (lf 385067) (lf 7896017190651223769104) (lf 385067) (lf 385067)) (node (lf 1663051) (lf 1107970729612066824) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 891789696731316236) (lf 1908967) (lf 1908967))) (node (node (lf 2080514063) (lf 1144021517400522768) (lf 2080514063) (lf 2080514063)) (node (lf 134702591025301) (lf 7379562404179991855128) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085524113) (lf 11141341222) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798732086116386390070) (lf 101165002326036) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 98966046916740) (lf 139649252352126) (lf 98966046916740) (lf 98966046916740)) (node (lf 516147) (lf 1008901985317683246) (lf 516147) (lf 516147)) (node (lf 14564384969) (lf 972886379418288198) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 114360350015526) (lf 3514795) (lf 3514795))) (node (node (lf 2326548) (lf 963880282359513160) (lf 2326548) (lf 2326548)) (node (lf 97926681079912863791333380) (lf 7527172400960118521908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942115) (lf 7674728314962298044424) (lf 942115) (lf 942115)) (node (lf 3424567) (lf 8560262117887677497380) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 972886377069330480) (lf 1204359)) (node (lf 1368227) (lf 1144031966183538774) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 8265060179407863906358) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 639588116121894924) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060943) (lf 9371864802941729341456) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 1107970729880502284) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 8560262104693537964044) (lf 15906726093) (lf 15906726093))) (node (node (lf 26939175854093) (lf 963859940656201752) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633159703) (lf 918826693564137502) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531287650886516756) (lf 891802896575283236) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 16577896633) (lf 828743703887020052) (lf 16577896633) (lf 16577896633))) (node (node (lf 100615985488007) (lf 1144009971319988270) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 963882481718313036) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 7969624018563054534664) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 12349079608) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 7969885260326791331908) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 6715326490739862650896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 9371864833728054919240) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 675616913140924428) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399558) (lf 878288798419763216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622097) (lf 819747501359153176) (lf 35737416622097) (lf 35737416622097)) (node (lf 7449698375) (lf 1107970730014720014) (lf 7449698375) (lf 7449698375)) (node (lf 16040960233) (lf 118756785979406) (lf 16040960233) (lf 16040960233))) (node (node (lf 114908697043081) (lf 819741998096760862) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 91269868027942) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007723) (lf 101165136543766) (lf 1007723) (lf 1007723))) (node (node (lf 48929945329673) (lf 1144013272338382900) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325175) (lf 7896026214343152943150) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 82472499068936) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 118761215164496) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 8560226107782356140102) (lf 1006706695)) (node (lf 128104447402121) (lf 6641611572038928285712) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 10402988040) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 9396289548) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787531) (lf 900799095143686160) (lf 112709673787531) (lf 112709673787531)) (node (lf 29140480991253) (lf 7084360455804573614104) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 738675561106538518) (lf 5436416017) (lf 5436416017)) (node (lf 1108019665060905138) (lf 82473304375316) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 3556941843) (lf 98967322124340) (lf 3556941843) (lf 3556941843)) (node (lf 12416639129) (lf 7896125284738862252062) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 891820486613844036) (lf 5973401673) (lf 5973401673)) (node (lf 140203706269886) (lf 8560181045397803286550) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 119309428007049) (lf 918839888039215168) (lf 119309428007049) (lf 119309428007049)) (node (lf 1597507) (lf 9371909855430677545006) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 747672313524437000) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408175) (lf 15972958318) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 1098997064925085784) (lf 13355835527)) (node (lf 3288686629) (lf 7379517363785671557136) (lf 3288686629) (lf 3288686629)) (node (lf 13758980235) (lf 698140415009931276) (lf 13758980235) (lf 13758980235)) (node (lf 1908965) (lf 1062926485121531916) (lf 1908965) (lf 1908965))) (node (node (lf 81604190059559036492267526) (lf 783709901133471768) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 9371810764144247308312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 13154607172) (lf 1728595) (lf 1728595)) (node (lf 17114783987) (lf 118757188632596) (lf 17114783987) (lf 17114783987))) (node (node (lf 47830836387863) (lf 810743594935025710) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414197357364789290) (lf 918833291304992820) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 15101272217) (lf 1098987171132375110) (lf 15101272217) (lf 15101272217)) (node (lf 3211529) (lf 12348489776) (lf 3211529) (lf 3211529))) (node (node (lf 1288063580368977934) (lf 1144024264971190339) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412634141899923931268) (lf 7896125296833490157620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 7674737322161552801800) (lf 1990885) (lf 1990885)) (node (lf 3277113) (lf 7969876236634862157862) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 8781623047872106397734) (lf 155655)) (node (lf 105014031999119) (lf 1008918477656555596) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217821732469624815622) (lf 9371954894725486215220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 8560226073697495678984) (lf 1892515) (lf 1892515))) (node (node (lf 40133315338247) (lf 3482023) (lf 40133315338247) (lf 40133315338247)) (node (lf 7315267621) (lf 7379562399781945344016) (lf 7315267621) (lf 7315267621)) (node (lf 59928820162629) (lf 85221546786828) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638012073) (lf 7674728317161321299980) (lf 15638012073) (lf 15638012073))) (node (node (lf 96217938927759) (lf 819738699561877528) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 7896125281440327368728) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 15570526312) (lf 16309182611) (lf 16309182611)) (node (lf 17114783927) (lf 135249863294996) (lf 17114783927) (lf 17114783927))) (node (node (lf 84022336846697872777953286) (lf 878307492130979886) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564851) (lf 963870387090407478) (lf 1564851) (lf 1564851)) (node (lf 1558312547588390986) (lf 1071971070926241872) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 3457291) (lf 15570108464) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1044953867785797680) (lf 1597579)) (node (lf 99517145063557) (lf 6420151563962208682000) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964745) (lf 7527172407557188288576) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 81373255860236) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325701) (lf 3473791) (lf 92919001325701) (lf 92919001325701)) (node (lf 91277957943850287122137102) (lf 6420178589958019465240) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132676) (lf 738675560569667598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 81373390077966) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 1144003925751349272) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015777091751) (lf 6715398556030482104350) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 90170356400164) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443580601) (lf 8781532965983954173972) (lf 16443580601) (lf 16443580601))) (node (node (lf 7896026202252887867526) (lf 864790088998453300) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309023) (lf 1144037461929738336) (lf 4228309023) (lf 4228309023)) (node (lf 794719) (lf 6051198663690790535176) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 130855037943876) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 8560226106682844512324) (lf 10000343173)) (node (lf 100617059360903) (lf 8264852992934283558928) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 9371909871923351961676) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 9395634188) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 783715955024183312) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 1008898685709058072) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7449665551) (lf 85222083657748) (lf 7449665551) (lf 7449665551)) (node (lf 15973843176) (lf 9530507278) (lf 15973843176) (lf 15973843176))) (node (node (lf 114358941237384) (lf 900827138461597726) (lf 114358941237384) (lf 114358941237384)) (node (lf 1405154423445291032) (lf 7527091324072197799966) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804250415255) (lf 118757658394672) (lf 135804250415255) (lf 135804250415255)) (node (lf 15839494332) (lf 134150485868566) (lf 15839494332) (lf 15839494332))) (node (node (lf 10330573028832560988180) (lf 900819985864613942) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 101164197019656) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 127557845188696) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 9076843028238220197958) (lf 2617368583)) (node (lf 828755251310133384) (lf 7895990169053459496976) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906121) (lf 882790748243132424) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 747674507178983436) (lf 1908841) (lf 1908841))) (node (node (lf 112159850864778) (lf 918841536031588368) (lf 112159850864778) (lf 112159850864778)) (node (lf 64324987297813) (lf 9371756720948718764056) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 936833944711200790) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662517) (lf 7305586274501646270484) (lf 16443662517) (lf 16443662517))) (node (node (lf 434197) (lf 109964250382408) (lf 434197) (lf 434197)) (node (lf 12416622761) (lf 9371954882630858309662) (lf 12416622761) (lf 12416622761)) (node (lf 6510288969) (lf 1071964473856475204) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 107763145932836) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667656) (lf 1008911876090257472) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1614019) (lf 8264961099116549947444) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 1044909887320358920) (lf 827459) (lf 827459)) (node (lf 3244337) (lf 7305793448880598712356) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 1107986671322202160) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 1144026463994478659) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035937878814244998) (lf 8265006136212335362102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 972852294893371400) (lf 1990851) (lf 1990851))) (node (node (lf 9740205138888510980100) (lf 3228023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351139265060618252) (lf 9371810759746200797200) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 12249124497688531386436) (lf 882790748511567884) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943819) (lf 882782501369053196) (lf 16040943819) (lf 16040943819))) (node (node (lf 711647915559436422) (lf 878307490654584856) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638441930791) (lf 9371909843336049639448) (lf 34638441930791) (lf 34638441930791)) (node (lf 7852466245) (lf 16509788278) (lf 7852466245) (lf 7852466245)) (node (lf 140204310421687) (lf 972858889278455828) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 87421443301511) (lf 918829992434565166) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466523) (lf 918839888374759488) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1071984265065775208) (lf 1810587) (lf 1810587)) (node (lf 3408145) (lf 1048624) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3375437) (lf 7674728341350577111096) (lf 1089541)) (node (lf 1026919682362613922) (lf 7526956208386795044880) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 44535120437257) (lf 7896125303430559924288) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 7231790286609372577804) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 3211649) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176664260774) (lf 7379409281792660979736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 882790748645785614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 7674521152677973508110) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035244958226898321416) (lf 107213659291678) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135801968320663) (lf 7895990176750040891422) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 891803996086911014) (lf 52232641372183) (lf 52232641372183)) (node (lf 135256306679992) (lf 7969885233938512265236) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 13745439023113) (lf 918833290969448500) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 7527082325669036064814) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 7231790284410349322248) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 114362497499206) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 8707836088069808390212) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 819747500822282256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906183) (lf 90170356359204) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 114358605185036) (lf 6912794663) (lf 6912794663))) (node (node (lf 106507) (lf 810727102260609040) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 7084333434206809341976) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879407022094) (lf 891794098334777364) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15839592656) (lf 8560172033800502018062) (lf 15839592656) (lf 15839592656))) (node (node (lf 3422740499) (lf 963877533244899358) (lf 3422740499) (lf 3422740499)) (node (lf 101717107974297) (lf 7527136360068471586846) (lf 101717107974297) (lf 101717107974297)) (node (lf 8191327264458147414166) (lf 135250333057072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186634747998) (lf 828744798566744086) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 119307280507029) (lf 963870381587324982) (lf 119307280507029) (lf 119307280507029)) (node (lf 1441222253865320496) (lf 7896107279136445759534) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 1585320401457315920) (lf 118756383326216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 130857453863016) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 8781623070961850581072) (lf 4765048839)) (node (lf 1044936279962468488) (lf 7084360451406527102992) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262138234951729288) (lf 1044920334828765192) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621353597059760200) (lf 747674512547692556) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1140973579) (lf 1008913528579162128) (lf 1140973579) (lf 1140973579)) (node (lf 11363716797751741415444) (lf 7896026202248525037592) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709085556881) (lf 1098963531296833558) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443547829) (lf 90169885884436) (lf 16443547829) (lf 16443547829))) (node (node (lf 83572884127876) (lf 117660831776854) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953526425) (lf 900815594260594734) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210438467608) (lf 107760730464324) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260675) (lf 11006902308) (lf 3260675) (lf 3260675))) (node (node (lf 1269899) (lf 918844280247222307) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 7896071253637961613364) (lf 1613893) (lf 1613893)) (node (lf 843811) (lf 7674674271766769500168) (lf 843811) (lf 843811)) (node (lf 3424565) (lf 7969885242734605287460) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1044942872669356080) (lf 1335429)) (node (lf 352291) (lf 1008923977362178134) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 8265042165009354391606) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 5460875833932270125068) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189349415) (lf 9371846788543219826704) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531337228) (lf 1044920335097200652) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1639370194860933196) (lf 891789700623810572) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 783713206178758790) (lf 918823944382414872) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 30239992635415) (lf 819747501761806366) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531272257321074708) (lf 90170355744804) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 9372058511608756486326) (lf 81372450783252) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782161559) (lf 1008913530592428078) (lf 118209782161559) (lf 118209782161559)) (node (lf 1581245) (lf 918844286421270600) (lf 1581245) (lf 1581245)) (node (lf 1728667) (lf 5460866824533992112136) (lf 1728667) (lf 1728667)) (node (lf 3522835) (lf 127555697705016) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 8560226100085774745656) (lf 4630585349)) (node (lf 1368103) (lf 756691608480759824) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 9371909865326282195008) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 8559955859918876213260) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 878285499884830736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959233624260750) (lf 9371657641756916432920) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747527) (lf 1044920335231418382) (lf 7449747527) (lf 7449747527)) (node (lf 140203773485231) (lf 101164599672846) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 79724190736521) (lf 810737553727979550) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 7084360459103108497438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 1071947981182058534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134155989614776) (lf 972858891963138068) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 48929945346057) (lf 963877534721294388) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114341567) (lf 7084369475098456277038) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 9002677715489687502856) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 134153707094086) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 1062957272789778500) (lf 13221798021)) (node (lf 128104447402149) (lf 963862688898400272) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 698136016694919176) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 130851279847436) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167521805) (lf 864770297789153296) (lf 5167521805) (lf 5167521805)) (node (lf 1482805) (lf 8264925054926368129048) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 1044916485665652756) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 9076734911060837531662) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 1144021518340046878) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 7527172388865490616350) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 972878684984377400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204243271902) (lf 8560172038198548529174) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 101715094446217) (lf 1144014369366499382) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953567420) (lf 8265060175009817395246) (lf 12953567420) (lf 12953567420)) (node (lf 123710025179345) (lf 9127854088) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506477) (lf 135255768875116) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 1098992666878574672) (lf 13355786375)) (node (lf 11745452171) (lf 8264952072126085890064) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 698136016963354636) (lf 630859) (lf 630859)) (node (lf 15638257865) (lf 936825693676109836) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154255887) (lf 734173610880778264) (lf 3154255887) (lf 3154255887)) (node (lf 103915996881045) (lf 7527136356769936703512) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027399313) (lf 1269808) (lf 14027399313) (lf 14027399313)) (node (lf 13798732086116386258998) (lf 107762072190996) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 98966248267908) (lf 139649252048963) (lf 98966248267908) (lf 98966248267908)) (node (lf 516139) (lf 1144009974139043886) (lf 516139) (lf 516139)) (node (lf 119311441666201) (lf 1044943975603830854) (lf 119311441666201) (lf 119311441666201)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567))) (node (node (lf 2326540) (lf 963880277192015939) (lf 2326540) (lf 2326540)) (node (lf 125907840344261) (lf 7896107282434980642868) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 7969876220142187741192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473719) (lf 972867688056160292) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1044943972181000240) (lf 1335431)) (node (lf 1400995) (lf 1144037459110920259) (lf 1400995) (lf 1400995)) (node (lf 48933703852103) (lf 9371864823832450269238) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 7231763265011608305676) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 8265105194513416765456) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 85221547442188) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 8707836057283482812428) (lf 1941733) (lf 1941733))) (node (node (lf 44531361898509) (lf 963853888912908312) (lf 44531361898509) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 963862689837924382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 972867689868099620) (lf 1761367) (lf 1761367)) (node (lf 16577798361) (lf 7305793440084505690132) (lf 16577798361) (lf 16577798361))) (node (node (lf 118209782210711) (lf 819754099167117364) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 1008918477992099916) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 78074452492296) (lf 1843421) (lf 1843421)) (node (lf 3293463) (lf 108864805060676) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 8560181070686570725444) (lf 2483200005)) (node (lf 100617059377319) (lf 7084261372214724771856) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135164195684672269221896) (lf 8265105225299742343240) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986815079) (lf 7231799293808627335180) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379454317793767399556) (lf 92369916657680) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4362477585) (lf 864783497632940056) (lf 4362477585) (lf 4362477585)) (node (lf 5033746447) (lf 698140415546802196) (lf 5033746447) (lf 5033746447)) (node (lf 16040960209) (lf 127552879132686) (lf 16040960209) (lf 16040960209))) (node (node (lf 79724123619464) (lf 878301993499017246) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558581) (lf 8264952079822667284510) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 101163324604464) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443613373) (lf 108861718052886) (lf 16443613373) (lf 16443613373))) (node (node (lf 48932092846101) (lf 1144013269854871604) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 7231799291609604079624) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 127557308317776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3473755) (lf 9076734941847163109446) (lf 1543577607)) (node (lf 101716168319113) (lf 6715398548333900709904) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 738675560167014408) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 6125057699778824273932) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 900827137522073616) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412517) (lf 7379508360984463310872) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223377) (lf 747682760361295894) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 6051207677487115059220) (lf 2007157) (lf 2007157))) (node (node (lf 172051) (lf 100066833752118) (lf 172051) (lf 172051)) (node (lf 106115288703145) (lf 8265060166213724373022) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973401625) (lf 936856485035114564) (lf 5973401625) (lf 5973401625)) (node (lf 1148553160883421374) (lf 8560226081394077073430) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 828746454143238280) (lf 918841539252813888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 9371954891426951331886) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 828737101985349640) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 135256305746036) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 1099008060041363564) (lf 11208417415)) (node (lf 3288686605) (lf 7527091316375616405520) (lf 3288686605) (lf 3288686605)) (node (lf 1053954476615417994) (lf 10403020812) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241481) (lf 1107962482066325516) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365067) (lf 783715955561054232) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759956) (lf 7527172385566955733016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 712787) (lf 13288824902) (lf 712787) (lf 712787)) (node (lf 16577880279) (lf 127553281785876) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832447000599) (lf 819750800632234030) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 1008905283852566580) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 1107994370387132486) (lf 14564270233) (lf 14564270233)) (node (lf 3227913) (lf 13153894448) (lf 3227913) (lf 3227913))) (node (node (lf 1288081172555022350) (lf 1144024269602144328) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1026930679425286276) (lf 8265060178308352278580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876163) (lf 7969885227341442498568) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 882796795020214310) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548871) (lf 3522875) (lf 972868787567788070) (lf 548871)) (node (lf 855771350710796430) (lf 1008918473160097859) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 118210990497927) (lf 7379562420672666271798) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 936823497874341896) (lf 1990891) (lf 1990891))) (node (node (lf 40133852274697) (lf 3195253) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315267597) (lf 7527136352371890192400) (lf 7315267597) (lf 7315267597)) (node (lf 44535388872717) (lf 76974068727820) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 7969876222341210996748) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 878301993096364056) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796967) (lf 8265060162915189489688) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089988771729391762) (lf 15838961772) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 9933160468) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 900815593925050414) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 1008906383364194358) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 1044953871208480856) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 15838576688) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3375433) (lf 1062968266563715120) (lf 1335443)) (node (lf 125906229469349) (lf 6641512492847125954576) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 7896107289032050409536) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 6051198665889813790732) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3506559) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971407) (lf 6641539518842936737816) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 747682759824424974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 666610813397794830) (lf 8523735087) (lf 8523735087))) (node (node (lf 44531361882121) (lf 1143997876692082712) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 7084333437505344225310) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 91269867372582) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443449529) (lf 9076680871163843870740) (lf 16443449529) (lf 16443449529))) (node (node (lf 7896026205551489900678) (lf 878307492533633076) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8523341879) (lf 6715425586424339398702) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 6124985639985762959368) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 134153572876356) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 9076734940747651481668) (lf 11074084997)) (node (lf 127005875364007) (lf 9371657637358869921808) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013063) (lf 9371954907919625748556) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927719) (lf 101164465455116) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 783705504496336912) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 1144006674530418712) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407054918) (lf 828747553519894548) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 130857723298000) (lf 738668407435853838) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114358941221000) (lf 918821190502998046) (lf 114358941221000) (lf 114358941221000)) (node (lf 1405158271937331224) (lf 7896026205547059920926) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 122609976533143) (lf 127553751547952) (lf 122609976533143) (lf 122609976533143)) (node (lf 134156258083004) (lf 135249997512726) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10330573028832560971784) (lf 900827140072210486) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 70922862534705) (lf 8265006131814288850990) (lf 70922862534705) (lf 70922862534705)) (node (lf 70925010329681) (lf 107761266884616) (lf 70925010329681) (lf 70925010329681)) (node (lf 3211559) (lf 130856380121176) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 1071965571556163654) (lf 4764852231)) (node (lf 1044936279962468516) (lf 8264925050528321617936) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443769540) (lf 891797947497889800) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621353597059760200) (lf 7231871351402665394188) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112159649513604) (lf 963859940119330832) (lf 112159649513604) (lf 112159649513604)) (node (lf 11363446580124630417428) (lf 7084369463003828371480) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14027432137) (lf 972862741730230294) (lf 14027432137) (lf 14027432137)) (node (lf 2007269) (lf 7674521155976508391444) (lf 2007269) (lf 2007269))) (node (node (lf 99516071190675) (lf 112161461657676) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 810743601713020974) (lf 12416622745) (lf 12416622745)) (node (lf 6510288921) (lf 1098986071620747332) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 114360215797796) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850651272) (lf 1008913531800387648) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630403) (lf 9371765743541136310324) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 74775381016584) (lf 827427) (lf 827427)) (node (lf 3195187) (lf 7969876235535350530084) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 891820483057057840) (lf 1106053)) (node (lf 8191210140077751713934) (lf 1144026468625399884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466154191170060422) (lf 9371810780636921724982) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1062924287440945160) (lf 1990819) (lf 1990819))) (node (node (lf 9740205143286557491204) (lf 3252619) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351139264657915916) (lf 7527172381168909221904) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 12248998395249496195084) (lf 891797947766325260) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040943787) (lf 7674737324360576057356) (lf 16040943787) (lf 16040943787))) (node (node (lf 783705509597364358) (lf 900809545872900120) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 9371954879332323426328) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973254165) (lf 1269888) (lf 5973254165) (lf 5973254165)) (node (lf 140204310323383) (lf 1044916484390125588) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615985504407) (lf 918841538044854318) (lf 100615985504407) (lf 100615985504407)) (node (lf 1400987) (lf 963875884648546368) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 1108013062084804712) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 107764488110136) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3440973) (lf 8560172056890246201400) (lf 872488965)) (node (lf 1026913085091496068) (lf 7895891089861657165840) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57730333745221) (lf 8265060184905422045248) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 7305577262904345001996) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261177481) (lf 3244417) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071952929991475342) (lf 7526983234382605828120) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898083468) (lf 891797947900542990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 90169483231246) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389073414974177288) (lf 783715955963707422) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7010591510958326464662) (lf 8264925058224903012382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 936839992360697894) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306548920) (lf 8560181044298291658772) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 31337759301653) (lf 918833285130903604) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575607) (lf 7896017207143898185774) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 7305577260705321746440) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 118760544075846) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 8781623064364780814404) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 864783497096069136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 114359612170320) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 118756651761676) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167489035) (lf 878300893047848976) (lf 5167489035) (lf 5167489035)) (node (lf 16308953267) (lf 7379481339386699038744) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879004368910) (lf 936833944576983060) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7986913395) (lf 882783600880680974) (lf 7986913395) (lf 7986913395))) (node (node (lf 10109185075051545919507) (lf 1008893184392585246) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12416639157) (lf 7896071241543333707806) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 882806692436803640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711704186634616894) (lf 1107967979624464406) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101715094462601) (lf 1008906378532118582) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115624304824) (lf 8265042160611307880494) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585337444088922200) (lf 127552476479496) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3375405) (lf 134155988795496) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 972891877311971408) (lf 9597689991)) (node (lf 1044936279962452104) (lf 7379508356586416799760) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769480) (lf 1071941932593037320) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 197919140266056) (lf 828739301008605196) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1140973575) (lf 1144003925214478352) (lf 1140973575) (lf 1140973575)) (node (lf 99517816152213) (lf 8264961083723387158552) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432081) (lf 11007123492) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 91269397528596) (lf 2023543) (lf 2023543))) (node (node (lf 98966248267922) (lf 123156577935456) (lf 98966248267922) (lf 98966248267922)) (node (lf 12416524441) (lf 918829992770109486) (lf 12416524441) (lf 12416524441)) (node (lf 123709622509769) (lf 936857584546742342) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 11140464678) (lf 3449251) (lf 3449251))) (node (node (lf 19059081228) (lf 918844280247222339) (lf 19059081228) (lf 19059081228)) (node (lf 5167980613) (lf 8265006135112823734324) (lf 5167980613) (lf 5167980613)) (node (lf 876611) (lf 8560117987306438590472) (lf 876611) (lf 876611)) (node (lf 3359031) (lf 8560181053094384680996) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 107760730013744) (lf 1597573)) (node (lf 417827) (lf 1144031964036055126) (lf 417827) (lf 417827)) (node (lf 48933166964805) (lf 9371846809433940754486) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 78074720927756) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189316623) (lf 7896125277042280857616) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323595) (lf 1071941932861472780) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941739) (lf 7969930265536739541004) (lf 1941739) (lf 1941739))) (node (node (lf 1187857) (lf 918817891968114712) (lf 1187857) (lf 1187857)) (node (lf 65424633258007) (lf 864783498035593246) (lf 65424633258007) (lf 65424633258007)) (node (lf 1531287650886631444) (lf 828752501791981604) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16577896681) (lf 7231952420594004721684) (lf 16577896681) (lf 16577896681))) (node (node (lf 100615985488019) (lf 1144009971319816227) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548469) (lf 963880282695057480) (lf 1548469) (lf 1548469)) (node (lf 1663131) (lf 5534653800828964536328) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 134152767569976) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 936849886153408568) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 6420178585559972954128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 9371954901322555981888) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 666609719254876172) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 734173610343907344) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362477615) (lf 783718704340123672) (lf 4362477615) (lf 4362477615)) (node (lf 5436399631) (lf 1071941932995690510) (lf 5436399631) (lf 5436399631)) (node (lf 140203773452463) (lf 108861181181966) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114908697059469) (lf 810734798842003486) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651826838) (lf 7379508364282998194206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 1098969578946330662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 91269531746326) (lf 1040507) (lf 1040507))) (node (node (lf 48932092846103) (lf 1008905279020490804) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819292335) (lf 7379517380278345973806) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 9076464691784659927048) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 135253218738246) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 1071964472044535876) (lf 7231862348606289805445)) (node (lf 101716168335497) (lf 1008898685172187152) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 698139315229851656) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 134149814779916) (lf 16577847527) (lf 16577847527))) (node (node (lf 106501) (lf 878307490117713936) (lf 106501) (lf 106501)) (node (lf 31339638579237) (lf 9371729699350954491928) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448785) (lf 1071941933398343700) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 8781623034677966864398) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 95668787241006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107875993) (lf 7896107270340352737310) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777753) (lf 1071957876786708536) (lf 1777753) (lf 1777753)) (node (lf 140204243271870) (lf 882787998927192086) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 119307280490633) (lf 900825483422752832) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953567416) (lf 9371864819434403758126) (lf 12953567416) (lf 12953567416)) (node (lf 123709890961617) (lf 738665114269679624) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 15838740588) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 8707908156658962727000) (lf 10134610055)) (node (lf 15772016811) (lf 9371756716550672252944) (lf 15772016811) (lf 15772016811)) (node (lf 614411) (lf 698139315498287116) (lf 614411) (lf 614411)) (node (lf 15638257833) (lf 972854491231944716) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154239499) (lf 711652308504789016) (lf 3154239499) (lf 3154239499)) (node (lf 134702322458773) (lf 7896071238244798824472) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206673) (lf 1007664) (lf 15101206673) (lf 15101206673)) (node (lf 13798700558169410289718) (lf 108861583835156) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1237015) (lf 139651064332414) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 864790095776448564) (lf 1007679) (lf 1007679)) (node (lf 14564384921) (lf 1044943973456347206) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 135251071254566) (lf 3383707) (lf 3383707))) (node (node (lf 19059081228) (lf 963880284506996808) (lf 19059081228) (lf 19059081228)) (node (lf 1026932878649893058) (lf 8265042163909842763828) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 8560172030501967134728) (lf 1892581) (lf 1892581)) (node (lf 3506487) (lf 828753594659766310) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 108860241657904) (lf 1597575)) (node (lf 1466531) (lf 1144037463741677664) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 8265105215404137693238) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 7305550241306580729868) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (node (lf 91276186993368266130636814) (lf 9371909838938003128336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 698139315632504846) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 972854493916626956) (lf 15906676941) (lf 15906676941))) (node (node (lf 26939175854089) (lf 963877532842246168) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 1008898686111711262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 1044925283906158628) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577798329) (lf 7674728321559367811092) (lf 16577798329) (lf 16577798329))) (node (node (lf 6715326495144419672198) (lf 819754092724666420) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592287) (lf 1144026466813460556) (lf 4362592287) (lf 4362592287)) (node (lf 1810637) (lf 639585922467348488) (lf 1810637) (lf 1810637)) (node (lf 3326231) (lf 114362363281476) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 9076689904751377694788) (lf 4630683653)) (node (lf 96218610196615) (lf 7379409277394614468624) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614661) (lf 9371909869724328706120) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 675616918509633548) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 92368640958480) (lf 1138699) (lf 1138699)) (node (lf 1369129474381430800) (lf 900812294651969560) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449698319) (lf 10403086356) (lf 7449698319) (lf 7449698319)) (node (lf 16040927441) (lf 129751902421006) (lf 16040927441) (lf 16040927441))) (node (node (lf 936828446616682632) (lf 864777994370547742) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813337) (lf 9371756724247253647390) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881943) (lf 107762541953072) (lf 122610110881943) (lf 122610110881943)) (node (lf 16376496348) (lf 114359276273686) (lf 16376496348) (lf 16376496348))) (node (node (lf 48932092846089) (lf 1144021519816441908) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114325167) (lf 9371765740242601426990) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 7969669054559328321544) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 130855843250256) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 936857582734803014) (lf 2617319431)) (node (lf 128105521160357) (lf 7084333429808762830864) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668971721) (lf 747682759421771784) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 7231862344203410636812) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174300680324) (lf 918813493921341456) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339638464533) (lf 7527082313574408159256) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 85222217875478) (lf 53331750395977) (lf 53331750395977)) (node (lf 1675403390463279156) (lf 6124994653782087483412) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 3556974613) (lf 105564391891008) (lf 3556974613) (lf 3556974613)) (node (lf 106115288703129) (lf 9371864810638310735902) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348809) (lf 972885282054144068) (lf 53332287348809) (lf 53332287348809)) (node (lf 70927023611969) (lf 972859991474765846) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 972861642219094152) (lf 963875879145463872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 581699) (lf 7084369478396991160372) (lf 581699) (lf 581699)) (node (lf 123709958062288) (lf 882780298319101960) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506479) (lf 16375611508) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (node (lf 7315267627) (lf 7896026197850478526480) (lf 7315267627) (lf 7315267627)) (node (lf 1679437) (lf 9396248588) (lf 1679437) (lf 1679437)) (node (lf 1908937) (lf 7231952416195958210572) (lf 1908937) (lf 1908937))) (node (node (lf 96216999387275) (lf 783709902542848024) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 7896107267041817853976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 679955) (lf 13959913552) (lf 679955) (lf 679955)) (node (lf 16577880247) (lf 129752305074196) (lf 16577880247) (lf 16577880247))) (node (node (lf 30238650327059) (lf 819750794189783086) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 1144013272673927220) (lf 1548467) (lf 1548467)) (node (lf 1008925627905540248) (lf 108860242092102) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260681) (lf 13288128560) (lf 3260681) (lf 3260681))) (node (node (lf 1288081174635470870) (lf 963882476215304227) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1026932878448541828) (lf 9371864822732938641460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876131) (lf 8560181037701221892104) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 7674737338654227218470) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p36681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2440008092a3a70ca41265111839644428b1c3e523a5206e3d487b48df309dc1c846f5a2c6206a2f4c6f90bd21bd28ebc65307ce113420651d380a6474a8eac2130c9a08ea864c6552191474e22c83fca2d7084c0d9830f22d602428e8c2970471473e0259142a39b21d4335487d8782170410547cd90fa1f32850c00f003e42828e5c8630f9547262c884a48c0f195c38a853f8c0e1ae229dc53f0a7616628e3d15110e9455614c82388aa70f9c22291548aa315442c78552a1d7020487551c58da218cc30851c38c66455a8e0c3e5214146ae18d91aa90fb202443e86688c9319242978404a37f4644030887b237b023c8ddc8630f0146e60e8807101710cde32e8075081d0cd619a8385066d46de021813522f145261089148a357084c8d551b584260c4411d915f0cdd223e1098297047203ec3e48789911e1e228d9c543081d46c6009800f033d46be00781a0a35b084c11c9169011d46ae3208069047510261f38408a353220c3cd51a784c6119405d430380f6103217fc30306fe0bfa869c08121a546960c885bf0a9d468e2a08408a343161c8cfc3bb0eb1069e0d38ef303763e4a0d3c1b9037e3bea0d1c1a70036068a88cc7052231467610c804d0455466e1cf85a9226146668cc8efb1f2606bc7a05199a3323bcc0db8edaa33306f40d88f3aa32f05440b5519589e215e42ef519386fa1d6a3e9c8850fa51f5e40b87d6a32318fc336518f84e60a8a8c6c6370465462e06280de841b0e0c1be85bb0419093e1dc83bd049d46265558aa7067a2aa28c3c3b7065d4616404887ca3070ecc8bd50b583d242d42cc5181843645fe32f824e8bc30dac05e45df8bc2161c2ef480786f6205c403517d863e228c3f9c8950fe545ee1b583cea2f30314070517783da0382443c899110d45d6062810ca2e70ec41e75171803a18428b7c3df00da10128b6c21b0cb618428b5c23b22d320543bc516782aa14ec283516580de050a3e0c7c122c722643bd47e5911e1f928b0c66b0472457e40a88748fc7225c3f1515d811a456e40f88970ef1456600d80210219211644a8844a2af0f9422d915580920ff236bc6110dae16621f9c3dd07e5454e01c80411c59454644b881ea29f16342cb84a6a29b01c405a514b87ba186421583f28da71b4c2cc514985be186c01e8222a28f1864217866c8ff30d143e288970ff145168a2812902363ae28a2ce17024639328a1c15102d9450623a848ea27f06442df820e81d317041e0875a81cb039400880e8a27b138c09850a38772428a898d1310b9d1c462de87110eb144ee1d2817903fd44e61d480f9040144de33f84e70d9944d61da86fb0eb144ce2e89131879a44be435886d1025082e0f4820aa25b16e4894512b8aca172a894c3b50eb5449e29a83d98ede1eda1ebc59f0e8905d63a187450da218b4308416f82de004c0ba40bd87b20df41eb40bb817a003c05d512580a60fe2891c77b0ed700343b58768a2431a3423e441180fe104288fc6fb0eb2163c36d511d8ba21d4488dc89d10c91e9644a87a488230f9c2a4865d082143f631483f6a193086c19382590499021603081251efe049402e80851e71044e1f390fc810b0214092811700be016c02c8eb31ede3e241548112810b049409380851f01044e86f866107ce044c0ce8410810b0494042805f00b23dbc330910121ee3e1421f90c91ef944661dd8756a22f18ec3375115859e0e42889c89710e944460a881a48ff7220c3fd440b87ce102a887c3e504320154015449f8c5e127c1fb510d888643fa884d1090cd9220644b8880a21732dc2cc5109a20a21da883c63700aa0fea882c8990f81440e19e8ab88817150c223840aa203112487fc65321ed43f62a18447081d43ee02882f702e1432606a90c890ab220c42a50f987ce102a87bc3e7081943d633082aca1d70f9c87550f3a18a32a2872c38105611ece87287b2a1e31a9415850ef899242763b887b8907b427441e50ed849e196c32f875ca1d7198420650e98436093a873c151033d20de2d284c90ba220dc872c89f10c9438e1f38410a1c30f9c3308410a1bf086c330824ea1bb0e541ea50c98c76432286dc57d20fd43661b5836d158d435e44f8836915f223c45750d59132206a869c6610499212e44f884aa1a31ea443347718ee220f23e8c89b0fa11dde3bb88370999214e43688528edf1dbc42747f790a621b43fb50cf8d0a11c2866c7ed112a1eaa865c36b0d0a1cca864c007000218641f990c78cda206c44c8876a18b07a40f6810ca1870da41e750c186be422a85fc33907160ad285ec21d043e0e42853c39b214d42ee3b8878f026142e640687a991361ea285bc109041942d60aa820aa1670ba440687eb91361faa858c3e907d61662857c8dd11b200aa856c4fd0a6942ae07c8a3ea1530e741cd8bb6a14f0b0c18f50a586ae0792851c1e9031e082a850c63307f9427e3df8815912e1f12088c1110032044a3bac775102921c615187e18eea1f823b3c76710e217d284ec8851149426e1519099914a1f7644287dc8fb3227c3ec509782a200aa84ac1e90419424e4059091913e1eca847c8a70f7721b43dd489d913e2272846c37f06610d761ae908b87260f3a844c3cd210f227444f880a8ee71dcc3d7508581a207d43c6c1310f52226c3c650838b4a1742840c5a9073e07fa83fc0b103cd) (ReplayFast.packedGroup 6 0x49f62a1922ea4f721144025279a4d221da93bc2c7076e0cca0c5c5870a9d055e0c58156a4eb0a5c5b6527380e2073c05c527184c2011c936526f8c82498a936c62b045d49ae5488a2b02f628fa115c047045544268a4861b221149a68828222a4cf0cec0f0526586760cd41878b84a4c7010430d866b10ee43541f9847f236d3fa630d866c903f010440f8222895f19047f444a98952162c257523f902a478c8ea8021247d478e326806d102a478c11c52618552497e32d90e8a2c30aa48b0525d90ee435426b914a830b052c0d78184a49b186492651b580d646d21a9c353079d496e3e98792a4b3173c92bc7e710cd495613b8610a4a70ecc1ea52518b3a1cfa927c7a903e5493686391d086470c8c0d251e980d247a2925c8010f4d492632c90e29fd33fa49065247878249162e09094a48721d48c8524190f619ba91fc3050349474601d91d096af48fc5ab8179182548fe0be817b168548f60be8404957f2afc91dcb9702f62c6291cc619113148de1be8338a46b012431483faa38f471c337523384b601cc05b467186b60cd2337c6710bc619ba918c5bb041148be03a90f8a14f01d4853522d8b82083a914cd1b0b3142fe1db90bea2bf0e2c19c4fef890e0fca7f4d15f23f53f967f48fef08563f92906c0652419481e3208238a3f7186433551ef8cb2103a8e5d1cb23a9423684683d0a3d709f416c8784a3a3121c8a551c58e6a1b443994fe9883e10547f451bf8c5e0fea8d6c5bb2129458632d824a9fdb45847f684151fcd4586214841d1fc9450630c9190a1db185433450b78cc2103a853c653081d05568588154911f0194447489f80be46b244dc427237d22663209160912f1854335489580da47ba442c21b21d921b61f2922890d7108c903486380b64832430c05f23a1217e03491ea90bb0f948e2464980da192242dc06d23f5216626a9140844708441114857867a429a11bc213046d10161ef84048473084c11c4817877a42da3a9c7370ea51d3e39b874e8e9b1cdc3a647518e6e1d420a7c817029d1ef640b87bc8f63205c3d84791902e1e423ffc86d0ffd1db6436876c906721b4435480990da20ca3c1c8090f05208e43188228f3b218c3ce40c3910a030a418c885106120ae442882a8f1f22143c747ed912a1fb23f3c89b0fcd1e1644d87849003227c40047ef913e1fba162c89905891d9644b87648b0b21842c2480590b61612401c85d0b09200642b85848fff217c2c247e790b216121bdc80506f51e56400837a8f27200c1bd47858ffe0dea162c7e70589053e3ca814e8edb1e4c0a740c38f0a030a006c76d00191d963b2800ca457196420451a783b6469a8eac06d23a90c0e1f38302849f086c127518d843246328b3c3eb22cd464e2dc9192a2a700f48a9513f83d244fa890c3e9224144e62d99138a24b0f94892440b80fe102a24fc3e5093d43f61f290fc822701fc089415783d6055a13cc21d04f1092e10d824a8493086c124447d87d211f2119c219046508c610c8230845b0864116422f843208ba1fcc3e507f10ffe1f283fe881f0f9c20742d3843e0b4a283c3eb0a0d08ae10c822a841307a4104420f83d2083a103c1e9040d0fee1f283fa87ef0f941fb45498cba1522864c07d21911c461dd8710a1bf020486f510787ca441a914c49b07f5489e1c5838706612226015860304951da60c4802a84771904109922104751bde03a90e28be721dc43a8899112e1da4444800d0be61bda912c16b0042037a911c0752227196487b4337889e0f9c2a083368f8b18fc3e291132321477e31791de8f5f1ebc1bd886d1009207e16a81708f8b084c1ef87c5103e08ec20283050a3a069223dc47b09550c861908390a2c3084c14c9160a3b70694010810e8ccf185c333511d8b4e44723cfd1db0f3d213e2c2884f0a6948868af866ca43f0044087432984360ca432f8248a3a7086c8e951a38cba468a90ec51310ce210e44d8842a42742e41e451b587be484a369c64123690556369859902aa141a90dc08121c14866109823aa3d3084c32091e8a42f0464046517f80fa086c196917ea1a7086c8695215806206ec04752138a4a10128aac21322a94846298920f8b0a213e427889510b5434e19390d2a41b19048e8520b8c3218ec3355209824a0232903c6172321474e32f91d2a30b1e0c8c2866aa40b46143c1520183aa48028d9d1690111224e329841321ed21ce03f91b28a930f9c03f8549081d17d6329840d87ce01d420640098c861a1c37b888b1126226440488730f3e17d4004818690ff226443f4787912e1e1a3f1c2130fc5480e0eb9201808a02e28b1c62922c5220e2dc85dc8ffb227c3fe837a8f371e6c441877ea3ff0ed41ea51d1842647423c0c3df0f061e044048863104a1f2c202817d23a947be29283df23dd47f61cb82f8a3df19348f791fb861e47528fcc3e70ca6114420651f78436434a8fac70b066947ce0e480b8a3e31c2c2a843fd87ca0ff28f7d1cb08091f8e11c82bf0fc61f123cbc8970f2d47b618986f6a3d7179c2f191e9861e08ea8efc3e5009e477a8f3c2f302dd46ce32983e7089a46ca8f2c6030c0a00aa8f1c293021d19261ef831b0c9247548e5d1cb104547861f38625009e110c8efc4a107f5477637d8610a3b7202444951d9913221cc2fa424d84360932354c74b0d51024e01080e68123)) (q (ReplayFast.packedGroup 6 0x50a6a148d40a85b1b04a00542b9a8212d46a154299a8612dc654479b8f36061aa13c4472225509602e81ad0111508e67e84191a095086209866ea83f01840f681e9022a0aa4641864d27fd4bd60308615084e4bd2a0ecd631a56017c32093fea8370fcca0cc6f50119505e0f681e9282b0aa408a5413864e46c2a08c1eb03d206ac0dc81ad1a2e336ca07c327033d50362d493bea817481404653f583da07a49fa54098caa092aa03d40705360a5c69a54078b2e164c2c68595194e0a64885540583da07a408a53fb83d607b49fd5403815e1a0c2355401870616343a253ff83da07a408a90c50526045c94653fda2d202329fdc22f043217f401553f9873e0f2a9fbc13921894fd609c810aa7e7018431f853d8c3214f29f8c1ed03d2024423b8117021a31d29f7c0d903e94fb611e835704d94fae35890f6a7d30dbc34081e300a209ba9f3c6990d3e18429f2c4d501b207d498b8490901f1fcc40753e3843a086c15553e18b4e1cdc3f353df85ee4eca9eec27505614f6e34e86970c214f6637286ed0c214f5e1dc85bf033a082a9eac5a30b4e30d29e9c3b9031e081a9e8c5bf032208229e7c4c9279b1dc442853cb8b7e064410553c98772066c10344ad8d4212b29e3d05b21a2173a9e2c4dd0b4a4f0e82d93c1a1a217423c8c79110dd4efe10093bd8f66173a82dc0d103e92d4e2d385a916a538168228e050836416a9ddc23d055d4ee62858492a76f032c07581428d171a2c23e53b589fa157428b53ad856e4eb29d9c63504654ec62c084810a294ebe1df82b38e0616f43ac42af85660e1c15753ad84e60a329d5c6a109494ea627e8800a74f08f419a53a18d664e829d2c23d244e0ab29d1c5b927430efc3ad539f8b3a220a9cec6a705454e6e1da90c0a73316743a2509b8d4e426c3a95359872a16749ac8742a72f011405b4353872a0d4a1e9c36d07a54e561ca8744a7270eb42da8750a7230ed41e947e185461f84265538f876243029c6c27325c14e2e13d82e6a1cf0c9c03e90e6a1e303ac87847df8fbe0a8a9c4c36107a54e1e318822ca70b1c143ac47df8f761f7a9c1c39306a54e0611e82aca6ff0e5499b537d8d420f5a9bdc39523fd4de63599118a6ef02ac1b793758d0209ba248c47509214dce2bd85dea6e316e49b7c4f70bb909161229186a6db0e843a7531189da4c429b5c351079d4da62bd9356a6cf1dc426553658b2212aa9b1c62f07f91fde3fb831ea6c316e42ed535f8fe61eda9aec07905614d6e44e875090931ec44245359876a16e41e9871b0eb14d5e27b85dea6ab1674999535388ea132a9a8c36d01791fd63ee87f4a62b097498a509da13a132a9a7c5bb21454d363ee82a0a6970ebc1aa83d2a6930e54998531d877a4c729a3d08f04014d1632e8408a67b16c423a933ca6871a9c3a853418b66060c20190ef04054cfe0af81f2a67b1d4441e84caa6771a9c99786f110a61d4a99cc36101794cde3748742a66b1ffc453532581b24c92999c5b70ae2176a998c3b107a94cbe2d884030de2156c996c4fd0a614cae378874ea6530b743fe532785861ff2992c3ef26424c5c24a5323a62e123a990c0d9263f05940fb531d820a46b298dc369017920fe08282b08fc31f8441f531989224c5e41887aca62b011c05c485390a6229a989c63504594c4623e85988f471ea43d1530f864e082a845c3af0696422a986c35501794c2e0bb93098dde0cca983c23d05554c163b884c8a60701fc87c4353875e0d4a89ec0d501e20ae4100913d26031e3c3dc515b80be1094326808f22b61012853ca2501f228823c9c451214d11de02d811f01110c660dc92810f82024218ac21107be1dec3bc881522a24754202827b06320c540c087930ed611dc061509780ee425a97fc12b01214bf63268238a5f746ec048526180f24982042c08f010a024297cc2a30fba1e4a97bc6411fd14bd604691bb10f64642979c3c7017a2e2a978c5b90eb14bbe03d9112a5db051c52952eb80be084c01a876b08ee132c3b88802a5d318dc229886ca2c301e48b052e78c8219b28a3c641228d4b9607d92e382fe1daa970c7fd0f9e0a3296fc04d045d4b7621c866ea57718dc95d52db8c420b9404492d98f82088a315c0510c55207e311881ea5af095411846d5828a0392169c6d505a50d261e38348a5ab012c0b952d38c6e015411752d180a218d417b8230a59f168c27e9210a59b213429852cb809e0fe22a3c54721c54b2631b805507fd4b1e9208090a58b490404652c38c7e109c01992c18c3614f2347c68f04f14afe01a808ea48346ec9205217805e016c90b52bd84a2434a95dc05507f914f68c2808c8a7314f429c8598a57346ec43d9116a56f06fc04852b5887e21b2959c61925514ac631183f308fe45e2957c62908aa21b2956c05525454aae02991c090db013c43652a987e64a9e27e92a5892220c440152a384aa49b28aac64722a918ae12f862b25430bc4118529f8102443294ec64710c14a5e1709296a53711fc94cc62307e54a2e329928aa51f191c0178119251d4a5e31082229fdf188c7f7529588f21a42949c2c706654a46323805f02424a3e14e928d811a45a411c528b88920c0a944c44307f54a1e330824aa43f487c05a5285883e19aa8a6c1d12299431e86383f2a50701bc09a80c523c54a0601f82df044549fe034830f2431) (q (ReplayFast.packedGroup 6 0x32546368d831aea00bc95c842107be0184a3182831a3e086488784a708d627b44f880cd0056014466994650ef60232a32c15d0ed5518e0f581ed090e358c88794618506347aa2fc2f328ae3412a2ec6e10db5516e10d9454a8b351646af842d1b01516621884371ab9515e33f90fe99a3353c0df8d5e998f33440df8cc6a8ab18941c685950d121844392871f0db5514e35d8c96a8a302348b49154a89f34bc2168d2aa367017c8d99154a89b36142168d64a897512c1418d12a89700bc02f808d0ef220548aa94498506348aa0ec13d14915016179942d1a0907660f5805105e207640b553df88a60fda66dcd351a5a13146534c73855a5012635c02f006a3232632c033005e320262ec05127bd316628e8c628817156447542f3a802102c35e82f28be7104c88985f3087610cc2138cda8be7319c20c8c6485e70bcc67a81eb03da317c88785f303da07ac1798c5f221e316467a440b85e607ac0f6840b18ba443c62fcc5f086610e46ae4c5f98d210ac6324c5d88160bcc67a85f318b310e462bcc91132f0a0c7b3440b85e6104c67a94010816265c2198c5718a6323262bcc5318ab0a0c68c4c538c5e12641fb4997881633d42f9cc5d18a5102e179841303d607b4887899718a631bc632863b083210bc6338c6b21ea31540f681eb04320f9c015805118ae03048878c65007618641ee91a3081643e487b8c7318b2147433080630296317c334831b0be5265e0f681eb221e08642098cf5071e164c1c4843b0866109c6af8c8d1aca3564017812507ce00ac0288cc921ea0ac465680c100b60a6c3ad8d6b07ce468c2058d6919c21d2ca12814b1336265c89150f5871e0e240f681e9022a43d41815415996e335c6758863029606b469a8187060a43a29f9cd892416357a8f3c05b00ba32cc0898ca0a2bb20544314cdb9abe509c6ac4c77a2ba318a638d43f19c10bce67a8c5b05e650040f681e923ce4ae463b802f18e2336c9f9863f00c24b0c7b384b5096e348c65293ff022a0aa468953f38b2e164c2c6859524514fc66ac92c31a31336e01792b90cca165c0f5858d03da07a488784a708d6336c6ac8d5d096a12dc6b28cad282a507266dc02f19b64fcc6b74cdb843200bc0f581ed23a2121c926881d13e22e5431f878300560894042805117e6057c6654c7198b6500467a82f323ce31dc01781eb03da0f9c6388d810506347410c910f0056357c02891d119a220740b08783010931c6a008cf505e6316c8f38c77050633bc8f3940119ea316c1798c7727e24ae414183e703d607b410c910f005601446388d651992445c017887710f643548dd8085284a06aca1f8cda98e30f9c0178c7110ee21ec86a91bb289247440429425035650fc6724c71a41647ec31c863d18e2364a9f8d2b924824fc2a24c1eb03da0864887802b00a2333c8e88cc899b707ac0f68cdb19ca443c8e88ce0a7e300bc0429217011a06ac02f805d287e3374a0b8ca098ef4ae4649944918ee3204019924127e202340d5805d289931dea2483e703d607b410c8631221e00ac646802d00a231dca2593f1284a06aca26d43f18f5512e8dd887b0a22482c8fd8c99192e18f432086891936320c368916ca89307ac0f68c8f288e18fc030910f191a502e01a853ca57304ac0928c90a3cf316c67a91e72572049463e52b9a8021af467a85970b2616342ca940b288e4ae4914c28324514ae601780612586023495c8d22a88f320464792c380c24b0aa05d4010d7a07ac0f6910f288e323464b8c8f006a482c030940aa88f07b40f5910f289235946bc863f288d51260f681eb221e18ec67d9447805e47ec43d91bb281f02340308cfca3cf316c1798d0128021af467a8693088e479c862844719ea0e3c1c4838d0562503c5288a61280e198487490b7022615041998351056e2a12a07c11f024a31d28f3c1e9071e0e240f684f709de43dc33082ad022a501c5e793e51795465e0a390c4a1a7319c63784b518d133b6036889898e3150487142f399ea07ac0f682f318e2314c632910f18b931c667a8c71191a19bc092802f10f646ec1418085011a34640df81b500c2017c6a78ce11ab24af46954c7199ea07ac0f6910f18e2320430d80330cde21dc43d91052376088c9f882d5035606d40dd8c7b18ee014c8cb4c71850604940f681eb221e490401781eb03d2021404681ab037e06d402f8d1719b6503c68942f385e633d2631c06108090bce9208c63288e00d41f6850f0a1a33e41798125010a02340d58c7100be34dc8f38cc298e30bcc092808d00c202140da81ab03d607b410d8c7104a233b46658057289133b60f48cec85e731dc64c82f302de06ac0e5808f00ba31ea638c1e9024a021404681ab036a01846388ceda1ce05bc1798cec98e3332c8698cbc98c7511c6298c7118c531761418c5c98e307ac2878c570a1a0a0c6388c5d05e601440b954478c3207aca25866d0a1e21ec8dd944718a6315c141850d18ba31c402882f702e5512e320863f03d607b4287866f10f646eca238c5318ce317c62b828304363174028944987ce00aaa23c035037e02149f854458d1245b2a21c3e507ce11b2a20c62f287150fe0f581e90a860682a1ec6190c3634fc02a8d14a87718bc229943989320feaa1bc42b249950d60309433837e023a8f2c1eb03da4792a18cca9098a3522a17c4c51951) (ReplayFast.packedGroup 6 0x352c25c877922ba34d26a6ccb119ca32446978d4b005e030414b93de9973007468386890c62007c32c861100f601fc04080591a9a329c6508c750c8200bc04687792376205443d91ab0cd632ec30b86d1197135360408d4b0ef220549068cf29a97485c63e485d815201ec040807f003a341c6938ca91a8e321466f8d430c8200bc21c9291242e35243bd877923761a2432c90d5102a21ec8e891ab1a7e353442e86671a955076054807b05e6020ca0e8d4729220504a468c80a9233214054807b1952020469380590106341ca48928f291a3522a48c4130866523c69f541d81520e2403d838f01020aac1798083291a501ca0e548f8932441aa46c0a900f6341c35e948b8282324aa44cd2f052e32c2a43c4c5096e363435e8d82a9071af46a1535d809a520a194c38f07120ca49ae91d298d34fdc6345485839202caa41c631045d349668b8d25098a3612a40c49d22ed51fe09a80a8a8fb07b406f80a8a8f7003c02180a8a8f31ba4180547780de350c6928ca8a8eb02a40378075285151ce0dd889aa8e300bc90b80c127bf03ec3bc4237852e06cc187847722d208da3c3c63327bd1d9609d8043016d05fe0f581ed0436020401540fb84261e1c40a8239046e03ec2f5817f0ec94b0621c8641258151be8f290f6a8db12dc67e546b852e298aa34c5b50401519e00781148a7b317c29e8d5ca8cb350c6c291551a5d518e6bc8ceb1a6a0cdc6c45461a1260f2aa2fc1470221511e27a8110a873351c2138d40a85b10cc21d8d5ea8032db407c8b18a7ef349468b528781024a1a9fac80d079148a62b9854ea15f12e464b4d258972347e25b8d789a2f165c2c9858d0b2a32c488584b5195d33e66538d35097234ba677c56302f6339a649c2f307060e242c68c9314ae33d467f8d0f07aa17245278d0125da327639387429927164c2c685dc990307a451a8597071e164c1c4858d0b2a0ac452480f9195232c48859407096a020465749eda88e32522f3d205112d13a61878b68879f1c0c2a5435d884a225219bc1b50a4a456a179c0a919ea31f408d8125194601bc62d40a981520bcc2f38cf518fa046c64040a9a8020bcc2f388c109d20cdc0548cf503d607b41ae802b043248a21aec5e705e60cdc2259401118213a405880af08c6104c67a88b518fa33ec6828cfd0c3227b41c1838904a6097467983cf19f201b446b834104750cde19b940105e6179c46084e919ea07ac1c481ed19260864318804704c208cc01583e7193a0d74a118ca5857a276264ec3e7118207ac0f684ef284642ba649d22919e932069fb8ca2866f0bcc677833692c732044b18419085e35c2640cd591ac6108c6af4963a8c235d219bd4010bce1b0463e81ed03d60cdc01583e728020bcc2f388c109d233d41c183890d7a258c12b825307a231548cb82831a3e345c6928419078e27624b3cd23098a32924b1c38f07120ab49fa940701b2263a19bd40105e6179c4608cf5071e164c1c4821904361af4360875b055a4fd4a0389871332263462a80d9192a325c64e8419085e1d2c6478c93066e326a460c62f0092115ca1c44e9a8be179c1798cf51182086462a84e905064fdc10d8c8307124f8c63a829712ad13a63028219190203640688967117a13a487b942d12c5230617988c119df33d4677828318f933be0238cee918307ac0f688c1005550b620c8d1a91830f9ca1685e728c6230427a89652847508c67d54638bce0bcc08b80b703d224b4273896927ee034c0798c74a8c3105c6c3545f9a0a50b6a1685e6a28310648a05453883e10ac6ac4d579aae3562a24d4611929315662a8c8ca83f0d6c0ca870b0665501667f8cfd27f712d468452ed9a1e0f1c67c45e799ea179c914c9ed18f9465e2cb85930b1a16549148c8e9b2332d414b8d3298e712dc6514c6f896e3292633c0d9151d27b61418cee932f0e3c1c48c728bcf33fc0f681eb221e165c2c684a704320bcc023802b0bce33d463e81ed03d60864023802b221e33ec0948487082a23944f880af12d1179e1f38cfc85e70e3c1c481ed03d25014a2f85e71ade4bb46c282f3055a04542628cb085e750142f38cf51922265c67a940505e6517c4f6865525da0e3c1c482550496465c15845e798ce31bc2f38cf505e65014a2f89ed2802134ca248d91090e323c9fd941ea89333d4a0282f328be27b4a00859703d6164c2c6859503da443c35d941f245212d4a24541fa83e323a637c1eb03da31948878c6a8bcf179c633d45f18ce4bb425a8c6ea5db33d4a0082f3280a517c35d89ec8bcf33d4a2f859703d6164c2c6859503da179c210842d191e356488792288bcf33d4a0282f328be27b42f392ed191d507e25a8c96a7f712dca0f8c74a5db500495cc4b528a536466ac86bb1aaf12d46b245e79aae1dec67a8283005e5014a0082f328be27b495c93fb096a179c35d8d228bcf12d41ef90d5005e07ac0f6910f0d7635941f985e70c3e364462e92ed19ad4fee86a828303d607b468d910f1ab20f741f985e70c3e35ec62e8ccb25db0334a3252b999ea501495c82f328be27b42cb81eb0b1a07b4030805f1a5a346c8878255094e4bb26abccf50506501495c82f328be27b46ab806100be01746968d1b19c609549fd90c900a2354466581b90121355e67a802f280a4ae40464c6d9a46355c3158cd693db165c0f5858d03da)))) (q (q (ReplayFast.packedGroup 6 0xcc018817f18de3464664863126ba08cc178826c830303ec6838181189631340168c85806a355c2508cfa989b07b46268c851a37045c06f4c85990a31346838d1b00c202343bd90d51aae354623f91d11a65346e68381ed1ade33a624e80e6990b31340958c850ef6503a642c1ed21aa321467d914b19c711fc0734c859a0e18bc25083fe989b341c007804f00960134626847f01ba321486a91d11ab234cc68c8cb582564b0a642cc8503d607a43bd8821011a023c08f81ab19fa18fc202851d218a068464f81ad194132160f681e900c2017c02d8d2d195e0aa40854c4d809a012c02780cb03d2039408b8c4d0ef60234048806100be01740d58d591996346c6968ce30c320c64a098d50989b4fc486a8619189a332c68d83190a22143c6a88d7b0e4e35c2626c61907ba018431f808d0ef246ec8a8887b080a35f439c873b189a08443b34c4b9a0e07b46a0806118963214046877b2376435443d8c9b01ce50f48c84c9b88fe12742508d43229634fa642c1ed1909312e68381ed022e312c016803501c2128469f4c4b822e07b406f811701ca013c69f863f1a0e12746a1925d23f5060607d8181022e312c6a08d491a0e12d46288d429897045c68385970b2616342ca811f0256326c625910b1b0a520400790c49897341c6258d3301c9312e31f8061019607a401a920b0c3221dc43a90d522a20fcc202847f098212ec8bb92b3001e45d46254c9b9a0e35bc628c49d01c9060607d81eb03d206046748c511af2326c905887b23760234048805900ba06ac671819f064e35440dc91cf1995326e6838d59009e32d2628c0cb1a0e018431f808d0ef61de48dd90d522a221ec2028d6318a2360c64d8d7d8b5618fc30c92851afa0fca6c1cc510b5618fc065804f009a3594691861925324a146bec4752551358e68384b52416358c027804d27e1358e6998d5783da039a699c49d09423572674c21b1a0e07ac0f6802d006a326c65a84c5193201e401583e501ce127425a8d5c996b07b46378d58993707b46378d64993307b46378cac990b00b464249ed826e43120c0c0fb071e0e2415681811a82352426289ed1951321601a8d3f18df128407349ed83d250ac09b81108303060407d8d0900be341c0f6915511321f2c30c91bb011a00b4073849d0942355c6ae418181f6341c0f68d2d1a6a4b0c689804d01ce127425a8d2e81f7341c05482f3001e016407d8c6f00f201dc4f68cb519d206046418d2d19ba34d4017863f096a023469787792376454443d91b5197250ec6984181815231bc03c89ed1a0e03ec65a8ce900ee01641798641030200bc6428c8f18f6326c64b8ced22d6185c644871b1931060632080a900ee016400782f31a0e02343bc91bb102a21ec90381810532350466f833728563514a1d91fb1a7d060605480590c820bcc0468779102a48648a8877b071e0e2403c82ad00ee03ac00780831a0e07a46bc8ceb18a2518c1ef84050b5614a40c08111028e1344a1d92eb1ac933a6054805905e6351c64a8d331b1a00bca284cb58152003c6c38cb51ac635d265ac427247127b66838689015231bc03b807901f6016400782f30d7a33a44f68cb5242e0a4c6c182f30152016407d8c6f00f201dc65a8d7d192a320c64d863f240e1b4440a8c9910ea199a6bec0a900b20bcc017808d0ef220540548c6f00f20164682920719e527b60548c6f00f203ec00e801f05e6020c68393e70c2218bc318846b1b0e09a44f680d9172933a668386bd0cae33a46ba8c8f1a5a338c6b78d7d005e10e49fe91aa99d3341c64d802f2482358c6998ce90c92363a920c4272589326e64a8c7b1906326c2138648a42f31bc68386bd010607a4a2f4cb59aea323c6b7802f08724b12637c0fb18de32d46ba8caf191e341c91c9241242d4a3e8558a51047e298291cc4391ade104c219948f1ab132d665a8d07247200bc63a84c5096e325c35e8c90a47302a4213805905e64b128e8c61907e545763268860996b32d4a438d0698df03ec63791971a8131be179915d18de4b0c4b34c6f9a0e1af49618c6f1ecd4576a248d469b0f02a40079439232e360e2138d639ac610846c14d63884e109420d8d872876358a669d4311a81315635e8d0681f702a4041808100f603ec134948b0152020407d807b001e341c35e8cd318aa344c69382831905334e21f944098ab31546a48d230506325a62acc65015201641798cd30f9646ec0468d4b18aa10cca244d4b9a8e10cc69f4cd38c8e455411c885d853a32a207dc0a900f6020403f805905e6020c683941d04da217435e81d901f6352469f8d271952351c6428433251d03ee07d8cd3196e32d465392391959334e6a587792376205443d8cb910c64a746c64cb99a6634d49058d2a83b310fca4740fb9a0e104ca478c6b197203ec219942d1a5633840ec886319921f2c8dd942481f732e46358c9519d234cc6c88d63018210c407d4cb9996a10cc656485d810602a4040941d04da0e2403d838f055601fc02c800f05e6050442e8cb919a632d421c8cb099a7104c0418d0719a64d8c62f4cd3992a33a46998d911b0600bc060843701f703ec6c3877903b250946694cb980f601fc0408059197232546748cb51a663644a384cb980b2020403f807b1a9a07a465c9407146e29842038a6522ba329c6508cb718ea05ec01791b2a2bb) (ReplayFast.packedGroup 6 0x33d40898d0701f618942cb838f0b260e242c6859518be0ac4625865500fa31bc2f68645192e442c67582830182259c3b5825525ae052c12482d518da0c140d9834498df0184046877922a2165c2c9858d0b2a1014637910b19d612dc2928d8508be3622637c4b5098a32c4650845f0a4a32ca62fc06105e602343bc9151102a02a403c807718be101463784b522aa34bc66e845f0a4a34c2637c0a900f207a41c78389055a044403b84010106518c22f814698bf19143268d3493db0184179808d0ef220540548cf501f6020c68386bb18aa27b420082f3015207a40a08c4b251e345a62acd070d8203ea625c40119b6501c97e49ed80f22186684915519e51b5622a94408227044c67a464b912606e48de87c28227341c07d81130be61b04a0245f381f61aec683453d80be08d408f808d0ef220548aa8d1f28c9056e0ad841b085a35ba0adcd5908423572089c00f015203ec68381130d82475c02f8653009a012c027802d002a003c00b8d070c4a51640ad853d199e04ac0468779102a455435d8cd68a7b013ca2c805f005a341c29e8779102a455428786bb1b1114f6046921502563602194d1550472192c6c9415ba8b2017c6838cc91a3235746af815b025648548d992db0ef235946b388150d1218443688d690c9621849ff8cac822703ec007910101f6003c054804b009e14f4089812b0be5044e07d800f015201340898cf30a7a013c36a832913da06ec048877b0efe44143fd8c4b0a1e353a625c00f0152013c0268c4b0a1e3462625c2df11260d246b549ed9abe34746aa83198c460c62449c6232501218e0b28161144d0ca62ca800f0ca6005c683859304b24324a2d83290a9e438236ac00f0152012c65f45f39aba333c2878d808a7b003c8eb41818e5209920adc1bb0a7a357a089c00f112603ee0418d07071e0e2407d81810826477c6a58d05084e10e42198c5f285a34cc6ac8d57001e00b4025804d0be6332468c8d6521ea0ac430d8cad00b6047c29e808923661dec3bc8d2b220a1e5c33090b721be088c089851d060a056c0c38ce08a7b06ac0d68c708303341407d8d0703da312c0c0802d006a34cc07341819896060407d8d070daa218c29e89ed1a0e0f9c0bf804f0d7a357229ec0fb0302312c36a886307ce14f40bf804f0096013469f8cc3022e047c8628cac8a7b03ec0c08c4b0daa218c68381eb03da14f48878c9b1ece36146a18d2f0c3631ba29ecd2b0a7a017c69f8cad023e31540464c9b8c5e4ad262acd3f280e326a431cd071a6607b442ec00f01cd1b56625818101f6341c0f686d510ba003c02c807b19d2350c4318d2e90bb1b546258d0710ba27b635e8d2f00be27b43208c5527fe218e658811f27fa218a4f6d4831a0d217636a861907da312c0c080fb01060e3c1c482ad13da349c6a18d491952012c0268cc504d2143c6a2844721ea21745b64ca99a0e12746ab49ed8a7a501c4f6805b1936327e08f808c99371de48dd881510f6481c65c49ed994e27b4637c05f113114f604180eb218a27b408b81370c7634bc02f853c8dab312c0c083e701f602040bf804b0daa045c67a811f18de431464f4c6f9952045c1f3817f009a19840408619023e326c43b887b220a46ec2878d1b011e43146374ca987ce05fc0258081282e32a465d8d43197b047c6584cbba84e32ec08f850f1a8932ee2878cb29953331408f8c9e8dab03ec0c083e702fe013402586191896341c65e86d5199e482c35e8cd68dab06041f3817f01f6012c0268619197a020462580831a0e32a43bd877921aa441440a87971aa2143c65d941718aa1b5265dc08107ce05fc02686190096020c1c7838919760ac494390df04de0c9c6638d1502ca088a663c66118de02041f6920b27e63614a0a84470a3a42da65dc0eb193532a61f3817f0096013430c8cbd0cc20204046809100b606ec63794171937482c4f64c6f80b6479c65849ed8b2e164c2c68595221627b46c24c4b830203ec6258c6f001e013c025804d193632a465d9417198618643378cbd801e07a443b887b220a46ec046809100ba06ac68d8cbd282650fc6634d1b9a365042661c1e91a32332430d8d650c7619ac43b887b220a46ec8a48091284a353c0d5941319c132ee007804f1952013402583e71a0e32ec68c8cc9195a186c02d808d0ef646ec882887b044619ac172863d0c76359c6b48cc31ac932ee0078ca909a2020c65d914b08fe1b5265dc1e9103a43543c18877011a02448fd805b00ba06ac31e8ca119760cb48d84d1b82c6088a661c6890da218b48b64ca983d2045c095812122ea32a264dcc6f001e326c08b812b024243ca64dc0fb18de012c0078c4b0302326c046809100be01740d58cc319ba50fc0dd8d30993703ec637804d0096013c00a8c4b030246ec43d8c9b1a36017c9604d1ba37621ec1f38d071a5632e466186890cb214448fd8d370c7a18b469c86d10c21326e68c8d13193318649734c6f989606041f380fb1a0e07ac0f6817f1ac611fc2508d1b18de35ec046877b0ef2435440a8c9b22963464695821910c600ac03d8c989af707ac0f6805900be00ac10c8d1298df03ec6258d631a3606041f3817f1af631ba68dc1ed1a3535ee68384a108fe1dec8dd90d510f6452c97b8d2a9ac7355c07d4c6f811a313602f8cf2989706041f380fb0106341c0f6802d006a)) (q (ReplayFast.packedGroup 6 0x2304253841f086a35c2124c0750b261654038854d03d229845248a65146e026c6778a2482ff060405480750b26165408980710a9a0e24039838f00de0aac1798d070d7605fca03824904c229220bfc07502fd0926054807500de0e24039838f05560bcca038a6114ca100c8cb4181a8f6056a089c345022601d4227947b28dd048e05a80b703b6099a089c0fb18b6044c1e8811307aa0924683838f071207a4039806f055606042cb8d6f195e048c29e854128a5165e0378ca304920f54089838900e60e3c03782ab28f607b40f48597280214f404b80df05e5165e6838419083e35742a0c62f22ad14f6a008097215629820c0c06f2851044ea3d82490226341c1c7838911820ca40c080a900e601bc15585410a7a33d22a0c06f194514f6039942319e649d414b809714c10f560898d04849303ec62d83d50826044c22d84610a7a010c124815b1aea35046968d59026a12bc657453d8152026404f8c9284930e3c1c4804302b602bc09a80990556092463984a7a912350a1eac34500e611841e8c0a90086056ca3f838d99fe31cc67e434581f6316a089c67f02250ca609d948082ff35046a4806f285d044e3398d070d761b0407d811301520ca40bf815b0086434a194c99719a6265c1c78389055a02a40f5838303da434ca03804307aa092413192ed13022614015424983d607b44ab8959005505fe86980a9071e0e2409a825b0562092a089cd070d761b0407d800f0226056c0bf807300f231a20bfc17f28ee31820bfc38f07120ab4869806f280e0e0c1c4809707aa1ca49768b6a82b707b406f41139a0e1aec1c485970d8203ec1c7858d05e6316c03780730556044ca3a84a7280e45945308a630652134c6c24113803a003c00f838d0b2a470c8df834527cd03ee68380fb02260924209817f0d824d8c0ad43458e3a1b6a194c1e902224fdc68b84c51add060608b948105e505fe124841319ea044c07d80831a0e0e3c2c983890b2a0f9c329817f030202a4179805900fe01ec15586bb280e0f440a08c81081233e4194854f068a361421b8d88868b020c0a08389071e0aac179838d0e3e0cbc52e8345097233941878d52868b32841878caa8653501c67c88c3118e07a451b8389071a150419c8a5d06521f1c3e487cb0f1246ec1a2853d04be319462b8089097205e465043458b2e164c2c68595192e442c675802f068914f632392ed0fc50f461f3811302fe0604054807b19ea341c07d8389071e0aac35d940700fe09242c9838d0daa0f446958cdd1a6a10c4698871d0e521d7419c8d391a7634a4189874b177d0f4607d8cf504920f9c089817f03020bcc054807f00f6341c1c4838f05561aec36a853d0ca6104c2f9940700b2164c2ca83d110c21c7c2a7840890c321842188d6519a246ca430cce7046e35521e8c2f301060e0c1c4872907a204f49768a5e8be732b46538cb7194210c48d981b319661ca465541818492104c68391df07ce044c0bf80fb19ea020c1c781eb071207b42f9928b00f64bbca279459289a00ac1568299043206044ab45f39a0e03ec35d82490826341c8ef8c55289a33fc21684b91959092668380fb0d82092467e85f3022603ec68383e702fe47844b388df218a045c6268cfb07ce05fc0f681eb005608644308035011a1dec86a93ff0bc6338c1f948df87ce044c0bf88df00be016c65348df87ce044c0bf8cf503da07ac4b3802b043217cc07d8d0723c21aec46f486183da338c43049678be603ec68391e107ce044c0bf8cf503da016403f807b12ce1aeca0388df26ba097c073847f13da00d4046877b0ef2435440a83f328ca178c11c8ca7097234d24f6cce11a5635946a7864722d5237e4b389ed11be3574a32803527f927b60f68d231aca00cc046877b01ce435494d48df83da039c23f886122aa1f2c8dd808d097200d465648619a2634ac0199419253117ce1248cf50226341c07d80a905e6007c4f685f302fe01ec43086bb289642bc63a45f3822633d412480a905e627b402c85f290c3044c67a824901520bcc4f6886100b2007c68380fb0c4a020c1c783890ca605fc03f807b25120aac0a08c6b011a1dec63688df190631ec63a82371911237e1c68389065e07a46258d2b19ba329c1ee84870182237c52092e314f9312e62f8c4b19c2313c6504c6d8152007400f82f31a0e097ca2a8c8098bf353c6558c4f890e51aa625c389071a0cec1878237065e32b42438a7c93db016400f8d6f02fe01fc03d8d4c90c302a400f82f319ea044c68380fb01060e3c1c4886113da05fc03d82ab0282298435d940693db02a402c82f3049233d42f9c0fb0be6341a430d14f01520164179824919ea03ec68384430be7323c017808d0ef2205435d80591af24554696807927ed092608980fb1a0e0924017853d0be64ae464845f39a0e044c64282488a7b07b436a8ce918d509260898d0703da092467485f30492100467a811301f614f46928d0710c2086c06581eb03da07a403c91750056045c1f293fb00c202343bc91510ef643546c28c4f1aba3d9c32292990c46101423a84c12551218612a935c8a7b01841c7838903d20ab429e8111022e02343bc881510c114f62008d1727ee14f46974967825632f22f6c01f22e1092668380fb0d7609221a2c0c125c909264f6806105e602343bf87fb0ef220543bd80a907be) (q (ReplayFast.packedGroup 6 0x1fbc3d342a587561a9c2d882a521321d4a6c7c07103493636039824c9b1309bc1338d8780e646026c2c07324bd1e863f787a09b071c143294d818aba42b2152c6a7054935f60bc831e9af716d489d42a581ea0a926bccac506822e1a442c5c1078222126bac2bd022e35ac6b8c0e51aa535be1cb86e90b2a33be34e8cee9ad70e5c9be4d69a42607ba34cc6992529359e37786a50ea5339667287ac995b15f46564d65872e1ba43a185872741358e38291a10e85357e375822705fd0f4607486ab07a135766598d5981e634a26abc81b0a81355685881749aa703447224d51903632ca6a7c22505fd35363d4905a9a9703cc70b4d498b624d0a656c6850e6922a665688a89a8f13841f784949a8b1a043654d43873e32ca6a0d08f03fd34fe55f930b03fd34ee3da81fa9a6f1ea415e8d369a731a043624d37901a0f32674c21f19d134d69c990f128d134ce2c39364999316d46644769831a1da2698c06f016d34be2018fac9a5b0f0407592449a571bac17f4d29a1761ee2693c1e703c201c405b4d2585821ff2691c3a9040133fe0848cfe9a3f3cf479f84b51e8534769d68d1b8fa61eb268cc0eb0719345e03e824a99d7170485145ed87760b1c33f8ceb22321c1467387330e221aac357865306620ccc2be85ed22da00a40d04d158b6644ea689d0b9079932be3418cae9a0f13f42f94885910a01e49224d05a12244e265ec6530e0a32f2670c3f50ded0e3e1c58381071e3382680cb0b03062aca67fc107005533ee10590b5034933e65778c1f02f62d2267ac2cb0db533ce01881b9113533be17d82fd00a208ba675c2cb0dc6447a674c2c90055339e375872c8fbf44e41d487de99cb20c4248470fa1220802386c70f0e19338e37b800f0092438c2374cdd855a33741584ce1a17a49541c84cdf873e0e6c5a44cd3873a334a66ec0790499336e8a28e451f0204747594cd78cfe1b2a669c39b177933460938e44999f0f941f38466999303c41004cc78416425403b810e998b424c1e44cc3809e0ffa65ec5c10782194c10590950e0601dc8ed4cbb8042069265cc2bb16e532de0938dd48def11c437b8466996703cc2d9820099631a942e083c10eb91ade35b86108e1b1c343084caf847a02c4136449189ae1242656c775079532ae35280e899530ee41c84ca782ee0782650c7bd0be5326e0c185af03fd325e1a08f7a99271a941504c918c221c2412383308e131bfc3848610991f0a8c3ec880a99131b14642c6ad0d621842641c3a5268132061d4913c807b00f496d4c7b8e6e4472194c4190651027e231809e846f017c11b48978c82225a63ac05f286531ce212943498e318fc94244af885612ba637c05f22d51d9e2d1876685e7020417943d3872a0f4a256c03128490c8e2cf84ac810b00bc042403980723fba0a9c15306450b1610b82c4957f16d455f49ed874e27b22cac3970b2905fe03a817e98db010494c4c6b80da4bf2634c3952721151e32c85468397072c8734c658b3a4d82630c3e72345317e1d991ac902f07a440b43898c620e22089c6330225316e1ca939898af117491a4c55810242da627c055231931361d993ca9897484c9f74b71879642e49f74abf875a1d3a548c23d230d27b62d6932a932f16e48cf49878b3613ac2ec4981857a0f224b3c5b5212222740ff83130e9d258e3af85a70b9d237e2d185ce91871acc0744861a24e07fa40fc5af02f607fa3e4c5610ba51e262e7911b0e9d1d9e2ac90ac8dab0edc98346538b820f043ac45f388ea16122cbc18f07720cba2cac6e90e81164e1ca83b307a5150606981f48a7b0efc3598756894f16cc3ac875507321a9484e820087ab1c048ee43d18782170407487590d5e47721c6c3c124590e260268232868b18b4a224329806a186444d863f0c32464443a91510aba318a179c66121c616fc127820a84931ce439d876683db16ac27e93cf0a6507ae019861b1135024e025809325a9060602f920682ff112c3b2415ba20a207a089c05307fd03ee22e85f4813f13bc919409da44208e204cc30f0475025607d809518b5025e1b48264812b027404a806f28fd02560898d07012a056c03a80991a0e044c04a815b00ea025c6b88cb31abe230425b8d80812f341c089809d012a056c039809700e201d40bf88c1013d05fe2c98595022615341c4838f055605fc6b784a719ca14945b8417f9a0e107421a8caf1aea1aec25c8d7882b7104ca3d80a923ca0ca48ef90f702b635c46b784291ab1056e0ad8d5f083a35720adc417082a360204fccfb0133340420b8cfc812b0274a3d81131a0e07ac0f6809501520ca404c8ca319fe027c01583e728d9027e67a8ca30712086c9f18987052e33ca04cd47b03d607b4057809900560f9c1c640998712086c9f1895719e6328c14b8cf4812b0e3c2c983890b2a07a403a809900e601c404b8095055615345b68abf03010276a3d947d02fe51ec08985930b2a01d4039809f013a01bc038854d0492056c179424987120e3c15581e91492288c51a8a5502f606061e88cde82ff044c683838f0b260e242ca818101520bcc03a807300de01c4155854d02fe09241ea8d471a82337c6a283450a4a2a421eac113030202a4179838900e60e3c03782ab049205fc03a85930b2a01c42a68d0703d236441a283d114a2026c93543d199ba0a5c650434592c6) (ReplayFast.packedGroup 6 0xadc5244f09a01637740dd8f08a89f168c2984cbb803232eaa26cce52897206c40b54498036003c0b954418b5e060c101543f9a264fba1ebc3c107ad50f61d0839f16c94b960b292e519c950e6969938724eb4674254522782ca1e8e3d18ce49a030b0ca084cf99a0233e2325c0350c95467e1ac823d244e1b52318c63104650086010919e9a0349d46805435970e2df419e8b909abf0d946af54338782360c15981a4901f0e6c40754319c8a370c08c8eb28d37004434d542f8022003c08640218042006c08546d7a1621b5aa16c21f004e00740d08338a8571b9c3a043d783d242f41eb542995c6157460046b785860e9435b539d8b6203d49ce529186de07928bec18322f90a2e948828b03ed509e36e873ea84b1a9491cc3a7247133261d58cc88a8b1b742a25423876e325aa0ec2c30a89506614082e695230b3454854158dfa5052a0bc6dd0e55505638393e6863b0a5418e541389c204ca8edc2730572476aa08c2730f0935f6161833f1af94e76353939c8c0317dc31891c28a7f180429f4a9186b22a42a07c33f05d1432e2b990caa80f205c5d054059aae32ca662c33d19894916011801d2489203e19e880ea8030dbc340826c8a8b1514672520780460074085429f86f20b04903829e863f0cfc18f532787464c9a9ffc2cf066122a61d088a88a0b141436d53fd8d4a1d329fdc33f05cd48e62d69238a7ef1ea467253f3a17233929f8c1651de54f7e1a190e7267d4f3e10c821b04cd4ed62bb870b0e654e7623a84d7099515160b28544a733043c107538580860382861c3b321854dae350873ea6cb0e6c1d08c2282631eb43c78130a6c702c40f1489f884a193444f535f87ca0fa49598322a68f1ed43d481eea683167c9a0534382ca3892942c267250a09b2866d0cd03dd4d06351932b8dce1cfa985c3af26d54c1e1bf8332a4b713f428a514587724512145c2df05b2496c14541319a5a04c289ec0f522794c0616d828aa5fb1a1413652f7a5ee1b52846c3af0e0a423297bc38b15214bb68f387aaa5d70cf4611522580964892347c39b13010a9e153868ea5cb1e9c3d587fd0fda4e2a96fc27b0ff94a463d387ad0ffa1f4c16b5285808e4eca16bc37905ae0a2a8bec3a70de245f44f6528184f60dea79fd3d3031e3cfc2cb4d79875a32ca64bd091113a34fc1c58c969aeb1c2c0ca91f5250e3e22407c80f10ad34d602381e2901f203c1e44ce582ca07ca64dc39b0795325e1d68d34902f0e9464d47a38f561fb417346b7830616bc18f935f03fd151686682e889471adc67284a3058e0e5c374834f1ade0bf417d8a91044a450a251d285094603442a28365250239122a2cc9719ca0ef437483970e86161c1058817234603446ba928509464a446bc86811c8a1cb439a82bd0a8a1e8c0d281511c4935d694284a31ae94a166728c97077a4b526b2c81b27dd325e6728d650946034472284a301a2396c96f86b725024a141b28e47078e325c5a88c0d1af64b8e40d905aa5bf339496dc3b125a94b5e0b08da2a5ab0e5c9c446b789461adc6bacd7501a20d9c374839723464b043a18595185e127c61483ef1c911ade67283b107a51ad635a86b685231a4c14852c18dd245c295cc2fd00a20bea95ac2b1055a01e48ba52b3804a005c06f4967874e259c3d352a98b6a0eb40ff529d875a259a94dc3ad28d1325e64b8c22a53315f423851dda3ba011c17c5291822e03940688e46992f30dc58782bd192d35e66bc8b90a51f12e43a8528987360f22942c2bd15f14a0615e8b90a4eb05f40bc8b60a4d71a9407582aea1e319cc87848a991521d4292fc21d04360ab292ad393075a16d49a35245821a4f8a8eec2f923ba08ba920c241055d48e637887529a771e1469d419b8d4a4e4a0cbc19b032e00aa91ad22d00fa0aaa919c3a519650c5e1d385b5157e0c5c0ff522d85620aac32d824c9aab0e5c99b469b801e043a251c1170dd20e5c2ca874309460392347c0c70d1d0f5e2cf83d70d36355268cc1771a31485e84887d903f60a7c0bb9207846a0cba8fdc7b723cf1e940e24a05940a282401551e5a3ba4b7c17c4d3f8b6a0eb4848889d1a7d47861dd9384a3bb0be431a82fca3b70eac07a86a70b62135c23a87e099530b1c65451d7857a0ae45e3509b8b62426a8e7c8a70ea5470e133826f00e643a28dfc67f09ce1b0a8ded301025946c606a8e44a347167c350874699cb0e5c37487410d26339406882b904e6416c68dcd1b0519339637483970e821a4c9be8bd501a2339482d4d4f82d2353a8cfc077033d465e2df820ea31b16ac86b884b0996160429a51718afa45ae33f8734a2cb1a9488c514f875603d49ce514b890a31b28a2c5bf033a083a89ec4d72109449e3b988a6a247448c047511d8d021b32887cd1b0515442e1d990c09e7f3cfc19946278c5a189c36150f58d5e1d5a879c4d721a543c632f872ca1cf42e41e550e189fa21862d78860a1a703d409850bb8d2612423d1c16115f1071e3d181c6848b05840f94193832609126aac65301d2170432b8d54997332e45c850b782c24ed285ac017005205b2857c7ef063942b628086fd0dc633d2855cf7906223e6a7c4c5770aa137ee20c8dfa9edf082c03b9094853b3dbc759829d1f11426614c8fd89fdf010c05a4f3f8cbe01e41254d418b5e0eb44f681831a81364e17783909b23))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec70785d707f2323429c4e0f87f23a1a530c351010613dc27580e50d7e1af42788e0f0b3a1d1462d873f06fa0e041cb8a8514de0adc5288a6104d20aac62e92ef02ca38ba707c11f1c964bbc70b435189ee13ac07284f121d6392c27584f701ca391427884eb09ee1af435f80e51ca2109c707811f06a20af415c8e1709e20aa405e8bc086a3394c08f842706a209448b08e1686a30af414282b91c324984154916106a22f02707c4272586294470782511cc64bd401a80311cbe389c2ce92ab0e7d383e213808304de441c05e8a851c1e4bd401a8e8d078e39fa707cea1078e3a02706c75f26d9381e327865b04d10276320809c9c0316d41d591390d4e37e63dd91ce9bcf058497682449bb70e7c2d491329baf03cc26e94589b830e5c2ce933696d30f0486047f9876a1d623e0c5bb0766082a2a4c17922760cfc8fd44e980e201148f9440d8f824a5a016c681005900f63fc91d4805b104c33d86510e3a103400b800f002a13a4024802d20f2092c1268ddb0e121b0435f8277252a43f2016c71d299210342748053009236e438b871f00aa013c016800f0ca2104c2a486c10d7e2da46e0803d1c1e0a146f3403d9bae1094030907b20523cd474f81250079375e80f90011d2a46cc83345499b720bfc2098ddb0802152420781e30e162ae455d903728be10dc70982e11bad376e6ed8df920c610848374df9884a10dc82f4ddb9c1a381c20e8e009b73376c70681bd1b71376e0df81b91e6937066eb8ff5084a3fc2274c40d001e1944209871d09d243dc6cfd4c520be4104214906289d3103427484130d82011c38b871d001e2da47f58d9f050a41526cfd029203e105c80b4b698ca243da274c65108261034007871d29ae13a487b8dc0881b19ec209871d081a534c6fc86bf299253642748dc12516367c83c8549055e376c82b8ffd202e3d5c14d830f16d21c2c9a24ddb886200d48039029046e3d7a6e0d0410862418a6cfced908623b3a274c6bf299238049458e111bce367c14d85491b824d14875870b1bb60abc2744df9a09237e470684291c0d4126828843708624122828d051085a41baa6cc41307fa535ea6b8e0d08364142a6bc417084a37e2206c71d29a610347e594d5882e3eaaa62d4c520a2105483754c588021074a624feb9fd63fd2206c651082610347dc54d38cf6534620983fc92bb25744af833d12b5533e03780b4a41300bc90454cd80660232a65c05f011945be326916ea9931c7c7cd54c7a062105c81654c5a092105c82f54c387de1452a60c3c10415344e68981f2a97f156446f545fa0c615248fb8f5f061e401a9cbd45f26d941f69f983c8a0ab415483e5075a8924e5a81bcf6720ea0b8481b507998aa1c2c8fb5055a0f2143482a54bd83e252ee86885cc9fd73fc420b8fea8d530e543a046438c861aa2a5cc36d22e1510699f881b103d4fa61ca937c9c130efc3ab4d4f9c1210cc213900e995b0dbc65645ed869e17b2657c357195d31ce0198c729a930e94a20436386c6353a282c3ab1a910b4616885048a8f01fc2a3431580da0c523e2c06d0f8948fe03b923ea5630104958526582ee4992052c0a527d12bce2b2856715e552de1d38bb4a6b7169c9ad85cea96b0e841ce839b177d47c60ca91f0a24f449c0f954b38aca15644fb49c793ee271c4fe8d41128952c62be8577081d217600c885c9113086c44454afa1ce07d20abc16702ad52b62d385a90b462d8aa55c63307fd52a62d385a9148d529e1cf881ea94b05640ee546d976a2f246a08bc49a4703c469154318e6e1e12819c8670ba140bea3785d09b3b50c4a368d9d024a385a661c4a1198537ae6f484191bd5382680a841b203937f6817841b206537d62b28559172d378681d8de09bcb169c8994de19bea37f47044ddf9bca377c20c8de0a8bf517c453535ba6b62192a51c38506fa0beaa50c57d08dd527e1d08c7aa92f086ca4b40c7818e0e42a4ec38b058e3372654c1e91951526e02783fca0c3032c0fa503ba076412c20d90609bfb10646fe503b884e10cc81d5499962e0af451a549787ce198462a90ad0c2151ae54d84df1529055e2818156a77f51ac9df8a50a92b441c1fb91250c660bfaa31d463150d524e84983cca92330c40698a8ca91b159c2ac8af6a91729a415b8a8ca8cb0af44af4747872e4f643a347898b4e1e22668d46519a112962cf84a4a9131a7435083fea90f036472654839b963ef47d692c31ecd099610c8264918b4fbc52042c9857a0adc46240dd81ba00aa0abc2c902ad52061cf83cca8ff138c612547d9086144aa3dc0e70285099610d8264a8ef1ea49f754758c5e0fda661c62f198551b608f811b1b310466a3694751c9a04646e55475823a04846cc547180ea011c05b546f8f6607faa36ceb91c2e049c6ce53bd8b524ef40ff546b89ca137c529545ba04e516aa34c17b1e815196a328e4d024a372aa32c12902563662668cf8119a2370a2bac1910aea1532a31c2b714c5402e15c8bc4949329248054f7585360a5c7ba545f90661742a2dcb27057228f2805d00b16d5401614d82972009292615e8a48a04f0adc15e8a369fc7409c73b82891fc551662d4839f28ab17443d98200a70b03149c25453875250328d9c1252365514627284e317954efe2718b94a0170ae45274f0d8b520e7c9df4de39e12378c0dc8f0c9493) (ReplayFast.packedGroup 6 0x105c7c74d9f878e367a769d01d085e403a6cfc3e51b3e105c7be4d9f87ce3dfa21ac765086a10a61f3841708523eb221ac3e707ca367c3b2901f086a3f9c7698017203e104c3b283e724e61c7c2a885df20513f9e21a83e707ca098c769ced3078e403c20e9010886b0f9c1f28fe7207a10d481c4fe7884610748224ed387ce0f94a63841d20551d963b286811da53f8e2dd85989f8b0ef49e54fbb87de27723b2c0170bfa08bc3b24ed387ca3e8476984191f893b4e1f38fae992b3b4c80d476587ce3ebc1f28c950eca3b4e812841920251d962098c95003e407c76987650d823f8a769c3e5204210548094c95802e007c80f8413016e0f9464a8fbb0d821aec8028fe705063fb409a935712e213642628ed29fdb3a5c20a8e869fcf0f9c1f28fed1ecd3eee1f28ed79f8a10647d04c95803e407c20983e51dae412c3b283e707ca3eec20c8c95050e41327ddcff3050a41da76bced70d7e3f9c20a8fba9fcf0f947f382852099412e8259043083241a2825c41f082a412a76bced70d9140168368415209d3b5e00b801f203e104c05c80b70c060f9c09c840312da0f3c8f88977049a0abc4ac90050d4e3b5a824cce5137d41060bc817d129940ee81d8425087610c481e5037882e108c6fb50298aca156c50a43cf8b7a0f3a80fc3e5203e40a421284171b8d40be2178dfea053407c81483e707ca10c47ce502987ce372280fc3e707ca3e847d7841b1b99405e1f383e50cfe15f4056846c9f3715dc8d24f798b520e948174ec5877a4252744c4b51fb11b3e079894487b73a241f38fb92002105c6878fca805b02ac4b8400987ce3ee4744841307b6007c00b841b082e3f0c7e58dd5005a1c8c3948fe11fbe3e6c30f86cf1ef21afc36080b7017246e47ed8fd7027206ac7a48ec500c60c4c29780089ef33e6c130825b1eda3de4855804123aa427c94b500787ce0f948038f9d083e3e8a803c41508563ec2800c3e707ca3eac20a8fb89ffb058477d4dfb886637ea7fac215042e1e12687cd0f1f853fc61f383e51c3f13d470f43cf87ce0fac1e74feb87ce0fac4a683cf12a93d7e06993229eaf0f9c1f28685016211b276cc3e707ca500a767c3e51f3d3a863d588450a293a7e1e092d49d3716942e74e9587420f2a749c8ed094626e2748c4d11c393a2e2dc90b09a1f343c2ea85d721613a261f28faa999f139c667484f8866186442743259d2e3d9c141902086430c941904ab982c22ae2740c073240139ae02e8e6a9cdb20548a8923d243139ae01981b3011d377e2dd85da9a9f353c6ef4e6981a2292a1fcc61d07f1399e75d8eb90b923b12731ce631e7a149c7db4e638a4a148c7a34e61896e3b0a637c64d084204ac6374e5f8b3a027272ec51d022e48fa646c6410256323271fc071290938f614c81809c6f049402f928c9c4318fc9264e1f8cfe119a1fcc03b07f1387633f8cce909f21dc43a887b21aa45448dd863f006a21fc63183f309fa16ac23a884e9c33018401881b9011d384e25d88009c230144950487f80ba06cc1a8469590fe1a52707cc350d4e2f126ccc2f7071132363359205299529868e5916e8ec700bc093808c8a73190402f887510f620548a891bb23aa10140be835087f3122c1f9435188664afa108c54326050756227927c813b0e543a140678d7e019c27b84eb1919019e1a884f709d603946cc84f709d6039472286bd09e21714911821100ce29841fc809d1d423a4c7358e8b0c32383c0ea409d81ca0fe40378a610c2a14e474a8e6d1d1a18fc036809d0cd60a4c43a810f22a2004405a87631c1e3a7a3b1c50f236a38dc0e48e3e8a73185407283f914c2171429c8e4303ab01bc07286410cd621d443c88af0ec638447418e910a1e38bc02281d5016938468a8864100de478c00880b5039e393c8da8e388ec7039472383c70ec514e630a80e507f214e47258e0f80de18fc335887523c60044707453980de039429c8e5d008e383e2bd80b487f329841fc8e0f1cd210647334e0f992a392c320861508321f34320806f18d60a4c0878011016a45340ed8e3d24fe39fa64acc950832108c7434c959d0610bc74843f99d2610647094067842213c491184f709d6039472286bd00ce3254708804907f60fe43098e931cd618fc7074e119c96106472443f98c2a488c1fc8e690c82383e3e6920c992b387c20c8a611c39019e27b84eb01ca019c30d853904920a147104539850a39aa033c4eb09e2019c7358e211cc6092488386191d15019e30a80671cd2387c124c0650491019e70b861500ce390c124c29701390846278922309ee13ac0728e450d7a14e464a8e0f1c22390431f83df01ca1344108861b0cd621dc43a90d522a209241428e2100ce101425e84c31c264a9c6364e1394c23a2a708cc951d260a147304e0f9c960fe620c83f8992b01cc0238253016d0fe61fc80491c910fe61fc8e4894c301241fc453980e649841548111269e487a1a8c4f709d60394722835109ee13ac07286bf0d7a13c4268853900c2298464a8e111ca6383c7214e118c7e018404180e5151e294423a8269220e502c2478e8b106a4bd43d8803103ed383e30a82b90139325627584f70d7e32360728e5094c3109c728453989ee13ac07286bf09e2298472586592226102400c800f2242323464a85391d3610c41fc8e888a73175c29c4c8d8866)) (q (ReplayFast.packedGroup 6 0x333e27a89c3815a05124cac56712b31734491d0d104891d964e8890c899b1d949a88959099a13d44ec842912b2133427a89d90eca155c2bb89590b4a248c26684ef09ea26541f383e513ba278423a83ef09fa100c6ad92cf0fce1bbc41c87570d4a131a4cac3b507820eec1df89dd13b227844a089c3130a11d407c8c828ecb256426684f50b8a1d944ca84291bfa15fa4f3c3c10565265627a80bd13b11d964ac84cd09ea17144ca84290eca27624cac7210afe194c4ca44cd92b213341da839522f64e4466787270e42279c3a14ccf88523fc44b249e78b0e1fe2428c017004a51ea266c9e712820f042e0820b0ca61bbc07486a507820acc4f089590b4a248c014801f02ee50cc3b3901710a227649238771080603ac26649e7999e25646a681f912460f9c4f389e11d9e405c69789d89d9f07e44f389e10aae169449185c50afe17b42e689c310ca424440b4d4d92b2248c4248d4d13b93a4e3d991389a9b07e41f383e5199e279c4f08d4d202e276420183ef207135364f089a703f200a400f8017121a06840b8816302f63b9a4f3c577132925664f38d4d07d23a4c00f8025021a007c76792b312b13b3e1da86b30a7a3d9415791d307024e42749cd4d12c1386e2ab85cc92b3256406880f50572386a6a6c9e70bc200a400f80251a9a3d5c4868e8b12820434079899503423aa40bd89e09d1700a400f80250b82230c1e094332731353649189e70bc216944ec84290aae28562e68d4d10cd0fa601283e894131734502d3f710cd27e60b1854893cf4dec46b49d18b9a26e6868933e8f671ecc2e6497187760d5438293072695248e49193e909ba212446b495182fa379a1c9c393076a4e22491c4d509b213744f888e5046225a2476c15f038910d626a89dc87d744e423a80f909aa42721f4c5c120a90c8e1f383eb0aee16fc767402d92e223b47498435124600b41f483e51f4e279c4a88343205620343d481ef0a82032c1918a0892e3005c0148025003e2124502843501ce03644b8823113f200b4014801707ca05b41f78e2c909313bc2cf8e8a886b00a400f8017004a27444dc8e93072e4df47d38a0513ce4fbc424843493a3274421489f91eae25c24e8c9d10aee285427e85570dba00b450fcce51092145a4e8c02d03e61ea440687ab108a1e9c425889d0f623e9c4f38951086a40ac19d833d22e225c44e889f90d024ed43968a1520521bbc38284fd143e1cdc2d687530b0a12ec2984435805a0fa41f2901713f210d42ab8577142a13f428a83ef14121a8427784a4a0573e9c4f3898111d9409633f9442a0430fbc77a4dfd85660f044ca45fd8bfa37f46f7499587ce00a400f83eb0e2216f4381819f0aa925461ce83a1073e265450f88c312a1403e13987df81f21f7a7abc57d1ead3f3e014801702e53ed61638dd09f4f02f41b589709ecb1acc1584f4587264082650c5b309fa3284a53402d805a403a76cc393204937ae1e093ca9ba31ba41cb82fc8bfb37ac2138433205508c627a8ed8805b417c01690510afa27e42bb8a1507ce0f9411884031f3908c682882310afa27e49a889e707ce0f9428885fd0e46401c0048dd1078e353a6e8cf911b8a109c7ca4231846241426e7c41b1b9d17f61f383e51ba2415c7da42319f4e0b540e985fd002e0f942bb857d0e4e0dbc50a89f91e8a08c428882e51ec93e9e1b389b89e8b0f9c1f28f451f4e3ed420c852f1f9e1c747ee505f82ca3a4a82bc41b1f4d0d7e1af80bca0a310a44fc815902ca26e41b39050a0ab230c1e08cc6a0a33a4c827c0ad03cd412e85c81f2a04b0b1c1a582fca0430ecc9c4501f8cfe1b3280ec579122500261f38fb9001210647e9501381b227c2807c161124540160b089189fe7435c3d34fed9f56143c783498f929244e44c74feb917644e44644e918b9e174474894b29fcf16842d385a90b463faa7f1c5a71c193b360b094bc9a97446c2e54ccf885238744ec4575885227641f3801707ca009433f8467199e13d44ee88d701c2034c46b842913b2161c27989e707ce007c1f580251c9e159c2ac890d13c215d44a0810d1a953a2e1f483e5275513ce745867f09e53a2e2ef859d08520f9c00f802509ee13ac76685db11ba27c474585a10b6e16ec23a89fd13ee04344a2873701e60eb46598ebb1d6e1ed428f87e6994b16741f483eb19493b3600f801722ee02a26cfc59d0b721762652c1e91fc513ce21484f30bbe13c427b88dd09d627c400b802501c632948d844f3817a177c1f3801f002e0f946cf846d09e60db41b580b29b3f10a43b2c36b12c910a6214901f08264d4400f80170bc202e2214c4350eca10a42b289e68853367c21a8fe7086a367c7f687650846105c214901f08260f9c00f801707ca0fac012854d09ee02dc05a88d70322250408680f30d023b327f6c5b71fcf100c4f04ecf832215326cfcfe71d9e10a46cf80bc9fcf3b3c21a868112c13b3e1f283e71f3a1d942178ff288531d9421483e71fce1d9420e8ece9fcf0f947ce4d9fa03e098c80744358eca10d47f68fe7201e367a7becf8f078e3df27f3d0051fcd403e209901f003e005c93980b70eca0f9c38f84f70aa240a2802c42f082e3fce1f38fb09fdb1d9480f83e71b3e098c7f38417085e3ec27f3c3e707ca3e8c2118f9c9b3f367c3b283e71f720f94a6a4d9f8eca0f9c6cf8f9107ca) (q (ReplayFast.packedGroup 6 0x22ee1548f34822b0aa401685b90d6613dc2798029003e005c01280e7028604543b2c3c112d10466154802d0d4a007c00b802501c21d9408c8435119e1acc087924711e623944648feb117611d43dc80f90b664d9a479c2a9005a009400f86b3021e491c2dc84f30052034c4a491e10af6067c4e5891902f2263a467ca0f01a623ca08cc765119e1344012801701c20aa401684f3003e404426b8a0f0d6615e4745810b016a0462808c2a9137f00b4475c57b09e5233e154802d09e6239426990108ecb0aa401684f307421d944df8ca50af615c46e088bb116a23aca2088cea02f13cc1ed90118af223724dfc2a9005a13cc2bd82a9005a13cc4df891909c240724dfc2a9137e009400b80e1055200b4279801f0af202d44f890b5200a021c0688d94937f1cdc01684f30aae13842a087a70f56211479a8571137e27da79ac02d0af213ca4dfc1610b5a13f44b6d3b110011d96012801701c20aa4016843501a20364472443589e639342eb85d518fa42c2154c6a51d9e1d944df843505523cd48088025002e03847e7896d13b940467e788d69f03159c4894f7387664372428c10522891f8e0559400855310d44df86a51f9e180c30482310d7221441548293022e10d43b283e71f5a3e047b9806d0c9a1f8a803cfbb081640e27ddcfbb13b12146767876510a13f3e3af949e886b3b3c3b29007086a180c30482310d72041442844359d9e10d4733c4d51f9d10d621a89bf0eca3b3c3528e6720220eb49ad501189aa2522803cecf09ba1354472460d9e7a138c4ee4435937e1d7c3b28ecf046210d49a884d5261a42d4802860d1dd63f3e26c89f09dd715cc70e460d939624643018029003e18340d2871514061bc40be8eea9f8f388c2438ee2937f1d947678231141e401c26a8231141e005c012859501ce26fc7e780d91f8d401e1188ecf141e3f9e34993e49f8f05947184c7ba06a40b420c9030934f408c808841920311d963b286bd0b291d963b284d104621a947e38fcf18f6219c3d489a698f70f947f685d2934f412463d83a703e605944d3930d13413f1e3b284d10d4a527c2688231137e3dfe67287a912c3219c841491f874e31ea3b2c6bd09a23b3c1188f350b2a247c27a8f7f0852155c4b085771f8e169c3af8765134d3f1e49489bf1f7b16944e849619efe3f3c1f383e512c21d7c50789bf14360fbc0b284031e3925861f383e513ba269c20583ef02ca3c7248fc4d10b8a13e42d289611e7a3e7c3af89290ace247a7cfc9dd121a034c766c5671d9925867ab89610ebe25da7bfc9d90ebe27f279ec8d70ebe23ca79ac2310c12180c9a486b8923f283c47989290b4a247a762c0eb24a93aee0828ec49ccf155c70e4e1f8196050a70dc161204125a62bd89689bfb05847124df3a7de27726e5c0cb028125b60698e4c92ab0a1c0fa49338ace058479a492d8b4e16a44aa491f81a63b32483c105248d23e61ac93a69113401c1f383e51f3e3eb420c8fbc8d9f058476d44cd876a0f4a205c40b13c100261f280091f55102e20189d887d3109c6f943cf87ce0f947d68f9f0836372a118c4cd04621b3c1e783e90b4a102c475894d09ba03cc1cf82012122219470d842913ee3d5c4b643e984620fa2205c6cf079e08c4266801f004a0434444840b082617141f384d908063eb476784f888170e7c2d1840b0aae15f446e8cb309ba1eca205c3e707ca3b3c809867f08ce13442d18e670816387c4724889846222ec012801f021a133436783cf005223e44449119035122262668231004a007c08688bb11f21b3c1f38889120e3cf475484c51e85241e49e84cd0462009400f810d117623e436783c507ce241c9d08587123e24b46aa8939067a3e441b794991efd24b62928403098a25142be8fc6923f0f9c75b852508063aec2be8944920f24f4301801f126643a407a8eb1061e3ad41b7892c91f31acc80b488987ce00a400f8017004a4464382835b0d660cd4499888901ea3d5c75b840312891b3e11884cd0052007c0128dfd1d16068408686cf123e241c45d88f91fce405e49980f505763aca7f3c6b30a7a4464390893d0682410479d49079d16009400f810d1bfa00a40d083e7131e05ec0c188b5120e03cc3828eb70a5e3b0a4c7c3e71e7a3aa426280f301f23d0c35988c8923f1b3c2ab82311d1616942668dfd11d6253426e80f3073e1ecc10046cf899a37f41188e8b0d9e3f9c26884290052007c0d08025131e139c086891f129a25242ac8e1f89fa11d468192570b99247e70f88b5123e399e07985591d75387e70f856128d1387e47580f30ace3aea4c7c9f7122640a44a246cf885208c400f80251d1604347338e1d0d9e2372118c3e707ca263c6fe82310852212470f90128463263c014801f20a208c24b4d433041508c62e2898f1bfa15fc27a8017004a08c4424891901ce1354a434231899a17144c78dfd0afe08c42d2884912d224b44b684d52051071e1228161038d263e80b83cf1092404ca5985a509b2173443288670f52263c9f78a02931f2124201884b212213f429886ef0ca614f44c7905587ce0f9423a83ef1ab62002809d4b313ee27c42d184d50b9a219c3d4901303e90f3e2bb83ce90d320c443450518b8250cca60502b8806131a814c5610f66529a7b2c3bf1ec93fc689783ca9f4f036472d4ecf90924d7a6a6c4d50ba1) (ReplayFast.packedGroup 6 0x2b0a118d48d04610f9600991ae87b71b043a043cf879e0f6c74b84851d0d0f6e244848b20850f3e8358e9d090e4132118cc330aba2be20e7c0d9268500b657094bf15c500261ed802d04620022054c15903e500a6282908f2271007e1a69276802f0ceca114009803e0f3c0e7886510161e9c004801700520e841ed802d0ebe02a449681f50ba20f3409488dd1092399a0e7c009002e00a41d083db005a1d7c054892d003e0f9c848889d1fc61d4437781cf040242040bb8f8907ca27dc4e3852706b644c414d94231315102e0f98e9502b2499a1f2c01f079f15f41ed802d002e00a43af80a9125a0f9470e84d10ba2219c3d48fcb1f56143c0f941cf913a0f3c054801f001225142be801707b600b4014889d1fc61bbc1f38f890cfe40940e78732879f0f6c01680a90012251400f857d002e00a43af892d1d222534433855913da1ea4486893d03e6339419d81591f6a24e2004c3db005a005c014875f00110c8e15e83cc805300a400f89fd1eae25da014c3db005a3b3c50780a9125a007c214856509be15dc2e68a1b00522192054c3cf002e007c19183db005a23cc0548ecf0ebe283c50d847509aa156427e85cd10ca00a440090130c06340a054c3db005a007c19188f31942219444e801710ce1ea443787750816383437783a10e6e3a540f981f5079a0cec0ac80a90772063c30683328153005c3ba83a1079a3a5419d873719ca02a46e8860d8582182613e8806881741241cb86e923461d92054c9b513da2682014c4fd08064152012c10527a5005e054802913b210a400f83e7002e0f940128ecf0aee27747dd80e701b2102c74140298c1200a2301c57d003d15d6422882e89e716b439b84fd0b96219444e884b0e9a384c29843cf879e007a1edc8eb003d0f3e11889be80533b3c05488d7002e009407089dd01a602a400f8029002e0f947248fbb0afa393c2ba850f1aaa04560b98e24803f02a41e788b5003e00b41188f3d1d9e04542d3875f0c1a3e7a08ac3cf003e00b41188025002e3b3c070802902da0f6c4678e24803f13cc1e7801f004a329408a85d50c0504562ce83cf022a0f9c00f90b119fa342486284c51945180e0868602916b22d401684f31a1e261445a802d09e615e44a04985916a00b41e7901692830f3c26d84d726be27c2486c963225e3a5245ac0a90052005c0b688b5121a058478348b58052005c0b683e51fda00a400b816d046222d41ed8f06916b0f3c2d3896310ce1ea412293c7116924a6927886692271a9c9ad483f877a20fa472c775076e4fe419d8c9691771c2c47c48899e1a466c14d935a8adf16fc75d43cf9176104c05483e70052005c1f2816d079e24340b08ef51dee3eec20a84ef1df10f3e014801702da0f3c016823111760f942b7875f10922394507456f801222ea1e7cca5079d0f6e0b08928879f22ec2148571015200a400f81a1079e24344f0894102f615bc36743cf917610a420983db0b3a4dbc2ea88890e520f9c00f801707ca1a0405c8f7d079e10b420a8dc8917702a408a8029003e22ec01684f30af215c42ab89d9122627dc27e8ca5128a06841cf817b10c23d0c3778f490e9627f44b4c5b90ea922ee05483e707ca08c44b489eb13b2347c27a867f08d622ec3538a03130922ee08a83e707ca3ecc7d28fbf1f9a22ec7108e549a3f13d477580a91282243408a83e70052007c0d089e102f6347a6f9c7a9048932862e785571d21280e082860292d308c430489fd122625a449189628c13045408c4009a0020022301c609022a180a4e5c4b51f810a76075829c931f1704894434b875e0d2a14ecf750539046627a8cd6816705e47bc40a9815200b49f4935113960464268801f002e17840598a030b4a263a501c557204a25a24e5c0a9005a04642d284ef26a213444e5898f8b9a219c3d4898e939702a4016811909ea4d444b4498fa7de40140f949698aae10a47c0434b86964a4a4b2c3ad103d25261b5937482a7054c1c849198cfe1cca479c5a70b46286a464c39522f51d5e1da8756917704d430446038c063efc2628eb88c13045430184b5096e3b0221acd652535046630484351176046421448bb8d0225923b2d3ef141d182633f8435822a1b2a054c0a909e6175c21a42a9883e10e46f840a989e60aa42ea84f7004a005c27580e10151180e08a83e71f5a3adc25c8fb28553045415484f28adf13cc01480170af605b221ac11505531b2c08cc7290179045676781150c12180c1ca933123fe1ae208ac2a9005a13cc00b8025022a277408c80e111ae034c21a84e10af2276208cc115055200b408c86b3130a15bc4a091390f6a1ea46f9456f8b7213cc014801f0ec914ae9078d808233045408c894113d6277445d8df3075a16d439b82a9005a13cc35287a70f62424444e81ff0ea6134c23a89d90b0a15bc29589e0917727ac08c8941075a16d4154802d13ba13cc3528df30f4e424444e90d703fe1d4c45d856f08ea131c29789e091770aa401684f709e60f9c1f28571200d0466154802d0c12180c98e86b8822b045445d81188153007c05490b0917722ec80883e5216a232450789fd11cb386c49448c9855200b439b859d055200b4279857109ee007c00b80250bba23942dd80e7028e02e434088891191045608a811891cb42d41f38a0313e240142018ef6919325144fb8ca11225)))) (q (q (ReplayFast.packedGroup 6 0xf40b5823b022e3ae42ce8ddf11ea057c08ac0d11c4900f60d48353022a4da401e88d2822b09941cf823b0b3a377c08a81a906b60be400e93330c0a176c87185a100463e4c7c885250a463cec0ff8f9921220cac4059369079204349f182c885f31674999936105f106a6132859d26c24ccc11d81a905f3285c2ce93330bb616842ef9361075a4da427588e0835316749998ddf26c218143078715004e00740d490e31cc63ebc7e4852f1e8109962ce8ddf04ca16746ef823b022a0054013817327e109961b7892a822b0cec17c936904761674302821b003a087c99990e3022a099405889a3065e00f40e488e711b2100c0b28ef69347005400e8027035205cc0f04115802a008c06f811501a222f217cc33b0b3a005400e802706fa1d140b993550bbe0be40f048e1934623844d8cd5119c9268ea02847511de239c672873709fa492a3c5c19523e908ee11d833b0b3a4ccc9b089bb0b3a176c2dd85df0b421e2a497c47525491e2e3c589b109fa24d41d68737002a009c0b981e102ee07fc3de85f309d626b23c5c015003a009c48081a102e2466211dc01d004e08ec480878b126a4d544d881a102f615747a0478b8b3a377a11dc59d0476377c49a423b8b3a181400e80270c1e07e49999361136208ec4dd835b133a1c540d486f103063d1a17cc1a906561b04399423b8b3a181400e93331362438c7c88403232a26a2096c681279d038e3c293f4807b045c10d8015003a087c10c8023060a034463e8ec1007a1b7407182f9125e0cbc09682ff01be07247208e43016a104c31086831ca219bc11d8877000249a2096cc7d1d820be4497821f043603440718083025a165c08b8015003a3a4405a412d825a045c922412d926a087c4bc8ecf04e60ea415c812d242e1e2a497c2f901c6020c01e86dd1d82034410c83af07760ee41db94a3134626ec49a8ecf12f20af48de8cc885f33b0463e8e9101c63b0408b821b002a007410f8023016a165c0868ec1043e086c01e80e3022e005400e80b50b2e0be410e821b076e0aaa17cc219022e481c17c80f501e624ba17cceb505c23aba071cec104ca31f201ecec118fa086c10c803d0d0209aa01ecf3d01a23b0472b8eeb022e0df4302821b002a007401180b51e8600f419a81e123ea1c5c955840f05f24df407142f99c86391c7278e4b1c723944724842f112900f679e8117002a007405a81ab060a03447608eeb07720edc1be8605043e08640e4819505f2103c7588eb91c8e38947258e4105be00f2758c117240e086c10c8f711ec23ac479a8eee9e87086c00a8719229a0cd279ecec11d2231f279ac2df1d9d3bae72b821b1d82087c1988c7d0e2e4f3a72bc0d1022e005401180df1cad3b3e49a80f112f13b061ac8c7d81a2087410f8ec118fa3b3c4af83af072a0e42767c0d11d820af472241158432390400a802712b60b7c08a4ec1822e3ae600a802301bd3ade35982ac9d3b3a5c7b482831f0d3a5e14482871ec53a4634193ce8eb70df49be431f85860c7a35bc33d0d6d162e34b858b0eb6161c2c8874507021a422c5c37d070e1d142c586909d170cf4a0e475d8d661d72743c2b113160aaa741c4d51481399e2518a929be340dc6f8464f8c220c2432784669c430ac492f89a081c3006400780e09c3b1c2c8cf4e1ba8c207fa709c2531b191606163834d05f907c60b081f107de1eb43d58831108a123c2c085149c1b0e7415b943e9b1f0ef48d64d599a0a1e9a34cc2770d3134de65984dd1ab134c627285d29a3f0aec8694207877a0414103412f88ea135c3c788310ee204bc24784c901060fb4200846c93fb0fbc249450393fa1d620ccc5030332153a687c56111bd1d3639b84b1096a1f9c450874c9a13363c009914c9a07034469b81f4993f1d7c64f4cff8b721fe267ed04b1d2933a68489080994b1a4c9ca4ca3873e47ec0ff4ca18b7216743ac89fd0eb5327e1d08788943f059450f4c9b885a00e263bc0330256108463b4c978ca21b643084c9186260c3c7fc43119e9e0c447a54c898e86161c2c68759217a0f52642c70b032a3e2255cc035085a017ca0d4a1b818a012c0044a0f88624ada501c15f135127f632b87450d1205d24fbc705132d27c6032915480b7016c64f49eb80f643e23ccd20d22d211da184c6890cb21842162cfc11d8604846e9414d829a0c241628799030d27862cd84ed0bb927762d4946f0b99276609b9178938f108497f40098012425a3a3c0090e8d26fe0048ce8832f00240cb476980121da24dac00928291ad600486b49343002467f438f80120e3a1e8c00907a11c36004870c87ab00241ea498b801251121a2c009068926160048c9092ef0024642494d80123222384c0090e11251600493da928300249f3493d80124f6249cc00922d905d600481748c230024308402b801200aa496c42d229523ce320805f0c3600cc4799219125a023c19f927925cd24b630d918491e71904475c61b244123762de87030ea9235e09c8d30919f014495148b582564b1a44fd2a507e521260a881c9008a056a417c04b2561201e19e8c9a8ec706fc44f46f580e6096c901403980721bd43b1476580be5332306d4111019180e09d8fee8917137484141f182c207c206ecfe51ecd036e00480db01b9122679d8dc5035a3bca214c15f15710f9e1f385670aba2e821f3cac50ab2) (q (ReplayFast.packedGroup 6 0x48c0708dd30066323414183151f8103860918e4901c1048e7e8841f01c33f041418fd1044208d472c83150826109c20c84231ba63ea47e485f50086126c0708122862b3964326806d1a1a393c6e980331ca220548ae81811d860a4c09b80c5021e01dc7a38e6d062a023a728c61b2399393e30d92431c972054941920d1d85392625b8ec31c923f4430d8c71050621d49418e589c9312dc76182831cb2010c941813510324ac47d4845d1c87477c720c2851fa938fe1428a618d763f522fac13b0a5b0a0c72c430f8a22143c7ee87231f91098e2fa826300e2453405a8fc903923852131cfb7061e098c8d38fc90a5315447318b96861f3d1c11a8d0d1f320cd442d830f0f8e298453d90d50a5214b463682850506135c4974e158a1e3c126fdc12b0ecb1d948b48ca493e3094c7c58f77236e27c47614de58c7e450428788751e0a45443ae8db5a36a3d1a325cf05109221da01cc0390c96396450d8f049b4b06ec0da8f0514363d1a6bec6ff059e0cca6bac4eb0bbd001601a8149000a056c3bd808e8027004c00781a49aa3052c18981af030d23d647a933e9a7705640fb4d0586ce374267dc33d19f9335e405880d21221ea484081b103e502660348098926b137449a4ccb884a40da662c42b1bf532fe02f9208994f18ec8764c818b523202652c05f22a9325e10f8c968f170d6c3c5475d808a38fa0ccc5bf03311bd61df875c88cb119437a438f84ae3a021c3c387071d328e225922299233dbc67d429f86e60a7a4c2c3b7130931f611a92648c4b0e14a4e46018c4a180250bc3ab2135282e1d28d7c94070d6c9da49f386aa42324f1c2cf0db5140e281912893b70ed415949d39fe2173a47ec21f043623f24e4cd0510c9182e30593f8843b086c10e82ad05561a9476249bb858645f24d6c06922aa3f648d58fcc9353156487049a3873e331440b499d867a0b0c174499982ca344a4c6c01d007a045c00a802301be26344cc80d11c8a086408b80150046037c0688e41057a0a149f289da9333086408b80150046037c350899911ce394a4ccc2191d39240610d821d1201263608b80150046037c4f1897d857a354a4bcc33d189524d615c892581ea421248ac3a11229246e10f821923f924563af8de4807b370401e490f86b635d2480c3bf1d6d23f6a16835b066123d63d488671a1d0a06405880d0ffa1ea414081f491df16e49d0460b9016424444e860a91cf3a5c72082851c8923862d4913a8f030adc1e4419f83d2067a307d0e70489182e94d926b272518163d393ee881f167c9b54369856e312a188c21b043a0ef4207429d8b4e1d42132c5670b9d067e1e090bc82171dcc94040f182c2099200ed3390039025e04b80f106223d32078c31b19223fda04bd00d19223d3a00ec507076600742f0892a803b141c1d883af076a0ecc10d801d0432008c14e89bb13a626640cf8973012e0da4302810b11de03c415c8ec71d923b2c1878eab05be0724753419f8a0e0ed41d8899904e626ec1d789d305860ecc1cc801d004e067c49281790c16183c0758cd91a75183e1da83b113320ebc4e9892502f2009c00e83b3033e086c79b82971d51182e1da83af13a624940bc8027003a0ecc0cf8f38853b1e04283829d26a20ebc1d8897d12f223f40bc860b0f6a4aa2305c3af076225f419f82c30fd6057c17446058156025a14ec29d0f52141c1d7860526a21ea428383990c1e0914480460599ca267214ec507073216d43da820107620ed4305860504361ae414e48d98b52348a469c8a10a09232e3d793208f031b7400a80230a0e0df43a1859f01ce009c0b983b1075e0ed41d983990f0226ec4e9899914160b0c139932101b205943d38c790ff91e06013801502e61e0449a899d135a03640fa87a721224d446bd8900916f0b0c458c2730f5d1e0639b82190f0225f44e48273264203640b287a72652389a3c0c73704320b0c307898d19ca059406c87a71c4e4b7c714460f85861cdc2ffc2730ffa16363d38ce48a0f087410f8395072216346528094881f0414155432f8856431a195c4ef028d025e10d8219012d0be627e8a1e8593159c7fe426582ca2402096c36f025908ee65392a8822b13c466b410d8de20c7a01ec6050bfe005400e80270c1e00f42ab857b0ae215e428383fd081e043408a82651236240400a802702e216740b2840319963c7411d83ef0bba24542c886a10949099601e857b0ae215e40868557022a17fc00a83fd0c1e009c28381710b3a058400e8605081e099211dc60b004608ea132c60b00463bd477b8cbf082a3be411dc5d52621045608b8015004e05c410c89a9121e27cc0b184fd022a287c77682e1038d06a62d7817b194504564f984fd121e26a400e8605081e0054013817102c6086c10c8a1f1dda3bbc77b82e10eca017c32687811bcd043601e80150af2009c2bd81711d7204344878a03022a2362086c03d0af6009c2bc8015003a02d43028571081e17fc1fe81710432043448081650351043610c810d02c606a60d48ef708363bd20d4cdaf1b5a369420c8db30e521c8c6d582e11b690436465808725ad00f611d8015004e00f40b581a902ca4d5c08682651df5043675c816503f2007401188b1021a03cc0688e1484cb09142ae87a721221674999936111ce35e450b41a9835216742ed85bb26ae22da0d4c027002a) (ReplayFast.packedGroup 6 0x3d1c0d9829908de126c96442998c7e02dc209845319863f047ea85e7138d0a56018805314363b0c08f82511f9207348a142519f6e18fc04180b7082619940188557037e11bc048849b2376044c127c87b0cce3f720ecc63f016e104c01881d91f9206fc88b887510f645448dd91b5098a02147a381cb1d8508161288e1083b302dc22989ca829305247c541cb943639620a4c0b7087e3f040a484411f92198420988b5043600c402981bf036a3e647a3815103960c9c015824f21d226849ee4149816e10fc7e084411f921984209803102923e647c588b5036a3d1c0e583270a8e093c9309094829302dc21f8fc108823f2420981bf116a3e2a07dc2631ed502de0188053224a4d041fe406f84c63dda018c0311f1501667308fc080ab43ac7bb403180b23f440378ec305c63dac01880fb1f6e015428e81491f9202dc22b8fc1040a07647bb91611d11076621181d8840b108c1298f7703b3471c8b7414980620b8c7b5863722ad01561718f6b0c6e00c48ab80fb1f6e00c41718f6b0c6e01540378ec300b23f447e48423016e08bc12e82531f323ddc44a866f1e8e052443a40c7821e08140634149815e094c058923f1eed02de17180b681f700c417180fb1ed500c61718f6b00de3b0c02c8f051ba600c40a482951f6e076420992ba83b33ddc6e98fd105320d240ec86591fb10a666e98f7700be0a647e842959ba605247bb805f00b23f447828031084e0a5414ccfc102564b1214ac0591fa2109c0a48f7700be3c1401882e31ed60a5414c8fd5112e4bd443d8125066d0a66782803100aa01647e8943b28e63f2214ac0591fa201bc76182e31ed63c1401881491eee07647ec86150d7a3f520ecc64100be015414c88991c6e185472c8fd5094227620a4c0591fa23c1401882e31ed607647ea861502923f6431d82951f6e109c97a80610cd604ac092887b1f820cde72c91bb25d248547e4429580b23f440a48fd90c7607647ea861505c63dac0378ec31e0a198414a83490cd63f0443d91bb066d05260ec8fd500b23f441718f6b00de3b0c78291610cb609447cc81b9086e3edc14a8349029110de213863f0bce38621a4c43f060507661718f6b00de3b0c02c8fd11e0a07647ec916104a23e640dc86bd1f8210e445a41d980b23f441718f6b03b246ec43d834925ba3f021a4d421291d076602c8fd105c63dac02a8f05066e3f040ec948f28763edc2098fc900c2485219bc439025612d425680911f6e3d1c0dc92bd1f310b8e1428fd50506330c72c429588260c0a037c06f1ed60a0c14a8e5919863f5214ac06f050a3daa12fd0eb1f6d01be782863700de00dc0188e591ba603ec7db84b71f82115c436406f80de374c31b80fb1f6e12dc7e08457118221b47ea82871cb103ee31b855280df18dc02a80591fa23c1408f80c3037206b47cc8f4700de3ddc90687cb23765344a65406f864e094495e807d049a3edc32d806e8187030c20980fb1f6e10fc0a4c8b51f8103ee08f92f5098a12dc72940c38f323ddc08f910721d63edc97a84b71faa12647e040599f1601647db8443253e3ddc07080b7a5763daa02cc0591d8602dc0448fc0816f016473040898d7e01be2628fd880b33c1405b807700de01ec03c8f471ba63edc7bb8f8b0062016419b8fc908b242847ee829700620b8c63780891f8102de05b8f6b01863f2422c92ba811312749578e59024a02243bf87fb06923f82061d10d1f6e3e2c05b8f6b01f6374c9568f771e0a06ec018805f0aae343419b915b084a3d1c28e85210a3e023c3bc8815194a3f64724805f011e1de440a91d5060a31ac14a83df0426015407584d1096249b412f81e7034a48fc0a481472246032c061880281f7117495d40b79f1619347c58629016e3f2422c83fd009e14b205bcf0504c63ddc07d8f8b0bea10dc6e9825b009202da21bc557010604ac21b81bb14a228ac12c81e68beb17d47c540fb9f1603ec2fac4430bea3eda07dcf8b14c2374c12d80fb22c23a247db4a6189a2020c72181468ecb393c7cc449d837e06e47e491631e09098e0708f8a8303072478240e18302374c0708fb704c63ea4222876484c706046e98a611d86098c7e081390939098e5308ec30302374c0708fb704c63f64977841308a20a0c7e8926f1cb1098e5308ec30302374c0708fb70c8e2ae41418e59008604d49318fd108a2098a55cc0e11f6e06046e98075082610ac87f8fd0893b298476181811ba60a141418fd51cb212749c24a618302374c0708fb700ea29847e084af23f23f42530c1811ba60a0c72c813b050a31447ea48eb99463f620c0c0e11f6e23ac7d48e571fa229842168fc1251606047614a619cae3f444758fa90c4603847db81811d864a2c7e0812b1bf62ae47ec848514c1060608f81809caf23ac7d486230066017c219828511323234729cfd51fb2394635e8fc091d700cc02f80e11f6e23ac7e8861b0c8239448aa920d1fb23b0c9778413087e32347e04e51902a39441418285082639648ef8fd491d703847db84430ecb0a147ea91df0a5919363268fc0852f1ca47cc4181852e0a147ea81811fa21aec3608fd91f8210b43b241818c8210cc47581809c9f1ca47e44e498d7e3f02326d2af0a590c5688292970e463f72070c0e1062a3f02070c0e10beb12d471f8fd8862b0384091c2850d823f52070cfd10c36))) (q (ReplayFast.packedGroup 6 0x1dec3be90d50fca0a147ea86bb1fc23f641e38085000a3e2c12a8f6b050639640388f0504b6374c7e0804b00720a6c15f408980e23c140178fa9000a096c6e9803504b23e647c582551ed6086c02d8e6b1d863d1c50d852c80e300bc7d4800504b6374c01a82591f323e2c12a8f6b0372224c3e191bb08ee3b0c02c8fb725163f04025842d0631016620d8e18800b0014782802f061e3ea2025cfc11ba604ac7c540318a1e3f22002c0050a3a00c46e98465008a1e4c7e48e630392450a018c0c300623d1c02c8fc1009601c47cc404b805e3ea402e842d1cd6326c3bd8e5921aa24b47ea86bb1fb212e401cc02f1f5200d4311842d07e611fc0258ec3018a039a018c0050a3a195403e803121c63eda018c8cf1ed643247cc8151005e3ea402c8fc1085a00d4041821b0802018464d80391cb23b0c162804b00620234234877b039a056a02cc0050caa00bc7d480891ba600d402c841308be11247e48fb71cc60184864807d1f3209340df8305011e1dfc3fd83471fc20f1c7c540598112374c002851d005e3ea462a8fb7083601647e487231fba027c7a380b70187233c7b540b7805e3ea401a8297081a39aa04fc0591f921c8c7ee80891ba600bc7d480050a3a31547db841b0d8243247cc88cf1ed60b842ca8b7880b3001428e8c550d823f5410d8e63119e01647b58ec30512072a044c0050a3a119423187931f9213a473140858d8239047c540818e4a3f72002c00500e300bc7d487290e4a3f24029c50d1fb900c67e0812101d600bc7d4842d01060202002c02f1f5200c46e9800500a601c47e082c5085a02060a28a5080e3014c761800500b3022412f4053800a233c7c58f6b00a6048c7e04053a2c23f6425a825e800b00c46e98f99043600bc7d4841300a63edc226844923ee3f247e088cf060a06fc7b580591f160a0c0958e59141e286c02587791e8e07943cb805d000a061a02cc02f1f52374c0df8fc1058a283c3bf88551fc217242b640538062374c0308413005e3ea40299161119e3e2c7ec8f6b0c8a101463b828310423f0472c90d5026e20ba029cec300b200c46e984131f32134422f8fc9005e3ea401a8d0d097a130c7c5811f141e14343bd87791fba43548a892d118c63dac2f182850506142444f4031843601cc0229409006213a40a8875d08c6114401580ff1f8239847db403180e6502432a8d8d076e49c47b5804504360ccc166802b0062118c2288fc11f6e12dc76180c5029100c62328fc9005e3ea412f8401082e15445cb402f8062014c0178dd301023edc0388fd122c6117462b8fc925563f740428f770caa49c404f838f00e6096c1258d8d1ed63f047cc80b909d2007c64282e1083a398c5fa40859f16020401880711fa2458c7e4802f1ba6117404284e91cc615447a380e11ed618ac63e8f98810b01c47e8802f1ba6098407d407180e23dac0178dd3016e115c7e0845b1f92104c0408fb70c7e00c4042887522a246d425b8f471d86098c0ec8f76810b01c47b5861b016e104c04091911f6d01c605b802f1ba600c40388fdd05ee4b44058816e80e302dc20980811f6e18fc0178dd308b63f240388f47236a208c43d866680e300bc6e980711eee094c9694071805e374c05b803102a2072487d8fdd0c2e01c420980810f8a3eda040c02f1ba6111405b402f81023f440f58f47005e3edc03f910c805f00c40408fd101863dac3158f9900a607ac7a392a31eee017c10991631f9206fc10c81591a1a0f7c21282491d86286c0048e59017e00bc04291230ec6456c3bc851f102a475418683070eda09cc1bd424981863dac0408fd10062014c9518f7722c63f24212862b1f3206fc7c5915d023e4bec3e541eb806202047e891631f92030c7b5862b1f3206fc041817703ca07ac7db85511cc60d747bb8255158507ae01880811fa218a4029844307f9030e0408fd101863edc94f806e818700c40408fd122c63f2421280610066030c7a381b5011e1de48a891b50c8a3f6471f8f8a8187098c7bb803101023f448b18fc921923e640618fdd255611547e08e6103b3086c50d81498a5a3e2a061c621006631cc17092d8810300c405b841301863ddc0408fb70c7e05240898fdd03b2114c7e482491ed607ac43581bf036a21d47cc8f4722a201f41938c59222109260a492c883b305247e081d925923daa0a4c0c31eee02047db81491f8207647b5829500f239820ecc0c31eee02047db8cb51f15052624d84991cb23f540a482891ed5052605b845307ea030c7bb80830062014c14a8205003601f40f2816c8187030c01881491ed60bc46274149829246ec43d8641016e104c7f4414981f6030c05b841300620bc47c58cbf1cb24b2424d816f1f8206ac97f40c39f1602dc2098f990cca020c01881491cb2030c7bb826d0c8223cc65f8f6b23764b4412740c3805e0a0c7b5829500f201f47618f470366030a0a4c0b7082600c412481d9010302040a442498cca020c7cc8f7704da23cc7b5821925a23f7430b809904923d1c50d8ec283b33edc7cc81d9052a01e403e8ec31e8e047c0d9825105323f220eccfb71f32086c0ec8fd9016e1994041826f22c23b0c08f84b704a23f042298fc8852b3e2c0a48fb700c218fc10d80b7082600c431b82051f320a5472c802f024a02348dd887b0cce31747ee42959f6e020c05b8665052a) (q (ReplayFast.packedGroup 6 0x3dac09b804d22f1010626880211eee00e46e9802f1f5200d401d887b2376016c7618079000a3f4443b90d523a221d48a8821b000234347ea84f50d7a3f6431d80411f6e111c7e4850d0a1e3f74782862d0096049472c917514360bca025c03b005e3ea42878f050072374c01a887b2376016c76180211eee086c0488a0f1b4a3e6472c8205008b0a0c7b54041806a0184631808d098212ec27e8125254900fe046805d21c6150c7a3403b800a19bc7e84021805e3ea40028fd10c324b9c01c8dd3005e3ea401a80051fa218646468fc1000200847db84471f9203847b5821900be21d443d8815237648341a88cbf1d86369472c40218072374c02f80051fa219040178fa9006a00046868401065211b4010887510f614e4427881522a246ec7a38f99241a318c04681d31cba3b0a010c00500423f4201cc001000a3f440178fa900723ddc01d8fc108c23f248a3803b1f8200147e880391eee190401f403b9f1600e47bb80e11ed6011c0028fd10c8200bc7d49437095e39647618135231500e67c58001000a3f440178fa9007618fc7db844f1f9200e40208fd5050a3dac129822f0c6a014a020c0051fa2000401d863f1f6e113c7e4863b1fb200bc7d4850d1fba1b841a2403b807600040178fa9000a3f4430c866b218e11fc01f8fc1286e3964020844f1f6e12dc8db8ec2808300bc7d480051fa200ec30c866b007e3f04a1b8e59218e21dc86a910508fe3f24286850f1fba3c1402c8f6b04460b54049403f805e3ea443b887522a20004230844b1f923edc286850f236a3f747828f47039221240a890fb1ed500ee00080051fa200bc7d4803b008239647b5825326ba3f5401f84851f821184225813b1f9237947db403f805e3ea40028fd10c3200ec72c80411ed6094c9ae8fd50cd621dc01f8f0525a23f74000850d0d2a3f24343844f08c23f647db8fc122c23982000c04b1f1621ec8dd8875102a01147db802f1f5200046e98035000a3f4402d8ec325de0c0c7ec86611c7a3dda022c045005e3ea40008dd3006a00147e886191a1a018431f889b065245040d58fc910ee21d443d90d522a246ec8e88c63011a11d428e85ab09fa49742bf88011f821c9c2eb882d00a212440928f8a80a31a4c39f40459f3200bc7d480011ba600147e88d0d009621ec0228fb7237621fc7a382110e65012e0178fa9000a3f4430c91910cda00c47db40458652213a018c0051fa2190402a4001808a00047bb80730062480c7828f8b005e3ea42888fdd0e4e3e649798fe080633e2c0028fd100623edc31f80011eee00bc7d4825304ae3dac7cc804b22824424325404b84a63dac7a3806b000a3f4431f802f1f520a1402086191a1a450443b887521aa45446368283080a11fc23a84fd1cb216ac8db8e61113d01160028fd100623edc31f80011eee00bc7d48fc9008a094c7b5850f22823c1443b8875109245446da40459f9200c40178fa90a5213a470a4039805e3ea40228e1480630154000c0311faa00147e8802f1f5218647c580011f6e33b47ec8e51000a3f44320802f1f5218646388875286e392c72c400184c63dac7c58047000a3f44320802f1f5200e476180010096235c72c94371f8100e60178fa9000a3f4430c84af00ca3f0444c88ea800301d41318f6b1f16011c0028fd10c8200bc7d4861925de3f6444c920b000201a443a90c71e8e205423f89f11cb250dc0ea8fc11f9204e42878181016900c61318f6b008e08640028fd10c8200bc7d486190cd621dc43a90d5102a0fe472c80391f6e012c12e8f8b1f3248348f48ec31e8e04d450d914d00623c12025c0051fa200bc7d4947102fe04d47e08f8b095e3b0a01cc02f1f5200147e886410c3219ac43b90d507f2396443a8e4b1f1500860178c991f5100260e88d08800b00147bb80fb001249c46e9400980123e640178fa90042143404040218eca00260028f7700be00bc7d480351a1a00e47b5802100121f1c3e590d52376208c63a808f1f9206ac0dc81b31e0a3d1c0a8887321f63edc7ee916f0c3e16ac1f984750a1614aa010c02f1f5200d40028f77083610c42168fb71f923f04439928b00423d1a004c0051eee017c0178fa9006a002440c881d22a21e0c63a808f011a3f240d581b3022e01bc7a388731f6e45bc28e923e801300e47b580051eee017c0178fa9006a00247db80511e8e21cc03f8fc9220214347e08fdd00b2178c30e823900963f5202cc02f1f520fcc2878485090e3c147ea8d991cb101460048fb7000a3ddc0178fa9006a49fc42f864707e63f6435d8fd5090a3f0494580219f1608dc761400980723dac0028f7700be00bc7d480351a16216c63591d51e8e0a4c1828009104a1e0c02c808f011a3c140d5811700a205440b882ef05ea0084037cec3023e3e2a010c077018e0082004c0051eee47541838c6b10b600e47b5916f00123f5435d8fd9194a3e2a004c5ab00be00bc7d480350426343430e83f309fa11d400488050ef61dbc63a8534809700147bb86bb21323e2a004c4750b563d1c10c802f1f520f7468684fd100a1dbc29a850f1e0a012c028876b017e03dc0048ec2809713fc0a785f2807301bc002c02f1f52001412d825504b2374c7b58f8b1f3200d401c841b086210b47db8fc91f8221cc9458f471d8606cc23b83150ef500e600282591f323e2c12a8f6b0112) (ReplayFast.packedGroup 6 0x14c2124c3e307be092212dd36911a909661d685b50e6e0f8c1f08585029e1ec40bc933f139a422c4d942558e6e16b403a425398a61e1c39f416b8752075a09bc3e307be0f840b580f30b660ddc09b41d5a72605c625c929a80eb0f8c1ef8170807701d49b48075007607540c042518306205c1ec8532849b1a849a09251043f1b2410dc6e100b9056e93b8902807701d40ad891709da166c1f183e126e200ec4f0892711ee168439b88010fce1e9c3da81f5276e4a6a0eac55726ad01d60ad80750aae065c2bd8181122d065e8ca813589d6166c35093410bba1644699949b0949013e02791c080eb01d46ba813482ff053c0b6c527157d04d60ad919513de28042ad816c80eb01d40ad85b7026a261c47189470b3a1764268824c826b16dc8ca8987122e377c0c885890a9e153410f923080eb01d42dd815b232a261c0ea89ee80eb056c8ca807511b6238c45c89870b6e04d4474407582b6465403a8d7513dd01d60d5815b232a021c26d824d128e13ac4c380750b6e158c4a5407587ba0f7c701905900ea410a0b6c3dd07be3ebc7d0840921f217dc00783fa82b705fc0ad89e702b616e49d08197232a05b20bfc15b0b724e840cb9195043605b69ab817f02da093c45c88c709a6075a10dc15b032e465432986ef268a4d5c10d83e307be0f840bf855b0b5614c46b9920e82ff05fc46d421b91d205b44fa42058436250a0adc1970bbe056c8ca84f70409056e39b85b102b504d62b18134840b08144fd424d873e05aa10fc65d060505d639b83e307c205d2102c16d11e105ae079816a832f087c10285570b724e842bd8dc1049a014c0cb424f873a0e7c498424da32a05b4488898913560adc1ce81da84971bbc298424981f64b320b6c4e102d908e61ee83df010e10f211bd27b0a29087e10f82370ae215ec2ab873707c60f849f781970f4e012c40085ad129508de2bd855702da465427081811221087e39b85b502b70f8c1f0815a80eb012403a80b4843b12342ba85128437075c4c441358b5e04d41ec94a684331cdc1f183e10b5a4cd44f64213832227d2102c5570af607ae0c0892683b70d0c0ecd213267d075e07c816a83ab15a40c041d38682183a0e5c70b127507262bc9360833f1b7450f418187ba0f8c0c0419787ba0f8c459818182c23a84122417f89ae05b20bac5050b624cd20b8c0fb109a14ca0b6c3dd07c23d7c2a0416b87be0f842d990ef0401056e92593ee82a30f8c1ef86f10a6d053e1f183e10b0a1ef40ff4149873e17c42f588a10f6a203455f81ff23da4fe208ec3e307c216143de87b1040204740fa4137a60a200a09ac3e307be05ec299412d8dba397a095c3970dd2358a092c5a51026048e41985cc824301ac10740e387421cdc13980e2823f4cfc6c8831e81f70f841f187e681ef0edc9d240f18cfe139c23840e19f1e3e5420c8f9081bf167439387210e860df497840db8c2e33ca063c59d18a64cac1fb40c5867e0b0c2a24093876a0e542cf80928187399c5fb40bf820a0aba05bc57b1bbd027e0b2816115b900be30d8668802b00540174093802a140a048c0150611023e00a864e811b00546504089802a036a042c0150e8d020600a86d680f300540cb4077802a1da2038c015136901be00a86b480d700544d04069802a0f42032c0150e19018600a83d480bf00544c2405d802a25da02dc0151299016600a870880ab00544a24051802a2502022c015127900f600a8174805700543084027802a00aa011c37f0e7a1b6a00ec6a7201d005600e803d002a009c10f821900460e5c0b6947880470054013816b01e208647788eed00460a0c7124023802a008c07380df0d4213bc88e404185020f2201ec12d003b00f400e80511f1a263445e803d12be00740228041009716ec0294045807a00740288cf704323d8c4c688bd0622255c139895f073a491c0cf80e901d60e5c352895b25f20a8c16d924f0fb500f600e83b30a0d007601e801d12bd00f6495821b043e0f1401e804512e6012c15b89570c16087419d83b71ade2572025cf8d007b00f4020804580960eec022404b9202255c15b892b073e0f1402a87b521221ea440581f30792056419d804a80ab240489c895680a716749b7405192be519415b88bd0622255a025c91b12b9011e1b38d6e808b1c443828d8311f901064b7875f12e500fe06c8d1d27dd00ee2dd84eb0bb900e607c8e1680631b2c34486cc805f0424083802b032e2a42010c681000b09b40238266800300147e8802f1f52000420c8fb7082600c430c87cd000a3f440178fa9000210cc6e9842b1f8210647db80211ed63e2c0238ca300ea10bc7e484130072150c7a389ad1eee19841298e13250e02e400f822a807300147e8802f1f5200042198dd308323edc209922e804300847cc8001082600bc7d480051fa210647db8031085e3f242198dd3007207440eb8f471e0a45243df881524fe015201cc001082600bc7d480051fa210ac7e084191f6e10cc6e980750c060522010c0051fa200bc7d480010866374c2158fc108323edc03a842f1f92104c0ed86031f16396498a804480033e2c0108f770072374c0178fa9006a00ec43d91bb00b63b0c03c8001000a01047e0846b08e204ac330803e808300e46e9802f1f5200d401d887b2376016c76180051fa221dc86a91d108fe01041fc82851cb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x816095875f03020964102892706a226f41518ce50aca1eac4fd884506221b74656897486a315dc85685950dd20d9c02a87070e5d081612c81d785660efc1be89e70e0604ac1c7937d03ae0a8c67285570b9215943d58205108a19fca0b831083af04ac49b897b135e13540eb425982561d7c0c08259066d098e15189b284b30e3c1a8835d13660e3c09585a304c60964329853d126e25ec1288273056e267c8b287de84b304ac1ee83e307be1bbc37d8701289e015442682590e7d098e09585a307c60f7c2c3859f23c226bc4cf93ef04a21e9c1318936871f35542ca83970dd216242c3869d0d2e322403083850db61d54357805486bb04ac17b812b0ab215944d989f506ce4b021a8c12b06a2247467282a30f56159442289f506221b74656896a86a304ac1a4c559054733940b287ab108a0a8a19bc12b07c628642ac8337141a167c3508d550e7e1b7450f89bc866f0f741f080d927de1eb43d58831108a124c151869302ca16544de431f8e0e1bf401541818256159c0c0431584ea01e20cfc4ef028504ae18a803b0256287439b83dd07c60f840cf8a0710021e9c4169321136e165434980d90925067e01d812b143a0c5439b83e307c2167c3508d550e7e26dc36e8801033d0c5601d812b0b6228720cfc841062104ae01d831513ca0ed418f8a13025615741e98920825700ec18a89e5076a4b5401d812b139e0c7c50989b719ca51343d38337129d04ae01d831513ca0e541f1812b1ac6067c4db431580760d244a7839f063e284c2d78351139e04ac4db8ce50f4e42440ff9139062a264a1a8c35100760c7c5098349129e16bca268251136e155c2ae86e90e5e0d9c490435180760c7c5098349129e16bc1f183df0dde1c1418789ce869300ec6c18653139e1bec380839b0692281c4618055132616544db834b856e25e21a4c03b1b06273c07486530b3e4d046aa8061136e1a241a3d4271d150cde2d583e307be0f8486b884b0a6605dc1c6853101d61bbc65884ce863f1c0c2de803b0eb20df41da83bf13ca264c18f803b0e86167c5038741064f1a4c01f431f80761c0c2de8759076a279438889cf0dba3a2c37489b686331aac2c54315877e00ec1598a1303064de44e7431187ba0f8c0b28518861f060c40b83d90a6d01c633f873300e244da186c6ef0ff10bde2b382f6861315944a143078ace242a181c567124e276c17bc55912390bce47b856112950bc689c8982829f002c00383e307c20e7c400814f1016061c18983ca85df156450c417f87c60f8499a83ad02fd0b8e2ac88e885b715644a542c58ab2277a0a4c3e307c21f9c0a4417182e21d4215fc4ef02810a8e1ee83e30a290a6e1cd89d285330f8c1f085a924b10a5e1ef83e10b4a131a14ac7030b7a1bd43298930812716f404942818d5e2372131c84b289e1bbc32942618f3a2244379425f89aa173212dc10101fa009a128c3e307be094211bc3dd07c60f8411b42598dba51f212ac1012791092e1ee83e307c235b492c423987c60f844e9837724b107b63af83ca82a334b426740c788223ee201dc15100764d540639359143104b60b28514818f054406385af03da0964096823902f6249a11cc03b02a2031c0f682590b5e04b40c1835313a904b601d83dd07c60f7c299884d108604b428941ed807646542ad855d13f624449cd89f7135651344e240c780764654063894303da15749a88910818f0544063803b0ab608e40f6c0c700760f7c1f08c5f03da1f0211cc953225a097c67f415180760f741f18737049616b41308841047205442ad82550492145428981770de205640b286dd0f8224ec76c893682a316b439b80fb109a00ec8ca89430f8205dc12a81510aba27149a789108473092c2d6873701f61ed413087a7007646541d6881f0472244440b8ce5138a4e0c4d54239875a092c2d6873701f61ed440f82611082209c063803b07ba0f8c1ef855b087a09541248515010605dc0c186ef02b208e41b681dc84971cdc063803b26aa0f7c1f085b101f620e426484c701d61a9435389910762439499840c789a24654063825913f64d548ca89f50b5a092a12cd3590075031e268803b0b3a220c06384d327d22832063c4d10b3a17742dd80c70bba1684125c5df0aae4dcc39b803b0496092403a83af06aa4d2c3778177260d092e39b83dd07c60f844028249108a1bc428a81611209031e268803b26aa252c12c80c6847300ec48281650696240a063d373123900ee9aa803b232a0f8c1ef83e113ae277c2ad80c7121608e44f487370b5a092c49f934f13821bc4908424b8076031c485825b26aa277c11c89e90b5a1cdc8ca89d70ab60f741f183df07c21f9c12a82611052092a12dc03b018e242c8ca89d709b6096a125c1770306210421e89c10a2a020c1ad94a4847300ec11c893f273e13449aa89df232a275c2ad824b01f2260c1df93a325e2097e35286ef04bd092e9aa803b13be08e449f85af273e13448ca89d70ab60f8c1ef83e10992320c41d89c10ede092c4cb423980764e7c268935513be46544eb855b07be0f8443e924703db05dc07581ec818f00ec9aa89df02c20f748ca89d70ab60f8c28a884104c227a4423882b03564e7c63284d1047223544fb8dc101be13b44e089a502de031c19f8f1684c30f8c1f087370b5a200212fc3e307be0f842d584c7279a) (ReplayFast.packedGroup 6 0x212c3d48533289e07cc18982610309024e00182a3126e0e5c03a812b1d36000c005893f0252254c388893b07360a8c49b807507ba0f8c433886f0f52210c3ba81f30a260f2c0ac86dd06760bf41c282b2807701d41ef80c680174d4409585a50126002c03a812b00760f8c1ef83e124b2092c6c58d7f0882276c2bf4093801604a40f5408b81560502001c12b00ea000c6888298800701d41ef8fb900ea0f740018faa801704a4181812a8007024c222812b0b5201d40b580fb10ce174426883e107c616143d887750f7a07d40f980cb00060e7c08e814c800704ac2d483e107c605ac2c287b103ea032c0f98093088a104c03a80fb10ce174426887bd02b61474001812b0b5201d40b580fb10ce17440ad8cb7026d000e08b813f025616a403a800b000e000c075820103fa37541d281b10f36022a09bc13713b623520a6c1590aae04ac2d48075073e0f2c8408201067606f40bb80eb03c605044594093825616a41f083e302d616143d887750f7a1ffc0ad851d00ea17c400393ef03e6024c0fa839f079642040ba81bd04fa0dec16c814c812704ac2b2812913f6275c04989ee82eb01d4a404137825204dc478415b80ea34440bf815b02560bdc2ab85a900ea0f8c1f0858501f61ef43ba88670ba205d41cf9081079604740bb833b05c6078c05680ab1be905d6095815b02ea0bdc26682c482ff056409585a900ea0f8c1f081f30f4e3444400417582520bbc095416b80ea34420adc12b00ea0a642d485cf10ce1ea44218865109604a42f883e30bd60f7c0ad8251289e1bcc445888719ca17c41ee83e30bca1b7c289415b80ea04ac1ef82631aaa16541258d7f1b16110424f41378256137409b412983ae1ec4054812902b60db409585a700ea0f8c1f093e10e6e49642ab87b50b2605ac11d830882d704a40ad859302d60f8c1f0812b27c2228403a87370b4e49643778abf0e9e0b6c1d381ca82d704a40ad836d02560f8c1f080750e6e169c92c85571231056e03a83e307c204ac9f088a10b4e056c3a786ef02d604a439b92590aae075c3d88ce50aca240c48883611231056e0b5812903ae1ec409583e307c201d439b85a724b20eb41d583a711ee23fc482835505ee33940ce870b02b505ae09583e307c201d439b85a70ace4962094c12b0b4e01d41f183e10e6e496409483070256169c03a83e307c24f8443385d109a21cdc92c8557101a22841d08fe307961d44377833b02a31a940a7c72f0e661b2437081498ce60152094c1ab025205ac0a8812b07c60f849f088a11fc601d439b85a724b205fc0a7879f029105460a883e307c204ac9f088a100ea0e8440683cd1fc61cdc1e581d70f6207d449d830b0c1105ae09585a700ea0f8c1f093e110ce17443da88a103aa24fa0a8c12b0b4e01d41f183e127c21cdc92c87b502a205dc0ca908105b505461f183e102564f8403a85a70742075c3d881f302b220341e5833b0e6e49642ab81e0825304ac1f183e100ea1cdc2d392590aae075c3d893e1101a05ac0c78129040e102c03a8150825305ac1dc818f025601d41f183e127c2219c094848b11a904a609585a700ea0f8c1f093e110ce17440eb87b1101a22841d08fe3079607d41e686ef067604a49498ce5119905ae09585a700ea0f8c1f093e110ce174439b92590aae075c3d8880d02d6122c26c88d511a2236c1d083cb03e6086419d815911d222fc0c8936282d704ac2d3807507c60f849f088670ba213440ba84d902d625fc4e28105138505ae09585a700ea0f8c1f093e110ce174426c8175043205ac4c1856f13bd05ae095807504320e9c1f183e10e6e169c92c855703ae1ec49f0880d079607cc19d8159209e084c0f0415182ea260a03ac15100ea05ac3d881d70f562114102812b0be20f741f185e50ec20cdc4568887046e26f436f83510606144a11bc12b05460c442b283030dba52e44fd41d782560f8c1f087370b4e16120b5c07519ca05ac4de8d550b3e4fbc506416b82560f841f185a70e6e20044168ce502a20f749f4816b0b920d742b381d7091a1a4c2ca93511205075e48b8351135d05ae9f4812b0b4e1cdc11b816127de4d4448b415180ea081409589e90e6e169c0a889df058a05ac12486f1138105ae1f083e3100221043d383dd046e3394289815902c2269436e890b072e16020a8c3e107c620043d38151046e33940b089a506a2242a0a8c12b060e33941a889a480eb04ac2d28349040a054403a816b06ee075a0b5c2050e920d240a8876111562204095829702d60e3c16d82a3126d0a5e1c687b5071e1ea41e8416b825617bc1288817061e17243dc816b0ee2190c14b407587c60f842c287bd00ea276c159893f077e0bc203ac3e107c616143de838d102e24fc9a8812b11ee0bcc0be8074871b252c4ef913b26a224720a8c74907be0f844f3865301d201a438086a50cf601ec1c680fb107205421c6c5eb0bca0f7c3b088af10f219a46bb407ba1c6104403d838c861f04ac2d183e307be0c3a1a4c20506910f4667289b287631cb433d89e300550d2609582591382276c1c789cd0692267a12cc70523c2163c12791a122321abc3558055265600aa127c2cf28b90816095875f040a0e6c1ce839f04b20e6c1ce839f049e24ec461897e849f360c382853d049d09664a9899b13aa0cdc8a281810212249c50194571909)) (q (ReplayFast.packedGroup 6 0xdfc36e86e11d1601740ed8c1f0d32017c58540ed8946300415d839d01ea09cc068831d18921cdc353914f25f208dc3ed87d105ad000e0328c330076310c26b80d30a821e9c3d690910f1e347c5ec80031892230c183400381a615043d6883109ae1e3c23a848f0f62128c6008a110e6e0e842d88585057a42141f783f109fe076c09980ef01da000a032c03b061e01949be837d070204c410282290ebe0c4414c8b6301a20e3615e8d3684532d3c82d87a7212235e49198b8f186a302c3599380840b0814171838d073e16a497182008263167c350873f0dba4df41cb837f0262230c114875f18064d0437085a509ba034402e8e8b1d9a1a646108b0d00bf0d6c02f42298262230c2cf86a10e7e4f5406881f509ba1ea443393410dc2173402e8565237e309a098c38d0ebe4d04034822880cb0c3c01d80650ebe0394068813107ae0f44188c6b30b164e842c3853d0e021bec18883d980aa4caa1ebc03b07ab04441718e16826300ec26e830f01a20394032875f0262230c6228541057a16943d687a90f6220c443388590b9a142464385f2826300ec26e830f00ca1d7c1098131124a2f6a098c03b04261374068813103e90f466228299280a2d8a032c03b185a0f445a78065186a0eb4a02406587a22d3c2d4803b185a034c27180e51c9a416c64087a70f5a1ea45e2909110ce14f435985cd09f2162c2ab80f3246604bc33e806518150f4601d8c2d01a6138c1e88c3527aa1cdc82d87a70f5a1ea441888670b9a11d442c83d38a1220021e8c8c3071b24d45e2435d81aa34da1a4c56507de17344348494866f0af47c6431d881e194c07486d10d5e1aac9a0802a862f0e84681431180c23822187d3c500750c263e8839d04e64c04a0843079a862d820c3c187001b46a4006406f8df601ba181c34f24ed0bee15e8b8e84331a041b791c50e6a086439942f78cbe1c5204dc23f01365002179c3ef091d08e61d0823884770e7411d42f186da45ca177d17f0e650b8e07980f516590b6e0758d8e849b135c079824c858b039472242a38d021cb214cc3a1073e2d8a001c00322450036001800c852f000c8ec4295873e0e74596428f8af245aa143c4730955098e89c8bc484c3034c27081f18ad207c2128c08728250936694929a84970d6497b424988ce197437b406b859a01aa11dc39b177508e61ce8bda846f0aec1ce8273191e2602114c93517b50866942865f047a1c52109c2bd2015081649a8b2c83fb15ec9b041d78b3a02da0c0c6a709aa4cf209fc70112d103ee3da87b70f0a1fcc18e403b807606040eb8a73027e03ec544803b030227dc53f81e1867a0e6c15b907c83af370401d405180a21b320c0ca9f0e6e00ec07d8a8907423704539818114ca075c0f08a9714fe0cf416181eba5ca312a0f0c03b030a29520ebc4eb0499072e16192e4830b1a046e0823d06b2099c94280210c6249420c0c03b1512370453983a10b3a0adc0c0801d1485060601d80b703b628ba094c2b7003903ee01d8dc114e633943d390911ee6290c1ca9139025100ee01d8a9f01f62a241c7825914e629fc0b28ce51d160e6c19e82c30f561ea436e87ed101a103c17383c901ca4b941418c7e81f70e5401d8a9f076a060201dca9d00761d7c544839501f60ecc0c0d17b14a905fe06c84d51d9903ee52183ad00762a743af8a8927d22a5c1ca873701b24fbc3d387ad21221f4c07d8a2f06da05fc8b98a6482ff28bc1b682730ffa0b040bf8a7305864c3453f417f872a165437481758d260bec110828e81f7290c01d8a9d0ebe2a241ca8d7b269629fa049c5a709aa023623a913901f21a9c84e403b81262a2404680fb007628bc0ba839d027f23bc532408d811a16c454f40fb811a169454e408d81f6290c09f8a9d1ee62a240bf8a9f007628bc1e0808d072e29cc1a188ef14ca0e74307417f81f6290c09f8a9d0b3a05fc05b8a2e82ff04fc54e80fb14863dcc54483a102eb37049ef8a7282e30e8428282b7211105ae02e82b0829f13543538fce827f03ec5218093151204fc54f814f152e38344618a64829f024c54480fb148604fc54f83d7072e29cc4618a65073a0adc4cc413f81262a241d0813f152e2dc49f7833b0f4e1ea444e8867029b4db43a885d10b9e1bbc35284d10aae053a09fc09315120e849be86a1072e29cc2c6889d0ea21a94362868114a9024e9f4809281f716cc09f8a8901f607e40a6837d0702056c53288ef0d662a747ed817102d63f5c9f286a1152d05c61cf83cd1bb6202c25c870e82d70a1c95a8e5a82b70e7c15b9493227105369be8092827f03ec9ac8a9d0b524d6454e93e9152e04de9f7812ba1a23532094d33114c903ee54f80fb0052299208ec3ad0e6e424444e83170ff903ee54f80fb14e64d24544816519ca33f43d3833b067a508c53f40fb872e1ba48d18093952e03947d3407ba12222740b84075875a52bc4b381f4807715ec63240078cba01ea001c00302520604493812b0b4a0f8c1f0833706a226f467280070f4d002e1148d2a8007000c43e803b0ca5001e0b588008007000c095800705b6024c094800312a6002c49f8075052a031e1ce82b70799024e094800312a601d40958813106616946a6894726fa0df415940078006001c049894a800f000c005893f025201d409585f1000e0f8c2f583df0b46237c11c886510ce) (q (ReplayFast.packedGroup 6 0x2ca187c47306ca1cb20a5c75f02960c3c25c8567093112e60a5843f061d12663af8b09080b359489c430f895a2ad20a5c14b061e101221fc5a91d25101638185bd071e44e421f87b507a34fdc56f414b880a1c0c24c85570ad60f4433f814b0e5512662d28958891f16942e644058e222aa446e82b3071e0df455380cf82de3a2c0b286dd1df21af43a040b3881a02cc067830f8b5244e484888650ace1732067c40d01662d340678b53094d033e20680cf0165052e3738498819f159c1c78fbd166902ce5558af50166024c57d40b38b7a2aac381843e801b123c25c839f0b520c3c059851d0ba22194433886f21221ea43ba81ff019e101400640cf880a2b5a006c39f0b522b4447d83e10ba25164432886710de42443d4877503fe07cc0fa8e950296018c6a88037019e003225cc30f016610345528b310b4e12e2247c30f081a02cc5a984c1178510160f981af27f10c3e25d80b3081a0c3c2028aaf029e2ad2231c02916110c3e059840d091d02ce266830f09922b4438880b317710c3e26685a90ba2219c3d4824509920c3c266839f0b521744432909103fe05dc437877521ae16f4381871111ba2b2c352880708ea2b242638d550802118a266c30f081a13245528711164a074e1cd81d289930c3c15b8f8c89872bd489d8c08861f10341878b270b522b342e88865212244ec3888bb4861f1c44206830f09862d340598c0889871694260c49d0ba112f699f8b3489331b84223430f95560ea4187440d8932279c206875f097a12b456b44bd893210343af89e7097a12b458444bd893210344f3875f097912be2e68791095d12f61ce93e5056e1a4c625859527ae08da1fad33f07e910364f384b5081a2b4425dc5a50973248c2e8440d8b4a17444328867113a1ea4282840d03e512d62d281368963248c13244af81aa0ae48794499893212b62d28994894f036476644a58ace1694250c5cd093b51dc433449b89ea407a24ccacd13ce2bec39b8af527ae2b9c1d18273092a2b6c2ca90ad0dd21a7434b8055063e19cc39683651579125616188ca8927352c282448f95ea2b34555818115f5123606a8bc289070ae45e4447789aa2a1a239d0ad0dd600aa237c4f90d9911ae2358a6888db05bc783404980920ffa235d139148d11a66728a3888cf16949a944658b0e4722231c5890aa911861348e0721d1117e233845f08dd113e399844f0e69117e02494aa88bb03d450b41b38366368a0d3c1a71b4637140de8dcc837f378c78481bf037a36a222dced71f5d116686f91810aa1115e36580310d7111562d487b311b111462b28ace889f18d418f444d9ab23392225c56514110b6e501867f05b51126161815f281d111e14083190055111633f812e888715ac4ee42e98dba0ba2220c67f140510fe23a80f9094d0c3e07c830e887b16fc0c88120886f03e4a0644278dd2109a21ac04908dd10c636286730055109e17e92b922851096375867b0e6910761cd839d14b9106e32e865108dd10360b08b088817167c042440581f251621fdc0eb227d0fe61cd93de87eb091457243f389b228fa1f8c4d914dd0fa66728b3487c733945f843e18b4e4e5a1efc16115b50f76487868114050f5e6728be887a705bc4318f0687a3159c55643cf879e0f4420c8dce87a33ec42198dc8879f3e747d184271b8d0c860b28bf8863b44e452f40b7816e292a187c5a928a90bee8388f310a224112171c4f91f8509ae13592c908d90b6e64290eb0f150b5e1d0886510de4a743ba81ec8533159451f418b8b12062a147c6910055015e05d805684a3381466283e9207109361d083ab296d08de11b8af1067a2b92124c4e509c630ea090c3bd024108de1a0834317cd08a6272947e832b140436d401f832a007a109c4df2255081626a8a9a83030ea407c8180832f0eac0c040b7867a2932053c6ef27fa0aba032c321222a0174156405f8ace2c32001c003032e00ec16b80b700be0af45a780f3061d017e05b82d70076000c06880e5040a0a64114805f00ca2d6c9718cb280cb1cdc62585410f5a20c419d87a701a215ec03282130cfe0a3c39986e704920ffc67180a70cba5282109c59d0bb2168424886930e7e1b9c1fb83cf09ae3a1424183d280cb15043d6883101a216742688067210a03ac17190bb0e8a0df4872405f816e0b5c01d800301a20814072806500be177a102cc2d169e093461a40b78006167401d8205016e0af417d821301a216746168af727de1eb43d588310fda124434982850e7e1d1436e839717da057c176833f030a302a102c0030b760b5c01d859d046e02dc01d80e50b3a01942ec805f8af2017c0688dc102de15043d6878f040a0e8416d84e104a238c40b28ae080cb00ec068806709e213446e0806500bf311402f8b0480cb03442a090850f5a03ac3c78133040a0e8416d808700ca2b0c8ed93bb15a50b6e57f81db17e908161028b0c846f30b411b84d705b64212187cc2d169e10d461a430789c24c9216bc03b0006034407288ef07ae000c2ce80e900ce220a11bc213185a44f45e24229988a2d8c06a84d71ab908166228251187d04c606a824c81df0d0c0af8d6880cb2b844bc8aec80bf0e846e081db17f5000e0328c330076128c600800300be2d841cf89b081db4fdc3da405f894630040768bd91186312415e83a10d42167c9a0937d0e7e) (ReplayFast.packedGroup 6 0x4aa40e3870b02ee15cc181814a828716a41cf81430b9e274c26d93bc89e74cfc5f544b18b4a12c2264c34117c5129643288e510dd11162d384b086ef4cfc59c4145819e05141bb800d275e13cc102c20508ed0516279800d275e05142df83bd094a033c2228afb099228ca222c4a5019e0ddc3af8145001a13cc2d383bd0b8a28a406a85bf01ca425472693ef01d613e43d685730889132684a80eb0991154e37790ca8aa3140c02a454f867e23b22a6d0af0f4d0dde26a83768a974e9c525437789e603941bb84f30b8a3f0c1e984f9081b19fc2b9840c833b067445d4547808a0c02279c1450b7e3aec0064145801a06dc0a280cf155613cc3af93af156914e6a1f83750a6913ce00693af09e5051e27a80af028d13ce0db814509aa2ad42d384c0871b18bc31986a8828b00349d781b709e6051451980d50a720e3457d4539836e05142f08ac6828b0eb40a2875f09e606dc0679405145113ce29c85a909aa4fbc3d488670b9a150c2794539828a1d7c2d481b70a7202cc9f787a910ce173457985439fce126a29cc4d5001a16a424e85cd0aae35941ca9173255205dc7f393950d521c6c0c545018a025172296ca470ebe28f21c6c39f0719140e358924089d305bc712443589ea040e358843481ff03fc0818026895f08f48af86d488a30d6411e80af25f906de2d2817e828b16a409b41438286335c9fc87a7036e33a20a1c1f319ae06f49fc40cfa6920032047c5a9019d010e0a181450086039a046c4d10d99003600689db011a00340478ad117ae169c99c8bad0ace3dcc9868b2b13f22ee2047c00d011a4ce40478ad71766159c7b9930d16622efc2d489f8811f0034046808f08a2178455b4451801a4ce4072816f01b237f2047c5a7001a4ce4046808f1ee64c342288acf0a262b22228c4510b4e12742e684df16522edc04f8549175510fe9f784df2975023600689db126a02321b0c4e30b4a12ba046c00d011a0d842f08a5886c313a404683610a5a00347b98b5f075216a4584843f011e4ce428189f917fd14b6584856b011e30ea21fc5a913ba27440bc8bff211630721b0c00d26f600347b9808d011e0d8455a8b5909be07c606c81f086c313cc1b0843f09be2c0a1b0c3a90b5213cc99c852d02f20d844fc8bf88a5b4c342964537903644ea29ad3ef01b2346a296c5a909aa44e41f590910d4a219408c85cd0ad6305a295cd59267d14a626a94ba888713544e843eb8b520faa046c00d011a110c99c852907561cdc2f08a5316f609cc5c182c30a4d14a6986800c8a4f1ebc82d4443811a1d240068f73261a4ce40478443155e2bac56f85218a161ed489c4443a6724c347b983ab0b4e1cdc2b384430a422d1459c8163116e07ca290c5030a3735ec28ccdf30f69140e98684d9182113fe28587b488873a4c4e88b3886c3137c221408d801a169c7b9930d06c2146426a83ab0e6e09cc9f787a721221ff428182c3011a2aa2047c573011d0d8637490ad0b2a0d8427f80550d021c1c39645198ace13542d384a08a27137c225450b87561cdc68045079fe6132a1bbc0d31cb504ae2d2812a83ff435c8488475098e10042a5855109f605dc400837703fd140e89c8aa689ff0e54374859525aa0d841c28cee88a3159c22844f38ace159458144358cea1b2a047c67f09ea126c08c869d0a7e023c048843507fd13b62d28d4c89d3276c00644db835e24a2266c3411bcd11de26e847684930924a3543e18ebe0f820f6c3a103d9132615e908488cf135423342f585ea364a25dc36f21b504361d3810c894f1d7c486424f8dfe093a24cc5b10e99023e344808e88e70e7c70d44638ab213ca086c17d021911861de8e20885306ac21444398872323222fcb0915fa2b7c2d38565080f28142e7432f873a0e841cf8b3080670e741d08a68801b1264006832f0066101c2e385c90ebe136457e8c3b13ce1c441c78b55182227e45f944078932003419784d90b4a2bf45e5840716aa44e4848886504c9101e5e585a513ce30ec28288a710660992197c03308be1d7c006849909ba15cc33f840d065e101c5848bd722721ed43d483f4880f003426e84d111ba101c3529463201e298a197c499065e00342688e83080e2d7a22fc499065e00cc00684d109ba15cc33f840d08be0bb423084a708c62b42230caaf16560f445af445f8ae619fc20683d3080f19fc2b985bd0e061d5439587330e220a04355847306e2117c0578407219e4b2423044b9a1a20992102c75f09ba0812197c4990066279c2b982ed065e1d7c5eb8b090cfe10345ff82b703b50cbe4f3832f13ce0bb42b9867f081a129e9ef8bad17fe0f462b38912865f15cc5688b090a0a19fc450840d07a10bb61ce83a117ad071e26a84d91849052e2b3816f1ff900ce0a584991862169c5e183ab15ea003426c86a7184a15cc33f840d0ace05845f5816f1e664cfc3d387ab113a1fb442287530dde18f4399872b06761b740e382ed0a36186c019832e89331354006440d8dd242b42ca872b0e0e01520a5c00d13ce1c441c785a5016613545a68c0917d6033e2b389f88167135457a400d801a052c3af80b3081a033c59884a715ad033e0a580b3081a033c24c84a78ace16a44ac4499871e159c7de8b22819f0acc1be88dd0e222b2c1c780cf1591052e059840d17862b3459385a9094d02ce006840d0296)))) (q (q (ReplayFast.packedGroup 6 0x724999855705be2bd45688aaf15be2bac2958b0485bf0b845558aa515522a9c1cd82b705bd0b86279851705c22b9ca268af68a2f2b6456e8ae108ea03e42698c8285c30adc1d482df84e6162c9f78c4b0496160c3d582e105be211428b440d8e6e162a0f5c1eb269207ac2068f731565103656a81eb081a4ce4571440d881a2bbc2b68521161d15b64ed944d161510361ca930b1589092e06c910f27dd07ae1258aef0ada2be458385b911862c3c0f58ae30e6e165434980d927de1eb43d8883108ea16c42f989fd09fa2c042068b0a83d70b0c19e88c303d62c3a2dcc24b160e2acc2dc8b0f0b8e2b8c2ca8d550d261a7434b85890b0e03649f787a70f5a42444188475255227f40bb8cf916020c7c91445c784962be42dc8b0f160e2bbc161833d03d71cdc1cd81ea8b730c442b6424b8ada092c00a8ac484972acc2b68b0726f22c3c9f787a721224aa494d817701d6092c562456d8ada2b522cdc39d067a0b0c30683d48adb2be4583859b15de0e7415b85b9161e1cdc2b682b704e60e742c545b9871e25e4571459b95f209645878737073a0a8c5718273056e162e06c828b189515b65718549864e1652071c2b7067a0b0c07145379aae3322295c2b7134513ce5648acb289a2b4a261c8631de50dde4f58376894311f40aa43f99bc240ec6f843b182ca2b6a1bbc65921d60aba14dc55b21c105fe0e9825f036e00340bf8377071e194c37788c3048a1e9c425887d02ee1d9c6168c1917a62fec15b880e844f19ec1b282271b1105fe12f81b7001a0ddc0d1817f088a0e3c0b786ce82ff0e3c188817e83a74dec12f417f96b62f4c2958bfa82a705fc2e6408f8762023c1bb81b7001a30640e98c2c811f023c1c9825e811f0ddc12f81b7001a023c0a983f90ac2168c47a8be317d6130c14d43f998322fec1fc8c2c811f0ddc00681a3036e023c2228f48811f30645ad808f17f511160be817b16890dde12c825e869f0cfc6f3425f86ee06dc00684450ebe31142b0834f17fe0a8c12f8c1c869f15841a1933f02be1eac3d481a90f4a20345af834f02fa30741ea8bd7002a2e7a222c00d036e0ec42228c4486ef12842d18377036e13cc7a28c31054630242c5824489e712842b085a306ee06dc7b98c3117d627442688beb09e61e9c3f7810d181216345c6451981a229f225ec275004d12861bb81b7001a3dcc6164377836e0ddc2509339169912861bb84a10ac206dc0bd82a32672302427e8c31074a1bc44304377894206dc25e8b4d16be0ddc59c87a70fde4c340868b44897b06dc2508561001a52b425e8c3117fe4c340af8549183912f628c8964894300340db8c2d16b64c3460c851911c1110e1a183c887ab0e743c0434f868623b212fc34112a105fe8c68864815f02bc0bf8f73001a0e3ca46825f0b4614a212fc5a50ad902be0bf8311001a02bc12f80030ac2168c0bf84770b9a0e3c25e425f82fe02bc1c980e5001a097c1a7930d0346036471c434f8ac2168c0bb817d02f625c42218b3284bf00ec07280d126920f52057c17f071e0034057817f26f60d3c2d185610622097a1f5c17d02f62d021a7cb4f181612842d48536815f05fc00685c5069e02ba1ddc4d51d250d3e16383bb0e0a17b41a7853d0afe033a057c0af0b4a1c1488c853d0d4a0fac2b0825f84be12f6432886721221ea425e881f07524cfc5d443eb969e0fac5e240af8776171405745298a524fba2c6c68106b21b2c36680310d3a016439686e1068a4a122bacfe70b2905fe006817f1ee64fbc3d4886727aa15d22c5c6f102fa1e9c4258d8085470e5c3748595069e0b1c34e869719de0164151458180b21cb22bad48d04bd05fe00694ad02fd153e3d0854e8adb110c5f6456385f22cd226dc6f102fa36021d8c9231a1d0a9e4618cbc82a717041e08f6f10fa491c0f48395131e31a41538152815f47841aa934b13e61c1488c89710b1e0dfc32d853d0d560f9468b80cf076215fc9d980af1291133686b8cab08cd13262d489c91a99129607c945289434cfc5f6445f818e2dd218ac0c7177d0c3e0638b308043138c250401586b208f401080150daa0c5497b414b893a173a053c23d014e467a0a2c105246a081a067c73306660cc434086731a2d00360068145019e052c57a830f0ebe4ebc584430f801a4ebc0a2814b16120c3c51680cf062e2bd2187c1450296003418784d109b22bf433f85730207126c08180310d3a015418f86e10e550c3e006814502962c242648105094a2bac0678af5123e0f8435286ef023220fc1578ac108be09dc1208681061d13260a58145094a2bac0678af50b4e2abc16b85cf0ba2155c2b284d115822bf40a380af0936330c86744a5801a21440a280cf02962bd42d3800d155e12942e7856515fa114456044c386861322258c39b073e2d12256c80b2122350a0a5c145029612b4072800d09621d7c9d7897d153512c60a2814b095a050c258844513ce4f1454d44b1a78a2902256c0cf029611dc256414b828a003425893af02961d7c2b382450f4e42442618b5f077a04148a29197183a05dc26644c38b5244ec8408c1d02ee1c2c47c8b9e829700349d78145019e30c42d38567048a1eac3d487a510ce17340a583bd020a45148cb8c0902ee153c0e3840d17d5052e0678145001a4ebc2b38c310b4e09143d488670b9a1e9c8488b4d0986) (q (ReplayFast.packedGroup 6 0x13437485951aaa0d4439680550b0e1b646e885b102b207dc75d87b11a0e2d82026cb3d020a3aec29a8587009a0e249d9873e808f0a441bc83670dd21654023869d070a0e2c165805500ba43c415643798e6e2cf41de81051f8a051475d85b118020e0413a858708ea1d14021869309a24a9a148c31106f22d946aa85871d75089618881f927de1e9c8488521253603ac1128291286a1654023869d070a0e2c1658e868523089419d93ef0f4e424418881f90a424aa40bb93770d02088414883510bd90a462da873727de1eb43e987a721221ec406c8309102e01d460083c705221652184cd07183d08969f787a721220c440fc8521253603ac954822516fa2e1c1a89406844b0c44055937706de17ac11286e90b2a0d44a448cad061214f2290cc050a420d446244219804e0c4422081850b72086419e8c2316921cdc75d8fc50b4207ac60f421986224d9410c8ba50e6e2e1c16193ef0f4e2c7c3fe83bd04e2051210cc31101564ddc340836f280208d42a682190aee113c8e285f90d2e016a10cc7370156500412082d526ee313c1b78681013608642be94b10bfa0bcc61e454d8b8e2d941618207264205dc2a645b9830a009c22085d70e6e0b5418880d903ea1e9c3d59091108a4aa494d817701d617bc19d833d0b7250d434081650bda086460f85570afa13f4a61853c8bdf0c449b282d5189617ac0e58b868bd705dc05593770d020dbc2818c4f0bd617b62bb844f014a17e411945eb86de1a0404d82190afa52c42fe853c8baf0c4461182c3067a2e949f793770f5608843f6816505cd171e61188c316910de660288c3167905d61608379072e05d43a0453d982a060c61e403d863214f49d0858700791106013818526f20a8c2e38c050e6e03640fa87a70f5a20c423a82e108122fdc2208c008b8f0d6c1459379004a50f41db8ba50e6e171c58f801727de16d41e387a70b16424413892a9253605dc0758d7d05560ac40f586ad12722e8433d8a028b8f0a2c0128b1f26f200941458ba50e6e50f41db85b518964b94160941f03d62e82145c0ab0d024fb2013c185004e0a2c5ee87370bae03642f38bb106ce1ba42ca835122e21a4c5ec85c7179d175e26782a31761133e16a80d926421eb44188b730b1a13d41708bce86131a04a00921b0bf90a2e0c284cf0516009c1848737073a0adc13980d90bae0d9c2ca8693051a4b843ea82c10ee634ec6e845d784e60adc1ce85d68b8f16b4291c4fd08190c2660280d906ce1ba42ca91710d2631049d687d510120b82145c2d5099e0e740c28027056e09cc06c85230e6e0c2414587db0b8e12545c345c786de17aa291c273056e0e740c28c23067a12545d2836f1a79133e0c280270b8e0e7415b8273099e1cdc20282a3167a428c9eb93d30b42300407584fd0d4e21c42f944cf980a0b1c1a6840516ca09540c793d307723cfc265c0fd0156059c0ee44878d4e11d439b816509fa10243f387a71082228441c931f0ea6132c26784870a4614522e3c39d056e09cc2e345eb81564ddc3408e6f28020e2411a8c930d890c2615b87a9061207da2e3c24b0b16088439b93771749009e12c80270b8e179e5de833d05864fbc3d58b730fda0594173822126ed179642b8165249e1fc2013c25919a60adc13985e5080a0e3c59e85c11bd6491c43e83c10ca603a47b7806908ea300407580fd0312104435280270cf616ac05087e109a2134ca508bf68bcb09cc15b82d50bad178e42b87f5231d175e625824b044216e22e3c38f176116e69bb94348b071cdc27e9335247115b606c81f50f561fb43b9833d05860b9c9408c4a8a6b02ac09e416782ce05a4013435786ae4bda295d2eb180914865b28c23042f512c9f74215842a085c3fe451781ea03cc55244d790620b82206c475100620c44fe44098b564ea2179c5ad03d50b8623a84d305e50ae62d5847509a640aa07bc35901ed07ae2049320830b06140f5934909e60b8456882b914590b8627982e1081a3dcc26b8aa4881b178455b85b5081913ce9ab80bd0e4e397a15cc0e50572354a26bcc5b0d2609cc29a82b91ee62882206ca231aca348a170d35918b62b5c519869304e60ae429a41c9a2062aea0c2c1eb03920b8457a8185145a0af46b842e185c2061451480d5157a11d426b840d27de1a4c98c42e1830a03648ca82e1057a28ac51193ef081a1eb4349883108ea27f2170c18505c1103688e80671a710b16a1794ce830b0b1498e8aaf0b3a4ccc5828dc115be5134575818515810b1616288ef15f64c7455585b50e6e167499993ef15ee10263d88d0686ef0ddc20442c5858a4c7427b859d2666103455893ef0f4e2a8c44e81851a8a5094554440d87421cdc2da93ef0f4e1ec4848889d081a341c5614017a7de1e9c1d0801716e110362ce929b01d616d439b84f71a8a447428186a500aa1d4c37086ef0e86008c27d85f2858b23bc9f787a721224c7455a859d26662c3440b8af1030a2b1a0e4c1c9058a2b4457a82b71ae228b2162c40d159a28a406a82b9058910362068a25057a0354162440d856e0b8607280d91c8904fe357813e839307ac02581eb03920b8457a8ad1155e04a458442e19b820b845558ab5154a2a9c1978273056e1032170c59d2666370427b840527de2b4c3d39091102e2b2c2c68ab685bf1bc435b41c99b82167427b89f71b3e) (ReplayFast.packedGroup 6 0x1654349838f05461ba46238c2301b205140b081f70f4e1eb484887d303163dcc61b93ad06822f745d28105077a0d94340813b0e6a155c6f3418b871e0a8c6118d1516c9051600e838f188e06141af8027186d04ee0bb817d232e3122023c2c727a6063c12a834d01fa059c023411f872e18942a3403d807a197c157404783ba02ac8ee401d803a011c35084ef223a2df2023c11f26a22fbc0d5802717f9007608f9351003a011c2cf86a109de061c9be80610e7e44741bf837d0dba04e45c88cd3174a2dcc39b8273170e0b0c3ca87ed02ca267209cc35b1e7d011e08f801d26a2011c6178139181a0b0c09d8c370e6e0e9c06c8495263e059413882730f562f1c3f68845077a0b740a2413b823e4d441888885248e21f407e8077014250045c84139a6a200949e990a327ae33ac5e380eb0b4230cc61b83ab090d011e08f801d26a206ac013804718360cf4161839b02ca04e41158737031604ec7e28207188605dc37888570fe21ea43f5878528324c7a0c5c73707360b0c19e82730ffa1fa4173822126ee2e7209cc39b062203a4329924710fa2f5435286ef01d605dc15b85e2808f047c0d59351004e0d6c01293d3031e0ee46758bd505da03ac1158273056e1a9c50b87370a7a4be200ec11f26a2011c09c859f0d4213bc0c3873f0dba007488e8b910e6e062c7458bbc8317166c5c3401d8272061c2778047023e4d442c68b91047a2dcc00e8b1e8273047c9a88139031630bc60682c3264205943d587ed108a2e4416ed3510d020dbc9bb822105d61b7465687351852155c2bb83ef0a2a13f4619418b8272011c39b811f26a206ac01384b11836010619e82c3244e4b940204139808e1cdc08f935102722d4461785b503162e42101c475277217ca0c5c11f26a21a0450181eb186504e608f93510356009c5ae844d02720a2c5ce4047823e4d440c5859f0d421cfc36e820300c2011c61b40618b3e1a8439f86e126fa0df49a0831900c243d40154203831613bc12c858d1749062e08f935104560c4412c82dd16a230bc5e38c0d075216cc07c93210f4e42446a48203186605dc2bb870305660a040c5838506fa07c43a242dd823e4d440d5802716ba11345ea4291a49e1ed2115c11f26a206ac61b8027188d073e627927483971a0c23881c5989e09ba09dcbc70bce2f5209cc4cf17a9047e09d93e9030a3dcc09c937b023e2cf428d8c048383206c954411f82763dcc09c937b27d206141ca811f038209143d390911af64cc4597411f96ca05e41d2944d069e312408f8c410aa62e920e0c2c3074e1cdc139837b0ee6091209cc13b27d204e460d8f7316924fbc3d39349212244e45de413b827204ec5f78be515c60d040b082450f4e1eac3d490910f4a20341ea8bb106222df46028d7b167a04141de81c5232e05dc6f381c10aae15a40418bf7093613d48678cc3028107165718c012852254209dc1390276071457c8c0d05860cfc0e58c370e6e0e9c0868c330ade2f1c13987fd092a1fa461782910891072e18889e70ca621f45e38c330dde05dc1d185ab0fee36020e2c1390276072c1a1816f02be07141cd82c303b209143d387ab0fda0b9c13d8cc10ff90436086817d0aba153a0e2c15f068607e467287ab0f521e9440683d5177a0c440c38105077a171c9b28c1b0e6e076c9728b870582140c0e7919703e205dc24d81c50ad230520e7c73705e6307a0e5c18515de167c3508346827704e409d8b51181a0e941618af9067e2be40af816f0bd63304972413b8272337c0e58311030e061409d82c3068605bc0af85eb1982073c10f87b51af60e245ae421f8fd64e2c3c241cf8712311a09dc343030e0c4409c8cdf18462d2460d87370b6a4fbc6258b870f4e51043409091183e0804075816f0a06073c972885d058207c469c849b0d9a4fac60a92cb02760f3a0f8c6970d3a015418f8500839707c41a18cdf02de057c66085eb056e072c5de41f18a422b5415b8cf682734c3409c81f0830f167c35084ef2682087c39f413982722df409c8ac5068604e40c39379045604148a28ba50e6e16c45d083e703d613f45ce8a1f0523167c3509426845704e40c39379158a50f42f5813902be061c9bc8ba50e6e2c7c0b7846d19ca4b94a2087a705822e84848870b2536140400080eb0e9608ac7808eed00ba0b743738f02830f061c0f8c1391721061e09c8ac503e2061c5d8829107a9061e11e82590522110c1ea8186847b0adc5b941f186862df209cc13903e108661d68218827308f41ac868108a21634136928502721cd470e857e8433424444e929b255203ac0bb93bb1ace08620f8c5ef0b1a13bc0c284f509de134434085ed185e07c461445ed86760d0c2f68bb117fa088401f88e7027609ba2f7c3590b1a13bc0c28f7b0be217bc5f745f1856e2ec42f7c15f02de3bca2f5c16f0bd517b61a18bb117fa09cc15b824a8bd7057c778422ba33a08ac09e45d7815642921a7c569069d16e62cf937e8adb09f43fe41d9873607622a6d34d114914f61609308830f0e845ee415d82ba061a290caef15aa166c57144af9b9607d2220c6e1223d102e351840a8713057c2b643798aba379a156c3c9052337cc4064225868642cc2214219876e12ba026d239107a0ae2023ce8b1845009e0c280270882086406c822505221cdc02380ab26ee1a041b794010482))) (q (ReplayFast.packedGroup 6 0x20d43fe87d702e901361a8800306ce24d43538d6b0dd20a8c543917114f2013454241cf9ad6097a0e4c0471e8a35542ca859f0d26003412f8af527aa2bdc57d84fd0e6e06f606c84d5125d043e23a810e829f35ac047410fa7c2147c2634047808e053c08781bd039e2ecc67588850391073e3af8737008e053c0e78bad04420a245d742218ebe011c0a781cf175a06f40c893d101d6135423a83e1106e1bbc2008f88839f053c02381cf00c22eca0e7c3a10ebe011c0a7810f0b4a13bc1108baf0d4244747eb81cf1eda156414291308443011c0a7810f037a06442bb93d727a2040422c81c98fc62d9a0dec14f008e2b240bf810f0626043c0a78047159205fc2778bb30ebe0e840de86a515921a842cf86c302de1cfc3918932829f011c08781c9029e03f66758885248e03ac07486a500c203f42339477107103f63f18b7a80ef21f492380fd00ee02840c483c10b823dbc044832a829f08840e48047029e1d7c5ff810f008e169426a824b18060c9c9f7424b83224f5c9e88577020211643f18b7e829f088408781c9008e092c688814f17fe300c144c47509da1024432414f873a053c3538bfb16f64d6c7e7855f01561f8c34084d117e6486ca50424b821e011c0c893d727a204042bb84590fc62dfc0a78b7a8443043c02383890d42043c02384ef223a3f5c0e78f6d018e20343d4828903e90726023835f07ea05fc56f8d830ca60e7415b82731896092c034833b0392088433d8d8887eb0d7c189810e86bf011c1af825f15ca053c56f435f808e043c1af83898ebe13bc350911d16fd0d7e02385a502e22b9425c83f4808f011c0878d6b06be0e2400584270ebe16547f38bd6884f0d9c1cb86e90e861d048b88fdf093e3eac213843508931ea41ea44358a2207ca213cbd307de2f321eac867297d0e261af817f15a20e241c78ad687131d7c569834f093a237a1afc0270019002e1e085c100150d3e2b3855915a50cde1dc82c727a60d340c78f3f04aa132a023c38f008d002e923887d1ede03f40b3807700d20d9c005431389de01a433d869f0d99011e087834f066e0e5c9be875f008e0d44374859506ce1a4c8b8803f183a311461d85a309fa156426c84030b9a2194437884b0eea14cca27831307a90d3e19b8d6b0dd20d9c7ef9171292a3eac1ce82b70a22344a19bc3370ebe0e5c9be817f06110cde6b5808f066d009e2bb802702d2009c0c880a103bd0cde7068171161106f62d3935b11520a740de9126864f1564a5d42dd8de227b44298766821f043c1e282dd064e296c151838f06a2107452e8a6900061bc43af85590f110c9e16e810f064e0f1419b8a7713ce01840018a710b460d1e2ac8528866f1d7c0b84327878a0e3c6b583510b2a000c34982370ebe00fc54d4237873a0adc11b42dd821e24d419383c520b61ea443383171766279c001855905b90c5e3af8316864f0f141a880030b461ba41b382a3071e35ac8b8859528a21a4c193875f17ae2f440688348864f52d468142378b4608da18cc83305b908de2ac9130821f043c11b875f06120a9c5724309871e35ac2ca8ad7064e2c2211bc337144a289c6b58595056e28b43498538821f043c11b8d8302fe0c243af8d6b14ed0c260bf8d6b07a508de08783c50b8a360c0bf86a11ad64f5c0018561046e1d7c49a8bb2846f3f2c89b857e821f043c0bf8d6b046e1d7c1e9410f8612043c1768ba70736340a087c10f06131d7c176823782fe0184350859f02de08dc39f82c902c21c9c77942ed9ad605fa16ec4dd091d043e087886f0eea031a087c17f1ad60f1416e810f09ba1f22087c0030b7e1a842cf816f26fa3c1c1be809f212a3dbc273810f0d36462c23d42e789162a0a16ec56b1a610a7e6928d3e853713d494c42719b8a3e547c78433258d087e10f87b4847b13bca1c422b81d60a7a101cded1bde10ac6f441f786fe48da0eecefb1db606d46d1418b8022519a0a2c1dd10a648e209dc2e1262e07d208ec0f9090d009e9e8815704b5007600e8d6b004d035e13980c710160474405880d21221ea494d92a9017f07d40f9806301ae03340ae4027803a4ce4013813b003a0a8c2ca818b017e30bc60d824506821e9c3d4884b101a07741ea8c4317aa42b40828551173902fe0c58027027603640a283a702c207dc3d3884b03ba00746aa85870b12165434e86970dd2080c856831f00aa19cc396872b06760d942ab85731bce05dc2aa949701222e4462580bf0479080e0d5801d1aaa161c2ca8693072e30cc01f8bd9174204141de83650a06083c21382cb00a907762d684da828b1cdc00e85950d260a8c6068245007e03643d687b1177a20c42d881448317009c09d801d0546062c5ae851b1835062e00e802702761cdc2ca86930dd2062c12280d90f4e1eb43d89091106235ec5a88341163e0d947cb85b10405062e00e87370b2a1a4c1518c0d1692091401f85b501b21eb43d88bbd1062051618490ad05c2015421a8c14804f04ec00e8d550b0e0a8c374818506a20d9c1af9171028a0e9c0c58ebb0b62009c6218c3926762f52013c027186630a45e386a70099062e09d801d054606141af8145074e1ba41b3917106a2062c5ae8c431872060c378829a8317007409d818506be1ba41b3917106a21cdc2ca869301b2009c5a88c33185216d42914145981a009c60d413b803a) (q (ReplayFast.packedGroup 6 0xe040904157840e06340c48025020a0ef405080ab0561048691a834f027901164618075072e0484163818f069a064c654918704ea091c0b38044824301d42e283670dd204846b582e306c60bfc0ab8fc309ba135426c8a8e85ff32b427c42e38dd201d41b382e322e24efa171c6e900ea0d9c2e2917105c5055e2be80b10d0a433c39882ed07fd04861b385bf032215dc0ab812102d234d417f43f5a7de30c21f0d4bf09fa48721a2d3ef150d0426069851880eb0b54026831100ea35ac0bf800d02120b5402692db05460f841f883450ebe2c2410b8af087e32c343af8af687c32ad43af8aaa80eb0b54026831100e90c0e9f78aea80eb35ac0bf800d02120b5402692db00ea2ad457d8b0d00be0e7c9de818305462bc203ac1091ad605fc006830305aa013496d85c504620a8c00683e1066e156403a8aec860735ac0068109295a173c43387a910ca22740bf82d5009a0e241d693bd157e05dc377830327de0cda02fc55900bd0f862ac8ab0833f032c0cf4337811e003419b830887ab0e7c1d28ae6872700349f7831287134fbc55743018bee17e4205422f8cf61b32084cd6b001a0b5402683890212041c1de83970dd20a8c3a185950b0e1a741058013228626fc6e8822f06010e2e16a92db00990e2616a804d077a42542c38d54870f37841fc903b199640ba136c2410cf209b21afc6eb0dc60e1c02e883e836706bc0d9422f86ca08ba158c4bd245909de13b82b0869f0e2c8f24085872e1a848d1859f0dda1b9402e86990d8e19dc04242fd89ba2a12022c3bd03d21be402282fc869313bc1cb86a123461bb4372805d0d320abc363865500890bb62fd85f70e2908de28b90a6809b4ce41768349009a011c1a48237015d0d2617680af00160d166b582a315ea3594555881715cd0cde5758d41161106f60de8a94865716a489c84d90f650a6694a802a84cf173c2e884dd053102be99c80ae81af1a0439a40af808e002c6b58267015e152400580471ad6099c0578b5b062606ac4ff838f188a1d7c06b431382fe2c12057cb4f185a02bc2d481cf86ce0e5c374874122e21a4c0e78c26815f02bc57b4309811e2c12133cd6b06a200320ffc67f0afa02b4a5087330822078a0bac567086d053e0478af6808f011c03d8175029e002c03d8b230b52011c1cf875f1766018412c8bad174e13540ff8baf02bb15640ae41ff80c22eb42bb88dd0e0616f435281ff0c09053e03d814f17524d44023414f80f60c245d78267029e2eb2184c07b00162c8c6eb8a5b073e16a4023857704ce2eb49f78b710f520cec5b388670d0217448e2873509a20caa133c07b00162c8c6eb8a5b0d4213bc88e8b6680f7011c9a8807a8497159427285cc83a70e940aec18313b901ee023800b00f616a41b383970dd205743a185950b3e1a4c1c7917104961d7c0e9424b9786073c5e0415d8dd20e5c2d4836723460d44151838f22e21654349946d02ba074c6a083d528ee2ee20e9cbd717a2073e06c81bd89be0d220aecbd317b62eec03ac0d900e901ee593815d0ebe01ea0aec6e9072e468c1a88b2b165a053e22493ee819b297c3af8a6880f70e3c59840518b5201ea01bc1f5019a07cc01b815c808f011c9f48050808f01441e28047159202bc5d64119a7d2074a028c04715922ea4028875f176601840bf40518016011c5918ba902862b22023d339008e0bb4566804d8ebe0c22023c00b029e2b341c78ad7008e35ac006834e808f2a942d485cf05ae0a8c5654027897e1022005c047009a014408c817526a2009c5e285a300162f2439b8d6b0b2a13f45e1869303790466023804d00a204640bad351175104667a2836714be35ac5e1848d27de1eb4374859510621a4c8b88d47178103f64f686f111461dbc1254051809a03f42e0811902ea3a7c05e8ac902fe01443294175823203f40268047066e2b3208cc2a701fb013407e8f4515924fa412f40fd809a011c5d481cf1599013613381750232013407e42679ee6099a028c4ef22521abc89a871f00a1099e023804d04ce0464189817484cf2b6c0db8bea82330d149a8804d008e0d145f8817504ce2fac1af8bed0d4e11d408c8be9057220e427e93e0823302b433f84f50232126ca50853f0d3a02421afc175009a011c0c8857727ae4f4408084590fc62dda1a2cf7302ea01340238adb04be099e27786a1223a2dda113c69b299d05d6023804d1ee605d2002c267000a18c20e8c4dd07e107262b9807082eb24d4536404d809a05d4005804d02ea2da4023804d02ea37ac1b380690cf61bac2128ce722e2001c43e81cd03a2357c17f8a4925a607220bac04d008e05d41c9833700d2360c329822715790cde189817e851319f467041c99a9e2e2a0bac2a7009b011c0e4804d221605d40138337186a156427e93d506ce0e5c3748d6b0b2a35548b88c310d26127c61581c701b211d420183ef05124a941ed8d611ab63184396432b8fc644741a286ca85130a2439686070d950a263408b9282eb009c9ea833702ea1cdc1b386a70dd235ac2ca91710d260a246048c0709fa03642064289a472228c3b78583265e11d4612424b89fa1564125846282eb0eac39b802706ce1ba46b5859522e230b43498c2701b211d4139817513f9092e24c8530809b3d1402642218ab24f1a026c047009a24d4546404d8392011c0264175905a) (ReplayFast.packedGroup 6 0x16a40c44197a12222740ea4193804a06345028962831b33943d4880d030e0c3a0abc557004a05342d48156829b007c59f85a712c60e84031811f029a4d6a0c4c5cf10ce1ea40c4415782ae173a0c4ce1f263d05a62ab85d310ce1ea40cf81f482af219c3d48e1f03e905360238b330d4a4eec5894149a7de30220a3ce3105ca3a62087d3c3098229c2082c737074224548f581ec814b036454d4063873a018a044c5a3021d018e15b9130804b00944f380a4804b02941e085c1004a051c03185a3297e2194433884b0f5233940448104828f029401283c5000652fc43387a919ca04de461800a8113082c0bb808882031f6411540a5804a029408085a7026e33943d48867297e173c2e8856509a2018c626847705fa1a8480f41378202169c0a3810506a604da0a3c01f189a04f69e28a6c826f007c9e281490075041600f8003044229b2080c01f01fa1ea44338101189a122c5464101803e03f43d48867297e018a052c025078a02940058ce50f4e1ea444e8867297e000c08087370b4e0e847f189630ba20a743778557234a13ec25988008203002c67287a910ce059424583c50066522c68940a5804a02940c781010b4e0e8409b8317003e04142b28a6f195e292a082c4a7193e0cec377854a8203007c07e87a910ce122c1e294bf0006067452c40a5878a040400181050b4e0e84052813799ca05943d387a919fa2274433833b029902961d08d030b4e007c5358577014a1594537867f023e35345388a4b06de02c40e280f0823f0e8439b886510ce21bc44e87a90eea3f8c0fa8e95079a0c2c2b640a58aee06442538c9f016e1bbc0cc80a50879041600f80fd0f5220344338105100e0b9a082c01f278a29da080c01f0b461564a5f886510ce22743d48ce501fa0e844f69131057a29aa07ecce520b629da031c593000500960128907001637ac6758ce50f52203443394bf00c601dc276811e80f727b48438806804b00940058ce50f4e1ea444e880d10ce01ec08094bf001604dc11c80630796428c0c7833b0b42173c2ab856501f901ee0129351001633943d48867101a1e9c44e810500f604de9e5839903224f449eb800b100e0f2c18a833b0b4e4db44b186ef0aae06640f280a104b504160058ce50f52219ca5f880d0b4a173c2ab856500f608e41e580630676063c07ec5d703ca02b45cb4063900e031c5dd40258b26081c0c4818d1f8a1694012810502ae007c03180fd026e04f46228bfb1832059467d413da97e219c3d49061027904e60059321099a1e9a08fc593185904069a880fd81fa040439b85a70272047c9e993d701d630b40cb8bc4823f007c08f8147049a169c99087a70f6222743a7829d0dde169c39b8e0f0be613ec7cd4147981205a45e14139803e047c7e28c2d01b24c8426a84750f4e1eb43d488011062219c42c85090b95047e0058fc517d9040607e801f186230d45f893d727a23f140c89321020216943d484d510ce172c5c9855701561164a0040fd823e073400f81930e6e15642d181e701fa124c0e383b90756073400f81930e6e141445087a928224c7c16080cb028e04e207ec5590b46124c2d184d501fa30220f3c1eb1785073600f81930e6e168c103802502ee0b740f58c088327168c005802501fa2f7a08fc4fd0ab2168c28e801f18622fc499081650f4e1eac3d4884510ce047c2e58213090230ac400857d1b1505a628588d28293168c53b80fd14d50226186876680f7007c27786a10112428c12a8d3300f6119208fd25b1869022635084ef0016167c08f81490112141445087a90a16302c98f84fd01960a1c9f041498d4213bc88e8b92823f16945e48bb501fa2f14044c75b279501ee0448c4f059a0ee49bb813880c7022415f401f85aa007c057855905aa047c031801f015e168c005807b0b9e219c43787a90eea031c9f78d6b1699047e9a8807480c70b5400f80af0ab20b5400f84a500f5011640b9093018d00dea3b8a7c803f011400f839700ea00dc031855706ce1ba404287410e6a194434086bb0c4a33ba031c04500ea0d9c1a88d6b071e0214a5686ef0b9e327c433947716bd00de03a938f006e15641a88b4e806f01d49c7839726fa2d342d2814a803f0e5c03a801f06ce1ba41a882a31ad60e3c04287410dde0bb434b80370aae1cd43408c9719dd00de6eb85a90b9e3c3464f886510ce03ac84887a927de047c40b8c44804f1cdc1cf85a90b9e3c349ad93bd10ca219c16b80630f523fd40138036823f2a0c1a48c1c807b1acc01e8e08803f01d49c785a9003e0eb41b383511ad6021437787890ab2073c0904085872e1ba43a185890e821cb467a8148803f0e3c03a938f003e15641a88c34803f01d49c785a9072e4f1c2e78a8d10ce1ea40fa81f307ea05a406581590d420c04277859f234603ac254808509561b74372940d07da4b4c23c805d074a0f8408f8c0f186a1c4c00f4169951a0d241fa4051873e01420b3c4f503fd04862ac8c2c81b7060c239404580ea07a41de8045040e06340ab83670242036c0f3816704ea0bd49bb40db80ea0ef4103818d27960d9c0ab826d21c6062408285350112045c0d5857d039a4b2c340835f04e237547838fb91fa6036c7ef412180ea01140ab8367040e06340c48025077a041409081e702d20ac2090c075008a055c1b38207004a0ef408281cd246a))))) (q (q (q (ReplayFast.packedGroup 6 0x4220b9c00d0625053e006814e82e30af42414119835604620b6c00d061104f61cf813c82d71bf42804169808e2ec2026c2d5009902be16a80ae82af06ac12f408f8356023a0a8c1ab02fd01961db806481f70e8c07d414b88a6094a0a0d3e51535047e9f4838d07ed00969a88024821f16a40a540a78cfe0a6a038c0ad0cfe0a6c627937716ed00f639b8a8c804f0e7c063888900e2202a012c03d003e1694012802708ee07142e84027804a00f401380eb003e029c0ce87a70f524244433929b02560c4408f40258282009c012942f007a043c8ac801f02e605947834141828200f42d2802701d6007c0c38061027a08043da87a907c600a40ab4141807a00940538168827b0eb41d48bc8821f007c09e410581564a4201ec02701d6007c01e81050b520e7c6eb82010f6a42443d4880b03e607d49fc83cd27de031c13e810f14e2298c18882d928622a6a087c105004a00f42d4802701d60e7c100909110164fe43da87a903e607d41e68f0d0aae516400f895504fa0a0c19d80cb02b21344a17814105b21e14087863119e10506734907f03a1041601e8027004a044401e8025003e041440687a920b611a2082c025007a009c075801f0282201c0828025278a28ec51a8caf07e504160a08961100e1ea40f981f520b6041451d9379148d050651c8323057a0e6c8428b3309ca2cdc6578b12807b009c01e814102a1055e672804682a316a4075839f0402424440587b51e1a155ca2c93f906761ea400f93ef19ca13445bd84d90156072c5f941418b5203ac1cf82010f6a424440587bb28b213440c387a903ea032c1cf83cd27f207cc00f80c704fa2554141804705b20dec350810f8952313c690403d804a00f40a0815102ae09649f9810e82af009401e8141096a055a0a8c01f167238340234141862200940a885a502824fcc26c880709aa2d545a284511635054600f80f121a2054201ec0610079043e40380c71649022e28293f7114100f6012818701164fcc01285a5003e031c1878b11017e02ac340937709b2313c14d8b28804f00f4013816d02d6009c01e802502e2375c2d4810f140a13b40ad831114c505c69e285a51d064f04462416b804e00f40b5816d88ee16942e888670f524f141a2416b804a00f4013816b1bae16a40878dd70b52039472d80a90149043e00f8a7109aa043a0b5d3c50b4a007c51c8e830281009e030803d004e4f1401281690b4a007c5468a6d015333943d387a9032e40ca013c16d007a007c0548026817f1744433886f0f521dd40f9810503e902a60ad8dd7073e167c350937d268234447eb873f06fa0e0436e86e102d629a467281651d161e9c67e8d1314ba0cec13f829e804f375c2d481ab14ee009c2b2855914de02fc2e88a4b032e12ec3d380a882db4f1401285a5007a291c0b88a370742007c51c8ce502ca1ea467e8d1326fa219c19d833d29320e0413394bf03921b545a34169a78a28f2095c3f5025630c20abcb2b02e22d7a0a8c4ed167105062e8886710de1dd40a0414d89b22d520a0c7a903ea07cc9f7810516bd03c69f78b388117007c0238171167d014626c8d2e807b022c02880a7003e1594078819d0f4e1ea4433803d2122047e89c84ed178500f62d488670ba200f444e909109da075461840f1803e13bc0c380f119ca1e9c44e909122721a845e0867f00c22f240cd86c281e3011c014806117e1022e02880a70b52173c43387a9003e067402880a70b52173c43387a903ea032c00f84ef011608f402880a70b52173c43387a902ae050419280ad09b20f5a053c025003e0fa43d488670b4a173c2b28b4b015a19fc14d8c4f26ee2c5a041c7a700e3424444e816d2551018e0bb833b01060792028c157014e01441cf85a9003e33940b287a70f52344c848880d10ce0adc840820127f2201c2e785d1297e05dc19d856509a20534031807101e209642768bb881e3117c2c6831480e300f42768b9f06ae3072031c18700c22f6c0388bd080a303c40d5801f00c615942ac811f017e16a42e884ed09a22fcc02880ad0f4e12ba08fc11f073e007c01e8bff17f22dc4056867f06762dfc1378c4f0535047e0ad804681e3056c07840bf8e6e0e7c2d4886510ce047c84882150f52420405f820080c70e7c2d481ab13a64ef42e78063004e0cec0bb8867008e1ea40f9815903c602ac01e8b7e81b70cf406d414d913a4a3a078c187008d029e01280f1032605340538a0519ca1ea401e880d09da031c59540a7829a009467287a9101a201c43387a7113a031c00f85a50ba213440538b250b1a2c42053c5a509da2d7c5a280a716350536012801f0aca333c59b40f182ae01840a680f1004a06341d085a509de33940b287a719fa227419d8fe30ea21bbc0a840f1804a007c2b28b37015a03c46279377162505360b48025029a16940c44157804a007c2ab81570332067c2d485cf038b219c3d4819c833f155c59a8ce50f52219c2bb88df169d06769f781f302ca2faa0ccc157033206742d48557080d06762ab85a9033a06260318188833b155c2d485cf10ce1ea40d5801f27de009c5ff419982ae155c012819382d2007c59c814d1c1a0626023803d9eca0e0401e415780c2055a0b4ca051d35055e2ab8025003e05a40ab8b530b9e219443387a907c6339444e9091003e075459a415782d213442ab81570326) (ReplayFast.packedGroup 6 0x96403d807f047605cc0a88aed15a60da419e8ae080ff2bdc0db8c2c80e3009c0578071008e002c030807b17f6101459d4071804e01c4030825900f601fc2d2808919ca1e9c3d69091106244e45e98bbb0a520364745850d10b1022614a8b4716b60d2c596407f815e2d3c131881b033901ee14082b3070a0df40b581f12856111a03bc2c30bfd01c601389e700ee360c329924710fa221437780eb02ee1f8c03885e5170901c609c8c2c8047163c01140518ab20be2013c05126a20e2c028934900a24d447b9930d27d201c4268855902a2168c01385cc80e301449a88f73261a4dec9f4815100e201ec023819315b22b941d181830de226a203dcaa3289a2aea038c36b0d02447436580050cb601c2013c86510ce42443d48027071101c68e180050c0208cc00790e880a301c403a807b00e201fc3af85950d261ba46b585a306ce45c404285590dde022402884d10b9a21944258403265902269f28c2480ff165434986e9054635ac1cb85a30a3a01d41b39171010a01fc26883db0e6a155c2e688670f5207cc0ac8d0505960bdc3f18b9f087e2e6203fc07f00a314749a2805080ff4f9461d407180e21d7c03d807f014200b42ac816f0b4605445848ae5264213f40b287a90f62022443385cd090233042c240a18ab2043c2cf86a1030e1cfc36e811305f2011c005832b167d01fe2ac807f09de13d4268807b00e21d7c2d180fa80ff01ec038875f0a3a02fc2cf86a12682447439f822d0dc2028433f80ad0afa52843619249289201fc0ef40a18ab21b7408984d90b46147408b85cd10ce1ea40fa80cb095212ac1fe8479001e028401590f90ce6520a089c2f917f102fe03d80710ebe043c33f80ad25320fb4964855926ee2e7c05f8b7e821f15642d180fb09b2135461d40fb8b9a219c3d481f30642112c21f8bfe80e301c403d851d0b8a08c4073859f0d421cfc36e80f103e61eac42282f9216e2b6a078c1610761039e28e85c50462168c0a88af515f62b6c1d893210e6e13f4047c7a70f561ea4400884510ce039a038c08f0b3e1a8439f86dd030e03c42ac84fd143e01c2078c6dd0ab213f450f8be9008e002c195856281cf4ec42e6408f811e13d433f80ad25320fb40ce87ab108a156427e812d00e102fe27e8088811f15642d1819d0f52219c0e385cc81130594750932080f702fc07381f900ea1474188806104b205441ea807b0346023c0448183102e33643da87a901e24fbc56f40f1902e060c4d1833d058603ea073c0bf01e2168c1c7831100c209640a8819301ce2aa48c48aaf154a0e6c1b440e7871e05bc12c80610a3a194c377887d02ee32ec00980e70bca2bac06c81eb02ca31e2078c0bf0e92168c28e838f062201843b0815115ea05bc45689091556064c003806902ca07ac309867b0e721cec66a8ccd0c7e0a5a063c38119b902fe1c7831100c2096407880bf0ab20e7c06384d509b2043c089836f16f651345c1410f97e6513460840c78b4617344ee886510ce060c84887a922722ee49908046817f02fc2ac85a301b6071c089836f018d03c6030838f0b46043c07885590b9a053426a811306de2c6a078c8670f5207cc0b280f0821f01a432980e9248e21f434e867b0dde1a9407581770ab202342d18152800f001c32940db8b4617344329091102e30241dd8bb4818f173426a8b8c817f219443390910f52205c0a440b38dba32b2047c19702ba2b2a044c5a301062baa03dc1510a3a17141188ae700f6074a041c559077501ee26a815115e9017e27e84750b461cdc3f38839109a13f42ac82b908061d2ca27404580c2005a016c6a1226d009e40b8302802f005c0168025011e4d249bd804d004e011c56f818115c9009e00b802526924dec016800d011e009c569816d03022c32013c017017a0cec86e83af004a4dec016808f0bc243644dd8aba802f009400b808f018d005e0138311002d009e012802d001a023c0138ad3099205b2013c02500ea005c016808f04b2009c023804515b1009e012802d002e09642d4808f004e036c5754027805a16a406d8017011e009412c8e0d1595005e00b8025001a023c584802d00be043a00bc017004a023c0168af50106053a00bc08f004a005c03a8adf005a0cdc2d480bf00f62b0200bc027005a009403a800d011e02cc5708d41002e2b62013c02d004a023c0138b0909922b5a013c025001a023c0138ad315ee38340b64027804a00b4047802715ea020e9f78083021d009e0168089004e011a016c02500ea023c0168aa7155e02ce50284ec805b3dcc012808f005a2aac012808f001a2ac42d18075154e0e243d4880d10ce201c2e88aa9154601ee268858c805b009403a800d011e1714059807b15be4fbc3d48867005901ee4618025011e031c012808f1efe066426a8b0900f62bac00a8ac081670094047819301660222063c4b515e902ce7bf84d100d21a741174089804a023c0cf80890256031c059412b811e202c44e84d50a0a2c22044c08f0b4a1744433886f0f521dd41c980c715ea0224095419f811e16945668ad7032e02fa0cdc47d1921066626a816c832f135456840898d4e124c0448504832701340058aa6831b135426c8bf282cf142442c4089914222943b88088822745c405680a70226059a0c4c24d17920e8c607414d89aa05320bfc399065e4f2c11c4109822e)) (q (ReplayFast.packedGroup 6 0x334065802719ca05943d387ab0f52211443380330e6e1d7c2d38a87017e000c1ee80af01b709cc99340bf8ab213f44b685cc8067001c03b803d011e055c06680cb004e2a6c5468033017e000c1ee948b12f202ba05fc027000e2a6c67287a910ce1eac42281650b46156427e85cd0a2a121454d803f1519023e0038157004e164c0068a2d146600ec39b85a70ab213f416a8863011e07ca01ec077000e009c9f4840f01961b740288273000600f49eb80ae807b33943d38e8b007a4c9a04dc35b00b21cca049c1bd153501de00380bf02ae024c06680cb004e14b4a54809b00060f740578ce500ee1e9a066c02714521d7c51940cb804e033203bc0e504e601dc99380a518fd026e003802719ca05942ac84fd00a2026ca2687ab0f621b74057884506b645c412487370ebe16149d88a868127001c05f8157004e4d445128a21145a024c51940778e6e0ea4049807714f902fe013800727d214b467287a7212211ac3af831c815f009c541875f14f102b62ac8a1481573b54756852f1da102863c6931e8137168c1938ce4811b0e94a024007a6f602344618007004e01ec03080030b4a026c49a8347150d026e1a38bc2811b001c013807b06220964030800308ee026c0468a3d14f215640e9409b88ee2c9c2ac80da811b11dc001808d01b63204090408d81622d32003c0ab01d21a9432986ef1186028401385c500f609640308069000622140a8867b0d3a02b452e8a25011a001c04d40ad804e02ac03d806104b201a434e82b70006168c33d80a101d21a9432986ef011a026c1a38a7c81570284013807b0622096403080030b4a10740558a63146e297426a815c8157107405680ab28c6020ca2d40ab93463a0c05540ad9476020c53e40ab867a0f2405588128143009c188806101420a9c0a882bd022208dc75940a1804e01ec00185a300c2096418885c5015a01a432980e9110a1a7437786a5126a1374003809b068e2ee2003c0690cf6001c52486cd014213e204dc80f1a32168c19e809b251100862ac8020815b009c03d800300c2096418880ad015e2c945dc839f057a0d72057c4dd0736057419e90272512156418c8812815b009c188811100c2096426e80f5015a02ba058c55906c102be07281091c2d02b615d833d251220443c780d11a3d02ae2ac81228137203c405809b0249029e34a8876814301a4340836f0afa02c413585f709ce15f4144409b8a4a1dda038d0031ff610cc6ec402780e2009c9a893e90019009e04d8071004e4d449f48f7302ae52b499c8b0515c2144c2a18afe8137018404d8071076a276c013815111922b0a04dd35100e1022606c80a103e901c60388089015a1d7c0c3809b014e00342bb8351017e06345fc85650b4a03ea053c09b00e202240c380ad0ebe009c60185751889026e0448187015a1d7c038809b001a15dc05f80cb014e30ec2d284d90895029e06c93ef0f5a135c5cc409b85aa01c4044818702ae02b43af802707e22e8c3f1836f26ee1a04145809b015609046278c2121c6029c19e85fd187d02b60448071004e02b40c3807f030e02bc1a8857717e22fac05f85a717d2159421f40afa7aa2fb40e78c2c815b0224013818700fe02240c380ad0aee02fc05780cb8fc60dbc9bb86810482471422780550bf2016a05fc4f50cfe040a057c5a5038e112c5c540ad811201c40138c3527aa061c61680d90e6e4c84050c7ad0f6220c429481670be501fe006807e811301c404480a1001a13bc056875f015e1a8488e8b74815f01c401380af014202b43af80bf00162b9459f8d59048902fe056839d0ebe0224050800d09de01c4350911d056e076c56340ad804e02bc04480a1001a13bc05680bf0b1a2daa05fc027015e0284044800d09de02b42c6840f262603c40f987a70fb205bc77686a11dfe1c2c0008305017e1d2c1d58273019608d414282a08197028404480ad001a4df42078027015e13bc2c6837d06fe05bc38583310e4e0b2455e40bf8bd21d84457888c815b0224050800d015a011c5da8acd018a103a056c027015e028405f80ad15b62cd45ef88e101e20a42056c0a100e2062401380af0112003427780ac817f01c40c48027015e0224050800d09de002c056c6a1081e447436e80ad0e6e2e0416180f1116207ca056cc0f15f60cfca0e40a181421d7c038808907ba15dc01380af017e2dfc03880a10ebe02241ee8027015e15dc05f8b7500e202843af808907ba009c0578577017e07845c440a181120f742bb8027015e02fc5bb8027015e02241ee80a126fa0df49e58577017e2dac2268b16814301c401380af015a02840238bf1166a024c5f540a1804e02bc044857707ba02fc5b58027015e02242bb83dd017e02845c640bf8fc60dbc9bb86810e661cd48c0800f27650286038808907ba15dc05087e306de1a0417781048143062405040ad80e202241ee81890aee002c0c8810516d62e34050cb81058609cc9f787a70ffa1cdc5c94089804e022427780710d424474050875f174502860138b8e8113009c03880890ebe31140578c0317b6055c1f8817f056e09cc67b858a811301c40138c35178a30b40448093169d02260138071185a055c1f8802700e213545e28c3507561cdc0578bed27aa383c23a808927a603ac2839320811302bc5f68bc504e6125460540718622009c057807100c2) (q (ReplayFast.packedGroup 6 0x5460038bbc829f001c5f2414d800e306a0a4c0071829050e0038c0c8283001c6114139800e30ca09bc00716b904ce0038b488263001c59e412d800e2d42095c0071489049e0038af8824b001c6174123800e30a2090c00717f904660038a748227001c571410f800e2fba083c007180904160038aee8207001c5be40fb800e2dca078c007163d03b60038b8681d7001c5d240e7800e2e7206bc00714ad03360038a308197001c5e340bf800e30da059c00716c902c60038c46815f001c55040ad800e2f72054c007188102860038a928127001c5e74079820e01e2045cef91dfa107c77b40899e3e021679884191e55020e7128ef105063bb203fcdb91e3501de2ce85d880df01bc1df92f080df01bc9d14075800e2a2c540833d14e9003602c800c80d7001c03586f11d163012035c00705f22f92031c16f098500d601a861908710076003801c80bf0adc9c640518ab60be2027d30321f248bca2481de809b1a842078465009e34ca023c2bd026101166ee9009024e39ba014c029007b001c8eb4037800e2e42014c00715160adc5334027800e2f1c5a88e01186d00961c38b8a80430dbc06b401f800e128a005c27308b9001e0058007003d002e003800b0042001c9e240218042001c1e94017877a01e412390bf00d60ce2005c00b030e005a006c18f0ce1002e010800d00160b540b78165000e3c1a006c00d000e00940138037008e2cc455285a7005100de01e80370756001c1e8403d806e009c0038025009a001c012808b154d00de2d28027000e0094026800d167e2ad4014c9b904c9009e0148027008e16a400380a88053001c0128027001a2b5c0a181191791009e0038029000e005c9f4815b000e0ea4012800d02ea2bea010c007004900360228007804e00f4010875f000e35ac02880750dd20d9c8b88249001a0d4401b4021800e1ba46b58051007a0034013807506ce0d448b8800327aa08a4056400780a200f4003800d0042002c068805f057a1d7c1de802709ba16940658ecd210a000c1fd8ae480bf00f4003800d00be2fac0448bf080bf001c01e800d0042002c350840f26821b8402e8d3916ed0086010800d000e2cfc3af8b3480a300f4006802700fe35ac374859502a21a4c066836706a245c400185a300a21d7c052809280a300340138a8d150e017c542403d8622001c023838f004e001c010803d00a20034030807b167202c40014051871e28e201bc0cb0005008601b84dd006e1724028800d004e01fc1518075015e0d441b38003010a1bbc0104037801a009c01b806300ea0d4400185a90159018e028807702ae001c01b85a920b6034450a87a70f5a1ea42ab90910f1e2034041875f073e0af484083c915ca018c099408380a2001c006803720b61e9c8488d7917e101de0768007008e01dc01bc051001a009c03f8d6b0546055c05780cd074a0d440018559006d01fe0068007004e29b43af8a7680a301440068007004e0c4403d804709ba000c2ac845480a30e3c2d4800d000e009c188806100f6011c5388083000500861d280b2801b4ce49bd93e902ae001c03f80a1001a2b7c028802115c1028603f80a1000e4fa42c98b39072a0bc4023937b23b62cfa03fc0a127d2001c013807f0b2628e2050d339014102ce0c190e0806f16a42e689dd10ce060c01b40a1a6f64fa40ab800726a201fc0068ae515be2b841d684e30ab227740c1930d15b101fe0038027144e06dc538403d800e04da019c3590b01001e013803d0142001c01980fb02ae03944be80cc8067028401e800705aa00cc073807e806700f42d280a100661a8420793410dc2017434c802b0ce61b0c26884e715e6285405f40a181e21d7c07d8007007a040c0828033021e19fc05080898b4e1cdc04440a1a0b61eac3f687a72122169c50a80d10e6e04840b28a031af230245a682c3074e0ef4293913f01d6028413d8b8d01660baa087c105000e00f407d810301a2009c07285c509f23932078c105004e001c01e80fb0206043c15e80e501a2416c3d4880d01e216940658003022619fc5018c1d190e0222089c5c509f239d2087c0e518621694a488c7f01110416003803d19ca1ea4433880d02ca009c07d85a5020602fc2e6867f0ab2000c50180af020a1cdc3af8089150d04161618a8d028203c419e82850f45040e013820481f700cc076c6a1081e4d04370805d0d3210c205fc007004e16942258a850ebe2a52028c5a30b4e2c3201ed3490067001c01980ed0ebe0af405f905b0f561ea43f6880d007a2b5c0ab83430886057c207837305d100f605f80ed0ebe001c01982bd007a416c3d4880d01e22efc013805107ba2f5c00184e3019503c619e92888197168c056405181da1d7c003803d017e009c20786dd1d1601440658bbe81db001c01e80bf1792169c39b80ed01122f0a076c033000e00f405f905b0f52219c5e485a7049600b45e040cb87ba000a05fc935006501de97188d8807b00f400393e902ae00cc03b800d15ae2b4456985a7004101de2f08076811f1cd439992851b12361c8bf8c5d03c501de2c9803d27d200cc0038b6f0a821e9c8488b751af22c4201ec5e1000e4fa4019803d001a055c56084e30b8a2b1c1f385a7142900f601980070b264c3401e80d1263e1e9c1398b21162a1cdc993403d806603b446c4033800e00f40ab8077011e) (ReplayFast.packedGroup 6 0x4641a180fd00c60d6406b4041815e03640fa87a7212235ec151815c807b4c344ed815d015e35ec3da87a9267e4ce408c403982560ea41d283ad02b605749bc80ae806f04ac0ad81110071008603481071c2d001e03d8075000e06146b5818527d2049c15e818527d2049c0828113067a06da003c075000e007c07380fb072a03b4929808d01e1007e0038d6b003e103c36e81031d1603b200fd3e9006d001e03a8021003e4fa49be837d2796103c1b78681004e1b8436e80611ad64a1408b8003015a00f411a82f70e66155c02d806b0082001c0de40418e6e0a940a8804102d1016e0a180bf01961bc4152401f8042007c013c6a10d024d0420786e100b5007e03a811700424fa400f86a1022201a475f819308fe00f434080611d7a009c2d982010f6a1ee43d487dd038e463c30a8687014e329a034c0f301ea0562013c133016604b409880e302b1008603a806906de045c072931b0216007c08b80d3020e1a0406180a1000615dc01091c50e661b9c377870700aa016c08880271c2e0cf407c410b803e045c08580d3020e0c440888e1701e603e40b5833d0265042e08b80e4820f045c0e540d3822e03940e58e468187045c09b80da8143028419e8131030605fa050c12d289a043a034c07501420dbc3408069024a04e406985410f5a20c424882e10d26048c2be9171025e4714373805b02d501a6050801f00d205340dc816507361ea4406898080d3034c06185410f5a20c424886930d02045c23780d30a821eb441884910d261e9c86b868106de15f48b891c50dba1b9c745806900b605049ce81508187045c00f836f0d020484069854102761e9c3d680c321ae20c42be917109224714373869300d2016c083939d02d102861ca90c280eb01ec00e80cd26a2007403d80cd003a055c0ae810b067601d43748d6b22e252540a980e5039602841f78e8d078e39c2085c01d02ae00740858119003a0b0c0b3814f06de035a0b3c545081d053e00e839b01ca072c6458040821700743748d6b06ce45c40a980e50396525405083ef1cfd01ee03d809d003a042c0ae815702560d040a78d6b01ca072c723836501ad053e00e81ab054e02bc39b815702ba0e6c02081188217042c04e807b003e06240a78189039a04cc06880ef02e6230c0b341cd8312057c161839b003a089436e840f01b506260d5801f003a0744087414f829e0d041cd82ac8217027403d801f007a04dc0c082c3057a04b446180d102be042c05f4181857a043a0b5c0f5019504de15e814281d70af401b40db81ca072c722409da67201ec04e93e9072a007407280eb026204cc09b80d10a824cc463f87a701b60562075c0eb02060e548c140eb803a4fa40e580e50356057c274409d872a007409583b322f6035a03dc16b003a01ec2da93e926924ce404e913b0f6a03ac0ad850b023103ae3a493e901d6073409040eb8b6a03ac89d87b50f52071a075c5b509fe44ea04ec15d029a14dc0a8407b83f206ac04e8179030201ec0a0409d8bc2035c2f080eb01e603b41d2801f03f61edc3f98103076a282c37787570eb21abc2c39395013a1b8402a416b803a03f60b5818903a6075407e80bf021e35ec0af80d1268d03f60e983410d1e202c40690910f5235ec07e41d5874a055c057811900ea1cdc6bd82c303b2057c10f41d3803e146c057418982f206ac0fc838f062201ec088816f03463aa476d815f01f105ae0a181f902ba007c0a7834302d612b44c0410b874e062439b810b03dd07460af80d11de2489472241cf8e461b0a09cc5ab0b6204e44f380be834306840c24085810a31ea0e0c1a909a6067a0d4c1a90856107c7a8419f833e111460c41a78346027c5ab8eda834305bc0d341959bf24a6a0bfc1310242041c0e093ee82db065416881a081f7035401b82bd18960e7c1d0839d01e203ac46180fa81ab05b400f811702fe03549bc80eb0e6e0b6c2d881eb000505b600f810281ab11fc08b80e501aa05b472241cd820e476c0b441cb81a203640a941bb81a2319a0dac1b5037606c46cb41b59c4606d46ca41af835e3c74797842f1e5906be0d78f33082e3c8a0d7c423035d07260da843b03763ba20d7c4191e4106460c881af20e6105482941af883e10648234191a0ba40fc2159064810b06440428f1f035e3d4a042c419085602140d78f58815b02b406583ab017d02b61d0839d0159015e9c38056838f33940b441c594d613845f141bd815a041c15d839d20f905962a081f302ca04820dcc12502420cf40a641b799ca42e494440778b6e15c403b41ad842246e40cbc19704a2331415441a99eba3d6c20a8f54833f11140bc8b5a833b2e341a08b82833307740cc81ad03763d020cccdcd036236ea0cbc251032e10b420a8dfe832f37dc210903c832705ac06583a90259061e27e818682c715740b140c98b7616742ee85710e4e0d6464e925106fa083464880c9092e1a2a074c6530df603a432b83d900d1058e1a18163035106260af90cd031106467ae9035035e3cc20c6c4891b7606e476d41898586057c9fd40f9826203e40b4418788ea0fbc269821c800f001c2954185800e0612061c007018506060038cf882ff001ca1a4175800e50f20b9c00726c905b60038cb882d7001c66f4167800e334a0aec0071501056e0038a6682b3001c5974157800e2a2a0a9c0071531)))) (q (q (ReplayFast.packedGroup 6 0x38bc65a8e30803715ec0c285790aae045c02581f30f561e9491d8ee51dd23b7496181c2802715ec2bc8019081e4944a3a800b1b8205bc0c2801302c2006a009c1610111003e2ce80190e860e041be8579081e4944a3a86970d3a15ec6e0816f030a397c00580770066003c02e83770026065c0188021006a000c072817d006e021439081910a5e3cac747810910c500de0e2815f0037006c79784151e4500d62bc83770042065c2bd816f030a4c740cf803509a6021200dc41f003500d6051872104ae0b4407f82aa8063068c0258008804306a401840138af20064928800b00ee003c1bb869d00ba1ac434b80330b3a1d0c1c1838106fa103ca3a857b1b8205bc0c28e5f013e00ec01082ab000a004c8db825d01050086930823f0042068c65d81a50b7600dc04082d080433b9c77284b71d45003e00c92510d3a1a5c019859d0e860df41bf8579081e51d42bd8dc102de061472f800b00ee00840078197013e00ec009865b1316110435c4013832e09a400286310e42004c01c8ee11dce3b8c77480351dbd00ee0138b5702fa012c00140399b5e36846d386491b6d003e62a91ef04d2003c318402f974e2f8c01f8bde804300649288dc10d3a1a5c0198d85000a09742bd816f081e061472f8579001601dc01d8021013e009c017804b03462d5c7708e2305063b72017c003037600240be8e22804315e42bd802f044e00ec00580772456167400c874306fa103c92894751cbe37040048d85000a1c8406f84570c7200842dd820e8043000c0b7818500720704010886301560304718402f8076002c03b857924560064207925128ea1a742bd8dc102de0614025858d0146068c6c28233000a037406f915308ae18e40e089a705f600bc30d8877220a088c14181468077002c03b857924560064207857b1b8205bc0c280e5009616340d38161011500860c881c1134e02ac01080319eba3d4c20c8f58804305ec297888f1ffd006e2158f1c8033006400580770af21b84373922b0e4e1c6436e857b1b8200c4366802b12721a4c3509475000a04fc00d8b9717322e545bc873705e5006e2ab81970176012c01d8335012e2e0c0c38b848033002c03b85790dc21b9c91587270e3200f42bd8dc10d4a00c4366802b12721a4c350873d28ea001409f8095030a00840cb80bb009600ec19a80430172006400d827905a60e4405e83c2808700440c5804280770f940d64021972e2db45cc8145056e009c9868b8a80171af435f859500761b9c01e800b000e13ac27b84f100ce0fdc0dd80210ae215ec393922b079e361494280ba80431af4005800709d613dc27880670376167401d86e707ee316c01e85950d7e016c1c3801f1b0a2924942836f030a05bc0b081ae801700ec37086e7007a1af42ca86bf0d4a4c3412c800b0b3a13ac27b84f10e8a019c1fb837f06fa0e0c0dd805b0042007c52483590e664a14377870b065a000c02f81d728b616bc03080d928c5018609e81710236065202fc18502de4662010c5710041016e999922a803f007c7698c94805b02ec0d040218baa1c643938331066624e4346815480170964986803b0dc21b9c01e86bd0b2a1afc00e8021005a4df42cf802906fe0df41c1805b00161c6419883331272459c34685990a76170c0c7857e801700a400a87330dde1c2c9a2800b000600a4201855b2035002e049800b0151016e1ad83590e4e05bc05d8f831de23e146e1843b013d008635e8595261a0084023c01d0081008600e803b09f2104c35e8015261a00f435f835b140615f40728047031e511c010404780060054014810701ca39e473d8e6f1c7639dc30a80990a4a399490d8e7280771af42ca86a9081e494400e800700820d6c8b8803a8083039400a8107030a05bc71280db02be060201ec6e7043500ee2079251003a13e201cc11701ca336c1628cd0804f05242ce803b180e009c025937100722d0a01dc14909e6009e0138c0702924d6460b8a7b26924fa45db91db1821009e0138b43007600e601c8c168077009c5a1839f14f60184a028c10804f05246e08be114f6075c574815f057a03440f780ef0f5a0dd485480270fa60a3403786930dce494201cc149007607e49b980388077052427584f71822011c53d4039829200e46e08be080732d0c574814900ee058c609403788fa1a3413b402787360e8460b401f8802325420b84232029005600a80cd00f60a8c06b801f02ae0054066811906860d64031401fa61a005404e80cc802b00540138d8300e90056013801f00ea005406b401f804e00dc0a9859302b600a400f803906fe4df201cc35b031e0ee413980af0b62165c19982350dde1a9c1d5854d0ea500de01380d9006e4d44057815b07561cdc0ab8029275a017c00387cf27a60d6c1dc818f020100de05785b10e6e1a4c003859507ba04640f5803a804f04ac01b80af004e054c01c815b0b6a001c9f787a70432035a01cc12b006e02bc2da83ad004e054c01c8293000e0a8c1ee8119023a00ea01bc02702a600f414980e501b200da01ec02702a604ac0ad93af26f200ec10b815c804f0184057812b004e056c09493e902ad009e01380d6807304ac01c8153019a00f41ca85b9261a04648d180c502b900f66b5815700b6033201cc039019a04ac01e803b1aca207a01ec03d0e22001a01ec12b019a00f40ab804100b7) (q (ReplayFast.packedGroup 6 0x61419d8017022a000c0039345035e004601d8378801300340038dc100020dc4340801700161c9c0b7800904ae1b146a281150d42314c87580e5070e027c0dd8e2d1c6638d46ca83291c5d002600680070b3a000439386e10dce002c004805500561d141c0801280130034003800b00021c6c2ce87271b820dc434086631bbe0022007c18502de003c0088015039236cc2178dac802b3ccc6d884331e410046072818510c6021c00880711c16366c6df831b021100460d8850f1b79003e072818502de027c0dd81b51c65002600680070b3a00043938dc102de4ccc8ca85df034648bc275819903090006007800d000e13ac0c284f1002e37042ce816f017a000400d80090ae2175401386930d3a1a5c04a8029002a02ec002824100e6015405a86e100221cb423e80808053068c65d83bd0335009e00780bd0002006c012c00b0d89006e00680070b3a002c36086730d021d141be80c68013003c00680071b82005c27584f10016002469c802c8013003c006800709e213ac39a86e707ee1ccc8e280bd000237040b78185002e1a5c02a831f06ee197c94280bb085206fc0128031078e01fa000c001001a001c6e0816f001a001c2dd81e9001e13ac0c284f1002e167499985db0012005465d8cc706fa1d143a186970941005624481b3031900260048227041100060068007001e13ac0c284f1002e37042ce800b2666000c0d1816f003a006c05d922f0d0246640a580e10d8a00143498d87002a000477b852f1db5006e244818d07d605f40bd83431665006677b8ea5098a3c02007c00b1a8a003a00ac18502be0614017834107bd003e00d8185002e00340038dc1003215e405d80151ee6009c0148693006600d400780b7149d00d60b781850062218c04f8087040500ce00b800d000e005400d80e50032009c2bc8dc102de00a402b86930b3a03a47b980bb030a002c33987230e3a01543a182d1070211845248035001e0112014c00d000e002c0e792508037002c350801b0d85009e00680070af2002c0134015801a001c00c85790b3a002c00a85dd009a009e1fb94750c4e4942010c02717162e645bc82df16310056010800d000e01dc0d18017003215e405d8dc10b3a17740b7804d030a0394244801503390086006800700ee005c6e0935927d206140d180e502de00545cf8b7b173604345c1401d82de03940c281a316ae027c0dd8e22803300342ef8006802f003400384f70bbe003400384f70b3a002c00b87430e461b2a00bc00d000e13dc00586cb001a001c1bf86730e461c7492880550db6163c02940158852005400b8b1502fa2c7200bc17b02f22e1200acfc71dcd003600c869d0d2e0164006859d002e00549b4801d004219cc391872900aa1d0c167837d06620ccc03e816c8043005400684f700161b2a00ec01526ae003200ac03300321a7434b800d003a00a435080e5002e016415182590016008400a8355006a465408880bb1b39005639985790ae24c3400a403380321a7434b800d003a0164005835900661ccc370919500aa090c33182110669008600c869d0d2e003400e802900b2002c07b8020805315ec04d402180321a8400e800d0b3a0a8c00586cb232a4ccc62980bb06ee00a200ec00d0b3a0064360867300aa093c2c785dc802f00342ce80190d3a1a5c02c86a10546002c2dd81d700960ee40b780e5002e19fc36086730d0243f42ec805500ae1c8c39482d127fe35f43a18d170702118200bc0190d4200340eb8185054605bc0258f73001600841ac801714921b2c08a8c53017610a40728f0f1c523c2c00e8da8806b05bc4318034802f00841ac800d0096006435080e50546075c0b783b90b76167434e869700b2002c365811518a6015c00b8743261e00da00bc1e900321a7434b805900161b8439e805500ca09d400b403787020ee40fb8079056900d60728a491e2a3c447898e290e960292010c00d0096006435081d705463dcc34e869700b21ccc39685790ae21b8402a80150486001200ac0030e5a1b7439985570d26005401082f914dd00c60728e2b1b563c6478b801d886606ea00ac0bb01ca06140b7800f085238ac6d580870375003e0078b7b04c22de2007c34317160c1c5c6400da61a007400c86a10d3a1a5c02c8259001600340728015020e000472a8e5b0e9602c405f80b302ea5012006c2a300320074350804106b61a5c34e83b9031e00346be80550486003a014c16f01ca0f3c04f81bb1c4900860288a4a80330a8c005930d0d8a1a0400c801b003a003a00dc6730cf6002c207937d0dc20e0414c401980161b14339867b0b3a49443a286e10e460e0401580138d2216442ed400f81ca0054075810700820d6c73780d501cd002e005800f003a001c009867f0d021aec98680190026003c003840f26fa1c9401e87230e2e0dfc1be80ce8033005407590fd01ca041c7388e751cf6121407340138026002c36640138026003c003930d0d3a1a5c02c86a1003a002c1ad872d0dc200f400a80e5020e02444c580291ce639f473c8e651cea39bc036841f0da5004e0078007261a1a841518046801f002c2ef800f0d761c8c928400f8af615e42ab800b00ee370400c840f24a206140b7869d0d2e003c9c3922b0026027c010804b003605dc0d1805903e61cb43d5833b23cd00860dd80e5017636547148e351c4e) (ReplayFast.packedGroup 3 0x7a000c00d000e465400680070b3a00040048e5f0e4e005c9f4871b0e4a17847b98dc1023e4ccc05d81a3003a003c8fb8386802300348ca800680130044004840f02c20612008c00d000e37040b7800b0b3a00243a1919324a21a74207818500020dc4340833b002e004c2bc85710e420fdc00880c9002a48bc1628018802b039400a8da3010e029400d84331df9006e7928f270e963ca200ace2d1c6a10cc6ca40118006001c008818480270034003800924a21a5c34e840f1b8200041b886810e560c7c00983f729120124278841b19c5004e00680070012494434e86971b8200041b886810e560c7c0b7800b081e))) (q (ReplayFast.packedGroup 2 0x160098011001a001c2ce80010af64da40eb8dc1001607f4999800f238a1cd439986e7268a0bdc1fb801526a200140018021070e002483a82af285e349a00ac025001f003400380010af616742ed85910bbe002c33d86730d82167400740138022003409a8006801f49443a286e107020a3a004c08f1492) (q (ReplayFast.packedGroup 1 0x1c9492887430d82015401185d880070004002836f06da004400680070b3a15ec9b481d71b82002c0fe93330006013c36280070bbe314c010855b08b5) (ReplayFast.packedGroup 0 0x1a001c2ce80010af6001400186730e3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36681 : (runProg 6 (evenMask 217) (s36681,get4 s36681 0) p36681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h39 h42 h62 h80 h88 h103 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u86 := (R u22 Z1095 22)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u29 (R u22 (R u14 Z1508 14) 22) 29)
  have u106 := (R u42 Z2136 42)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R Z7604 u128 128),(R u1 Z3 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4599,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R Z6855 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1101 22),Z4844,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6987,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z331,Z4070,Z331,Z331⟩,⟨Z1358,Z5016,Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3030 124),(R (R Z7198 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z528,Z4378,Z528,Z528⟩,⟨(R u93 Z1486 93),(R Z5352 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6602,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7660 u88 88),(R u65 Z28 65)⟩,⟨Z883,Z4734,Z883,Z883⟩,⟨Z1825,Z5697,Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6896,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z178,Z3882,Z178,Z178⟩,⟨Z1170,Z4897,Z1170,Z1170⟩,⟨Z1969,Z6106,Z1969,Z1969⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z7030 u128 128),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z360,Z4103,Z360,Z360⟩,⟨Z1388,(R Z5207 u20 20),Z1388,Z1388⟩,⟨Z2194,Z6383,Z2194,Z2194⟩,⟨(R u124 Z3088 124),Z7250,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z560,Z4424,Z560,Z560⟩,⟨(R u29 Z1557 29),(R Z5403 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,Z6748,Z2382,Z2382⟩,⟨Z3432,(R (R Z7446 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R Z7740 u128 128),(R u1 Z45 1)⟩,⟨Z969,Z4775,Z969,Z969⟩,⟨Z1846,Z5782,Z1846,Z1846⟩,⟨(R u49 Z2579 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3988 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R Z4943 u20 20),Z1254,Z1254⟩,⟨(R u39 Z1994 39),(R (R Z6175 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 Z2878 120),(R (R Z7078 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4212,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1419,Z5247,Z1419,Z1419⟩,⟨Z2223,(R Z6458 u88 88),Z2223,Z2223⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7300 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4471,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1595 93),Z5532,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),(R Z6778 u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3489,(R (R Z7466 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z7776,(R u1 Z92 1)⟩,⟨Z1031,Z4816,Z1031,Z1031⟩,⟨Z1862,(R Z5982 u88 88),Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z6950,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4014,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1322,Z4985,Z1322,Z1322⟩,⟨Z2043,Z6254,Z2043,Z2043⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7176 u88 88),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),(R Z4272 u20 20),(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨(R u124 Z1452 124),Z5298,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2249,Z6543,Z2249,Z2249⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R Z7398 u16 16) u80 80),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩,⟨⟨(R Z614 u80 80),Z4532,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5588,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6820 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3543,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7635 u88 88),(R u1 Z15 1)⟩,⟨(R Z772 u80 80),Z4604,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1812 u103 103),Z5654,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6863,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3850,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u22 Z1114 22),Z4853,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1940,Z6058,Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6995,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,Z4077,Z343,Z343⟩,⟨Z1363,Z5028,Z1363,Z1363⟩,⟨(R u42 Z2138 42),(R (R Z6334 u16 16) u80 80),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u124 Z3034 124),(R Z7227 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z539,Z4383,Z539,Z539⟩,⟨(R u93 Z1491 93),(R Z5362 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6638,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R (R Z7672 u88 88) u128 128),(R u65 Z32 65)⟩,⟨Z929,Z4740,Z929,Z929⟩,⟨Z1829,Z5712,Z1829,Z1829⟩,⟨(R u113 Z2551 113),(R Z6905 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z183,Z3886,Z183,Z183⟩,⟨Z1193,Z4925,Z1193,Z1193⟩,⟨Z1973,(R Z6122 u88 88),Z1973,Z1973⟩,⟨(R Z2809 u56 56),(R (R Z7053 u16 16) u80 80),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z369,Z4120,Z369,Z369⟩,⟨Z1395,Z5225,Z1395,Z1395⟩,⟨Z2204,Z6406,Z2204,Z2204⟩,⟨(R u124 Z3098 124),(R Z7256 u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z564,Z4430,Z564,Z564⟩,⟨(R u29 Z1567 29),Z5510,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),(R Z6752 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3452,(R (R Z7451 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R Z7747 u128 128),(R u65 Z65 65)⟩,⟨Z984,(R Z4785 u20 20),Z984,Z984⟩,⟨Z1850,Z5856,Z1850,Z1850⟩,⟨(R u49 Z2589 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3996,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z4966,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1999 39),Z6194,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7095 u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z406,Z4220,Z406,Z406⟩,⟨(R (R Z1439 u20 20) u60 60),Z5253,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2235,(R Z6478 u88 88),Z2235,Z2235⟩,⟨Z3211,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z593,Z4478,Z593,Z593⟩,⟨(R (R Z1627 u16 16) u30 30),Z5541,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨Z2452,(R (R Z6784 u16 16) u80 80),Z2452,Z2452⟩,⟨Z3501,(R (R Z7472 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,Z7797,(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),Z4825,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1866,Z5998,Z1866,Z1866⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6962,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4027,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1330 u30 30),Z4992,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2069,Z6270,Z2069,Z2069⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7182,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z499,(R Z4280 u20 20),Z499,Z499⟩,⟨Z1456,(R Z5328 u20 20),Z1456,Z1456⟩,⟨(R u42 Z2257 42),Z6562,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3319,(R (R Z7406 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4551,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5598,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),Z6829,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3563,Z7525,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7644 u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4673,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),Z5663,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),(R Z6880 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3856,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u22 Z1121 22) u30 30),Z4862,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R Z1948 u46 46),Z6070,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2731 u125 125),Z7002,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z350 u103 103),Z4083,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1369,(R Z5194 u20 20),Z1369,Z1369⟩,⟨(R u42 Z2156 42),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3044,(R Z7234 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z545,Z4399,Z545,Z545⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5368 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2319 109),Z6690,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3399,(R (R Z7435 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,Z7697,(R u1 Z37 1)⟩,⟨Z933,Z4746,Z933,Z933⟩,⟨Z1833,Z5724,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6909,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z187,Z3974,Z187,Z187⟩,⟨(R Z1198 u88 88),Z4931,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1978 39),Z6138,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2820 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4199,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1408,Z5234,Z1408,Z1408⟩,⟨Z2210,Z6422,Z2210,Z2210⟩,⟨(R u124 Z3102 124),Z7266,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z569,Z4446,Z569,Z569⟩,⟨(R u93 Z1581 93),Z5516,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6757,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3458,(R (R Z7455 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3721,(R Z7753 u128 128),(R u65 Z69 65)⟩,⟨Z1017,(R Z4789 u20 20),Z1017,Z1017⟩,⟨Z1854,Z5939,Z1854,Z1854⟩,⟨(R u113 Z2603 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z4003,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R u93 Z1299 93),Z4970,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,Z6206,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7137,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4236,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1444,Z5263,Z1444,Z1444⟩,⟨Z2239,Z6498,Z2239,Z2239⟩,⟨Z3235,Z7353,Z3235,Z3235⟩⟩,⟨⟨Z600,Z4496,Z600,Z600⟩,⟨(R (R Z1654 u88 88) u128 128),Z5550,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z6790 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3528,(R (R Z7477 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7805,(R u65 Z116 65)⟩,⟨Z1042,Z4829,Z1042,Z1042⟩,⟨Z1870,Z6018,Z1870,Z1870⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6972 u88 88),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z308,Z4047,Z308,Z308⟩,⟨Z1347,Z5001,Z1347,Z1347⟩,⟨(R u120 Z2073 120),(R (R Z6295 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3018,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z509 u106 106),(R Z4296 u20 20),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1460,(R Z5334 u20 20),Z1460,Z1460⟩,⟨(R u124 Z2274 124),Z6574,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3335,(R (R Z7412 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4556,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u42 Z1730 42),Z5607,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2502 49),Z6839,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3574,(R Z7538 u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7652 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4691,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z5674,Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z6887,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z174,Z3868,Z174,Z174⟩,⟨Z1155,Z4871,Z1155,Z1155⟩,⟨Z1962,Z6090,Z1962,Z1962⟩,⟨(R u120 Z2763 120),Z7013,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z354,Z4088,Z354,Z354⟩,⟨Z1377,(R Z5198 u20 20),Z1377,Z1377⟩,⟨(R (R u42 Z2161 42) u46 46),Z6362,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u124 Z3081 124),Z7242,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z551,Z4418,Z551,Z551⟩,⟨Z1553,(R Z5381 u20 20),Z1553,Z1553⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6716 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3424,(R (R Z7442 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,Z7733,(R u1 Z41 1)⟩,⟨(R Z959 u20 20),Z4771,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,Z5756,Z1837,Z1837⟩,⟨Z2575,(R (R Z6917 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z191,Z3983,Z191,Z191⟩,⟨(R u22 Z1204 22),(R Z4939 u20 20),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨(R u39 Z1987 39),Z6158,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2839 u103 103),(R (R Z7074 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z386,Z4204,Z386,Z386⟩,⟨Z1412,Z5238,Z1412,Z1412⟩,⟨Z2217,Z6442,Z2217,Z2217⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z579,Z4452,Z579,Z579⟩,⟨(R u93 Z1591 93),Z5523,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),(R Z6763 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3464,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7769,Z88⟩,⟨Z1024,(R Z4798 u20 20),Z1024,Z1024⟩,⟨Z1858,Z5966,Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z4010,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1310,Z4979,Z1310,Z1310⟩,⟨(R u39 Z2035 39),(R (R Z6235 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2934 113),(R Z7157 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,(R Z4260 u20 20),Z459,Z459⟩,⟨(R u124 Z1448 124),Z5276,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u42 Z2243 42),Z6534,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7362,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z607,Z4516,Z607,Z607⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5572,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2482 u128 128),Z6811,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3536,(R (R Z7484 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R Z7826 u128 128),(R u65 Z126 65)⟩,⟨(R Z1091 u86 86),Z4838,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u109 Z1905 109),Z6035,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2663 124),(R Z6976 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u39 Z320 39),Z4056,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1354,Z5007,Z1354,Z1354⟩,⟨(R Z2078 u103 103),(R (R Z6306 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z3024 u60 60),(R (R Z7194 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z518,Z4370,Z518,Z518⟩,⟨(R u29 Z1477 29),(R Z5342 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2285 124),Z6586,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3351,(R (R (R Z7422 u16 16) u80 80) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨(R Z1760 u106 106),Z5616,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2507 113),(R Z6847 u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,(R Z7576 u88 88),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7612,(R u1 Z7 1)⟩,⟨(R Z750 u13 13),Z4600,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u39 Z1770 39),Z5642,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2513 113),Z6856,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u22 Z1107 22),Z4848,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1930,Z6050,Z1930,Z1930⟩,⟨(R u120 Z2673 120),Z6992,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z332,Z4071,Z332,Z332⟩,⟨Z1359,Z5020,Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R (R Z6323 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3031 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z531,Z4379,Z531,Z531⟩,⟨(R u93 Z1487 93),(R Z5354 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2307 45),Z6606,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3359,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7661 u88 88),(R u65 Z29 65)⟩,⟨(R Z907 u20 20),(R Z4735 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1826,Z5701,Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6901,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z179,Z3883,Z179,Z179⟩,⟨Z1172,(R Z4921 u20 20),Z1172,Z1172⟩,⟨Z1970,(R (R Z6110 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u126 Z2777 126),Z7037,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z363,Z4104,Z363,Z363⟩,⟨Z1389,Z5222,Z1389,Z1389⟩,⟨Z2197,Z6386,Z2197,Z2197⟩,⟨(R u124 Z3092 124),Z7251,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z561,Z4426,Z561,Z561⟩,⟨(R u29 Z1564 29),(R Z5407 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3433,(R (R Z7447 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z7741,(R u65 Z62 65)⟩,⟨Z971,Z4778,Z971,Z971⟩,⟨Z1847,Z5802,Z1847,Z1847⟩,⟨(R u49 Z2586 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3993,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u29 Z1255 29),(R Z4946 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1995 39),Z6182,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7080 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4215,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1425,Z5248,Z1425,Z1425⟩,⟨Z2224,(R Z6462 u88 88),Z2224,Z2224⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7303 u16 16) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4472,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1604,Z5533,Z1604,Z1604⟩,⟨(R Z2433 u103 103),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3495,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R Z7781 u128 128),(R u1 Z99 1)⟩,⟨Z1035,Z4817,Z1035,Z1035⟩,⟨Z1863,Z5986,Z1863,Z1863⟩,⟨Z2626,Z6954,Z2626,Z2626⟩⟩,⟨⟨(R Z296 u86 86),Z4015,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1323,Z4986,Z1323,Z1323⟩,⟨Z2045,Z6258,Z2045,Z2045⟩,⟨(R u124 Z2976 124),Z7178,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4274 u20 20),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1453,Z5302,Z1453,Z1453⟩,⟨Z2251,Z6546,Z2251,Z2251⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z615,Z4534,Z615,Z615⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5589,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6822 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3545,(R Z7505 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R Z7636 u88 88),(R u1 Z16 1)⟩,⟨(R Z773 u80 80),Z4618,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1813 u103 103),Z5657,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),Z6867,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z163,Z3852,Z163,Z163⟩,⟨(R (R u22 Z1116 22) u30 30),Z4854,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z1943,Z6059,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6996,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z347,Z4079,Z347,Z347⟩,⟨Z1364,Z5042,Z1364,Z1364⟩,⟨(R u42 Z2144 42),(R (R Z6342 u16 16) u80 80),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u124 Z3035 124),(R Z7228 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z542,Z4384,Z542,Z542⟩,⟨(R u93 Z1493 93),(R Z5363 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z6651 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3392,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,Z7688,(R u65 Z34 65)⟩,⟨(R Z930 u86 86),Z4741,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1830,Z5716,Z1830,Z1830⟩,⟨(R u113 Z2552 113),Z6906,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z184,Z3887,Z184,Z184⟩,⟨(R Z1195 u88 88),Z4926,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1974,Z6126,Z1974,Z1974⟩,⟨(R u120 Z2815 120),(R Z7056 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z372,(R Z4190 u20 20),Z372,Z372⟩,⟨Z1405,Z5226,Z1405,Z1405⟩,⟨Z2205,Z6410,Z2205,Z2205⟩,⟨(R (R u124 Z3099 124) u128 128),Z7257,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z565,Z4431,Z565,Z565⟩,⟨(R u29 Z1568 29),Z5511,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6753,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3454,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7748,(R u65 Z66 65)⟩,⟨Z985,(R Z4786 u20 20),Z985,Z985⟩,⟨Z1851,Z5883,Z1851,Z1851⟩,⟨(R u49 Z2590 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3998,Z247,Z247⟩,⟨(R u93 Z1287 93),Z4967,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2001 39),Z6198,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7107 u88 88),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4231,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,Z5258,Z1440,Z1440⟩,⟨Z2236,(R Z6482 u88 88),Z2236,Z2236⟩,⟨Z3216,(R Z7320 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z594,Z4480,Z594,Z594⟩,⟨(R (R Z1629 u16 16) u30 30),Z5542,(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R Z2456 u46 46),(R (R Z6785 u16 16) u80 80),(R Z2456 u46 46),(R Z2456 u46 46)⟩,⟨Z3505,(R (R (R Z7473 u16 16) u80 80) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,Z7798,(R u1 Z103 1)⟩,⟨Z1039,Z4826,Z1039,Z1039⟩,⟨Z1867,Z6002,Z1867,Z1867⟩,⟨(R (R Z2651 u20 20) u56 56),Z6966,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z300,Z4028,Z300,Z300⟩,⟨(R Z1332 u30 30),Z4993,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u120 Z2070 120),Z6278,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z2987 124),Z7186,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4291 u20 20),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u124 Z1457 124),(R Z5329 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2260,(R Z6566 u128 128),Z2260,Z2260⟩,⟨Z3320,(R (R Z7409 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4552,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5599,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),Z6830,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3564,(R Z7530 u128 128),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7645 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4675,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨Z2522,(R Z6882 u128 128),Z2522,Z2522⟩⟩,⟨⟨(R Z167 u20 20),Z3857,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1148,Z4863,Z1148,Z1148⟩,⟨(R Z1949 u46 46),Z6074,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2734,Z7004,Z2734,Z2734⟩⟩,⟨⟨(R Z351 u103 103),Z4084,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1370,(R Z5195 u20 20),Z1370,Z1370⟩,⟨(R (R u42 Z2157 42) u46 46),Z6350,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨Z3045,(R Z7236 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z546,Z4403,Z546,Z546⟩,⟨(R u93 Z1527 93),(R Z5372 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6694,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3408,(R (R Z7437 u16 16) u80 80),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7699,(R u1 Z38 1)⟩,⟨(R Z934 u86 86),Z4750,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1834,Z5738,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6910,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z188,Z3975,Z188,Z188⟩,⟨(R Z1199 u88 88),Z4932,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1980 39),Z6142,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2822 120),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4200,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1409,Z5235,Z1409,Z1409⟩,⟨Z2211,Z6426,Z2211,Z2211⟩,⟨(R (R u124 Z3103 124) u128 128),Z7272,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z573,Z4447,Z573,Z573⟩,⟨(R u93 Z1582 93),Z5520,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6758,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3460,(R (R Z7457 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,Z7757,(R u65 Z70 65)⟩,⟨Z1018,(R Z4790 u20 20),Z1018,Z1018⟩,⟨Z1855,Z5954,Z1855,Z1855⟩,⟨(R u113 Z2604 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4006,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1304,Z4973,Z1304,Z1304⟩,⟨(R u39 Z2031 39),Z6210,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2927 113),Z7145,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4251,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1445,Z5267,Z1445,Z1445⟩,⟨Z2240,Z6502,Z2240,Z2240⟩,⟨Z3237,Z7354,Z3237,Z3237⟩⟩,⟨⟨Z601,Z4510,Z601,Z601⟩,⟨(R (R Z1655 u80 80) u128 128),Z5553,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2461 u16 16) u46 46),(R (R Z6791 u16 16) u80 80),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩,⟨Z3531,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,Z7806,(R u65 Z117 65)⟩,⟨(R u29 (R u22 Z1044 22) 29),Z4832,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6973 u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u39 Z309 39),Z4048,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1349,Z5002,Z1349,Z1349⟩,⟨Z2074,(R (R Z6298 u16 16) u80 80),Z2074,Z2074⟩,⟨(R Z3021 u60 60),(R (R Z7191 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4310 u20 20),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1473 29),(R Z5335 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2276 124),Z6575,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3337,(R (R Z7415 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4566,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1735,Z5608,Z1735,Z1735⟩,⟨(R u49 Z2503 49),Z6840,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3575,Z7546,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7653 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4692,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,Z5675,Z1822,Z1822⟩,⟨(R u49 Z2526 49),(R Z6889 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z175,Z3875,Z175,Z175⟩,⟨Z1158,Z4875,Z1158,Z1158⟩,⟨Z1963,Z6094,Z1963,Z1963⟩,⟨(R u126 Z2768 126),Z7016,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z356,Z4098,Z356,Z356⟩,⟨Z1380,(R Z5199 u20 20),Z1380,Z1380⟩,⟨(R (R u42 Z2162 42) u46 46),Z6366,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u124 Z3082 124),(R Z7247 u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z555,Z4419,Z555,Z555⟩,⟨(R u29 Z1554 29),(R Z5384 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6724,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3427,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,Z7734,(R u1 Z42 1)⟩,⟨(R Z960 u20 20),Z4772,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1838,Z5760,Z1838,Z1838⟩,⟨(R u49 Z2576 49),(R Z6920 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z192,Z3984,Z192,Z192⟩,⟨Z1209,(R Z4940 u20 20),Z1209,Z1209⟩,⟨(R u39 Z1989 39),Z6162,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2867 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z392,Z4207,Z392,Z392⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨Z2219,(R Z6446 u128 128),Z2219,Z2219⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7296 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z580,Z4466,Z580,Z580⟩,⟨(R u93 Z1592 93),Z5526,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3465,(R (R Z7461 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z7770,(R u1 Z89 1)⟩,⟨Z1025,Z4813,Z1025,Z1025⟩,⟨Z1859,(R (R Z5970 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z277,Z4011,Z277,Z277⟩,⟨Z1315,Z4980,Z1315,Z1315⟩,⟨(R u39 Z2037 39),Z6238,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2942 u125 125),(R (R Z7173 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4262 u20 20),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u124 Z1449 124),Z5279,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u42 Z2244 42),Z6535,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7364,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z611,Z4518,Z611,Z611⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6817 u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3538,(R (R (R Z7485 u16 16) u80 80) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R Z7831 u128 128),(R u65 Z127 65)⟩,⟨(R u22 Z1096 22),Z4839,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1906 109),Z6038,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6977 u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z321,Z4065,Z321,Z321⟩,⟨Z1355,Z5011,Z1355,Z1355⟩,⟨Z2083,(R (R Z6310 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u124 Z3026 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z519,Z4371,Z519,Z519⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),(R Z5343 u20 20),(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,⟨(R u124 Z2287 124),Z6590,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3352,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4587,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1761,Z5619,Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z6848,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3585,Z7590,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,Z7614,(R u1 Z9 1)⟩,⟨Z767,Z4602,Z767,Z767⟩,⟨Z1789,Z5646,Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6857,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z148,Z3830,Z148,Z148⟩,⟨(R u22 Z1108 22),Z4849,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1936,(R Z6054 u88 88),Z1936,Z1936⟩,⟨(R u124 Z2674 124),Z6993,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z334,Z4075,Z334,Z334⟩,⟨Z1360,Z5023,Z1360,Z1360⟩,⟨(R u109 Z2128 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3032 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z533,Z4380,Z533,Z533⟩,⟨(R u93 Z1489 93),(R Z5357 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6614,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3366,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7667 u88 88),(R u65 Z30 65)⟩,⟨Z923,Z4737,Z923,Z923⟩,⟨Z1827,Z5708,Z1827,Z1827⟩,⟨(R u113 Z2549 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z181,Z3884,Z181,Z181⟩,⟨Z1173,Z4923,Z1173,Z1173⟩,⟨Z1971,Z6114,Z1971,Z1971⟩,⟨Z2787,(R (R Z7038 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z365,Z4118,Z365,Z365⟩,⟨Z1391,Z5223,Z1391,Z1391⟩,⟨Z2198,(R Z6398 u128 128),Z2198,Z2198⟩,⟨(R u124 Z3093 124),Z7253,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z562,Z4427,Z562,Z562⟩,⟨(R u29 Z1565 29),(R Z5411 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6750,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3434,(R (R Z7449 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,Z7742,(R u65 Z63 65)⟩,⟨Z979,Z4779,Z979,Z979⟩,⟨Z1848,Z5806,Z1848,Z1848⟩,⟨(R u49 Z2587 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3994,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1278,(R Z4947 u20 20),Z1278,Z1278⟩,⟨(R u39 Z1996 39),(R Z6186 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R (R Z7081 u16 16) u80 80) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4216,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5249,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2225,(R Z6466 u88 88),Z2225,Z2225⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7304 u16 16) u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4475,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨Z2435,(R (R Z6782 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3498,(R (R Z7468 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,Z7785,(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),Z4820,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,Z5990,Z1864,Z1864⟩,⟨Z2628,(R Z6959 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4016,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1327,Z4990,Z1327,Z1327⟩,⟨Z2048,Z6262,Z2048,Z2048⟩,⟨(R u126 Z2979 126),Z7179,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),(R Z4276 u20 20),(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨(R u124 Z1454 124),Z5306,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u42 Z2253 42),Z6554,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3317,(R (R Z7401 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u80 80),Z4535,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5593,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6823 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3547,Z7522,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7641 u88 88),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z4619,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1814 u103 103),Z5658,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),(R Z6868 u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3853,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u22 Z1119 22) u30 30),Z4858,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R Z1945 u46 46),Z6062,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2719 113),(R Z7000 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4080,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1365,Z5046,Z1365,Z1365⟩,⟨(R u42 Z2150 42),(R (R Z6343 u16 16) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3038,(R Z7231 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z543,Z4386,Z543,Z543⟩,⟨(R u93 Z1494 93),(R Z5364 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6658,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3393,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z7689,Z35⟩,⟨(R Z931 u86 86),Z4742,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1831,Z5719,Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6907,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z3888,Z185,Z185⟩,⟨(R Z1196 u88 88),Z4927,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,Z6130,Z1975,Z1975⟩,⟨(R u120 Z2817 120),Z7060,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4192 u20 20),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1406,Z5229,Z1406,Z1406⟩,⟨Z2207,Z6414,Z2207,Z2207⟩,⟨(R (R u124 Z3100 124) u128 128),Z7258,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z567,Z4434,Z567,Z567⟩,⟨(R u29 Z1569 29),Z5512,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),Z6754,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3455,(R (R Z7453 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,Z7749,(R u65 Z67 65)⟩,⟨Z986,(R Z4787 u20 20),Z986,Z986⟩,⟨Z1852,Z5899,Z1852,Z1852⟩,⟨(R u49 Z2591 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u22 (R u14 Z255 14) 22),Z3999,(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨(R u93 Z1292 93),Z4968,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2002 39),Z6199,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7131,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),Z4232,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1442,Z5259,Z1442,Z1442⟩,⟨Z2237,(R Z6486 u88 88),Z2237,Z2237⟩,⟨Z3232,(R Z7332 u88 88),Z3232,Z3232⟩⟩,⟨⟨Z595,Z4491,Z595,Z595⟩,⟨(R (R Z1630 u16 16) u30 30),Z5545,(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6786 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3506,(R (R Z7475 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,Z7799,(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),Z4827,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1868,Z6006,Z1868,Z1868⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6970 u128 128),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u39 Z304 39),Z4032,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R Z1333 u30 30),Z4996,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2071,Z6282,Z2071,Z2071⟩,⟨(R u126 Z2990 126),(R (R Z7188 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4292 u20 20),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u124 Z1458 124),(R Z5330 u20 20),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2267 u60 60),(R Z6567 u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3323,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4553,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨(R u49 Z2498 49),Z6831,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3566,Z7532,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R Z7646 u88 88),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4676,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1819,Z5667,Z1819,Z1819⟩,⟨(R u49 Z2523 49),Z6884,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z172,Z3861,Z172,Z172⟩,⟨Z1149,Z4867,Z1149,Z1149⟩,⟨(R Z1950 u46 46),Z6078,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z7008 u128 128),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R Z352 u103 103),Z4086,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1374,(R Z5196 u20 20),Z1374,Z1374⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z6354 u88 88),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z3051,(R (R Z7237 u88 88) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z548,Z4404,Z548,Z548⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5373 u20 20),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2324 109),Z6714,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3410,(R (R Z7438 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,Z7706,(R u1 Z39 1)⟩,⟨Z936,(R Z4768 u20 20),Z936,Z936⟩,⟨Z1835,Z5742,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6911,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,Z3976,Z189,Z189⟩,⟨Z1200,Z4936,Z1200,Z1200⟩,⟨(R u39 Z1983 39),Z6146,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2828,(R (R Z7071 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z380,Z4202,Z380,Z380⟩,⟨Z1410,Z5236,Z1410,Z1410⟩,⟨Z2212,Z6434,Z2212,Z2212⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7277 u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z574,Z4448,Z574,Z574⟩,⟨(R u93 Z1583 93),Z5521,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),Z6761,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3462,(R (R Z7458 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R Z7762 u128 128),(R u65 Z71 65)⟩,⟨Z1019,(R Z4793 u20 20),Z1019,Z1019⟩,⟨Z1856,Z5958,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u22 Z263 22),Z4007,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨(R u39 Z2032 39),Z6211,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2928 113),Z7150,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4252,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1446 124),Z5268,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2241,Z6506,Z2241,Z2241⟩,⟨(R (R Z3258 u125 125) u128 128),Z7356,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z605,Z4511,Z605,Z605⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5554,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2466,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2466,Z2466⟩,⟨Z3533,(R (R Z7481 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R Z7816 u128 128),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4833,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6030,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2660 120),(R Z6974 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4054,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1350,Z5003,Z1350,Z1350⟩,⟨(R u120 Z2075 120),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3022 u60 60),(R (R Z7192 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4311 u20 20),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u29 Z1474 29),(R Z5339 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2277,Z6578,Z2277,Z2277⟩,⟨Z3339,(R (R Z7419 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4567,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1750,Z5611,Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6841,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3577,(R Z7551 u128 128),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7654 u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4707,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1823,Z5679,Z1823,Z1823⟩,⟨(R u49 Z2528 49),Z6891,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z3880,Z176,Z176⟩,⟨Z1167,Z4889,Z1167,Z1167⟩,⟨Z1966,(R Z6098 u128 128),Z1966,Z1966⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7017,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z357,Z4099,Z357,Z357⟩,⟨Z1381,(R Z5202 u20 20),Z1381,Z1381⟩,⟨Z2189,Z6374,Z2189,Z2189⟩,⟨(R u124 Z3086 124),Z7248,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z557,Z4422,Z557,Z557⟩,⟨(R u29 Z1555 29),(R Z5385 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6733 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3428,(R (R Z7444 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,Z7735,(R u1 Z43 1)⟩,⟨Z967,Z4773,Z967,Z967⟩,⟨Z1840,Z5774,Z1840,Z1840⟩,⟨(R u49 Z2577 49),Z6922,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z193,(R Z3986 u20 20),Z193,Z193⟩,⟨(R u22 Z1215 22),(R Z4941 u20 20),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u39 Z1990 39),Z6170,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 Z2869 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4208,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1414,Z5242,Z1414,Z1414⟩,⟨Z2220,(R Z6451 u88 88),Z2220,Z2220⟩,⟨(R u126 Z3202 126),(R (R Z7298 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z581,Z4467,Z581,Z581⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2420 109),Z6769,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3467,(R (R Z7462 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3738,Z7774,(R u1 Z90 1)⟩,⟨Z1029,Z4814,Z1029,Z1029⟩,⟨Z1860,Z5974,Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z6946,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z4012,Z286,Z286⟩,⟨Z1316,Z4981,Z1316,Z1316⟩,⟨(R u39 Z2039 39),Z6242,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2946,Z7174,Z2946,Z2946⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),(R Z4266 u20 20),(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨Z1450,Z5280,Z1450,Z1450⟩,⟨(R u42 Z2246 42),Z6538,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3263 u125 125),Z7371,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z612 u80 80),Z4520,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5580,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6818 u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3540,(R (R Z7486 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R Z7847 u128 128),(R u65 Z128 65)⟩,⟨(R u22 Z1098 22),Z4840,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z1920 u103 103),(R (R Z6042 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2666 120),(R Z6980 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z328,Z4066,Z328,Z328⟩,⟨Z1356,Z5012,Z1356,Z1356⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u124 Z3028 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z522,Z4374,Z522,Z522⟩,⟨(R u93 Z1484 93),(R Z5347 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2288 124),Z6594,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3353,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4588,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1762 u106 106),Z5620,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2509 113),Z6849,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R Z7596 u128 128),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R Z7617 u128 128),(R u1 Z11 1)⟩,⟨(R Z771 u80 80),Z4603,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1800,Z5653,Z1800,Z1800⟩,⟨(R u113 Z2515 113),(R Z6862 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z159,Z3843,Z159,Z159⟩,⟨(R u22 Z1111 22),Z4850,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1937,(R Z6055 u88 88),Z1937,Z1937⟩,⟨(R u49 Z2682 49),Z6994,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z4076,Z340,Z340⟩,⟨Z1362,Z5024,Z1362,Z1362⟩,⟨(R Z2133 u106 106),(R (R Z6330 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3033 124),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z536,Z4382,Z536,Z536⟩,⟨(R u93 Z1490 93),(R Z5358 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6630,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3382,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,(R Z7668 u88 88),(R u65 Z31 65)⟩,⟨Z924,Z4738,Z924,Z924⟩,⟨Z1828,Z5711,Z1828,Z1828⟩,⟨(R u113 Z2550 113),Z6903,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3885,Z182,Z182⟩,⟨Z1190,Z4924,Z1190,Z1190⟩,⟨Z1972,Z6118,Z1972,Z1972⟩,⟨(R u39 Z2807 39),(R Z7041 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z366,Z4119,Z366,Z366⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨Z2199,(R Z6402 u88 88),Z2199,Z2199⟩,⟨(R u124 Z3094 124),Z7255,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z563,Z4428,Z563,Z563⟩,⟨(R u29 Z1566 29),Z5509,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),Z6751,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3451,(R (R Z7450 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,Z7746,(R u65 Z64 65)⟩,⟨Z980,Z4783,Z980,Z980⟩,⟨Z1849,Z5810,Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3995,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R Z4951 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1998 39),Z6190,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7083 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4219,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5252,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2233,(R Z6470 u88 88),Z2233,Z2233⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7305 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4476,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1624,Z5537,Z1624,Z1624⟩,⟨Z2443,(R (R Z6783 u16 16) u80 80),Z2443,Z2443⟩,⟨Z3500,(R (R Z7470 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R Z7793 u128 128),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),Z4821,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1865,Z5994,Z1865,Z1865⟩,⟨(R (R Z2649 u56 56) u60 60),Z6961,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4026,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1328 u30 30),Z4991,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u120 Z2068 120),Z6266,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7180,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z488,(R Z4278 u20 20),Z488,Z488⟩,⟨(R u124 Z1455 124),(R Z5327 u20 20),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u42 Z2255 42),Z6558,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3318,(R (R Z7403 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z617 u80 80),Z4536,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5597,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z6828 u88 88) u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3555,Z7524,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7643 u88 88),(R u65 Z19 65)⟩,⟨Z776,Z4620,Z776,Z776⟩,⟨Z1815,Z5662,Z1815,Z1815⟩,⟨(R u113 Z2519 113),(R Z6877 u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3854,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u22 Z1120 22) u30 30),Z4859,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨(R Z1946 u46 46),Z6066,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2720 113),Z7001,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4082,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1368,Z5050,Z1368,Z1368⟩,⟨(R u42 Z2151 42),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3043,(R Z7232 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z544,Z4388,Z544,Z544⟩,⟨(R u93 Z1496 93),(R Z5367 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6666,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R (R Z7434 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,Z7691,(R u1 Z36 1)⟩,⟨(R Z932 u86 86),Z4745,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1832,Z5720,Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6908,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z186,Z3889,Z186,Z186⟩,⟨(R Z1197 u88 88),Z4928,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,Z6134,Z1976,Z1976⟩,⟨(R u120 Z2818 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4198,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1407,Z5230,Z1407,Z1407⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨(R (R u124 Z3101 124) u128 128),Z7259,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z568,Z4435,Z568,Z568⟩,⟨(R u93 Z1580 93),Z5515,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z6755,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3456,(R (R Z7454 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,Z7750,(R u65 Z68 65)⟩,⟨Z988,(R Z4788 u20 20),Z988,Z988⟩,⟨Z1853,Z5923,Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4000,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1293 93),Z4969,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2003 39),Z6202,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u49 Z2895 49),(R Z7136 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z429 u13 13),Z4235,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u124 Z1443 124),Z5262,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2238,Z6494,Z2238,Z2238⟩,⟨Z3234,(R Z7341 u88 88),Z3234,Z3234⟩⟩,⟨⟨Z599,Z4495,Z599,Z599⟩,⟨(R (R Z1653 u80 80) u88 88),Z5546,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R Z6787 u16 16) u80 80),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,⟨Z3527,(R (R Z7476 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R Z7802 u128 128),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),Z4828,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1869,Z6014,Z1869,Z1869⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6971 u88 88),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z307 39),Z4046,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1341,Z4997,Z1341,Z1341⟩,⟨(R u120 Z2072 120),(R (R Z6294 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2999,(R (R Z7189 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4294 u20 20),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u124 Z1459 124),(R Z5331 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2273,Z6570,Z2273,Z2273⟩,⟨Z3333,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4555,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u42 Z1723 42),Z5603,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2500 49),Z6833,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3572,Z7533,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7651 u88 88) u128 128),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4690,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1820,Z5671,Z1820,Z1820⟩,⟨(R u49 Z2524 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z173,Z3866,Z173,Z173⟩,⟨Z1154,Z4870,Z1154,Z1154⟩,⟨Z1953,Z6086,Z1953,Z1953⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7009,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z353,Z4087,Z353,Z353⟩,⟨Z1376,(R Z5197 u20 20),Z1376,Z1376⟩,⟨(R (R u42 Z2159 42) u46 46),Z6358,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u124 Z3080 124),Z7238,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z550,Z4417,Z550,Z550⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5376 u20 20),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2326 109),Z6715,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,(R (R Z7441 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R Z7711 u128 128),(R u1 Z40 1)⟩,⟨(R Z957 u20 20),Z4770,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1836,Z5746,Z1836,Z1836⟩,⟨(R u113 Z2558 113),(R Z6916 u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,Z3982,Z190,Z190⟩,⟨(R u22 Z1203 22),(R Z4938 u20 20),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u39 Z1984 39),Z6154,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2831,(R (R Z7073 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z383,Z4203,Z383,Z383⟩,⟨Z1411,Z5237,Z1411,Z1411⟩,⟨Z2215,Z6438,Z2215,Z2215⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7294 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z575,Z4451,Z575,Z575⟩,⟨(R u93 Z1590 93),Z5522,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z6762,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R (R Z7459 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3733,(R Z7765 u128 128),Z87⟩,⟨Z1023,(R Z4794 u20 20),Z1023,Z1023⟩,⟨Z1857,Z5962,Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z4008,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨Z1309,Z4978,Z1309,Z1309⟩,⟨(R u39 Z2034 39),Z6218,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2933 113),Z7154,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,(R Z4258 u20 20),Z455,Z455⟩,⟨Z1447,Z5271,Z1447,Z1447⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7361 u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z606,Z4515,Z606,Z606⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5558,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2472,(R Z6805 u128 128),Z2472,Z2472⟩,⟨Z3534,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,Z7818,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4837,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6034,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 Z2661 120),(R Z6975 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u39 Z316 39),Z4055,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1353,Z5006,Z1353,Z1353⟩,⟨(R u120 Z2076 120),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3023 u60 60),(R (R Z7193 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z512,(R Z4312 u20 20),Z512,Z512⟩,⟨(R u29 Z1476 29),(R Z5341 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2278 124),Z6579,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3341,(R (R Z7421 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4568,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R Z1759 u106 106),Z5612,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2506 113),Z6842,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3578,(R Z7567 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R (R Z7659 u88 88) u128 128),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4708,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,Z5693,Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6892,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z177,Z3881,Z177,Z177⟩,⟨Z1169,Z4893,Z1169,Z1169⟩,⟨Z1967,Z6102,Z1967,Z1967⟩,⟨(R u120 Z2772 120),(R Z7021 u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z359,Z4100,Z359,Z359⟩,⟨Z1383,(R Z5203 u20 20),Z1383,Z1383⟩,⟨Z2191,Z6378,Z2191,Z2191⟩,⟨(R u124 Z3087 124),Z7249,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z559,Z4423,Z559,Z559⟩,⟨(R u29 Z1556 29),(R Z5389 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6747 u128 128),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3430,(R (R Z7445 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,Z7739,(R u1 Z44 1)⟩,⟨Z968,Z4774,Z968,Z968⟩,⟨Z1845,Z5778,Z1845,Z1845⟩,⟨(R u49 Z2578 49),(R Z6931 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,(R Z3987 u20 20),Z194,Z194⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z4942 u20 20),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u39 Z1993 39),(R (R Z6174 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2872 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4211,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1416,Z5246,Z1416,Z1416⟩,⟨Z2222,(R Z6454 u88 88),Z2222,Z2222⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7299 u16 16) u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z585,Z4468,Z585,Z585⟩,⟨(R u93 Z1594 93),Z5531,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2421 109),Z6772,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3488,(R (R Z7464 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z7775 u128 128),(R u1 Z91 1)⟩,⟨Z1030,Z4815,Z1030,Z1030⟩,⟨Z1861,Z5978,Z1861,Z1861⟩,⟨(R u113 Z2616 113),Z6949,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4013,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1321,Z4982,Z1321,Z1321⟩,⟨Z2041,(R Z6246 u88 88),Z2041,Z2041⟩,⟨(R (R Z2968 u60 60) u62 62),Z7175,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4270 u20 20),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1451,Z5284,Z1451,Z1451⟩,⟨Z2247,Z6542,Z2247,Z2247⟩,⟨Z3274,(R Z7382 u128 128),Z3274,Z3274⟩⟩,⟨⟨(R Z613 u80 80),Z4531,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6819 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3542,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1099 22),Z4843,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1924,(R (R Z6043 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6982,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z329,Z4067,Z329,Z329⟩,⟨Z1357,Z5015,Z1357,Z1357⟩,⟨(R u45 (R u42 Z2090 42) 45),(R (R Z6318 u16 16) u80 80),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u124 Z3029 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z524,Z4375,Z524,Z524⟩,⟨(R u93 Z1485 93),(R Z5351 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2290 u106 106),(R Z6599 u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3355,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4597,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1763 u106 106),Z5624,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2510 113),Z6850,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,Z7597,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36681 ok36681)
