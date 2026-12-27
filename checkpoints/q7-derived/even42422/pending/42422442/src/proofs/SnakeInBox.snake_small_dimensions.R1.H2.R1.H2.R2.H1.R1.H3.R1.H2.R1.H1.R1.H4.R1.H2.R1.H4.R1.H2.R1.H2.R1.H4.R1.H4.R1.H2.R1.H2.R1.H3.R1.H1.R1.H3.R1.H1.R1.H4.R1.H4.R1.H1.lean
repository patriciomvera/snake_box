import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s31006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 11142328850567662002218) (lf 1117024657037197379) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 8117504253868195217548) (lf 1130522262853320712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 972878684111962168) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624270987) (lf 3490139) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 7896017207143898185774) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 1130504672546062372) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510992432) (lf 101165136543766) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5973155863) (lf 1080971124496269356) (lf 5973155863) (lf 5973155863)) (node (lf 8389107765) (lf 8855392017465150701620) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 1130537661385048152) (lf 680011) (lf 680011)) (node (lf 69827109511223) (lf 7969930296323065118788) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15637880999) (lf 1144014371850010678) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964745) (lf 9298276015816687157320) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 127552476479496) (lf 15906709733) (lf 15906709733)) (lf 1007723))) (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 6715398563727063498796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 1130534357749841932) (lf 6510223433) (lf 6510223433)) (node (lf 132507057823917) (lf 1098992667818098768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11678113930) (lf 3211625) (lf 11678113930) (lf 11678113930)) (node (lf 93696104730989123407757334) (lf 9150485876150976970798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713690646) (lf 1130511270421233712) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1085497268139327664) (lf 134151425392676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 19193643030) (lf 963865983540641827) (lf 19193643030) (lf 19193643030)) (node (lf 1564857) (lf 9372080995515052818484) (lf 1564857) (lf 1564857)) (node (lf 6510321741) (lf 639588122027458568) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421719) (lf 8560262142076933308496) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1044936280432230536) (lf 954875284275494988) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 119311039013063) (lf 1135019264605683788) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927751) (lf 9076473701182937939980) (lf 7449927751) (lf 7449927751)) (lf 1720444884832141374))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 1974449) (lf 819749696624312364) (lf 1974449) (lf 1974449)) (node (lf 16107839688) (lf 138004682358894) (lf 16107839688) (lf 16107839688)) (node (lf 7584211047) (lf 9002803822876323872788) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 3342711) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9150548926545760272430) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1130534360702631992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306044981) (lf 107763951239216) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10773348927598900822020) (lf 900827139937992756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 963870382258569270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556802128) (lf 6124994647185017716744) (lf 193520556802128) (lf 193520556802128)) (lf 66528440295513)) (node (node (lf 59926672416811) (lf 1117009266760155220) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 9298239993616737894484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 118756651761676) (lf 1908841) (lf 1908841)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 8855401020266358947884) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 1130537656821645332) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144046262788374758) (lf 6789140491931134230550) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5838921751) (lf 3441023) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 9150404814656219037748) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 1130531063107223622) (lf 6510288969) (lf 6510288969)) (node (lf 136905641074869) (lf 134152230699056) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282355879) (lf 900827140072210486) (lf 12282355879) (lf 12282355879)) (node (lf 127007083520135) (lf 9298077857433082495048) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892515) (lf 101164197019656) (lf 1892515) (lf 1892515)) (lf 136905775456441)) (node (node (lf 130304007577765) (lf 1135024766928781398) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 1135039055815114848) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016101) (lf 972867688995684388) (lf 16712016101) (lf 16712016101)) (lf 3424537)))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 1138821) (lf 1138821)) (node (lf 131403519221931) (lf 1144046255204073507) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898083468) (lf 1130537656016338952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429613) (lf 1107986672933322808) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3020005381) (lf 3408225) (lf 3020005381) (lf 3020005381)) (node (lf 1098977826827436180) (lf 9297969756748374245422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 1130504672680280102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 9076734915458884042774) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5973155849) (lf 1135014320024813612) (lf 5973155849) (lf 5973155849)) (node (lf 4228309039) (lf 8855401024664405458996) (lf 4228309039) (lf 4228309039)) (node (lf 1810643) (lf 1130534363923857512) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 8560262135479863541828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15637815461) (lf 963880284506996808) (lf 15637815461) (lf 15637815461)) (node (lf 44535120437257) (lf 954875277631717452) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 828740406157443084) (lf 16443613413) (lf 16443613413)) (lf 2056427))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 7583703087) (lf 8855220876281263800364) (lf 7583703087) (lf 7583703087)) (node (lf 925777) (lf 81373390921748) (lf 925777) (lf 925777)) (node (lf 139104127590605) (lf 1098997065864609880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5435924489) (lf 3342697) (lf 5435924489) (lf 5435924489)) (node (lf 135802102669479) (lf 7896125293534955274286) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 1130531061630828592) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 107763280150566) (lf 16577880275) (lf 16577880275))) (node (node (lf 303139) (lf 95663954616366) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9298059833138968330294) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 7969624018563054534664) (lf 8389369933) (lf 8389369933)) (node (lf 140204310192311) (lf 127557308317776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3020251147) (lf 1080976073842098252) (lf 3020251147) (lf 3020251147)) (node (lf 119310502125705) (lf 9372026965513663807564) (lf 119310502125705) (lf 119310502125705)) (node (lf 6912794663) (lf 7674674273965792755724) (lf 6912794663) (lf 6912794663)) (lf 1148555360443678942))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 7527172396562072010796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839151123) (lf 1130485979774369812) (lf 5839151123) (lf 5839151123)) (node (lf 8523735147) (lf 9002893894868871446548) (lf 8523735147) (lf 8523735147))) (node (node (lf 12147925139) (lf 3187075) (lf 12147925139) (lf 12147925139)) (node (lf 8120639541) (lf 1116988373153349678) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882133) (lf 891820486613844036) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434676557187077582389300) (lf 8707800048277673082928) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15369412773) (lf 963869287243235380) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 9371909859828724056118) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 7674521149379438624776) (lf 876647) (lf 876647)) (lf 66528306077753)) (node (node (lf 59926672416781) (lf 1135023662652096579) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 9372081013107238862932) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196222757368004680) (lf 972858892902662164) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 3162451) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 1080958476085887020) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 1130500273559961622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788341934) (lf 91269531746326) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 118209782145159) (lf 100066497421366) (lf 118209782145159) (lf 118209782145159)) (node (lf 516139) (lf 7896107282434980642868) (lf 516139) (lf 516139)) (node (lf 136903762043093) (lf 1130538759688732742) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298276040563618513108) (lf 8707755016679445807160) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15503646887) (lf 100066497658934) (lf 15503646887) (lf 15503646887)) (node (lf 1035937878814244998) (lf 963880277863219272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 107761266884616) (lf 1990851) (lf 1990851)) (lf 136905641107641)) (node (node (lf 1062946280693907620) (lf 136347495694371) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939107644646129676) (lf 1144052852273938528) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145161) (lf 936839991488282662) (lf 16175145161) (lf 16175145161)) (lf 3408159)))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 1135043458626453624) (lf 131403384971431) (lf 131403384971431)) (node (lf 1504262754050588742) (lf 1130484879725854732) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 139104396091627) (lf 13154500676) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 7896026214343152943150) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1130522264866586662) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 130851950936086) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261056277933637640) (lf 878300895061114926) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8523341871) (lf 1116991671688233012) (lf 8523341871) (lf 8523341871)) (node (lf 1827019) (lf 1130537662727225452) (lf 1827019) (lf 1827019)) (node (lf 136905775538391) (lf 8707800060372300988486) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12416589961) (lf 1117002669690388552) (lf 12416589961) (lf 12416589961)) (node (lf 57730333810761) (lf 9371900864724097204300) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 9530605580) (lf 16443547813) (lf 16443547813)) (lf 14020088513050675216444))) (node (node (node (lf 4630683653) (lf 3211577) (lf 4630683653) (lf 4630683653)) (node (lf 11879702701) (lf 7379508371979579588652) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 138000521609264) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167116) (lf 15838855276) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 149538950184968) (lf 3285391) (lf 149538950184968) (lf 149538950184968)) (node (lf 135802505322663) (lf 9371864819434403758126) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 1130538758212337712) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 118758396592166) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 1116999921649516590) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 918834385984782390) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 936826796946096136) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968232630) (lf 130856380121176) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15772000427) (lf 1135019267223158860) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 963886874932985940) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 101164465455116) (lf 15638257831) (lf 15638257831)) (lf 9408965512754617893054))) (node (node (node (lf 2617434119) (lf 3162439) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 8855355984270085161004) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1130504671472320532) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834670) (lf 7969930269934786052116) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14295670933) (lf 3416479) (lf 14295670933) (lf 14295670933)) (node (lf 136901614297269) (lf 9298239972726016966702) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288983) (lf 1130531062973005892) (lf 6510288983) (lf 6510288983)) (node (lf 136905641320629) (lf 9002983982254581809200) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8412526040113556504708) (lf 1080962877555081268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1144014369366736950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 7305658325498614562824) (lf 1892581) (lf 1892581)) (lf 13872496543863466033208)) (node (node (lf 90673421184014633310388236) (lf 1144030866671910996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7181279307) (lf 1144031961552781398) (lf 7181279307) (lf 7181279307)) (node (lf 16175145191) (lf 747680011045355542) (lf 16175145191) (lf 16175145191)) (lf 3375377))) (node (node (node (lf 598025) (lf 3359063) (lf 598025) (lf 598025)) (node (lf 93091568025196665124454420) (lf 9150666019036560490540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 1130517865746268182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946225) (lf 8560081966206000955414) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963870385950048390) (lf 819749701120606252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 9371846808334429126708) (lf 1564851) (lf 1564851)) (node (lf 119311374647496) (lf 1130533262801600592) (lf 119311374647496) (lf 119311374647496)) (node (lf 9298262528114529304756) (lf 8707836081472738623544) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11879637157) (lf 1080971125167358006) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 9371909869724328706120) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 108860778528776) (lf 7315726437) (lf 7315726437)) (lf 1121531563521802424)) (node (node (lf 1433647) (lf 138549404860512) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 9372081032898448162936) (lf 130305886871749) (lf 130305886871749)) (node (lf 109412288176133265261412394) (lf 936845489046421552) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3522847)))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 1144052854756982908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1130511268005314572) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 972891878251495504) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891447050372) (lf 3260771) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 9297978763947629002798) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 1130537658029604902) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587504) (lf 107763145932836) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1810573) (lf 900827139535339566) (lf 1810573) (lf 1810573)) (node (lf 2089151) (lf 9298239976024551850036) (lf 2089151) (lf 2089151)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (node (lf 140204444672183) (lf 9002983994349209714758) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 828759099600830600) (lf 1135017070347386952) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455614661) (lf 9298122895628379537484) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 6493929530858903093260) (lf 7986815079) (lf 7986815079)) (lf 139105000128732))) (node (node (node (lf 11074084997) (lf 3440955) (lf 11074084997) (lf 11074084997)) (node (lf 16174686383) (lf 9297969755648862617644) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579145) (lf 138001998004294) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298226494919463764140) (lf 6493929535256949604372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 9298113871936450363438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 1130517868027969592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415221) (lf 8560118009296671146032) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 55528894341157) (lf 1144009973803499566) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9371864823832450269238) (lf 1613893) (lf 1613893)) (node (lf 17047478486) (lf 9530572808) (lf 17047478486) (lf 17047478486)) (node (lf 2039929) (lf 135255768875116) (lf 2039929) (lf 2039929))) (node (node (lf 8633859947400709554314) (lf 963886874261880899) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668971721) (lf 1117009263874277460) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781959) (lf 8707800028486463782924) (lf 16577781959) (lf 16577781959)) (lf 3227907))) (node (node (node (lf 10134560903) (lf 3375437) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 954857685445673004) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1130522263658627092) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192058031) (lf 127553281785876) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691175955) (lf 3539325) (lf 3691175955) (lf 3691175955)) (node (lf 1515701) (lf 9372080992216517935150) (lf 1515701) (lf 1515701)) (node (lf 6510288981) (lf 1130538759554515012) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028053) (lf 127555160834096) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10846928735012479320070) (lf 1135006073083625524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839069255) (lf 9298276005921082507318) (lf 5839069255) (lf 5839069255)) (node (lf 1876131) (lf 7969786148149640167432) (lf 1876131) (lf 1876131)) (lf 136905775554793)) (node (node (lf 130304007577771) (lf 1117010366271782998) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053954476615417994) (lf 9298276023513268551766) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803301) (lf 1044917586452348950) (lf 136905372803301) (lf 136905372803301)) (lf 3522833))) (node (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 9372062976718496792620) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319253) (lf 1130534358420930582) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129722695761) (lf 96767089967126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825393685) (lf 954870334929666092) (lf 3825393685) (lf 3825393685)) (node (lf 2056371) (lf 8855355988668131672116) (lf 2056371) (lf 2056371)) (node (lf 136354006204616) (lf 16846028880) (lf 136354006204616) (lf 136354006204616)) (node (lf 66528440377431) (lf 130854232637496) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 12416589991) (lf 1135007169977434147) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852103) (lf 1144024264971386952) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 114358336749576) (lf 7852630117) (lf 7852630117)) (lf 2056315)) (node (node (lf 61026184060967) (lf 139648916504672) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 1130504670667014152) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 1098975075632054320) (lf 16040943787) (lf 16040943787)) (lf 3260709))))) (node (node (node (node (node (lf 548871) (lf 3260711) (lf 548871) (lf 548871)) (node (lf 11142328850567662002214) (lf 1117024662070427760) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8707800064226900869260) (lf 1130531058946473992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 1062950676659535928) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 909820592747806859) (lf 3539291) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 828761849185206420) (lf 810743596881182766) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704470204565) (lf 1130537657895387172) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225344864161882050265136) (lf 107762206408726) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825377289) (lf 1116987276527599660) (lf 3825377289) (lf 3825377289)) (node (lf 8389107757) (lf 9298113875234985246772) (lf 8389107757) (lf 8389107757)) (node (lf 1007691) (lf 1130538760896692312) (lf 1007691) (lf 1007691)) (node (lf 66528440148023) (lf 8560226106682844512324) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15637733513) (lf 1144021519950659638) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 9372062992111659581512) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 129751499767816) (lf 16443580645) (lf 16443580645)) (lf 2072827))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 7822203208151649861676) (lf 1450033) (lf 1450033)) (node (lf 663625) (lf 1130537656284774412) (lf 663625) (lf 663625)) (node (lf 139104396091597) (lf 1107999867072856144) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11678113926) (lf 3228009) (lf 11678113926) (lf 11678113926)) (node (lf 93696104730988573316399126) (lf 9298059828740921819182) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748167) (lf 1130512369932877872) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 96768163708966) (lf 7986913395) (lf 7986913395))) (node (node (lf 2342974) (lf 963877534318641198) (lf 2342974) (lf 2342974)) (node (lf 1564849) (lf 7896107283534492270646) (lf 1564849) (lf 1564849)) (node (lf 8389402717) (lf 5460866824533992112136) (lf 8389402717) (lf 8389402717)) (node (lf 140204310421687) (lf 9002983999846767853648) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1044936280432214152) (lf 112161125564492) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035271) (lf 1144026463994642508) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 6789194529629104635916) (lf 7449927719) (lf 7449927719)) (lf 1720444884832075838))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 9150404810258172526636) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 138005085012084) (lf 131955422757064) (lf 131955422757064)) (node (lf 8523751535) (lf 96766955749396) (lf 8523751535) (lf 8523751535))) (node (node (lf 3556941843) (lf 3424633) (lf 3556941843) (lf 3556941843)) (node (lf 3825655861) (lf 9298122879135705120814) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 1130537659237564472) (lf 1777753) (lf 1777753)) (node (lf 66528305913909) (lf 7969885249331675054128) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12148121765) (lf 918833290969448500) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115941660810297348) (lf 8855401025763917086774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556769360) (lf 6493929528659879837704) (lf 193520556769360) (lf 193520556769360)) (lf 66528440295481)) (node (node (lf 24741897609229) (lf 1117009263874179139) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 9372026969911710318676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487820872) (lf 792714907807514644) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 3408207) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 9150548925446248644652) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045637) (lf 1130538756333289492) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372026984762366017710) (lf 9002749780780306956310) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3691175955) (lf 3473791) (lf 3691175955) (lf 3691175955)) (node (lf 499763) (lf 9297978767246163886132) (lf 499763) (lf 499763)) (node (lf 8120967257) (lf 1130533262130511942) (lf 8120967257) (lf 8120967257)) (node (lf 139104664461525) (lf 135251742343216) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745419399) (lf 918834390481076278) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 7896161336625625464904) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 7674728314962298044424) (lf 1990891) (lf 1990891)) (lf 136905775325369)) (node (node (lf 130304007577741) (lf 131952334995552) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 1144046255204073568) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 11007016996) (lf 15638241481) (lf 15638241481)) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 1144046259834699888) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747527) (lf 1130538755527983112) (lf 7449747527) (lf 7449747527)) (node (lf 68726792233005) (lf 12349194296) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167751181) (lf 3440993) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 9371756733043346669614) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 1130511269750145062) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107217) (lf 114359276273686) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261038683465875464) (lf 1144008874291871788) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 516151) (lf 9150548929844295155764) (lf 516151) (lf 516151)) (node (lf 1810635) (lf 1130538761970434152) (lf 1810635) (lf 1810635)) (node (lf 113039213253971786519593014) (lf 118760409858116) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 12416491657) (lf 109957605818435) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745221) (lf 8855392030659290234956) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 936826797214531596) (lf 15906676933) (lf 15906676933)) (lf 2072701))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 7583703085) (lf 9150368781461153497132) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 137998642561044) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590573) (lf 1108004265119367256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5436219405) (lf 3506539) (lf 5436219405) (lf 5436219405)) (node (lf 135802102669463) (lf 918829987938271278) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 1130533260654116912) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880243) (lf 108862791794726) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 107214061436974) (lf 319523) (lf 319523)) (node (lf 581699) (lf 9371846809433940754486) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 76974940848136) (lf 14832804045) (lf 14832804045)) (node (lf 135805189939383) (lf 8781713142954398154832) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7181033515) (lf 1117004868713644108) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147913) (lf 9298276018015710412876) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 7969822179145682452492) (lf 16040927463) (lf 16040927463)) (lf 1148555360443678910))) (node (node (node (lf 1543577607) (lf 3260741) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 900814489917128748) (lf 12282405043) (lf 12282405043)) (node (lf 102158438002440724053245970) (lf 1130493676355878932) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826438324271) (lf 107762072190996) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295408787) (lf 3219847) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058262908980) (lf 1135002771931267118) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 5973401685) (lf 1130512371275055172) (lf 5973401685) (lf 5973401685)) (node (lf 112434528969722038816768052) (lf 114361021104176) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15369281669) (lf 98966986031156) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 1080963973644025910) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 9076473698983914684424) (lf 942183) (lf 942183)) (lf 66528305946681)) (node (node (lf 59926403915789) (lf 1135023667417153620) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 1080981565830070358) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282196226605860044872) (lf 1098959682469265428) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3358987))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 1116987273641721900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 1130504671606538262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144045712696983726) (lf 6789194535126662774806) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100065692762246) (lf 783720904101576748) (lf 100065692762246) (lf 100065692762246)) (node (lf 1007679) (lf 900818887963639860) (lf 1007679) (lf 1007679)) (node (lf 136903762043081) (lf 16845946950) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298276040563618513076) (lf 108863999754296) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15503515783) (lf 100062001127478) (lf 15503515783) (lf 15503515783)) (node (lf 8486466154191170060422) (lf 8855401035659521736776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 7674737322161552801800) (lf 1990819) (lf 1990819)) (lf 136904835801273)) (node (node (lf 1062946280693907596) (lf 136350381572192) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082885) (lf 9298276037806919712880) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016073) (lf 11141234726) (lf 16712016073) (lf 16712016073)) (lf 3440927)))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 1144050655733727352) (lf 131403384971407) (lf 131403384971407)) (node (lf 183625824469066) (lf 1130485979237498892) (lf 183625824469066) (lf 183625824469066)) (node (lf 132507057873101) (lf 936857583674327110) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11610988677) (lf 3539297) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508503) (lf 819750796135940142) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587207) (lf 1130531060959739942) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057856721) (lf 134150485868566) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261056277933621256) (lf 819750800632234030) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1040447) (lf 1135006070466150452) (lf 1040447) (lf 1040447)) (node (lf 2056415) (lf 16846258284) (lf 2056415) (lf 2056415)) (node (lf 136905775538359) (lf 9002947965552190685254) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15637881009) (lf 1117002666804314179) (lf 15637881009) (lf 15637881009)) (node (lf 48933703852041) (lf 963882476886474828) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 7674512144379207122956) (lf 15369543845) (lf 15369543845)) (lf 14020088513050138345532))) (node (node (node (lf 4630814725) (lf 3277113) (lf 4630814725) (lf 4630814725)) (node (lf 132503030849709) (lf 7527082324569524437036) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510223433) (lf 101164600221752) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368016167084) (lf 15973073006) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 149538950479884) (lf 3375473) (lf 149538950479884) (lf 149538950479884)) (node (lf 135801968320663) (lf 954858784957300782) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 16845766704) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528306159701) (lf 135251071254566) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1400995) (lf 1135002774548742190) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 8855355989767643299894) (lf 1630403) (lf 1630403)) (node (lf 1810637) (lf 972855593965125640) (lf 1810637) (lf 1810637)) (node (lf 9150697582724241866934) (lf 134154915053656) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745452171) (lf 1135019269370642508) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 8855401042256591503444) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 107761535320076) (lf 16577847527) (lf 16577847527)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 3211591) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 9150503889449974857772) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 1130511268542185492) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 114359142055956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 3441021) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515703) (lf 9372026949020989390894) (lf 1515703) (lf 1515703)) (node (lf 5973401673) (lf 1130533261996294212) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576213) (lf 9076770958549554233392) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1368103) (lf 1080971125033140276) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 9150666024534118629430) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (lf 113643491687329514818043960)) (node (node (lf 90673421238059478307651596) (lf 117654187327555) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167996939) (lf 9150666042126304673878) (lf 5167996939) (lf 5167996939)) (node (lf 136904835915977) (lf 792716007319142422) (lf 136904835915977) (lf 136904835915977)) (lf 3408145))) (node (node (node (lf 13490004103) (lf 3424599) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593222676) (lf 9298239971626505338924) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 1130522263792844822) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 8707655918795945803798) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117659959222406) (lf 878301994438541356) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564843) (lf 7822338320538517733428) (lf 1564843) (lf 1564843)) (node (lf 136354006221012) (lf 1130534362313244752) (lf 136354006221012) (lf 136354006221012)) (node (lf 9298276040562678857908) (lf 118759604551736) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416508069) (lf 1116992774085738550) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964805) (lf 1080973869248675912) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 7969930263337716285448) (lf 7852597349) (lf 7852597349)) (lf 9187586568371679461560)) (node (node (lf 26941189349415) (lf 138546787385411) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 1130484879457419272) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 972874286065451056) (lf 16040960235) (lf 16040960235)) (lf 3178789)))) (node (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 1144052852273938499) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223437) (lf 1130512367516958732) (lf 6510223437) (lf 6510223437)) (node (lf 130307900154029) (lf 1044949472289554512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95667109314694) (lf 3309923) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855654) (lf 9371765740242601426990) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 1130538757541249062) (lf 65426780905495) (lf 65426780905495)) (node (lf 8892402629997261095088) (lf 108862657576996) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14765162636) (lf 918829992434565166) (lf 14765162636) (lf 14765162636)) (node (lf 12819292335) (lf 9372026952319524274228) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967398977738) (lf 1130538762775740532) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905775440087) (lf 118760544075846) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1044936280432230564) (lf 1144024267454660680) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 119310502125765) (lf 9371909871923351961676) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 6789077436038792790028) (lf 7047274567) (lf 7047274567)) (lf 139105000063196))) (node (node (node (lf 13221568645) (lf 3506491) (lf 13221568645) (lf 13221568645)) (node (lf 1450157) (lf 9371756731943835041836) (lf 1450157) (lf 1450157)) (node (lf 14027423944) (lf 138002669092944) (lf 14027423944) (lf 14027423944)) (node (lf 9298240007367613317292) (lf 7674521155976508391444) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 9371900848231422787630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 1130522266074546232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 64329148440629) (lf 9002839867066505691184) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10773132750418740527108) (lf 1144021519413788718) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 954863183003811894) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555800657) (lf 6493920521460625080328) (lf 53332555800657) (lf 53332555800657)) (node (lf 66528440393833) (lf 134156391448686) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1417261) (lf 116554675683395) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 1135023662652194900) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 114358605185036) (lf 16577781927) (lf 16577781927)) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579237) (lf 9298113870836938735660) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 1130531059751780372) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735727) (lf 130851816718356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 16711622837) (lf 7896026217641687826484) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 16845930564) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028021) (lf 8781713125362212110384) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10847144912193109418018) (lf 1135014320561684532) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 9372062982216054931510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 96766150443016) (lf 1925351) (lf 1925351)) (lf 136905775554777)) (node (node (lf 130303739125925) (lf 1117010363385823299) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 9372062999808240975958) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1107967981235650582) (lf 132506789388489) (lf 132506789388489)) (lf 3358995))) (node (node (node (lf 11476770955) (lf 3391835) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 9372080991117006307372) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 1130537656955863062) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695729) (lf 7231952421693516349462) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5972877333) (lf 94568939520044) (lf 5972877333) (lf 5972877333)) (node (lf 2056363) (lf 9298077846437966217268) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 1130531064315183192) (lf 761939) (lf 761939)) (node (lf 66528440377399) (lf 134152767569976) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 11879637129) (lf 1135007172595253302) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874311) (lf 9150666034429723279432) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 8560262102494514708488) (lf 7852564549) (lf 7852564549)) (lf 1024123)) (node (node (lf 61027123601455) (lf 139646433230915) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306960629957) (lf 1130511267736879112) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 1107982274886811696) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309861))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524510375) (lf 1135039058432458864) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 1130533257969762312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 1071957875914293304) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319140) (lf 8855247898978539700270) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834406084) (lf 16845668388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510795824) (lf 108861718052886) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972860937) (lf 1116999921515298860) (lf 5972860937) (lf 5972860937)) (node (lf 1423205656064065580) (lf 9371900851529957670964) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1558312547454173258) (lf 16846094424) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 69826975260727) (lf 8707800059272789360708) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12416589989) (lf 918844288233209928) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852101) (lf 9372081006510169096264) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 675618018826567692) (lf 15638241477) (lf 15638241477)) (lf 2089211))) (node (node (node (lf 872488965) (lf 3506485) (lf 872488965) (lf 872488965)) (node (lf 3288719405) (lf 7895990184446622285868) (lf 3288719405) (lf 3288719405)) (node (lf 7584096337) (lf 1130538755796418572) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091565) (lf 13959807056) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95667109314694) (lf 3260777) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669491) (lf 9371846805035894243374) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 1130517867491098672) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896691) (lf 8707691956389057855526) (lf 16577896691) (lf 16577896691))) (node (node (lf 19193643030) (lf 95663954444323) (lf 19193643030) (lf 19193643030)) (node (lf 1515697) (lf 900819987475267638) (lf 1515697) (lf 1515697)) (node (lf 6241820749) (lf 6789032397843495747592) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323415) (lf 118761215164496) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1400875) (lf 112156629106755) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 9150666036628746534988) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 7969786150348663422988) (lf 7986798663) (lf 7986798663)) (lf 14093884496544902529086))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 9297978762848117375020) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 138005219229814) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 8707691946493453205524) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3556941829) (lf 3449251) (lf 3556941829) (lf 3556941829)) (node (lf 66524279136309) (lf 9371909855430677545006) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 1130538758749208632) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329300533) (lf 108863462883376) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11611185285) (lf 954862087988478004) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943859833552900) (lf 9150548930943806783542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 7231799291609604079624) (lf 843877) (lf 843877)) (lf 66528440164409)) (node (node (lf 26941055082509) (lf 1117009268907638868) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 9298276022413756923988) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196226605860044900) (lf 828743704826544148) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 3457359) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 9298122878036193493036) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 16845537300) (lf 51132995510293) (lf 51132995510293)) (node (lf 1080995317913796782) (lf 90170020102166) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838921751) (lf 3506559) (lf 5838921751) (lf 5838921751)) (node (lf 499755) (lf 9371765743541136310324) (lf 499755) (lf 499755)) (node (lf 8120901705) (lf 1130534361642156102) (lf 8120901705) (lf 8120901705)) (node (lf 139104664461493) (lf 8707746009480191049784) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15503581351) (lf 954863187500105782) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789314) (lf 954873078608461896) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 7969876220142187741192) (lf 1925315) (lf 1925315)) (lf 136905641238745)) (node (node (lf 130303739076749) (lf 131948912312387) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 1135043453861691488) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 792724803412164646) (lf 136905372803273) (lf 136905372803273)) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 131403519221903) (lf 1135043456478969976) (lf 131403519221903) (lf 131403519221903)) (node (lf 1504262754050588742) (lf 16845438984) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 110016824881924623630630988) (lf 972885281181728836) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11610988683) (lf 3473761) (lf 11610988683) (lf 11610988683)) (node (lf 31339772796967) (lf 7527091332868290822190) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 9076770944255903072278) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261056275651919880) (lf 1144021519279570988) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523341879) (lf 9298122882434240004148) (lf 8523341879) (lf 8523341879)) (node (lf 2056413) (lf 16846225512) (lf 2056413) (lf 2056413)) (node (lf 113038991888536552793096246) (lf 7969930297422576746566) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15637880997) (lf 109964249792584) (lf 15637880997) (lf 15637880997)) (node (lf 48933166948361) (lf 9150539935839179931724) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 972855594233561100) (lf 15906676901) (lf 15906676901)) (lf 14020088513050675347548))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 1369155862660497452) (lf 9371729710346070769708) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62128917192781) (lf 137998776778774) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 14496677976) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5436219401) (lf 3244397) (lf 5436219401) (lf 5436219401)) (node (lf 135801968418983) (lf 9150503890549486485550) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 1130534360165761072) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 8707800042780114944038) (lf 16309182643) (lf 16309182643))) (node (node (lf 417827) (lf 1080971124630487086) (lf 417827) (lf 417827)) (node (lf 614467) (lf 7822338321638029361206) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 792711608869978120) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957968363734) (lf 129756331606096) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11745468587) (lf 1117004865827602499) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013061) (lf 9372062994310682837068) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 8707691942095406694412) (lf 16577798375) (lf 16577798375)) (lf 1148555360443547838))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 9371846803936382615596) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1130494775867523092) (lf 14430150867) (lf 14430150867)) (node (lf 8523735143) (lf 9002902902068126203924) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147925125) (lf 3375485) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 1144009971320225838) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 1130517868833275972) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028083) (lf 8560262124484747264048) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99517413499013) (lf 98962489499700) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 1116992771199860790) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 82472499068936) (lf 942187) (lf 942187)) (lf 66527500640313)) (node (node (lf 90671650296583557193433100) (lf 1144030864524427348) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 1117010363385905238) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 1107966881724022804) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3391755))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 1135001672419639340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1130511268676403222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 7674638250666331865110) (lf 1974385) (lf 1974385))) (node (node (lf 117657878806662) (lf 810742501865848876) (lf 117657878806662) (lf 117657878806662)) (node (lf 417835) (lf 9150485879449511854132) (lf 417835) (lf 417835)) (node (lf 136903762026697) (lf 1130522267685158992) (lf 136903762026697) (lf 136903762026697)) (node (lf 9298276040563618382004) (lf 8707800052675719594040) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 100617059360903) (lf 107214598307894) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 9150548940839411433544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 7969885227341442498568) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1121531563521933528)) (node (node (lf 1062944631225090188) (lf 136347495694403) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323595) (lf 9372063014101892137072) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579048063176) (lf 828759097989333040) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473695)))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 1335431) (lf 1335431)) (node (lf 131404458746023) (lf 1144050653250650179) (lf 131404458746023) (lf 131404458746023)) (node (lf 183625824469062) (lf 1130494775330652172) (lf 183625824469062) (lf 183625824469062)) (node (lf 132507057873069) (lf 972886380693356614) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13758472325) (lf 3162467) (lf 13758472325) (lf 13758472325)) (node (lf 65424633258023) (lf 8855256906177794457646) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254343) (lf 1130533259983028262) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057660081) (lf 135249997512726) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220749) (lf 878301994572759086) (lf 1220749) (lf 1220749)) (node (lf 1564855) (lf 1144013269855109172) (lf 1564855) (lf 1564855)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (node (lf 140204444672231) (lf 114362497499206) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15637815433) (lf 1117002671837872200) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874249) (lf 8855401037858544992332) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 7969660049559096819724) (lf 1892455) (lf 1892455)) (lf 114852565098911132447113276))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 1450159) (lf 810742497369554988) (lf 1450159) (lf 1450159)) (node (lf 7583965257) (lf 138001058480184) (lf 7583965257) (lf 7583965257)) (node (lf 8855504637150434525356) (lf 16375726196) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 149538950479880) (lf 3457393) (lf 149538950479880) (lf 149538950479880)) (node (lf 7010591510958326464662) (lf 8855392014166615818286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1130511270958104632) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306159669) (lf 7674674293757002055728) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1466531) (lf 1135014320159031342) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 9150503894947532996662) (lf 1663171) (lf 1663171)) (node (lf 2072797) (lf 1098956383531728904) (lf 2072797) (lf 2072797)) (node (lf 9372063017957162926262) (lf 135254426697816) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15772016811) (lf 1144026468625399884) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 9150548947436481200212) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 108861046964236) (lf 16040911047) (lf 16040911047)) (lf 3195139))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 9298077842039919706156) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 1130512368053829652) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 118757188632596) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 9298276001523035996206) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 1130534361507938372) (lf 8120901719) (lf 8120901719)) (node (lf 139104664576181) (lf 118759067680816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30239724199943) (lf 1116991674574110772) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 9298239977124063477814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 6789194527430081380360) (lf 1990885) (lf 1990885)) (lf 13872496543862660726840)) (node (node (lf 90673421238057828838834188) (lf 117660831187030) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 9298239994716249522262) (lf 15772262603) (lf 15772262603)) (node (lf 16712016103) (lf 828744804338171926) (lf 16712016103) (lf 16712016103)) (lf 3440913))) (node (node (node (lf 109960357789828) (lf 3490135) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025331) (lf 9372026947921477763116) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771155) (lf 1130531059885998102) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856913457) (lf 9002803823975835500566) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 963870385950048390) (lf 900827139401121836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056383) (lf 7896125296833490157620) (lf 2056383) (lf 2056383)) (node (lf 1117012018962530504) (lf 1130537660848177232) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2023543) (lf 8707908139066776682552) (lf 2023543) (lf 2023543))) (node (node (lf 11208532105) (lf 1116992771199623222) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 1117002666804510792) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181)) (lf 1121531562716496056)) (node (node (lf 61026184060971) (lf 138551552344160) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 1130485978969063432) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 1044931880103510064) (lf 15906726059) (lf 15906726059)) (lf 3195173)))) (node (node (node (node (lf 1597579) (lf 3277107) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 1144052856904466556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965261) (lf 1130517865075179532) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091621) (lf 1062963870799069264) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597698182) (lf 3342691) (lf 9597698182) (lf 9597698182)) (node (lf 93696104730989123407855638) (lf 900815589428756526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617969311018801217558) (lf 16845684774) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1085498367919390896) (lf 114360215797796) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 19193643030) (lf 954858789453594670) (lf 19193643030) (lf 19193643030)) (node (lf 17114325175) (lf 9298276004821570879540) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 16846323828) (lf 1810525) (lf 1810525)) (node (lf 136905775440055) (lf 129755660517446) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1044931881714614408) (lf 1144024269602144328) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128106595147973) (lf 1080976068271931468) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 7674521151578461880332) (lf 7047274535) (lf 7047274535)) (lf 1139548161054703836))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 7527091331768779194412) (lf 16174686381) (lf 16174686381)) (node (lf 131955422757064) (lf 138003205963864) (lf 131955422757064) (lf 131955422757064)) (node (lf 1957999) (lf 6789194534027151147028) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 963865984212058158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 1130531062167699512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727597867093) (lf 9076626843361478115376) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10773348927599370608674) (lf 819754099167117364) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 55531042086981) (lf 8855392018564662329398) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323098192) (lf 7674512142180183867400) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 66528440393817)) (node (node (lf 26941055131685) (lf 116561319559252) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 1144030862041153620) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 8707836057283482812428) (lf 15503777959) (lf 15503777959)) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3457357) (lf 13355786375) (lf 13355786375)) (node (lf 29140480991253) (lf 9371900847131911159852) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133264076869) (lf 1130533258775068692) (lf 51133264076869) (lf 51133264076869)) (node (lf 140203773485231) (lf 134150351650836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 450583) (lf 3383707) (lf 450583) (lf 450583)) (node (lf 16711622837) (lf 819754094670823476) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 1130517868967493702) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205973) (lf 129754184122416) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10847144907794593103878) (lf 1144013272338382900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 9372080996614564446262) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 7674674271766769500168) (lf 1990887) (lf 1990887)) (lf 136905775554745)) (node (node (lf 130303739125901) (lf 1117010368419266646) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 9372081014206750490710) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 10067492886) (lf 16175145189) (lf 16175145189)) (lf 3391763))) (node (node (node (lf 13624254603) (lf 3440987) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 6715425586424339398702) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 1130538756467507222) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 7969822184643240591382) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825393673) (lf 107213927219244) (lf 3825393673) (lf 3825393673)) (node (lf 137451705614506) (lf 9371864822732938641460) (lf 137451705614506) (lf 137451705614506)) (node (lf 761931) (lf 1130533263338471512) (lf 761931) (lf 761931)) (node (lf 69827109511271) (lf 7674737355146901635140) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 15637815463) (lf 1135014320695902262) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453641) (lf 9298239987019668127816) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 9002983960264349253640) (lf 7852564517) (lf 7852564517)) (lf 1040507)) (node (node (lf 11142112670088899674150) (lf 139651063988320) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 130305886822541) (lf 1130512367248523272) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 11812323376) (lf 1941613) (lf 1941613)) (lf 3326245))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 97318524510351) (lf 1135039060579942512) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 1130534357481406472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1098979473678565432) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3020005387) (lf 3375457) (lf 3020005387) (lf 3020005387)) (node (lf 1098979476296319124) (lf 9150395804158429397038) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8117540287063797563540) (lf 1130500274633703462) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312604388730732592) (lf 7969930271034297679894) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5973155861) (lf 1135001675037114412) (lf 5973155861) (lf 5973155861)) (node (lf 1564735) (lf 963869282746941492) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 1130533264412213352) (lf 1827037) (lf 1827037)) (node (lf 69826975162423) (lf 114362363281476) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 11879620745) (lf 954873085252239432) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874309) (lf 7896161338824648720460) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 792711609138413580) (lf 15638241445) (lf 15638241445)) (lf 2056435))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 62125695688749) (lf 783720899605282860) (lf 62125695688749) (lf 62125695688749)) (node (lf 794705) (lf 16845471756) (lf 794705) (lf 794705)) (node (lf 132507057627309) (lf 1044953870336065624) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288440841) (lf 3309929) (lf 3288440841) (lf 3288440841)) (node (lf 101717107859607) (lf 7822338317239982850094) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 1130522265537675312) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 101166210285606) (lf 16443662515) (lf 16443662515))) (node (node (lf 1335331) (lf 95668451147822) (lf 1335331) (lf 1335331)) (node (lf 12752191664) (lf 8855337975369133785142) (lf 12752191664) (lf 12752191664)) (node (lf 8389369941) (lf 7674476113383164837896) (lf 8389369941) (lf 8389369941)) (node (lf 140204310323383) (lf 8707908152260916215888) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3154485291) (lf 112163273048140) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 9298239989218691383372) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798631) (lf 96766418878476) (lf 7986798631) (lf 7986798631)) (lf 140204310388959))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 7717969971) (lf 9371765739143089799212) (lf 7717969971) (lf 7717969971)) (node (lf 5839167571) (lf 2056334) (lf 5839167571) (lf 5839167571)) (node (lf 7584210991) (lf 101165002326036) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704687637) (lf 3506553) (lf 5704687637) (lf 5704687637)) (node (lf 8120639543) (lf 1080959575597514798) (lf 8120639543) (lf 8120639543)) (node (lf 48934106603593) (lf 16845832248) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329169461) (lf 7969930285327948841008) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15369347237) (lf 954870335466537012) (lf 15369347237) (lf 15369347237)) (node (lf 117111747322053) (lf 9298122883533751631926) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 7305586267904576503816) (lf 942181) (lf 942181)) (lf 66528306077785)) (node (node (lf 59926672416805) (lf 1135023665269669972) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 9372062998708729348180) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 936830095883632660) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3539279) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 9371909854331165917228) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1130494776001740822) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374702) (lf 7305658333195195957270) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118209782145171) (lf 3539327) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 7527172400960118521908) (lf 516147) (lf 516147)) (node (lf 119311441764553) (lf 1130537660177088582) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664330421) (lf 107764488110136) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282290311) (lf 963877534855512118) (lf 12282290311) (lf 12282290311)) (node (lf 963880284776317062) (lf 9150539933640156676168) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 8560172030501967134728) (lf 1925283) (lf 1925283)) (lf 136905641238713)) (node (node (lf 792728653582860428) (lf 131954482479200) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947084) (lf 1144050653250650208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081641) (lf 828753600431194150) (lf 16712081641) (lf 16712081641)) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 1135043453861691459) (lf 96218744414351) (lf 96218744414351)) (node (lf 183623811153990) (lf 137998239891468) (lf 183623811153990) (lf 183623811153990)) (node (lf 110016382146554406048989228) (lf 1098986070748332100) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758472331) (lf 3490145) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 7822239238048180518958) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 1130517866820010022) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192074449) (lf 118757322850326) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261056277933637652) (lf 810743601377476654) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 516143) (lf 1080962874132398132) (lf 516143) (lf 516143)) (node (lf 1827027) (lf 1130534364192292972) (lf 1827027) (lf 1827027)) (node (lf 140204444672243) (lf 8560226107782356140102) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15637717129) (lf 1080973874818842696) (lf 15637717129) (lf 15637717129)) (node (lf 57729259970569) (lf 9298113888429124780108) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1098956383800164364) (lf 16443547845) (lf 16443547845)) (lf 14020088513050675347516))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 11879702701) (lf 6715425585324827770924) (lf 11879702701) (lf 11879702701)) (node (lf 6510223437) (lf 137999850520614) (lf 6510223437) (lf 6510223437)) (node (lf 139104127393965) (lf 15570419816) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 149536802701320) (lf 3244399) (lf 149536802701320) (lf 149536802701320)) (node (lf 135801968418967) (lf 9298077843139431333934) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 1130537658700693552) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 114360350015526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 1116988376039227438) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 7896125297933001785398) (lf 680003) (lf 680003)) (node (lf 1810645) (lf 828740405889007624) (lf 1810645) (lf 1810645)) (node (lf 9372063017957968363702) (lf 129756868477016) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 11611234443) (lf 1117004870861127756) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 9372081008709192351820) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 9002839847275296391180) (lf 15638257863) (lf 15638257863)) (lf 1148555359906676926))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 918828888426643500) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 1130500273425743892) (lf 16309199059) (lf 16309199059)) (node (lf 8523735087) (lf 108861583835156) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295408773) (lf 3391869) (lf 14295408773) (lf 14295408773)) (node (lf 12416639157) (lf 9150666020136072118318) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769431) (lf 1130522266879852612) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641320661) (lf 8781623053369664536624) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 125906229502117) (lf 107214464090164) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 1135007169977778230) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 13872496543863466164312)) (node (node (lf 90673421238059478307651620) (lf 1144030862041055299) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 630859) (lf 1135024762163822678) (lf 630859) (lf 630859)) (node (lf 132506789404873) (lf 9933275156) (lf 132506789404873) (lf 132506789404873)) (lf 3490059))) (node (node (node (lf 73733) (lf 3424597) (lf 73733) (lf 73733)) (node (lf 93091568007182266614972436) (lf 1144008871808598060) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974708232082422267924) (lf 1130512368188047382) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946281) (lf 7969786155846221561878) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117659959222418) (lf 878300894926897196) (lf 117659959222418) (lf 117659959222418)) (node (lf 11585104751533025017898) (lf 9298059832039456702516) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1117012018962530504) (lf 1130531063778312272) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 9150688575524852891828) (lf 114361557975096) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8486322024707295297670) (lf 1080963977066709046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 9298122893429356281928) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 8560181037701221892104) (lf 1876069) (lf 1876069)) (lf 1121531563521933496)) (node (node (lf 1062946280693858444) (lf 136352529055840) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082829) (lf 9372081028500401651824) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 891809492772634672) (lf 7449976939) (lf 7449976939)) (lf 3490079)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 1144050657881211000) (lf 131403384938639) (lf 131403384938639)) (node (lf 183625824419910) (lf 1130504670935449612) (lf 183625824419910) (lf 183625824419910)) (node (lf 139104127639757) (lf 1044943974731415622) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758734477) (lf 3195235) (lf 13758734477) (lf 13758734477)) (node (lf 65424633159703) (lf 9150404811357684154414) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1130534359494672422) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587536) (lf 101166076067876) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1810581) (lf 900815593925050414) (lf 1810581) (lf 1810581)) (node (lf 1564847) (lf 9150666023434607001652) (lf 1564847) (lf 1564847)) (node (lf 2056403) (lf 1130538762373087342) (lf 2056403) (lf 2056403)) (node (lf 140204444672215) (lf 8560262136579375169606) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15637880969) (lf 1135017068199903304) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745161) (lf 9150548943038434689100) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 8707529812508821061644) (lf 7449944167) (lf 7449944167)) (lf 139105000128748))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 16174686383) (lf 9150395803058917769260) (lf 16174686383) (lf 16174686383)) (node (lf 7584096337) (lf 138001863786564) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368015970476) (lf 16509943926) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10109185075051545919507) (lf 3482023) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 9076653869361651925158) (lf 9150539919346505515054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 1130512370469748792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415253) (lf 7969822198936891752496) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351717) (lf 1144009971319816227) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9298077847537477845046) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 1107963582786486280) (lf 17114587351) (lf 17114587351)) (node (lf 9372058511608756486326) (lf 134156257230956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15771984011) (lf 963886879429279828) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 1080980466318442580) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 7969930265536739541004) (lf 16040911015) (lf 16040911015)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 9371864818334892130348) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1130517865612050452) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 9003056024455457079316) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 188435) (lf 3506557) (lf 188435) (lf 188435)) (node (lf 16711622839) (lf 9372062977818008420398) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 1130537660042870852) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028069) (lf 9076843016143592292400) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 56628540203047) (lf 1116999922052169780) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 9372026953419035902006) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 7674638242969750470664) (lf 1876163) (lf 1876163)) (lf 13872496542763149099064)) (node (node (lf 90673421238059478307602444) (lf 1080981571400237142) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 9372026971011221946454) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 936831195395260438) (lf 15638257865) (lf 15638257865)) (lf 3457297))) (node (node (node (lf 1197998185629450251) (lf 3539287) (lf 1197998185629450251) (lf 1197998185629450251)) (node (lf 99517816152213) (lf 9298276000423524368428) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1130533258909286422) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856716849) (lf 9076590800270807924758) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675913) (lf 918841537910636588) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 918833286473154612) (lf 1466539) (lf 1466539)) (node (lf 136354006221000) (lf 1130538760359821392) (lf 136354006221000) (lf 136354006221000)) (node (lf 69827109511283) (lf 129754720993336) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 15637733541) (lf 1116999922186387510) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 1135017065582428232) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149)) (lf 1121530463204868280)) (node (node (lf 34637904994343) (lf 139646433230883) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 1130494775062216712) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 1062946278613024816) (lf 16040943819) (lf 16040943819)) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651726) (lf 6641611587432091074604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 663629) (lf 1130522263121756172) (lf 663629) (lf 663629)) (node (lf 132507057823949) (lf 1071971070053826640) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95667109314694) (lf 3178857) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104703966975552176150) (lf 8855337970971087274030) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419557713788950) (lf 1130504673351368752) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1085498367650955440) (lf 118758262374436) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2342934) (lf 954870335063883822) (lf 2342934) (lf 2342934)) (node (lf 17114325167) (lf 9372062981116543303732) (lf 17114325167) (lf 17114325167)) (node (lf 6510321749) (lf 16846340214) (lf 6510321749) (lf 6510321749)) (node (lf 136905775308983) (lf 134153707094086) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1044936279761125512) (lf 954875276826345539) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 110514274869385) (lf 1117004865827766348) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 7969669056758351577100) (lf 7986864231) (lf 7986864231)) (lf 2089087))) (node (node (node (lf 11074117765) (lf 3277117) (lf 11074117765) (lf 11074117765)) (node (lf 16174686381) (lf 7896026213243641315372) (lf 16174686381) (lf 16174686381)) (node (lf 16107839692) (lf 138004279705704) (lf 16107839692) (lf 16107839692)) (node (lf 7584211051) (lf 7969786154746709934100) (lf 7584211051) (lf 7584211051))) (node (node (lf 945853788350218387) (lf 3277175) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 8855401021365870575662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1130533261190987832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867061) (lf 101166881374256) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10773348923200854310916) (lf 900818892459933748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943860034904130) (lf 9298113876334496874550) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556802136) (lf 81372987424776) (lf 193520556802136) (lf 193520556802136)) (lf 66528440393785)) (node (node (lf 26941055131661) (lf 1080980471888609364) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 9150666041026793046100) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 9002983962463372509196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3490125) (lf 10134610055) (lf 10134610055)) (node (lf 64325524332597) (lf 963864884700430380) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327403610181) (lf 1130534358286712852) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452463) (lf 135249863294996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 712727) (lf 3408255) (lf 712727) (lf 712727)) (node (lf 2039993) (lf 8855256909476329340980) (lf 2039993) (lf 2039993)) (node (lf 66526963769417) (lf 1130522267014070342) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641205941) (lf 130853695766576) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10847144912192639614982) (lf 1144021519816441908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118210990497927) (lf 918844281589432392) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 8707691939896383438856) (lf 1892547) (lf 1892547)) (lf 136905775456473)) (node (node (lf 97318390243469) (lf 1135024762163740739) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1117024657037197408) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 792723703900536868) (lf 136904835899593) (lf 136904835899593)) (lf 3375385))) (node (node (node (lf 11476787339) (lf 3473755) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 7822230230848925761582) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 16845553686) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129454063665) (lf 8707691947592964833302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972877321) (lf 1080958479508570156) (lf 5972877321) (lf 5972877321)) (node (lf 4094074925) (lf 954862083492184116) (lf 4094074925) (lf 4094074925)) (node (lf 1007709) (lf 1130534362850115672) (lf 1007709) (lf 1007709)) (node (lf 69827109511255) (lf 108864805060676) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12416508041) (lf 1144014369366392867) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745223) (lf 9372026963314640552008) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 118756383326216) (lf 6778560549) (lf 6778560549)) (lf 1007731)) (node (node (lf 91277957943850287122169894) (lf 1117024659922944112) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 1130517864806744072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 891813890819145784) (lf 68726792478797) (lf 68726792478797)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p31006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc23f86eea147421483f9031825640c2833c5af06660e9c83350a186560a5c836908920ff41fc42a420787fa0d420ecc20703b201fc0dc509f8e1e15b2158c04f21090ab615682b105f9230642088c0912f232c44b854ea13b120c13f86eea13704ac02690318b4e40c284cc5f30c69425e1948029068542562f98664a1271a242d58664a1231244847c28b01e1421e1989086a11b06d417e508b805241ca843c045210d422609585a902bd1f363e68076a10f0ecc1a940a583e20292842c32b0b4a12541ad48a99152201a841c007002e163c23d8352a1033e34429507f910a201283ec5630cc541ee2b885c8a0f316cc39b84ab8ac619aa253c4ab094e146a83bd011113d41d60fc815ca0e70ca42bd845f068512fe397865d0ad912f625e850f097d3eb60348faca0e31a942c7856ca0df11841a150198b1e11ec80c4669866219a2831c29720c522a642088a90b8941b62d2849b06b50af62dc805d06d50aee15d82f1057941ae01a8734a01304a480450638256418a834c12b0522057c81185caa0cf12bc1b55065800e03b2831c59d00a2057a830c6a50eba1cca1b2c33306c90da60318368a0bf1c5c38c80eea0bb1df418987a10de73d0c09040f38a1a141c18e87ac81df03cc00980ee8ddb1c647f1463b8de6155437646378c76154c31b505b8ef614a40458ff50c16074c82cc8d5101b22dc40650578b36172282ac1a70401414e2c98150a0a311dc28d504f8d4a1baa826c6a52097163c3755049811636e2823c31b0569411605c80eca08710a43238e1e9ea708043be8f52a08302e4069503f9be2387433d8e1aa07b0344143503b80f2026a39ac07901311cc6398855d0e6905be09885bb02dd3fce18b8ff2a073239c41ec2ef108620f2470c29d11c220ae462882aa06f1cbc39682b3097140d62ae86f0889f113c35748b9919622e275ec07901393ae675e8eb8a06704cc0d78022a0630a440af502f83e21992816c0150ad940ae195805506b522ee45888baa053092c17e5027826216dc2b6481b917a206a812c5c702ba408e333889ea043232440b501f835a086280eccc304c2318280dc8d310df2314437501986620ed401d83528d5315b43c386a90a35233e1d985ec8f83233c3e088890a7d230e46987510f871f0c46150178a461e3280ac3290681404e3f990119192214209fc129027d1e3e3bd878ea01f016403a500d8ef60c043c7500b865215d41c38340a01309842bb802f0281401e2ba838b0b9140163738798a00710bc05950018a560d1c2004fff8f0a14dc39487ac9ffb0c2c7fdc0dd02413fe618781229fef179421c86a08dc71b8c369856c9feb0c0c30587929fe706b4118821e9fe31e1418c87ae9fdf037c08f8fed893e3e1c3f5479b8a621e6a7f5c7830f321e6c35285890ad93fa611c8698869f01141a747b78032004c04e47b5800a1edc3da4ed78bee0f621b6c06706d93b4e3c2870f0f5a143c35747a38a821e8c766cf41110d1f8646287e086db0ccc25a85b906d93ae67668eb90e8a3b5a75ecebd1d6e1d0c7694ebd8e9a1d0475e4fe78cea165c2e54fe58aee04fa7dec3331f793f8e18e87aa9fc311fc2794fdf80fe083c04d4f8981da006404e4003800600047c44fdd84a60bf27edc24b056d3f5e7eb809a9fb301140694fd7803203b27eac8c9113d3f4e05c80f08f631e143d84833916220ca1b3c33306cd3f461fa8695087d3f3e226851a9f9b0e747df4fcb9882146a7e4c7f511413f1e2c9804706a12136442884c9f8b03ac7e1c01901351fd646587f49f831a943994367895e0e841b34fbf8b5e3ed27dec4af07420daa7ddc0bb05f93ee605c87fd80860a0406947bf8f7e1ff27c4c5750b923dfc1a14081810202723f3cf890fcd3ede19983669f6b0ccc1b44fad86663eb27d9c14500453e8e7d187e69f63103c7d7c7c50fd91f263e487e68f1b1dec3c648e3813a0064075486591c621927d6c5bd06d13eae098816e9f531afc3758eba9f4f02f40754fa5817203aa430c8611f4723744434fa1819e032c0114f9f8ac61baa7cec1ad043d3e6e29584869f330ccc1b64f979f1615027cac1310b7a05ba7c9c8dd10c122b645e88ac9f231a943744f8f8f061e6a7c6c8cb108d21c646e88708f8b1f14432480b91a2202a3e4c7c9110e15027c5cf4d11113e2646e88cc90eb224443a4f878f8621ca7c2c235064d3e0e42688850ff53e0616f85eb0ee91eae3c287aa9eff211c46588a08e9f1d5c148874e9efb1afc18087909ef717cc31948b391661a127bcc823118a234a7bbc7c310560a727bac1ad04353dce0d6862d028e07a27b8c5510e5d3dbe2ae85630cc1236e2d9872e9167236c46e88b29edb1a1445ac7c511693dae171829c9ed304cc09a82fc9ecf06b40f54f658f0618bc3ce4f6380be02727b0c7c50fae02ca7afc14303cd208646888209ebb0cd419b851a9eb70fbc28d4f598992111c2364f57888e127a7aac60503a520560d682fc8cd3163c1a9466791921ffa051c6670ab619a2050c0a10022028a3e3c7c7102922563be87a28f671ecc44a854e9ea73d4c3d148e3916e238a7a9c8e3102322dc4084f5180da06827a7c44d09113d3646888ce9e97015c04e4f478efa3d1a7a4c8dd0fcd3d1e32183130f463d160918f4391ca1fbe44887ee9e83237446d4f3f884a150279ec3d507fd) (ReplayFast.packedGroup 6 0xeb445b5135903e09b2899c59d0e9a401a071c0e30f6944c641a880903a542be2ae90ae8953164c254512f895e3e62414c57f105144b617e912b8d4e095a858c39b216144a62bb802aa24f164c0238354a24b01f476b512383720bf2890c5f90371440e2bb85970cea440c01544a9808e0d4a251c4a90946146a88fc399116d0ebe2c283af116d19a60228668916f010445b50758b4641d27e6c0691f994476131911c9f7f019c7df51118b5e444288ec57d0281446e1ea85faa233092c15c511780be029288ac05f0135444e02f8ebca2230e8c1b4487390e601d2887c67f06f6171a886c49109ed442e80a8f7f0b8d44261dd90a8805700ac0e2813ea20f014414790c0a14312bc850510590de20ea881c7f51142171a880c03900e943fe2bf813f1f06430a87ec2f303d543ee02e8fbe90a3006406948298066430c0a0845710a11026414829c8807100c2858408a11f199c05290890032423a052c5a900aa199c052815ca1f3085c837c5b71f5540168379004a1ef22847c6841f201542f602990bca19b16ec86650f58d9a15b2866c2b3219943ce0ee90e78bea439a878c315064d43be3ee8888a1db094c22741b5836a15b2875cf7f0b9543a62418354a1cf01ec0dc50e589c643927e2c5b31f8943962688bd2a1c7121406950e187ba402a86fc31d05f943762c58630a1b7016482250d98b6a3e62853c051214d3f562ba8fd4a1af22842e450d18ae61d242e45005805a401285fc57b218542de070835aa16311f41a950ad807616141a850a58076017403a50818b5a1d6485845cda1020d6a2e5c5cd0a8a172a2e1c89f0b8519a62418668a14301747db48e38e86238a7b9c05d1ee5020e1eb8082a0e31eec402506f9efe416a836d05b0aea00c44508f8d218541a62ce815ca0b715d42e35037a0fe4222802c3df20153fd63bb86a50ee93f962b987490b993f5e2f0875f0eca1abc2b64fc59ede1cb27bec5bd06d53dce2d7836a897f16cc25f4f558b7640da471c59d20d1211e2ce884691bb15c485b48d18b3a4342467c30320b5232602f8fc4918b017c7eb48c180be238a45fc3031ea922de19890d691630dfc85f48ab8522230244ec33120e1226e3b490a4913301548504891865641b2447c055215922160948fe491071dec7fa48818f06401243fc585119d1e563bd8794827b04a409e413b825204ea0a0c12902810cfe194833e868b0ca41a24159825605621adc32b06b50576095815c82b704ac0ad47a58efa1e923d0c77d0f4121f61178f7290f71dec7be47918ef61e423c9c77b0f25210e1c5906e8fe3210c3f847e590861f923ecc8430fb12076448881c8f7322443dc485f9122223a420c89110bd1f8e44887e28f7b21043de47bb910a1eea42ac88510a9217645b885c8faf22dc3eb4823918a208a3eec8d10fb91f3e46887ce8f9723443e547cd91a21f3242dc8d110b520de46e8836816f237405b407791ba01da413c8dd104d0c164588304849322c41244879916222fa225c8c9089517c645585f08a9f22742a748699136153a41fc8990a9d14164418504907721f4282483990fe141241bc8790a09207644085048fbb21ec282444b90d2112a182c83f06090bbe41d82ee8fb720e417747cf906e0bba124c81d049102de3ed80b68f971f7405b40778f9601da3dcc7cf00ed00163dc80048f771eec00247bd8f7a0012844c05521110ac61c082b086d30ccc1b45053825e414a227c787089d3b5e19a8ed68f371e0c3cd434f86620d3a1b3c06706cd3ef60338fbc9fbf01847ef46af8f0e1aba0dcc13303711ea63c287a88f5b1e143d647af8f0a1eba1ecc33507b10546097815086ab0cc41aa45fb8f1217ea3ccc7830f311e5e3c1879686d70ccc1b54257826a095a3cec7830f390d461988350869b0cc41a650b58b7242d20ecc13303b13ffe18e8ffe9f2b01a47ca4fc786623f1a7b2c5311ec9435e1fb8350a1ab0bdc17982b6a1a7058405050cf8cda19821a1c38b0685057e2ce812b219e057a7dac05d1f6941be018906ea1230174812c5b51f693f562cc90cf20c50af61d48333095a0af23ffc59b0ffe3f5482b42078b16081a428c25901a5201e42088068fff04ac19587ff10a2057c848835aa047124407848cb806e403a439c009013d211e09581f90cea4092232d0230b8d116e2d985f30ad90d0e01890071efe41ba1a0c0310656200440388cb1082211c42b834106860d6c232845b079e1414439849ea1a31d0c81890cfa04617227c4c0591f1143363ad8fc0a1970a4c24d8b22a1930f2c7da50c7911221b6468886ca13b1d7484e506f865215d483750bd865642f2862c5bb05524182828c48120a1430e194834289eb1da427a50c18256057a853c12b0b3a429a0ecc5f503b142fe2b9874720ad42f624b835aa0eb04ac83a487390e6231443e50bb8aea165c33a85c6a13b1a942c7909ca173077417e50b78cf6171a833c06720cd42d61998067096a0daa460c04d0b4e1cfc46048bd862a0ae2457c8bd115d13d623d84f4a10f161484350b3807601d2843c47d210d20d646e883505dd42c6352872ca15f158c33250ad851e4222855c03700e9230681886a30e1a230440345098e3e0aea247c47f09f1122e2458509091d428e02a90a286a70cc41a95021a0421ffa854c03500e9429e147815e840f0cc40208206a14b)) (q (ReplayFast.packedGroup 6 0x8dc937869889170d1c245528b8f1217d417e47138e261c742b652898116074a943c13704860a12942c14303454a0e119814f035a07a2937c6550cb215b28f3c53323cd399e1878e668f471df43d142a186ea0a8283fc5a920fd48ae2ce922aa3230bfc8c8510f8b36443a802c3872009487e370921ea49308cc93752478ae649228fac57d248d43fe20d91f48be300cc87f444b865e112a124c7810be104b60968248a4ff08bc93f5155861a45528a0c0552281460e2939182a1170e3484544678062119a8cac3032329433625890cca1630114858489180a622421fdc58d07f5494613c9250a1d3163c87452818a6a1e62856c3b721593df60348f7ca0a7011c829445b86323fc422d87aca3030c4c7a48f4125013b368c08ecd1e7d4a0693c81210dea035425d527f863e197c0b28f74a4fb015c0ce527b819e046a90fc24b01a2487a93cc3130f4149de0b09046a3cb14cc8f252759e923d0409082930f4149ce76380ff1cd949c6937856d0f0e093c40a526f82ca19647ba526d983e146a7f6cfed024149ae0918d51016949a606f8120a4cf150492c8886a4cb14fc76687a0a4c713147ab5261879e1494282525f8d7e09aa92ec4310165496e05987d124b33d2409152578c5e1e6a92ac31f0cb61eaa84fc715213d0a3614681fc87f700fc0f2815087e30fc41fd851a8b9b162490b42a18b3600a42ba82a120ae137426a85cd21850a8601488a1113e3e3480890c30996486214fc2a105ce0a7a328c5ef0ca1494e7d8811ea4a302ec8955069809a41a2414cf8d0fea20a2874c04521d143ee1db90faa49f01647e9507fa17a41fc883524d8be6492e2da8660a493166439d85c8a48f099c0a05245830a0a1a232c46502b9490e3a385c8a4830a3c0af523f87ea18c27c1c57f00663e0a817c5a900aa199c817815ca47b00cc2bf813ea477018475e502d802e40b27c1d0151f0604fa91cc58d033942de3339011216e422291bc575202948d639484c0a42b0e6490a523387323f1a918cf970f2548be7c587929f8f0fd47e3468d8d1a16dc1059094a45b16cc332434d8b1e0d32915c5710b8d48a68a98f431ff9489e019857f244e450a907c58b00760ec490752279f064052912c39f217d488e2f99092a4431b343cc434d875a0d327cfcf9f0c65487e1688286a3ef010c8fb521b8b16486a1a6c47b0699487602a8846a4370fd484c5219809e0d6a90bc5f3204d48562c5920ea42716643a085c8a423162c1d6920f87ea0d42904c63324121e62906c55b0c71482e2c08693077217b2812c3a1204948262c187650bd9481e2cd85c6a40b0f841c79014a407148c8ef520181be047a440c52d1101184e309861f0ad947fe19b8333097147f629a87991f1e1b348f945f78f1217dc28d51fb826604c410c45cf8872188c298844d09ce0d1c2e784851e7a1b8a8fcc44d09ce121a8fbc28123a547d6290918aa3e71874308856ca3e31b54372856ca3df454c766853ea3db15742a886ee9ea7193c7a951eb884e048c8f4cfa30a85224e2a187d981661f6444951e7823619a420145cf8b9e0d741e051e58b1e19a41a991e3812a046a8f0c5150a2212ea8efc12303af3e8c29f41d183ae0b940e851dd8882100a8edcf031aea0ddc78750998d16426236cc52f0db21e628ecc447099611b276dc2270c8a3b6a8ebd1250a35452629491492329475629a8f8ea3a716440a851d18bce1dd28e7c717044314dc3d6421d84420bcc10e51cda38606628e5c1610575472632d91c0a38f1bd43d651c5a1aa086a8e1c58702a1470618f87aea37f193c1005151834a45428dec85d0fd946ee122917ca37304dc0e751b78a4621ea467c1a7044a233a05fc455017d468e1898709234521a643488d2a36b191444ac313112946ce45a8686a36314dc7f851af826e46b604281cc8f8f08043e38412a0fb157483e51ab8a521e4a8d4c77d0e02091481c87a0a34f06f413451a580ca3e928d1c0e50de61e928d0d19d0401467e38c87aca33b1fbc4094f799ef209aa8cdc153033546662c8858d0f39465e0d3822703a5465630591938a521e52441c5291105464617681bd04d5463e32d86eca31b179c0d1518b879e0f9a8c4c6db0f31461e2c4909890d321bc23647bb8f7621a28c2c6210c2a15b28c1c3010d8e1e4243ac875093d231e42f88c6a3030c4c8b9517f8b160d4a8b0c30122c21e428bec30b01ca1c0c092c12522f70a748bcc82b0fd545de2c78350a2eb3d0444a51738c8622528b8c6ff0f4145be0a18284a2db0f3c209516b8c4a3e3a459c8b311293ebe7d78412a2d3133c2a1516786263d143d051658c9e22528b1c7010e122f4a8b0cf7904d9457e46f915d9e9a21ea8adc89510ca104a8acc2f303d1455e29386bd0f21207640e88e4a2ab1c243d05153861a1c043d0515182a6086a3e3c7c710cd21d643a88e4a29f16e47da514d9082235a8a5c3d90a35452646a885d07cd451e23f863aa28b035437a82b8a0071f142074fb780ce3eda733c08b044a048c8018d518fae1fb26a0ce671aa201540298d409aa3399c6a880511a8d399e025804d009e399a8a1c57f00553dce1d58f72a28316a40ae513fa0521bba89ec0bb04ad44ee89082fca1f31ce42e54fc380c243e207ac05f1f8603d289cc05f01d942fe031902488cf119c85f434185160d0486051378b26) (ReplayFast.packedGroup 6 0xc9c17883151fee0c3c8f38b4f264e2fa45f281cd01ba1fac38082c705c63dda8f3d38f061e4c0418181cda71e1ac49e8830f2602069c11292590fa2202405981cd083204dc35082830bd204548f353d1861e4c040d3822527962d3c5f282c71b464bbc6f653cba5124f265d18b3124522e7a7fbcff7061e048c3f687d7016610649d34ff7861e4e3c11285e70d421a6409184190c7a1fb43eb87c5082602c41e78071149e3fdc52552c795964f242fe938f144e0c0c12086b1064e0c543418a930dc23ff455992c70fd14f269c793c9279602143838ab30a4e289c0458aab010a0c0c35880a127a2072c3ca88cd1e923ff4900812315262af41898fff15994f46299811b23ee09046ef53cf84824eb29e5c24127954f360918d51015d4f2e9e4938f144e1ac419383150d062a4c7fe87e90fda3d343eb919515563fdc54e8071015d4f269c78a2706061ac41118327062a1a0c5498ffd0dc2179c3f487ed15661a847a687d70a4e10648ca8795155607240588ff700e22a72420c84107cd4f1e0a982b68f77055c0aa87ba9e9f13a47a753c58c9e1e92341c319062a4dfa21ac5c10bd61a0c21a8a9ca787382c71a87491c5d4f063be877b17d146fe18891bea77f2f9c5ef83110c8a08029dec07114954a26181919520b24a229ddc30906222d42964c64725914ee61879258917b092c45e53b782a607f29dac7e91e9a1e3a9d9c6050f1d4d069a08be8a76329bc99b8a68a75f08a41128a68a75b0c6419353ab97d24ea69148be4a60329bc0918f4326014e9e2f386a0851b1fa43f687cf10220a329d2c5890b061a5a9d1c5170a1a121a9d0c4dd176d4e7e20f80b2a73b0f9c280846ca6670c7412586e523e21c8c999539b835a4e6611781e8a72f01348605395814616fa9c9c30b24d54e4602b805b04314e3e11d933d85b20c9c0a182d904764cf29c6c62522b3456419350b98f0614d494091d504fe09d485c811aa71718948ea5389862e08c419353878abe15943305385a6122b329bed37d15994c26189824b056e4dc437a80d526114e0e31286988f1b149c3c653818dfe459a9bfcacd15264df69148ac8a6f703746ee424f88a61c44368824e8de70c4c3798894a6f33d2408e5377969a1bfc5a0537586ea35aa9a1c31326854dce16c8326a6e3092c15a536f80e21394088536d8dea08829b5c0f718c94da67a48ffca6bb03749ae53678e06376a6c3cd2d1b0e02a46f85365849a016407553638ba215b29b0c0dd058e4d7e6f688c91cd54d761638dd4a6b737b46e981011be541fe6f28ded1bde374c83f8df2a52b14bc94a53598b5a1cba9abc0df1bb94d3e9a78a92a6ab02846ee535395262af456693518626455407286f2a69f2d2c5a89337861e4cda9a6c86d23b14d2e705828f1bb905360a680cd05054d2607e8d7ea68f0164078507d8b6641f439752fd8246191497e87eca68b0c5c19353439eea18f499a5341a66e2f8299fc00b01e14cf617882f3050604547af533b8346066c02d816ea673068c0cd906f80b641ba99bc645266b048c7a18894a66705a415b533188be3b9a941c62125054cbe04981e69eaf132c7ab532d81ba0a72995c06d00e206742f48b76a5f34be45ba52a789ca136c5dc47078a5e4a9a2e1c7050e0e1ecc2e15329884602d2993cffb169d093612680b905054c9639487b0a6471b6c94053218c8a468298fd26f02ca086a98ec60717414c6e042808b023614cc5d053198c4e07ba92dc42924b54c5e2188b92a62b10c492d5313814237b2988cf5d1fd54c3e21480b2a61b188c3cd530b8bd61dda980d30114814c263799278a28b49e48a28120a59b04d4966530785e20a0a982c78903620bf2981c14f0dbe0a12980d15314d546b63bd880b0f9e4a2412191ad17394bfe30281a7039d4bf64088202a5f7025c96251ad850614cc09b91ad02353d867b087eca5f310ac5cf52f7834a07a297ac7e90a4e3d343c952f383fa4bc617682a2a29b220c8a692e0a3c703348f152efa076001c39a52ed868e47e2969d2d30ada069c49551d78232025c8eb52eb89962ee2974c6e9050d4b9e06480cd00454b2e29391d89da70c7412585e51da61bb438c92cb1ffe194c32b82b7057240b4813802101d9217642e918aa5cb0bdc10d52e38d6240f2970c5290c164a8296fc5f303d109de17b827703cd4b762958f5ca5b7069c96452d9885202d21a4c3c706920f2296bc2f705094b5606f8b40849f093c35752d391f623f42b649e393c6279c2b652d18c0a293a769c24f0da23b4a967c407075a1012966c24d00454b2e36f876ea52f14ac1a3929709094b267fc830f23414b1e2938f4d0f294b16299811a8e4f196c34f47238e4e1c8a961d2ad000e00ec7cc83c8a5830f541eb81b8836b3da40da82fca57f02846fe52bd80c60f1a95dc14303394ae6358878e9f3b0c7c7ce52b7849e0bf295ac5550aa21cca959c04106a94ac600c80f0a55f0fe421f52ad87960f0402e8f98a5570d1c1ff4349869210fa954c07f03714a9e068811aa54b14cc04b811b04f607ba951c65f0ad91c8e391856ca543022c8c5c41f23154a263059288a23706c488d529f822a101a245c0c10d6213b4245529d812e07aa94dc13703354a660728120a52f14541ff529581a2025c08d51ab8c0646aa949c4ed01a2122a948c14903454a3e937821aa51b))) (q (q (ReplayFast.packedGroup 6 0x2f820e6c0cd039a1e34101843506320c9c11183030ef6069c3c2830f277220247fc87e90fda1f3c408824303fa40f417e8f530d02054c86a86050e3220345db86bd17bd1a061018435034e0c0c3c68319064e088c06681cd27722024187877b0f0a3d4c3028ff916960a34250c0a11c1510d6101878d06320c9c1118785039a03345658ac70606181421a824b1ffe3d4c55e880908933d24900443584062b2c0668ac70c0a0c0c3bd81cd0f1a0c6419382230f0a2a4c18580dd17121fa43f687eb10163d3445a882b1ea6090c3e781a9235a10d456482c70f1e1a0439d829c886b0c2c5c487eb1f0e20ac3f688b501ba24a449291cf086a2af43bb876f09861bd47f784a10546111c224914100aa2acc40087070f6a021403793cca35b2a4c06e863d1fe214dc8d1c0ef26a93d4e14282fd026e06940e74203a71e03343c68319064e088c5138a690c8e080c3c282fd034a4b22101d38f144e0c3c1258a411ff61fb440882030142382c9a582c701de473c535478d819a4e3c341878d15962fa45f08e03844a069c45ec30f1c051e3606681cd0f1a0c3c9c78683034e0894181877b117a048c3f4880b0f9e4a1c97f48bd834e08947a98be28f1b4e3c0668683060607345668ac70c0a1e3419388bd15264dfc9a98ffd0fd23d343c9851d0a4e2acc469c0d11e9d22f6125930902e20a123c6c2f1062a40f45498ab325ea3ff20e6c0cd0f1a0c641938223117a07345658be110df069c96441cd819a1e3418c8327044622f40e681a706320c9c11186b12592203618c83270446069c9dc886b061e0c0c7fc87e90fda46b440880c101a208045db863d0a4e3fc48ec8537179507361818319064e088c3588ac70c0a4ae446988d510de20348d182e906164a240e98a93155602147ff85330e0e046c55e81cd1565468e95c88cd1e922e26934811d157a03747ff8a92917b0c649c78a6d144e29a4964830f0f0a1ac49c781a505ca0bf4125827914823fec3f487ed1e9a1f5c5c488bd149d2e2629486030f2922f6299811b010a4c3a3c6d38f019a1a0c358878d044a069c18788bd17122fa45f08e03a642048a5c4c30f271e1a0c0d382251712092c09187e90fda3d3440881fd02a60adc37a8e0322ce2f8a701c3030d624eca5c4c68306061dec18781a7044a048c9a787e90fda037414687cf1022090c5c48589251618ca5c4c225034e3a044648e030c0a46fc5f148bd861e069c11281230fda204410088bd17d219145f048bd861e0c5409181a7044a1dec181934f01ba0a34191935e8f1b2b2c5668ac706060c4c302878f119a3d247a08ffd024249e454980d50dea22f2341d3b1144d03369e780cc88d31fbc17740cd8f1a17f423480cd0d06090419382f1060e0c541428287026e03045c481a702461fa43f6880b1022073c18191bf17d12e265658acd15264dfc06e8ffd0bce1ddc3b787e90fd61fbc26186f510161f8447287a52346043431e8aab00e21a7c21c8a9c8d071e342fe8469019a088c112832715960bc4183831506061a0c14282871526179c3bb876f026e030406e8ffd09861bd43f487eb10161f84415810d00da029c0d081d502a64bc23c6c0cd08d22e243c681a7061e090419382f1207a048c3f487ed1e9a1f5c40882010c7a1a6434e85e70bd2106405a807116ee2d945ba91e58606455a3c6c0cd159a0c4c120878d064d468e045860b03a146863f587e102152e261118225064e2b34183878d862a1a0c54985e70ede3ff434c86f50fde18f4368c8e50f4911a69e7938f019a289c18781230fda1fac40887e1105611a4120832705e20c541438a412602030406e85e70eee1dbc26186f5021a4bcc0368153034111a69c78a27061e29bc09187ef11ca03341118327062a4c042f3876f0dea4f12066d3cf0199073606092ca819b4b1c9c781cd0bfa11a40d38225061e1ac4368808501161c1c1208327062a048c3f487ed1e9a20440fe81530f1a14cc08d91f7019a066c0cc85e70bd24d9427c807500ae4d6a3c6cb891742149c18187948da3069c112830f0da2048c12087e90fda202c3eb881103a202bc0fe813702a64caa368c3030a03074c92c880888d34b1c18781cd0bfa4e3c3588a6d02461fa47a686d1010a1c1c3c643e389b60cec234850107c53fde0cd81a300b63eaa368d2c7061e4e3c09187ed0fae23f40e68ff7015e02cc120806d00e210641938a4b062a17a498081a10d3e1b442e64ff7a58e0c3c9c781230fd23d3453681cd0bfa1ac41118327062a4c04370878d8f1a29620e6d3cf039937de96082fc9bbf37dc0e58dde839b090496381cd2346069c7fb830f010a4e3c19383152342048c3f6881103fa08040a9863d0d3a10648f287d7263602d48fb932aa3cb0c3c0d381230fda20440fe81530d624f2c92c85330fa2046c8fb819900da02d28d0c1a7061e179c34c8ff90c7a46828d1cff7258e0c3c0e680850e0e1ac49c78a6d14de296409185270fd21fb47a6881123464c0418a879126120b949db51a3a71e048c3f788e50fda20441208327062a29042f386990c7a1e9410180a1052237b27fbd2c7061e07340428707271e088c11280ab064e29bc18a812314824c043f687ef0bce1f1447286990c7a468c3d28a5f0dea104c3ba83cd079e13ac52791e50a66101a0e6c24103993dde3f6930910224eda0e6d2c7275a) (ReplayFast.packedGroup 6 0x1fac3e7882b053207cc9af425b834e0c0c3bd880b0f9e096c97f4435834e10d410053098fd21fb43e7881104864f1c0fe4ba1a5a22e84536860717c14b46984860325a14c269848a68a84f1a9c951542582e6079a8fdc01b002a47eaa11d40105f9508616b82b6a83714ac203941b08094d8e2ee9362a5ef04dc97b541f8036005404d541d8032004c04f541b868e11029ffc301103e233413593ff201950667fe8b4ca82f0b0c14e54158d862eeaa09c06d00e20674a08c5e915d5503e0d281e6a81b1a9c37552dda5ba26f2a05c31927bd4ec69d8939a8d5b1ab422a8256a81309141354dbb83ce4b240ce4da79a56356c6d380a91d9534ae6dd80ab015a34aa8dcd1b90331501e7658dbb9b76029c6bc54058de21dba729cd791ca603dc745540389da01d212ac78704aa0bf2a00c5690042095a9ffc5fd026e4e6a9fec2c304d14976114925ca7f74cdc5ce48bd845222f29fcc5e90d314fde7c993eea7eb04bc098819aa7e7051c37853f185aa0c9a76fcb11162a2b743808a83161e08a43228edea7df0f3c20f8412a7db08ec9ed53eb8c9e190c563507d85862d3a470c0e111c13b7e76f907d1dc541c61959070a7d310a420653e781be043a314c5310c514f9621c85e90d414f360cd93cd03414f8e5a882c517cd4f8618b823527bf0b7c19346298c524f7636b879ca64b0c7499250f58a621e6c3cc86170c5243d29edc315275f0b4c19346c184564ebc56346b58d6a1b042a753d9807e0662411c64708251f6e41187daa7774eec549830d15994f5e1648ac8a0e301548389140a38b0c6c0b0823505a64c9c3f788e524f2225437a863d23894f5631e85fd0d314f4e185937880ff084c03f53d1837a20d29e6c03923a54f2e1128ebea33704dc8cd53c580e204329dfc4c302214ede03680b091c30c3438488e122a9435616182c91699236646c878e9f3f16247cf444f84a61b3c2274205840a43529d9cf49264d4ec609b826a9c0b2f8c05080a30c9e38129d5c4c30dea1dd29d0c7e710f54e3e978851520014a661859298a2bf233443d4125a2be454a072c0e502494e168bc8120a6ef08e49a2537190461faa9b2c5830dd54d860668b15266e2c3a36ec6dd0ad94d6e19b833109094d56922937716a149169228be70e062f42922c7010e122f32144d24505114a8e32e92a2a67f4d0499f8098a6a73af4031805707894d2e214841f17394d06008800701314cce1898120a6571b9c296879ca4eb0c4c93a53278626048a5b9c42916e54a9e9538b6509ba2dd2984c60b17394a260429308819b4a2411a80cca64313b422051b3a3661fb298dc42927254c5610d821d03663d2a984c0c102354a2616c9288a6032d2c9148be2a5eb158c2ad8732a5e7139c22692f1868e3e6a5b9c42316e54b2e0e180b2a38316243195059a3821eac29b85bb0e6522fe181822b0c0a22fc82c878e8f6314dc3d8523b96a23d1644a83131e89087e10f923b043547ee04e91faa593015c75e52c7948229bc9148a6aa583163431952b982ca0872846c7892119411e10790469167190c21488b2a56f1134273852b25170d1c2425289a68a0332943cbe7061a2d328f3d3ab169d44863c392b69f9f14ac7e7407f80fe44828f1c4dd176146fe29991e2819b0b6406647538ea6289a7b8c6a51ee21ba28dec44d091a122427382068d030c3c34051b98bd601d28d6c7eb0fc2043a8cfc08b2629467609781350509269e35880c123b1268e4d189a70045234e370852f11a545164668792a27f0c3c9a042958246459c3f487ed0f9e204414a81fc9edb3ff45494b8986263d247a091448ea70c3c980474fa37a462a36ac31d233d17d61418591050d080e03380f083a30c44327841f079e1f1a0e6c469024503360669281039a1e0c18c8f69271e22048ea832703a217d4050822304061d3c0d38b890ea517d636a86db0b121e0c89f85f5037200749994b89861e1e3406e8ffb058e1fb46ea881101de0804492c537101b18f47f8478da5922d2a3a9c6db25922f7a3a7c5fd14d2191c2148ff91eda1fb2101c6d50db61624440892b15662b2422d84dd0a6e02842798e2c83a34f3c0e6d38f039a07449d780cd25021b5436d86b123aa16242fe853511021e0c9d881a704063da43a7824b227e439c2fa81b90236004400e856d02d24dc415b872b20891d3e18781a70d02048c9a787e90fda1fac06e82c710161f5c40887e110561f0c10081fd02a61d4c5f18bbd09ba043c060811b010a02cc339874e8ea70b1c06e81a7266e1c049d08753053a04442e082e300da46e40cf4681a77e10d68ce812284070c3c18a81230fda20449df934f06464d820e8c1cd019a4a0436a86db23aa22043c1938f261a080c0e88241064d074618a81a7044a0c3c8ea81230fd21fb4405881103fa054c19182250bfa10d49b0896d12d2074459844358bfa27bc4f58b9f03a347cc04585d125360742101c30f0b1229bc53581230fda1fac3f78811105623941018315227e0c9c0d28223237d080e52080dd0e020b1c3d2829f03f209049af41cd819a4a0436a86db0d6247542c488810f06249c4958acd15662b2426e81cd26fa2a4c9c2913f02d217d48f841cd862a2a4c06e8ffd0e020b1c3f587e110561f0c088829f0ea601b40a985c106460682066c0cd0f1a0c641938223040610d40d381cd2592)) (q (ReplayFast.packedGroup 6 0x9c42ae86a50d9e3fd47fb84c3026e0fec0aa811b0a3a1a0c5418af70d0f193c9f7468384de12ac0638bba89570c043ca4155826e1ac406087fd04de006400980b915062c4c56e8af715fe026c7d580dd0a5211cc6ed8dd11baa376419d815511c509c6066824127b64f8416f85e727be0bcc35885fd0c4e04e49fa86f10a5e12ac09b83fb0236030423f87750dea1e94137894f15062c4c56e8af7230a0374294871b0b7216ec3ca80ef160e0684171806d0546043426981f9014241fa137c68304e209bc180907c8d070b8c1228b4f23262cc2255c1e70346066c99d809300b6500c3ba4475a7764a7434c86a103b211d20e7c24127b64f849dd80cd039e29bc58a8be9159a2d4418181a70ef60b967fd824508d1073e12082df27b64f849dd85e7019a0f8c3f788e5039e1dbc37a87a50c7a1a64172933b02a2001c01c816f03410b962a8858d1fed073e12093db27c20b7c2f393bb07c61fbc47280cd02720b940e786390ac6156c3788ff70a5e12aa0e7c24127b64f8416f85e7027214cc0e786f10aba3fdc255c3fb23ee046a0e7c5330bce0b7c9f0824127b6073c34f863d0f4a1bd43ba847f02360fec99c41cf8a6609049ef82f505be179c9f093db07f2073c08d877523ee4cea1f1d3bb02450b962f382410d421a649ed93e105be4eec9ef82f5019a04e41f184ab0a5e0b92255c24127b64f8416f85e702721a8434c80cd08ea15747fb91f723a600fc08d44758c7a033437893270fde23943d286f50eea13b421d43e38c7a033499387ef11ca1e9437a8775039e0b9637881d98aba12aa0e7c53309d211fc23a85391eb6046a09cc5510b223fda044c1d923aa17f494086b10a6a1e0c06680890476495c30c93db039e04e412dc23b0b120c5c0d68f6928460bf435392510ada046c0b283fb1eea08642d58dba827303349dd934f1dbe091486a813917c62f9c5668ba30452037409184310fda1fac3eb88b50fc220ac92e829d010a046c060810f0e821a1a09cd0d5269e09149dd80cd02724df49fd88bd02460b943f487ed10421f5c136928924b9073e044823b27b6475430c92570bfa4a042c486b10a6a03349f082df0db248849dd81cf04b62c54566935f16a1096e9dd82df019a096c4a7894b15062b7457b856d04524bf421885d502a63d449c9425b85be4eec34183e30452191445e812325fa096c17287e90fde054c41088e50f4a0a444b68969167615b406385d5253609c21f1c92712562aac5598f6d0d8215b421885250fd21c6c42d886d11660f8c54e425b85be4c4a0e7cb0f16963ff44f18bb7048a0b0c06e87e90fd617540638821105609bc8cd829881134a048ea825b11b2022418b8235064e0b040e78a6f17c61ac429a877e8f77004c75e477f819a2c545a8824505fe1dfc08d80c10f0309b49b4881e8eff2d44185822b010a496a14ac0c104d9073e06681390bfa4f1c11592c682732c3c5a58bdf1ffa0914189870101ba45ea044c8d904b647542fe92810d624d3c9dd80cd052a29bc58a89f713f62f8c56693e304560bfc0d382451ff649643f487ed1012207c3e78811232e073c136877f0f0207f404480870272030c3dd4295a69e0a5499b937c91b3096c8ea82d327b6088c11a88d914de2f8c4378acc91b3088c2fe93c7019a2b1c5878bdf0592381212dd28127c21b6412d93bb0d62033446c8a6f162a2d445de82ff048a0b0c0639259226923669dd86b1052a236434189e71526289c5598f6d05fe031c16187e91c07208413649e7917a048c17281a70fd229645208821018e0b0c136485180122142341c2ed048a22f45494295819a2c3c5a582450d05096e16f93e123aa4a042c480cd062a4fc4111829514de27f45f18acd061e467c5d1861704b50a5618a928105be4f848ea8589052a18d42f993eb014210fc9a58e1e91b3033451a8e03150522ce2758f808d832acc55e8aab062649a429280c7269a1fa2341c77d019a29a45638b0f05fe069c1878469264d0a563c18f690d9a1624066861704b6157c49589e725a622f212dc7831ed21b6438990f50baa05a43ba82bb284202f40fa84af272907d607684f1000e01cc8e9819e83b3076411d93db03ea44fc56593e123cd07d611d93db019a07d418b93e1064e096c34082c1052a2f9c5a886bf048a03749e993fe852b0c040d69343276605cc46681e72356025c9e441f5a7b64d849a781f5052a0b7c9bf822901ba37f44648e78852b0b0c75f82291e8e2b320fad36127b64d3c122830127761dec5f18ac7264e459c3f487ef0e021f3c4728bdf112a0b7c0fa82c31d7d07660ec8be9227e2b2c8e293e127522d3a0ecc0cd03b208d49f093db052a1a0658a8b1124522b7214ad2c704b608ac06686051dba3e7c77086bf17ce4a1c963825b04561814459425ba6022f7a0ecc77b0d061b0418182950c0a096c9dd934f03b222cc56641d9a6c20914341877b0d820c0c14a8605034e076416f8681107a1afc46c41d9a6c20b0c34186c11d7e0c8c0ec425b84b64d8606693611505096e169831527b61a0c3bd86c106060a54302825b159a4f1e18988b284b71a0c360830f03b2096c3f48ff883b30c3c34181a70c0a0c0c3bd8cc71dee382c0ec82fd0486073214acbe3158e0c4c0919167034e1bd414a934f062a0b4c984535f84520374161935ea5ff091406e82c30fd2) (ReplayFast.packedGroup 6 0x1f4405a45018622048a27fc6bd15fd11d67a4926888a70c3421ac0dd0857468409043e38e3e03b2176c31527e10b8e04b92fb03ce030409b826885470a5c090429fa5a24c74536425d8fd2030470141d58e221c6c8c241cf83e60a620d5c4e90de102262dc86a880b7016c04441398072403a085c0c723b1016e066824127b6016c085930d23aa17f4312813926ee0b040d58b1516222b7457b8a3502ae3ff438080dd01161fa43f687eb0fde202c3eb882b11ca0a7414f87a505da0b8c0a9863d03aa04dca0980b1083210aca08869e835709049ed805b02164c3494091d50b1217f4312813926ee0b043c183170c2214d40ab81cf1ed21ac412e827114de27f45d182ff011606ac1228ffd0fd21fac410885b0f9e20ac136850309fe09bc06080c707d20f9c9228bbd067210ac8fc8b7884e33ff4380825f8fd620ac137425d81ba09147b48a6b17ce27bc17f877d1ffa1fa43f587cf1056069414c82fd02a61a9c94741cf82ae0b043c18f69261a17f431281390c221ac45208b51169a25b459882ff0efa048c3f487ed0fd6202c410885b10da1f5c3e287e1039e09743e7826d034a031c10d8b3b02ca1b8a12ec08b05fe0bb40ea813704ba09c42f4825e84e32c9413884e50225097e4b686b10d3e106412f8b3b0dc605949db819c84bf1374292939c8357069417e86a7263e15b209cc0cd277604e45418b1516222b7457b8a3502460b1c38080dd0116069c11287e90fd6202c4158f6b03a504e60d5825f027109ae0b787e882734eec5378acd02722e8a12fc24527761df41f187e90fd620ac137870114d605bc56441aba77629045498b310273069c11282ff01161402085c24100b64f6c066810b0d0209049ed805b062e4ddc1608157027206b40aa81ab048a03749e9881f119a097c5f48be708ea0c0435f85fd2761097e06e82451ffa1fb43f587c5105609bc14c870102a62e7c7ba81cf8c7a4fba0d5cb51169a0a8c9d988cc82af0c2c1898b50827309049ed805b062e4ddc16081390bfa06ac0ab8a6f17d22f9c17f86bf276a3ff20abc0dd048a4f047fe87e90fd6208442d87e1105609bc14c86f5248a1c040a98a6b17ca27ac4f782ff0f9e069410d82190cb223040ab92e1279214cc309878708a60bf435381cf0d8e2ee4273928a839f464473a41ab8bfa073c92c88cc82730b049e08139048a03740d58a6f17d22f9c35f825f0bd22de403884e502224f4c3ef425f85fe1a8420c81230fd21fb441087cf0fae09ac8c892ca8357037412293c11ffa1fa43f5885b0fc220ac13782990dea4914380815314d62f9417f87cf034a086c10c88c125c24f249f2815796ea42fc03893bf097904e652081390d3217a40cb818d04e2356c6a781c71b0504e631e923a82174f04120805b27b619b406693bb02160b049bf8681027217f409187e90fda1fac7a687d71056073c137824501ba0a640b787530c4e11d4380815717ca17a40c6830104be1f3c042940e82af055c09582451e9a1c043828be513da2e7c18085290f9e12ac0d581f30d8a1ecc44f85c51bea2324738416f834e0bfc3e74139819a09049ed805b02161a0416093bb02721d4c0b785e9031a07a40f781a5010a025c09187e90fda1fac7a687d71056097c151824504de1c045f4877b06021f3a151cb4f166214a443d416f819a1a0434c863d02461fa4410933517d22f9c5a8877b06021afc12287cf25ee09aa09cd37f2776089409c863d0d321a740c6841924b21f4405980a11bbd04e61128434821709049ed93bb00b6033419382f30d02435409c875302aa05bc2fe81230fd21fac7a687e11056073c12280dd04de0a640a9810b0bd21a4c151847597d22f9c5d183010d7e464a151c70125f23bba085c1a1033601b41fd810b0182031c08d852f17721c045de41cf969a2d3c18086bf0f1d05be120832705e64f6c02d81390ea60554066868121aa4eec0f581e9010a045409b816f0bd2063c09187e90fda1fac41087d71056073c122826f04be1c045f4830124bd097e5ba92f900e202c20e7c2711ac105be9dd86990d42106409187ed0fae02c403681a11f8616dc7d58dc500ca03dc6ea41558c4e4a7209cc0cd26fe1a0486a93ca80b709049ed80cd27c20b7c2f38139261a14d494091d50c4a05bc08d91f70346066c99d803720de016c0aa416f8bce0fec9a081a303364cec01a906f02ab1dd403a83bb0d3d04e612082df27b64f849dd80cd02722c545f48acd16a21dec18092ff1ff504e60e7824105be179c9ef82f327b64f849dd80cd02721dbc3bb86f5267604dc0aa85fd0c4e0fec0b7811b0a3a14bc1f187e90fd61fbc4108f4d105623943d2825f0c9e2a0a12fc68304be09be12282c32659097e5a786c7167505be0e7824127b64f842f382df27be0bcc09c876f0eee4cec0aa86270bfa051409b84c30dea4eec06680c107c61fa43f587ef0fc220ac47287a50c7a1a7c0b7801301a613b412f8add15d603749e2425f9e9a208412f826e82df05bc0d083bb2155097e26184e909da097c03681a102a609c412280dd054509c60388b2484bf09c423a825f022511d6122882127f909c65a080df0219055694e86990d4210ec27590788273073c12082df0bce4f7c17993db27c24eec33680cd0d6204e423a85fd0c4e0f8c3f487ed0fd61fbc410886d1e9a1f143f0882b11ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1e143db86c105fa084c0d68ff1148228d429b824501ca297a03fc29b01e6088c02d8319064e0b64a0582af0f0a18ec2b186a50b2e1bac2c483490a5e113429b939b0a3601fc7f8445b969e2c4c12fc30b04be048a1ecc7051696178c587434985b21e1418c8f690446502c31d904d0ac61a949b285970dd61624297844d0a6e154c9cd851b0e7a0bf40d983d90692139c2208b731d3a40fc5a58b0f048a116a39ec52f05b2088c1218bb724a2006408d91f907b20fbc5b98e9d207e116e5f0870516962c3c534830b0ef60c043f481bd0f9d0a6e02d80f30446502c1578319064e0b6437a86d50582028422d829b04522a0c56582b98d7e38d214dcac716962c3c15c81f306123fec122917905350ae65638be116962c3c184877b06020b92157c05b063a03cc11193ae853f1e14050831f23f60abc3d540f3853e016c3c28319064e4f6c7b482d905721eac3d6853701de03cc94091d50b120e9c6e980a1055f084c15782fc874f037496a42afa802509a079c29f27b6016c18c832705721eb429b80ef0f560b6416080f30f0a37f40508fc304260bf412182af074e1e345ef8b1117ca2d34214830101ba4da4736881f05c610fa1d3c6a726ca165c6dd42af80b61e1418c82b90f5a03cc14f93db064e14dc6fe80a10f56084c17e8fc301de144416c82af0e961eec77188091cf23b84751836f0e761cf444c8ed91d8a0e9c76a47bb97be29ac5f28b4d2636181406e806d1ce63dec2c092388e9718ec7cf912b0f76506a15cc29f00b60c6419382d927b61d2c15c478fa3ae079a3a5c05b06321e1495f81ad05fa1b0400c80130176027497d934b087e37c225fc53526210ae614f805b06320c9c16c87851ed24f6c07984bf0a6a4a048ea86a50b120ecc3d385370f1e43142d682b9043a086c0d9809d000e015c8e9819c857303bc05082b901ba374a25fc6f5053e016c18c832705b24f6c07986d5097e18ec27f8ee08693155c2268f9b022a3e848ee807306be0d2225fc0f3053e4f6c02d8319064e0b6437a86d5257e0abc3a584bf01de1e367708e7901ba2b7435f8b4e897f115c299805b0f0a0c647b485370e4211347f892dd0a3612fc1a5848500fe139c419407f80fe020417e80130d811d2e079829f27b6016c18c832705b214cc3c286a50ac64d942cb8537089a3fc428d83d71bfa3f0c93e809c8dab2c445a694190bc70c2c12f445b8ac6413c29b87250aa619947f8429f819a0a7c94091d50b1214d4079805b0f0a0c6411d82351ed20c9422d87ab0f5a17cc29b86650c6a424c050868d0abe34d45f184c309ee3f8408d808507f6439c04a808f033e0bf40368073015e008c3ea82510fc20ae406e82c70221116e02d853523aa4a042c4878506323da435283b301421e9c69a8e0b1c66116c32393d71505116e1648b0e87671e147ae845a853f033411a829f01e608ec192805b06321eb405085110a0e1eac31e8d3513ce38dc36a8e0b0f1a1d143a1873f1c5a38bc71a83b907663e7c1ff429f846a0a7a2cbc5910dd5158e35286eb0aa2418227fc4ff282a2c4a27fc6bf09fd0a7e192805b0476028407980cd1a4e165c31e87a70b662e742b1887f0bc63dec827874b094a0ee433289e70bee14cc14f487f97c6139c31d93c28ac703cc31e8b9d0b66158c2f18f7b209e1d2c279887f077214bc33289e71e7a0a7e14f934b1c39158e31e8b9d0b6619942b185530dd64f0a2cbc05b019a03cc7f8850f0a0e144429b8d350b2e175c2f1904f0e9613cc43f83b9091a0454200934b1c49165e69a8e3317c613cc22b836f1c5e382c3a485971c6a3e7c8268fe11c6238446e7866f20d934d65ef8ac90c8e2e72693c0a10da91d2e7168e0b0e9638d25f1ce2d1c5e1d347054bb785a60b6412b477fa83e1dfc2b64b9d94d64b6c564487380ae21ca079c05b01e6502a4fec58d02a127de2ea8774906711045b98df08dab110436a478d853e4d2c21f86371e591b565b98e2481e7016c18c823b046a473c07980a101de377406e82b994822a4c0d3878d152507d65878b4b1796091416180e481e7016c18c82df019a08d411d87850e321b5437680f30a2218f405089e70e1607d415d82b902fa05a434682530eea1dbc33291d50aa61bc4276847b08822dcc1ff829f1c391c2e00c8251227507d611a805b06320b7c0508719019a473c11d80ed000e01240b3805900ce1c2c41985eb1f0213b40fa876e906711045b98de88e17016c3cf823b05be03341458719046a02844fe8739173a169c818880110063e34419887905961c2c2a386a3176e2f8c8e989f71f0211045b98e9d04c2371a5f1cdcb020634d25dbc23500b6028438c80cd047604540698bb71f0211045b98d31021238625dbc45708fa11fc2768e0f1b1e34d49de802d01160d125cecd370212040c7158dcd0852034c9908e2293fb1ce47048de71a5e37fc2d390891006201443c88550e160ac43518e011c0e27de8e98765033d279e53492db158d0abe1578637173a4d2c21f8be114d2182c76449e3828a4cba46cc52f090d0abe31b829f087e4d2c76440bd855e02f245ecd271b6e04146c9480988822dcc76547958012001c04e478f8a0e14dc7e087988eff40b400e809a8ea718ac36b87968e0b3ff45a540bd817a1b0635582568d530914072c30b01c91a0e2c486f08d0314bc049927a8a07) (ReplayFast.packedGroup 6 0x1d642d6875f0f0e1e246828d1d19f215b41c98379025e04c48ce8c0d19d6321464e8f73216a098c38f8c7f051e24f21f5c3eb00760dbc1d7875f201e01d402b84819c5a04046ee43eb8ebe17841d7836f1a7e01141a9835108ee12041f58eeb1afe3034080851b1dc63532775c10901fa3414747851b1dc712cc82f85389d8b0a2c8444e559caa3b1478d837d1e493b161c083931e2939566bf8d7906f235c269fce551afe041c69f4e558212040c72a437186e23c5477f83851e353a9e77f838d1e353a5e74b8d691afe0e146bc4e979d2e0e4c1c68f069d2f3c2c1c48f249ce739cc6bf83771e1539ce1b983811ad136c602a81f920ea408411643719b623c2c1b88f249b630d5c1bc8f3e909f39cc74f47bfa1f63b121dbc1cb031e3a7a1d7c3af06de1efc3b0875f1de60edc022803b1c8e35841c08eeb216a03dc74043b786de0edc6b083811dd642d442743b786de36c21d7c7610f7e0ebc6b083b7007636c603a80571c150ebe3af87611de6213c3df8761075e3bac1ce90b4875f1d841d78e971d4d0ebe3df876102fa3afc0538db1075e02b47774e978ec21d7c7798e9710ae3bdc2488e0b00be04148228e469d2f382c02f8807020a42247238e6585163e923dfc7610ebe3bcc7328d610f7e3afc0538db11c1601e407f8f631d01213e07f8e808f7f1d84773875f1de61d6477d8e651ac2422c42787bf108a404477185eb031205f474b8e051d4e391c07f8e81216a02e47058eeb2272124477b4ef99ac204147234e658ec239940ca8ebe9def16a48154e658ec23dac7778ee30eb23bec773875f1de616b479e8ef7031e3a5c0199073108a213c33387bf0bd6179c0c18ea71eda3be420590751dd6014485a8e649edb17cc8178eeb217e382a79ec7611eda1d643b0875f1de63cf47738ee30be2071c7b6c18f1d2d3dae77187590ec21d7c7798f3d1dce063c2f38e970be206ec0e381c51dee36c41fc92810c6d3b8e3b08ee70ebe3bcc2d6836f1dc53cfe78383731e293a4e77381011d0539967498e811e7e39927adc6cb0a96441a7a8c67d1da93cfe019911c9d333a646bf4f3da6623bea771c373071a35847da8eea9dbf3aac1b98ea89dbb14ac2424ed99db204241c68ee69db335a46b08373020235c485a8d4c9da70bcc1934e9986ee03f478d90b51d1d39ce74d83731d3139c606e830b0e9539b612288e09c7f10943218f3f1c6f1a1445a888c9c6b138c2a14e31863e1eaa717c31322e138ae3be81a7207246d270fc4cf0a7d21a68c186c710d1384611f93829c1f0b4476942a1809e0a82704c6e12525381e18891649c0b00bc8fa47ff80aa1ffa701c31324cd37fe02f908e9beb0c348d44de78baa3f5a6efc5232461349e693853e86d712bc1b54d65a6d2221a1c3cd65070e35ea6ecc4e309a2298a6e6c3030f2136ee2dc87369b27163c1aa4d8f88f60a1a6c6c0650b7d360e03290449a4302b40558d2086d7019c1b54d5d8eaa15026abc5bd0ad9353e2708a4c9a6f0c4c3d14d3589c613845c14d339be634cc0538d8c8f1f0ff43c74d299c3202b46994d27a2ea221a15cc08b0571307e00c800b01312ed60978bb497c301c40884bdf871e3c025dac13303d12a9e290851f154d2e76291851f13952e3e43c870c96e7029c6d54b67983e029c6004b0f80c20682563c5830b0e0a1252fc0ab1a5127666928d55015635724d0c5210a3e26824dbc9d9099e135c4db49d9938213144ec4a49a3e21e724f3d2cd050e0a1409792e690ff14cc1ff47bb825e1eea419c7c9023d1a6e2fe869a901f112444348098aa248320ebc1d7023d1f5627184d109c22db23ddc13103311e9e7868f21070635ca3c7c58b25651e361f08a488eab3e8c090474b83ae048239ec7850496437a382c4e309b213845b346dd8a4614845d546d58aba154437446cf861e477a354c5230a42147c5c745f585c635640818e3e8bc70a1c35285638bea4ba222dce6f1ab203dc71f43d989a2138c26c8bb4876749cc6ab434989c61d52171ceb71aaa041471e401180224ac215cc60b06064522157c5690abe1cca151c30f26f10a7e36786dc853715a42ab86ee852b4a048c391d484b7162431a41ff8a5a1b8c3cc41f589aa03ce06f91ad24d103963228245061a1df4113816f034e237c3f4880f0f4a0a8c0ff40bd8d620a5203fc24502dd016e15780f30446016c3c28319064e502c16082d900fe14d494091d50b1203943d687ab053e14dc2f980ef074e07d41158229017a096c5208a5f26ce29aa05eca93157a02f43818ac881cb01fc94091d50b1214d4079822300b60c6419382d905821e147b482af0dea1a941ec83b3045608a43d38537218a02f4072821c817b2a0c54986a9157901fe079822300b60c6419382d90582502c157878500fe1eb43d585370c7a03bc1d380bd03ea08ac14d82b91d2a0b8c35f8e931bba1edc109912c85c72b743818b0685732d3c22d8703179d0a6e5888b4d14d609140d68b1117ca2d34a0c8a6b06024da43f6881f0f8a0b8c9f78b9e83eb2f7c0fa8b4b0e062f2a05ec2af00b60c6403f87ad0a6e0e9c8d1407f81e6088c02d8319064e0b64160940b055e1e1437a86d505360f64115845b00fe039415c927f035a3e7417e87a70d5602f439942b9857228d205ec32705b20bf410c8bb7017a05cc22a878f26f62902072c6f50632)) (q (ReplayFast.packedGroup 6 0x213a46eccb700aa32223fcc7f9113b0be417a81750316213e15b88c08ff31fe40ba818b185e31141488c348ff30bd40ba818b0002061c01880030cce1e2417d87850ff208644278c2f03f220c4620484f82b630ba3fcc33305f20bd40ba818b056e061c0188003076a22847c686670f120bec3c3812f0ff2056c464821b0b6a42fc912856d074a322c2c68c8f21c23252418c5b50cd51fe60f882f905ea05d40c582b7119117863a187411975000e33382f505f2321c64f859d214e31a42f088a11f1a1fe415b8cb1052240c4844815b194630c4001882f87524282001cc9f19621d0c3c28ca7000632841cf92251656193c6564003800200e41a1800320e6313c22b8caf050241023fcc667193e17844508f8d214e31a480887890a32144c286812f0ff2329c4178ca3066616e485a808908be0e942c6859119423294655833f195d20be64f90a718d23bdc2488f8918611fe615e84b1194637fc61845e1a14e31a42ce8785025e1fe48688cb1195e20bc65382bd0eb612c46518ec50e6100c60c5818702ea063c3c1812f108a227c2f08ca9190e327c2ce90d1195e16443fc8cb1105e329c80c875b19423e442ba8457218611fc0188c4e905f16748688caf0f1244cc3a68ca10b9641ec44e8cab0b66483c656867319491fe62ce90d1195e1d0c2e585c920f615d46558ca108be40649078ca7194a428c3acc673194616d465645e1831e05d40c5889f076a34322bcc5b30cd5117e3c48787025e0cc42c9856c867f15e422f83dd067d168e0f8866a876b00e43c485190f0e144c286812f076a0ccc2f08593011215b42ca85b50b46237486887590e9a1d0c68190191a351d662e58fe70cfe343c90a8cf28b4733142d192471976406466145e18f121e142f08c89196a167485d905b198219b492545e186661e2428c87870a26143409785e1011215b42ca85b50eb2335466c87431fcd1d662ba90bb0b921d0c68b46d19a1e42ec66945e18b1a1644259859d192a326433d8fe4896723748688d10876b1e243c284b3076a1efc36881f1198e1d6464585e120b616cc867475999d6450440288551dee124466d80550f0a15d482d843d11a219b439c8fc51a3d1b463df87850eb232d4368905a8f7f166c2ce8c8c8eb31e243c287590b66198c336905b19b51d6668f87850e86172c368c66d014517866468c8b19361d0c21e43b580721e243c3812f0662164c2b685950b660ed46448c9b11ba1d0c64a85cb241e19fc64743b5876a168c46e874d0b9619fc2f090a319c6483c66e45e19e72483c67b45a3998a484c3a085710b9619fc2be43b58b4601541da8cbb198a40649238cc2876b237486883b50af6340c33f88e2876b0ed480c83511a22346c1fa88e30cfe33d22d1ccb719be434480c8ce6896712cc65b8c8d19ca168c7f390bb21a21d346658ce72032337a259cd190b363f9c33a90bb0b8e15c42b98cdb0e7212cc02a840b20ea201442a8ef7092215f43a6857b076a13da2beccbf241e32e22bdccfd241e33b2259cc8919321d3480c8c90890333846688377180511de2ba857319ad0fc602a83f088cb0b6c9bb443d8aea0dd482b44218b3a17221f8c59d08c90fae1888ff90c9e1fbc36843d5886e0eba1dbc3030c0a377a1d7c52324cd0d4e06e8ffd058646b2165c3af0ebe0dbc1658353076e060c7588edf216a040473443b785960dbc1d787610ebe3b6474c8f0a86e339cc7538d7086a71d7c3ac8761075e0b2c1a983b706e20dbc76c8101020e3a0c4658e4a86e31d7c3ac83af0bce0b2c3b08353076e0dbc1c6837307aa42d41b88d711e3e063c2bd845f109e00cc88e87fb109a0d141ed843c87ab1d7c3ac83af05961d841a983b706e60f540808e8487ab1d7c3ac83af05961d841a983b702023a2c8888ddc876f0dbc7858f331e4a3a640c78e9f006644743f98667076e42d478d914103e2028471643b7a23a1fcc3338e8f111e3c6c888848086a70dbc20c8e9706e2063c0ca8183216a0d4c1db8f0b1e663a7c76a8e8f0066014488e87f30cce41d479890bf1c590ede1c28e9286a73aa41c28eb085971d7c1f582cb076e0d4c75843b7876e0de41ea8e5503063aaa1ead0fb07263f346a943b79d5e0d4e0c18fcd1ca90b2e1f5836f075e1d7c4188e5500760b2c7928101201e3a2a165c75f07d620c472a90ad0bc20dbc01d83530a5606540c78d7f075e1d642108f331e363a7c76a82630afa0edc3f986672112223c1458e8f059612247a78451268d0b2e165924e876f04f401581c71b82081c79742cb8ebe1d64799818f1d3e15f41d78263032a115c2f385e10b5a1ce438883b709663a3c147882f05950ede23b90ad066241441f883f307aa3cbc6e081ef0ada3d441db88fe88431d7c1f588311caa42b42f0836f00760d4c2958457032a063c6bf85e7075e1d6439c83791e3e1efc74d82630afa35343f987f90cce22ec365854b220e3a1453484b308423d3a534c3791e3e29a40838e4e94d30dbc74d82630afa353472a803b06a6115c5344d4d827a00ac0e38db5040e3c72534c7f30ff2199c45d86cb0a96441c86d8e8488430dbc72a803b06a611dc74d905107e20fcc78e81ef0cfa071c2108a6890630ebc3af83eb06de42d46a690fb02024d22417c831105e22e43338f5a9a9b3a2c747839321f635326bfc3eb06620dbc1d785e10ec2) (ReplayFast.packedGroup 6 0x31a21daca9715221bfc54d43a985221e1424d8b4516922d0c07c87450c86317c8438cfe86e70bec17a821b05f20ad464f8c8918d632dc66082970936213a1aecceb030f336c1bb8c0c82b304bc17c82f5056a00040d0858700061e243c385130a2e117c2b683330982061c1ae87650bd605641d483b519d60dcc1bb8c6d196a335c24d88aa86e72fe45fa82910936259a1aec5130a2e0ccc26082f905ea0ad41b9815907520d741dacc0b19d20ddc66c435d8f0a0d74148829718d50ea65fb8c8d06ee322a1b9c33305f20bd415a836f06a232742898517066613043c28d1f05220d764c189670dfe25da1a8cc8918d632dc44c8cc4830f0ccc17c82f5056a04e40ac85eb030e2fe463580ff1975061e2898517066613040c38c67191a324464d84950526259a0c3c3330272144c28b84c1030e31f463990a318dd061e3c2828f1306259c4bb86ff181603fc68141598a26145c19984c105f20bd415a878512c226244ce8709198a326c1478c7c827304e46008cdf06ee333a09cc13917f60e04665413986e60e345fe40038f121e1c28987850b5a1cdc397856d0ebe47fa000c175030e062c000836f02b2000c09c914f06a20be417a82b505f61e1c28987850a2e1efc25c83b50e621cdc39c85b304360d741d48ca3191a31bc6728cdf051e07e454884cd15250ea61bf837b1922329c67f857b11fe19d42b888a886bb32ec1bf8cb686a30dbc01c82f9057a22742c9845f0952406423e828702a20d4465b87f918dd0d4615e889d08fa40641b782fb06f60d741a888dd0afa32e42fe83a891bb1d2463080f918f50d462d98351193e313c07c8c6886a31efc46e8667113e0d4246ec8dd11fe319c07c8c4c91bb322466088dd20e923fe02a888f18d241d463c489d99d60dd466d45a388fe1ba21a8c33f0b8904e6001815900020dbc0c5818702ea063c289851702721efc26085a306a22274675836f06ea31b46458cb5214e0a3c24d8743100603e4278887918a61c3423f86a319ad2276674837519b10d4601c82f90b2612a41a8901908fa0a1c97d81508ff303e462a45a38a26145c26087bf05f20bd415a836f076a168c66f84a9196e32346378ce90ff20a3c24c80f9168a31542418772909f07e454848438b2642c2418ccc7105f1d0c68f47f98e821d3466245a386fe0dec6488ca71976340c2bd80550e8640c42b8867b11510ed61da837506fe333a1daccdf0716332a1d4c8b703d50d762b8857308ee33d49078d10867f19d468c4159831e343209cc00100ba0dbc88040318f121e14418400380020dbc09c4001831e0004001815919c1000e000818f0062199c0c58cbd02ea324c0c38ca9000631d4808878500aa45048448ef720ea07c414587f9092241e468441598002063c61f818f02ea061c0c58001195200c43338cbd1926000c63a836d1139000e3c4878500a2441c14790750b2a05642d18d08800300c480886670316061c0ba878905ea1e1417c8003076a22847c68001056a0d742ce83a9105e1e1c28987850a2e31ac6168c7300ae210c63e833f18de12e402a873720ea16cc63c433f8f121464289850d025e0ccc2dc808908be16342c88c6d18ee31ec19f8c71074a0da2421cc730a26145c37a8291214612ec0ad8c6f03f2436463c43a98b3a210c6358c2d109e31f4148908902b631bc0fc83a9217e31e2427c785057a31bc02a91411dee41d40f8849120f231e2421c59d0f121e14417c051220e418c0ae9075198233140f8857886bb05d417c82f50316000415a8031202200e43c3878518ce0d743df8c8d217a014c4488c9106b6326c24887370b66325c617840b00ae323c1dd807486bb00040ba8c670316322401c835d00ba0ea403a435d82023242000c175030e062c0188003076a22847c680010b2a167442187be800305d40c3818b0062000c33387870f0a00041ae815d218207c414587f9105e16e425a8736905f4044333907521820a2c0ae81f10a321e1c289850d0f0a145c41787370b6623247e5482f89220d6c4648c388ff30a2c0c587f9119230d23fcc0310cce40c44648c4486bb00040ba803120220d74646835b09223e24617435d82ea062c64481870062000c1da88a11f1a00e417a82f90ff20adc64d874310860d74626882f19160e7c7db84af020e3242417c343105e32421aec059249e0d7403a484385f20bd40ba818b0ff20adc19980390f121e1c2868517025e117c2b68c8b0b22052464c8467189a493c05c84af21c51fe619987890a32144c286812f0b720af485a808908be32441d2858d0b22322c6478c95067e3262000c175030e062c0188003076a22847c686670f1214643c385130a1a1e1409780010ff2210c19985b9057a12d4044845f0e6e1644145884f1922322c8398c98909f056c0f888c5187a30dc8398c4290871fe40008175030e062c0188003076a22847c686670f121e14427805511fe210c53481f90af23392534c15b05162322421c2fb0f0e0bd43c281f10436056c2d9828b08be1cdc66584b10aea430c66f8457108641cc62a8fb919cd213e0ba818b0ff200040c3803100060ed44508f8d05f60bd4427821b0b66117c64592370b66117c6458c2f00b21e243c38785025e3af404e8661182a007493783e10b1a3252427c0a1185d1fe60ba818b0ff2213c61788ff80aa30e2427c2f905ea))) (q (q (ReplayFast.packedGroup 6 0x13360818c6085130e0c22f85950b26011c05c847d06aa12a41d6828919ea15cc3a48c3b00be1ffa144c3830512227c8688d150ce602a49158c2307fa3442144c66721120a2c20580f100be310209cc15b03be0d5c22f80010b82068466385bf1a3e0e0c027878511a2238c2b885730cda0a3c0518d11045e47dc09c41df800230320adc45f0b2a164c19880010b82068466387890a32144c17a850d0f0a0be409781df17ee2ff409580890b6a0adc6058c070e860a4426682891802151c2bd828f16ae30141ae889f0cce193c0ad457b800208f48fb810717e5151e60585c10f0a30243b985730d462d4c4ba8b5b0b8a08dc4508a970c96225a144c00105f2210c1cd8bf3095211ec604828904ca414c11e8ade83bf33ac66380010b8206840ef859306621e2428c85130a1a04bc0448c9d1a3e013403888e286a3042464841e18212337a0efc45f067219b414781df191a338c02685710cde33942d98ce911a20dbc1cb84a902b211f40818c5483bf117c2c983310f121464289850d025e02242da81df1a2e19bc79c41df88be16d419c81df1a1e325c2b8804d11a20e5c0ac88430206317a0efc66f021233f4421813982063172028c7830e721cec2f08cc308f61b52001c0010f0e0bd43c282f9056a000c0c4805117f2322465e8c6b0b3a077c662835103c232d409c83a9196e16e407f8737095a32ea09cc5750f0e1e1482d85c90cda1ce414788db027232fa1d4c59d009a0ea20f0c00117f2062465e83510b3a01343c485190a26143409783310b26022465b81e1075342dc44f41e188be16cc6608513025e0cc428687890a32164c0448cb7008e00045fc8189197a0d442ce87870f06151c66183a9028607842cb8cbf0e7241ea2a3c59d0ae622c420585c7197632e43379211197d0ea6829878305f247dc07f8cbb0eb611ec2f14351871e0e0c65a8cb70b72117a0efc00100a22fe46448c6b0006062465e82f920c6199c44f81df06a20dbc1cb838f070632ec65a8cb71086414c6c784a886a3491c66191f701ee31420efc0030312014465e8c8918d6418c333889f10023e342ce800117f208f40f081df197e305c0128cb506a20dbc1cb8383095232ec65b847b06e6330c660873b06b90d462b88c8918d6418c333889f0dea16741a885c706e604e63378cc0804b00942b8920480a3000c0c4813900a21204001813900a2151c2bd83a9051e1d0c2cc80512136199c44f835d0b0d0ea63a180510cda15f42e5836f071e336c25480fd075115f644f8667213615ea2a3c1390006014464e857d0a8e0134471839501fa31e43488c708afb151c147857d0ae2161e07e8c768afb1d0c2cc85c5113e199c2be909b0b0e325a2bec57b009a23422a3c7430b3219b41478547192a319c64b85710b0e172444f9011112215f22c3c3830afb0dcc64645478cda0a3c3a18599009a40c4333889f01fa31e463b907b07060dcc637428f8f121e0c14743738f121e14925415999be333c67f85b508bd01460c4800118062fdc5fa874302b201442668c070b6a2ff444c837306fe3002028d0630cce227c401887900a20a443a1859d0002238c2e2836f0a8e15d42b9870d17f6302424c84a908f63002266c7890f0619b43378c05051f07849604159a0c6199c44f859d00021e243c38785025e117c5fd8575087a17145fe866d066615b42c68c050cde198460341398006062417c82f5056a00043c38785027205646018bf717ea302c2ce90a70b72199c22f87370e5e227c5fd84ad0e72401c60041598af605642dc84cc82b3013419987890f0e1e14097845f0ada15bc2c88159090215f439b84ad051d15f663e8d1b0e924902147c59d009a1e1c28987850a2e12ec3978739248217246368c7b18e60a3c450448181fa31d2147cf8d211505663c3878502b2342c6688737071a12b467d41598f0e1e141cb838f19b2333c25687368273000c0c482f905ea0ad4000815908be0a3c24081390afa0e0c1c78cca8afb00041b98bfc851f35043c387850afa161c6018bf718162fec147872f0aea1ce40af458781fa15f63c3878518ea31f46378c6d0f7e1cdc39784910e720d6c83b843c82b300040ac8bf70af703f46334159800205642d98c0b099b03f463e415980023504001818905f20bd415a85bf02b20a3c63f43a98212040c639847d189105662ca81890002144c28b90c1100a21540ac849109720ea463780fd17f90ea6000835b06de0dcc1c18c75090203e4254847d18b50dce1b7800118062fd41ba80f917f62fcc23e84a882b316548608667113e15440c480010f121e0c3c287310e7233ac63f8159045e08dc31980fd1806301c602835d8ae219bc2e241598f0a1cc439c85952182199c44f8189000231fc1ae866d06e603f4601843d06fe0dec2e28bfb02b22ffc2b88047242230121b9c0010b9603f4601435d8f0a0d7454a8a9b0c8634621aec78506e62d5c323835c86e7193c1aec0fd180d056667d83831801000e17c82f5056a00042898517025e06842c3800302b217542e885d70b5616bc2608d1f05f60bd410d82f9056a0dcc26683a906ba15ec8658c668af71e14148889916562c9c1da864518f1133617d82f504361e146518c8d19ca0a440fc83b487530bec17a821b0f0a0ea46338c970526126c1da8b490c8a2d0a1d4c78505220ea463c83b503f2) (ReplayFast.packedGroup 6 0x11e02382fb051d038e336833f06e633aa06cc5710ae6344467a923319cd02de3c3878304fa1da42cb40a5994e41d40ac40778512000c101807719b600a41a04077809a000c0c28289040632cc83a859d21820a2c83481f10af6029403b8d15188600c467388c9075231ea052c04d0006061414482031966029c44f907520d207c466a8c37183201e405b906318da017c01880a5199502de66a87890f0a15e466c4077809a000c0c28289040632cc2bd80a711423e34452847720d207cc2ce90c1061204ac1608779065200a491b909708ce1164839822500ee225c12386a30d6e1aec05b83d30f6a03643e58408816f038c18282ee80ef000c0c28289040632cc2bd8029015a22847c69073009a11dc84b845908c6119c91b832907fa029c45c906903e641d42ce90c102560b042a683d10492038c2ff882d0d92091414e9063021e1f7c03b80b70f690a7614490690006061465981f30582167402690c1061200a412280ad0652029c450907502560a7406c83a90f6a1f34431841087fb01342bd80a711423e3444f847720d207cc83a859d21820a2c184812b05821e0c3c287390e761d1c2668329005248dc84b84670d861af435987b307a2038c47287a507f9038e3f187b901c6043a124c3d1108209222bdc4770b3a171c1149068899b1e1c3c28cd911b633521fec2d916410d062ba87870f0609f42c886f10b2e115c39c90c31efe1082101c003030a080c65942dd8b261e1c3c1827d0de2120c23d8c4f020a329a101c04d20ea080c16e80ad19e50b76101828908be000c3c387830b66029c1a082dd06a2491c1b684cd07f630741fe8c22899b1e1c3c18cf11a220ff633f90f90b2d0db62c987890f0609f40a18d1118460ff431c42dd8512000c2ce804d2182080c22f85b305ba41a40f8834120c6029c1458785113e404477b849101460b64001818d030a133407a836d181d1336609836d87f61a821a0c0ad19ed0b7622f85b5015a3372101c04d20ea0a2422f906903e216741a0889f014e0db42da85b3040630e46748c1b20c601e488a8c6e8407117c144859d009a41d41a0889f014e0db42d9901121820a2c83481f10006061400082fb0f0a3bdc051868b040613341d69137184a07ac381870920a60b745c144cd9a062d9c61e906300f2445c63942039dee12442ce90bd020a0ac463e8c63040631121b6d0110b2631046109137223e01e467f8ce5014a42f402f8c788683013483a845f0b26011c1988289000606340c280010f1214643c385130a1a1e0c0978351068216cc0448d0f19ca48441fa8cff0c7222c495d8d150eba165a1a0c351009a41d422f836d0b6a0d021b6c45f0b7e48cc68743518cf648aa1a0c45f20d207c43c285bf014619b4345922b1a2509ee13d905284331e2417d82f50f0a16d485f82190cd50a3e89b921103d50a26001818d1a19080e02f8fd283131e1c3c2872d0e5e1244145804e82b71edc89c40038006343417a8189064d04e637f8d1e809f40dc77b400383be04e400085c10342331c00180d50ef2056c101859b009e0e0c14480290aea0a8421e88a1113e040c7c686672022425c80a835b08ae1494223841f079e20ec3ee8f871112127c29e909b189a010c05c80cd01a50a261c1859b19160a2414785ca85130e0c027859b113e199c808815d21820d6c0f8828b092203d461b420382b604e400085c10342331c001812f0406322c665804d0512426c333889f06820e541cb8ccd06ce333a1a0c59d11c60a3e83d866d051e334a144cccb0f0e1e1466c8351096a16e485a856f0e6e0dbc145815e8407056c66380030aea0e3c144834104063e3445085c908421efc1b68c9a8407000c663815b05120d041c782030af6133464c8467189913361c785750f0e1e14026815f0516040c2a38c55096236ea101c57500520e3c80a83db212e115c0018cc702b60a241a087890f0604bc02180b9099a0134084815f0516034c0a481430c72080c6718115004a306a101c7890a32144c2868333040602242578d02899b02e402187890a32144c286812f191a326c19980890292034a1a0c38f0aea0bd417c86f50b320adc2e488a1113e3e34333909b191a3264033908b08ce324462684af1fa50a261c785750f0e1e0c2c883410b321724450889f1f1a199c84b909b08ae1bc41408288868316441c785750f1214643c385130a1a1e0c0978341066615b404485950b9222847c690970af6115c14086f086830e3c2ba87870f063234674842111423e3484b810908ae133466f415b8272331c00187870f061e1409787390e861d2468e85910dd2165c22b828127460d040ad8351071e425c42286670af612c4398872d051616542dc9397191915ee0818c6286a31e2428c85130a1a3364665833301110d062ba8cda82b7000c09c8739198e1d2468e87870f06165c14085910dd20a241c1804f27461d0c3a6859b0e7203543bc87851062336c63284b106821cc209cccc703be04e42bd815b0e9a1d24680415b998e056c0ef81390af6000c2a380b906a215f42b981091a0115f61c181090ffe017c61e457b8a8e120c2c987870f061bc414085478212040c62c413982723272144c103189904e60ef815b08be164c66380030f0e1e0c09c85b309620a2423d84cd8eb61ba2144c45f0b2a0a241c184cd21a2227c6ff81031855)) (q (ReplayFast.packedGroup 6 0x34443a485cb11423e3484580fd19fa036463b408980a2000c0b887890a32144c286812f01ea19fc2cc8ca3196232ac199858d011103d6028800302e205dc3c38ca919c2341c33b83330b1a485c68440b7816e19f433c8ca8816f146420c850d0bfa0ffc2ca87890f0e038c1ee80b7252215b419983c51309038e65a8cd11996166466c80fd18da12d407140b78a32106428685fd07fe16542a2854900520f7480a884910963e3445688bb114218340c285990b961ce407a8ce71986346c05b874d095a340207ac6bd0d7e03d20c2ccbd19c201a408480fd19f644bc63a40f58a96151428687850a2e1b2c57e8af315ce1ce437e848509ce02dc68587491989036625880e280a300040288c0c808f000c0b9817105f20eb4254847b08fa0a1c023405180a2000c0bb8d0c80a3000c0b887890f0e166c1c180d90662164c22f90270b76014407a882f0f121e0c83d85cb0cda06141018fe719e648fc68742038f121e0c655923f1949061633f8673195903d6028800301b2117c2dd816b02d205943c487870b260cc481383830b3605c444f9011243212440c28cb1112231a407a8c30830b0e0c2cd889f20224864248820302120612101c3830b36227c80892190922102c07e8c4101ea31e20c2c10301fa029c0c2820318e644dc6384203802203c404f80b9185506166088fd31825014600180d908be16ec3c487870b260cc4813838302e605c464f8cc1198a19d402885cb113e4044158840b197632e489b80a7182d0366001817301b2331a0acc02911423e3491b83db014e305c39a8c3481b303641c1859b00061de40ac802905420614680810301fa31ec10187390e86346c25880b6830b000c0c28281054200a41c1859b0ef2040c07e8c59189243346318743040710f4450889f1f1a4044123923724321494223846d079e44120c2c5910f0e1e0c2cb86f10e72115c21e8f7f048d056606c8cd70212040c07e8ccf18a631b423f8fb881c71e1c3c285bb05661cda06cc3830b36000c0b980d9196a434444f90112432124465a810301fa314c6c18c6c81b3000c0b980d90706166c0b880290542091c91b846708b2038c44f9011243243dc0ac8185193e31440538115182d0616001817302ee03f41e785250d621de441d8f871eae1bd43b741598706166c80883cf2432124429284570ae60cac3bc80b702b21d2407e883b1f0e080c7ab86a30309080e2798ca6830b029c1e788370fba2164443886307ce14f49f785ef13d21eca0acc779198a498444887e5021d02de3c38785016d038e2cd90d1198d03662b983830b361e1c3c288451f1a40444509219248e415c8688491198a1ce405bc5bb0e59000e0018c9c814b1e1c3c287630149000e0008003181902962dc84ad0e5901de3a3900680070a24001807710023e3405b8249051201dc333889f014a0e0c0018185016e32cc1a880a70b3a1e243c184770b8e19b406c92471846038c68840d9851201dc333889f014a0e0c2ce85c70cda415c39c804d0006061405b8cb3108e0d4440280a710aa3bdc248878501b2056439885b3059e1b441fd8c2082b31e243c18f39184a038e0f292c081b31e243c286610312345a05bc003030a32cc001828900ee2014333889f014a0e0c05b88551dee1244053835101b222c4611836d02b103661448003030a1464289850d0a2e036410180e319fa0fec93642038e72117c1ab8289000606343c282cf02860db439885730e7616fc8878f39243633da071c04701c6443c2b98c2302b30fec68840e399e20fec60e40d98512000c0c290570b9615cc33f8d0106da011c67a40b78b261e1c3c1827d0de202dc24182031a09029603b8667113e20047c682890b3a000c0c287870f060294071827b0672164c06c827d0de2165c16e84830e72080c6768159072a3f9a101c10518c9036622f859306621e2428c85130a1a04bc101857301b232bc6738d01072a19fc04485cb0e82346a071c0e304f7092413d8ca1194e422c657427b88ee16743c2827b051e00a41c790c320b642ec1a884dd0cda33fc66f924d19f90a3e66b8747199d09ee2ce84210b8a0e5c1c7867502b109263c3878304fa1644378845719b6091e2ba838f212d038e20c87870f06091c2b880d904fa165c16e873901c6172c1b783971f8e33f2123c59d0f0e1e0c123827d0b2e0b7439c80e30b89091e2ce827b048e09241cc8ca284f748cc7e38ce719be0dbc9214249848e0dbc1cc835119c5091e2c982fb0a1a145c25488b7091207ac13d40a580ee199c44f82890b3a000c0c2812f016e0294198859308be091c10182d9008d091e2b88573195e339c68880a70736081c611420384060e542e3867f0eb1080e3c485190a2614346528cdd19ea02242da8cf719e61cec33a85c4814b000c05b80770cce227c4008f8d0512061423b80a504060e541c78ccc840716742e38203194219fc66642038b3a171c336804d0f0a00a491b8431194a3374423835119e6493467840a5800602dc03b8667113e20047c682890b3a06143c48783014a0dbc1d08ca31996029c1a88029246e306c67183db0b1a07ce0f28638814b11dc66d838f212e172422b873909f101de02682890006061403b836f072a0e5c1c78383014a0b640f98ca1008e32920f9d07503e6011c665821919a9011e023905283e733cc66e90bf1875) (ReplayFast.packedGroup 6 0xa7219dc3350662189c1ea427380b6155c007824904b209cc47e815104820cec19e845f05864f6c4b6445f848209644fa84350aae15a471e845f1f5227ba19ec05b11fa08949bb892a867727d418082590ef610d42ab8021002e15a416082df05a627bc375896d01d61afc122830b01ba09b473a8e6327a2207a139c46300b608fc4fa82490602096421a85570ad20cec297833d022a117c4f786eb0d7e0b249ad8273098620941a987e312da044c1698ebb014e36ba22fc017003a0b7c9f082ed013625b47d280dd0586375219ec52f00b608fc12c843506620cdc246848708be130c1a982ed12d90cee0dd825913ea19b421a85570666008400b800f0ad20cc400e89bd0de2034c36392fb1c82393472489a306760cf44c685e91cae166c2e388a3103608b40f8809b1b95118e0dd824904b227d402d866d086a155c1998021002e003c2b48331003a04dc23189bd0de2034c36392fb1c9a39244d1857f247a0cec3fa898d114217a49038e5688c7016c11f824904b2157c19883370a5e118c08a848d090e117c3b485e727c20bb47fb446380b608fc0108017001e00740f381ef05e606b42fe862727be24ac4d189ef061e14a435f81230fce12aa22fc5570ad21bac377852d22d511663ed8268844f089c437443588b214bc21a445981820cdc1988249018e26f42468431019a118c2ab83330042005c2b4845908be1bac27684e9131a2754076807101be351c1ba8d4488bf030422f44598182046c19b8331018e26f424684310aae005c007856900ea13b422c86ea88c7030412480c7137a14bc22f800f002e118c03a80c10aae15a41988337086214bc276848d019a1baa231c0c108c610c421a4463886a118c060833306620cdc29784ed09d212344c689d50eca01c41ac8d6e88c703042ab856906620cdc1248259018e26f4297848d0dd6117e08d845980b610f6007801d261a4e2c04c4435937a031c124443186620cdc46c4411859a43c2205c5312311102612282c522f90ffe3c185351eb90ff635e86bf128d0a1e12582cd050d0f7e18a82b487ab14cc04b840687a710bc2a043d1832e063c1d6ced303cd0ea61188f66874326d4441890c8737005c00e809d188d0e661cc89a90c1624021ccc6030c0a23da1b9c31322b50dc6185843486db0c5c80f4357838e48f2177c017003a027214ec29d05dd0d460e3867112010cfe010800f06620cdc19f80d2868314dc28d433f8a5e1212182c9cb0d86256a177c33106660dc216ec30b1ab90ac61bb8d7885430e3c9ba429d86de0a22147c23b28150a2600b800f00e90a0618783d484f717a41e04249819a253a123c4e309a2277210cc41b084a26a2106c7670dd5080e2a8855b0c6907ce2bb85c683c30c0c30285230f25077e1ef9226830b00cc8614177892e31fa0acccc70e9a34320a5c42f17490526273912680630834018412b82123412001cfad000501de8398f7f00ed03d6203843e81c702e489c40b78f0e1e142dd82a90e5d0226686873b1a3901a6323864f16fd01463b584f8808f04ac83840258bde19bc30740038f121e142da82190d221982000c003004a0dbc7d6802500a2000c0bb800117fa33841ca8397071e337466f8047199500960288ceb025e000c06c8149029616442c685bd01c602dc04481df02e605c40bb850d0a2e01a46548c9f195e32ac65280f5004a3ef424281e081eb1e243c2866d0cde19846564069825e000c06c81490296051c2c8858d00d216f407180b70112077c0b981770f121e1407a8185040607cc0ac4203800605dc0b981df011204bc06c858d0b2202dc07185bd00d2052c0a480f5090232f20acc06902b2080c2c34159998605642e590bb0e8e33048128cba8407009407e8c7a804b1d242e588a11f1a119c01280fd189204546094185997203f463840f581ea33bc65c8cf519e206143a4867b18ae172c7bf846681eb1e2428687850a2e3ef424280f503c207ce336867b0cea198468740f581ea32f20f0c02901ea330c65d874721d641ca07ad0410a8d038e05b808903be014400181731996333465a85bd01fa04246368fbd199d02de04481df00a2000c0b9812f0b26036465b8cdd008e0782044c12f000602242c880d900a205c465180ad03bd02260ef800302e605c40bb8001025e022405b80e30b7a036422f856f03e6080c33c85c711423e3407a8cb501fa31b2101c0ad195107ce03485bd225e10642de8069219106162868517017244bc87140e3816e17f404481df00a2000c0b9817102ee32dc6708ca3096622847c681090206337c62a80e3199603d601490e081c71464286847d224e12a408a92ce816f077c028800302e604bc05b859308be03640b4816b196e03f463781031f4a315205bc0b70112077c001817302e2038c2c6814b029232fc6698cab1a2212cc4508f8d048e119c07e845718ba410463b40e3816e02240ef8051000605cc0b887890f0604bc06c8cb71946339c665867f21a200a480288a118363e3480583db03e6338a06cc7890f0e0ccc6ab40b780a2000c0bb87890f0e04bc6708d07066616f406c408983be0144001817302e205dc00087890f0e04bc2ca845f016e02246708d07066603662c6856c8113000c0bb817102e601440ef859508be000409780b70112038c3c487870b3203642c6856d066633aa06cccbf1e72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22544ce43b986660cc40388d69077235c2254c5750066442a1fec2251ba5043e1248427021d0c161fe830487730dd46c043998aca155c2a5863484130e6450389090c0e26ca087d3870632171c3c285650abe155c19a83310492082c1dc810f10fe14cc23186332502199411a93af04e9043e9c38249041612e408784f90492082c3c2852f1eba14dc27b410fa70e0c643c2859705fa043c9c3801d0aca171c0dc82090772092410584b9098613cc29b83ff0aca155c31a83191ffe0c9c16c84a907323cb2087d387049200742b285c70f0a0c642cb82fd0372082425c800f0132155c31a84c30a5e139c08d80c1275e0c9c8ea82c1096a14f444587e10a92043a2cbc5970aca157c11a86648b2f4e1c18c80210ad2165a1dcc5650abe199411a93870aca157c33283190b8e1e1425c8557001e0c9c22083bb0772172c17e821105b205440ce45cb804215a45db45c7a70e1e142b2855f004215a418c8665035a08c417e8597976e0c9a2c9d02f0fe60d5a2c3ce370a8515f600081e88af70ccc1988f071e2a0dd479444b98aca157c25c86608af3221c4448f411e9a22541d08a1c8ae7000417d93988973005c00e809d097238b22b8cff9126915be4df891f0502272a2a6c23106d9152e2988632885b092414e899d131e2614189842d0f4512e6124820b06660cdc1238537096e092410583330042005c19b824709721ca4075454981ba037c4b3420b855e007400b809d00420c648e780ed04164d5c9bd8966841715942af87190dda0b5417682bb041619922a3c4370866263a150c33306620a848ed83750706358a150c33306623bf41508f0e8a8b0cd4198868f0d1221fa266c4d101be1d2a19ec36f067912ce31e8412895b457444442af8482109c157433f8bd201d2157c3190f0a00842b4940b275a4f6c5db82fd055e196c16c85570ad209cc37585650042005c00e81b9067603ac25a84ad098612cc19f8430896b148c29089b2855f0c647f887ab0a6e0aba259c333066e130c1ec8537097112b629e88871e923ff4091830f122912a64be895b13961206063835288ef0904a0544638a663d7221ac331066e14ac24643d584820ab21b8c2db064d0ab616693ac84eb0c5c11a832705b209d44b88a0312a60c2c204827113ae14dc5054275886e005c01080eb053609d4482897701ba08ac73c4275886a3ff4479822b09c63b2c76a83f908fe046a135c27304920dc492b826b04ea0ab448a843707aa24c422fcffd086b3e8c71a43d5803a159492b81b90f06155c010800f0ad20f52156c37124ae09ac00e856503721e0c2ab8021001e15a415683d5a646054412b82fd05be0c8c21a42ad84e60dc492b824904d609d41ff82ad061e10dc99b8123121a3d2429b8887048e150a156c27306e2495c135822704eb005c00e809b0aca06e43c1802112e224b4480830b02461fa4156932304ea03ac9ae8a02855b25c4010856904ae254c17e8245063205bc3be8a0a84d7005c00e827323aa09241b8809b0aca495c0dc92810d6217f429a87830042003c9ed831505a6088c17e8243049609ac36c80d302360214156892d1202254c4df830f034e0bfc0638c2922610ab6940827323aa09241b893db05a60c543c185350d62495c135800f004200742b281b905fa092c36c80d302360fe41ea855702a2088c2fe83330662117c0cf83c5055a1dd42788fff08c6247c49d851f1c7d118e2af85650cc6005c00e809b2085117e00b801d01361d942f5829d130e136421b8e1887ab0ccc0108017001e0cc403a817b032a0f043ad84eb01da0aea135c01d0aca06e417e824b0486088c13583d500da117c036843708c624c4233c30f24d5118e03684371c6a22343eb80b488bf24b4187842724d50f560078557003a15940dc82fd0496054400b809b033e0ab41ea845f1202254c501830f034e0bfc164812318664c2222fc43d10de241221ec4371c6a4ee444343d5922224c41648e0a84d717041358911126210f4496426b802e007404d83d51202254c501830f0592048c619826a887b0b2421b84e31c6a231c3ab43d58bfa170418784372366048a13ad2810f0609d41e8c32105f90dc613991d5250214d43c185650aae00842b4863504760dc408d90f303ca0f441ea82ed04ae0bf41908435802e157c7d5800f23723fda1eac55f0aae005c19883370536121c1ea8327062a3eac7fb8199077e17b21eac0210ad20c845db82fc87a3475429a811b03ca0eb419090b8875b4c1c193437184e647542b285570c6a08ec9408333066204541b883ad07aa10fc1e883c087ab0ccc198843f07850eb62ab80210ad211fc44d87fd07590dc613991d50aca155c31a823b002e007404d92810042003c221807507aa24644c782291b0d09ce120928123aa189429a843d023647dc98682490abe09cc9bb8327062a0dc42f48ff686e30924010800f06e20f5614e847f091e4c8c069437191ea2614733891884e74a048ea86250a6a10f408d930d0f060084007832104fe034c36c93db0aae15a444d829d04fe03042b283330662007492882fd037209cc2f483c1078e4264177817f043909ce4b08941132a138c1a9424984920964139805b086a0ccc010800f0662007429a91d525024c3431280990236034c36c847f13de0a74164898d048217a49ed83c712da01b41b8433d89f2) (ReplayFast.packedGroup 6 0x15047f988871e92060c2a088871e920ccc19b812310660c3c18580d5122a480449185372469008618a802085630b347ed42af862e08c47ba4273813a3fca07ac27301ea092415780690413221c7a48183801e00a400b801d013a3fcc9938ff9127503d60078249067612d2015c24127b500861669118801f03d413983ff01ea14d47c7802b07f203d40078399004214d408d80d3264609cc10440f5886a03d40c183990056157c0108017001e14cc21c807505620fe4349869502360bb4069846505b63eac0d042b181ea00a415882410d310ac607a85e70307092407a82af07322e740158419067a15044448f4d030610e41588905135e453450842b1973a138c1d0418391ea26644ca91e5130d03d61248399173a0ffc01584190a8222343eb8335066215942ab86330a66101c04280f5044602ca07ac2b10aca155c319839900560cd42b4833103060b6419382f10ac6045408b80f48307155c2b486e90aca18cc014800f02a2060c79d8ee11d420d4479b42b1849215942ab863307322e740158419073600a419983350662082c1ff853308c6101c22084b9062e045417785410a72221c44484eb1e823d3411a821f043a0bdc16f85eb02c20f1c15881750dea0a0c93c84a889730ffc01583990492082c1cd846308820cd419885330aca155c3198407002e15bc81d84d90a7213ac71643ff887e00aa1ccc39907fe10d6124802b087e0abc2b285570c7212d420c8541110e22247a48f4d264e12e2218c31324d10ffe1cc802b04e610fa1ccc3ff0db20e6410443ff873214bc0158419049215942ab8335066218cc2038115086a10c435884c307fe47e42a1888711123d247a685450a461e4417091ea8a8b48044f043ff888200aa1ccc02b0832092400b800f055e09cc21c80750a8a130c1ff83988a8b09cc29785570ad20cc419b8485090e47dc21680d10dd510b612082df23190ffe2a188891e9a0ffc14e8a1c87ff14bc19a8331066e148c1818dcd0f261ac42fe929f09190e6648688f506260dde27091ea860b148c6e642b18666008400b80eb097a14e2104c3ff0a6a09242b2855704d61e647c78235041218d2150c23527b50a6e2f2877485130c44715427b844a37f20e6c77d0626073213ac3190f55060e1828a1112ae1b1c4e2402b805609242b28557066a0cc414d8183120221fc21b863304ea0a242e5418380560a6c0c18249066a0cc498682af12122434291887f0bfa09ec15884c3120a14fc8f7888911e63d3443d901711de1ac435e824b059a40f447c429b83060a6c15082b180521794120869e8543060c14d827b098600ac9868335066221fc2fe8249054228442138523060648bc2a142a183060a6c13d8249055e00ac986839b08c614e42618557002e15a400e809d09ce0a7437489d1143a1af42138e2084f70ccc198827a853700ac19a833110fe15942ab863304ea0a6a14ec31323d50a6e19a802b066221fc2b285570c6609ac144c235066a00ac198887f0aca155c319839b08c614cc1249281041209aa13ad3e104d508269ed8274830700ac12485650aae0cd419881830412021414488f5131e151c43f863304561f6412485431c6a13644ca86d9130d0a26144829d030600ac12485650abe155c19a83310a8e14cc43f920905410a2601581830412005c8544209866a0cc420083990805060e0c1824908660a2419983310561060e124802b261a0cd419888f51332148c181887f0bfa1e4c46b885f013f148c034c4270a8100ae124809f0a960cc4034842d1e0a0ccc788829b013e00ac0c18208805701a421683311e0a0ddc74e857f00523cac1998f1105363ab402a8545032a3b2483a88010fea00ac6dc906b1c3915161988069085a3c141998f11013e08221bbc069085a0ccc78883311e0a0a6c04f818f041335dc1bb8208885b15942ab863904e618d214dc5650aae0a6c2be8634853701a404f833306623c447828f2706ea08264c288f5001e007404c904880d3027c01485fd00d21a5c2a2829a80d317f401485970d3a17f404f82490abe155c10485ed0db2082c9f089a10f2e1d94216829d00d224622cbc5fd04824754104429b91ea2614303898e813f15942ab85a30c6a165c00b801d0bc21e5c7c7852d0536027c2f1c3171f0917862b285570c6a082479645cb803a005c04fc09f1c49171e0e285f08afb09042be45a3848217a42be4597884e09221d0d1df0a7e0c4c4448a1d1e9a0e822bec0290d3d15ee44687d7016115e6188864f22b50fc63e0879287730bec2be402980520922087c527088e031c43440298772043c18b83f1084e33e401482af0c7a09cc25a93770a82172c40a85788a9710bc21989848a93168c14142b19e0e0ac478a454585120a8225cc3a123aa28721f8c3f10052043c34584b90d221064157863d1a6e10444c18d650a810fc6014810f0d1612e420c82af07e2151450b895f23aa28747cb887a8a8b00a4087868b0972106431e8d368973475425a44a9943a257c8c189d087e3043c15785650abe4f8433543b9821e0abc2b2855f0cd50a6e16f82d9053500a621383db021e0abc33685650abe0ccc198854507723c1c78a8f290af6166c2ba84a91d3a442c0148d7902ea19ac75781f107e10ee60878545084e10e4087868b23aa0abc31e82890972148c1dc8998897315044438f410772)) (q (ReplayFast.packedGroup 6 0x29468f80031a3201441fb8025184d01462cc8001190a15dc2e087890f060d3404485c506ba19b486e8d12804b0004642857707b60fd468981cb004900ce0008c850aee00c401e8d05014a347c00585190a1a00cc0288c7f00ce00bc63290b108fa162c1a781150809019e3f987f50cce22848319247193a3474098858f01b100be0008c85005e1e1c3c181411c0a096468e87692095014601e8d050062029468f800b000232141b584af0aa213d48588d1d18ca491c7e48e04806701dc606803318fe4dac026c031007a34148588551025500ce01e83671a0900c601e8d05014a347c66d8051009a3034018817d1a1a00cc1b38c7e806716640008c850afe00cc07b8c65030a1ce42e488a11f1a1fd480a923d0116019a0c2c001190a15fc27c848f08ae34740c28f7f248d05f68888c46806301346068cf9006202b4659403199f20134606817d184e01440008c8519b615fc01980a51a3e002c0bc8193193a34342d3819507b6442c6238673006234620cac0a51a3e002c0bc8c9d0b4e064c686805119b600f468287890f0606541ee8d1303c6202431c836b0b1231fc0448fd4832b0004642857f00661e0c7c18b61221606ec33686050c6e344a0bec0a919f10136028804d00ee34320acc001190a077c8548c2680ef01740058001190a424485481911a32309c8818cb280a3336c00582fb05ea0144686838f181a42447da85bd03220652028c001190a336c2bf8033007a341400585af20ce1dac63f804d181a0e2467c920b0326344c65983570ff6213407b8c6500a2115c1a283e100cf0454613404d832e002a01ec0a51a3e144c17a82f90a2e130c0268cdb007a31fc25d84991efa327415f829716460e2c1c68d0d1ee6303201ec04d014a347c01e8fbf1a1900f60008c8519b615fc019800b0f0e1e0c2cc8741071601dc1a190071a3a3194450827f01723e344148185007a115c34181ec809b029409585bd0b5e34340be804d072e303401dc03b201d0136052812b0b7a16bc0be8067193a01340ac8c0c82fb347c6868741193a130c28982f505f2145c63f84bb057e126414b8b4501f6082c3b6404d8002321468f8d0d0aee484c44f86670b32013408290c11cca31920acc067216504ae1b48c46814b16e40528fb51819029685a8c7f0016029407f8d048017331c0058c0d02fa05640958d0d0432082467590b504e508260008c850aee009c1c190570212228468287f5041108660008c85025634342bb817d02b20af4663800b181a347c2cc82191f5a33ac1c1905701fa040c44f8c7f18ca404405c90232431086609580010016067a105c66918c904ae663800b181a04ac0be820b1a3e1d7c10c420b801e331c0008c8500163034013878905f2145c10587651a3a44743f98667213632740988de68417003c663826b02fa056400580010f121e1c17c8249050a2bb4570895505220a4c64e8c7f0b620dac2b68ceb0b0a061a0acccc70e72056410c8d1f0e7e1d1468e82491a09056639c8cc700021e1c3c1878505f234340ac87491062341468e872f1ee21544105417d856a05f467585bd0016303466380fd021231fc1b58d0482fb003c15a81310016331c0008c850f120bec3c382f9056634342d8856d0b0616142c08ac702fa34740c38d13196607a413181c714610ace663800b181a0acc139420984120502159c59b000232142bb800b181a0e0c15a82bd198e0acc41890570206227c63290110172486424880ec856b0a2c6638001190a002c606802705ea1e1417c8c9d056e0ad485a8ceb211220043fa911d0212347468282090962050484085771a190af615e805f188d0af6663800b181a09ce07e8c7e849300043c3878305f20922135c001190a1e1c3c1825904c634743b293648493160c2a4936484331e1c3c293588417413c23f828284130004642878304b2098c1308d1d18ca1d6c8a3400b80160bd4193419584360284623417b8b661e1c3c288db0e6e12441ad837f05963432005c209032a3434105800b1a0a0e2c8598cda8017082c0ca8d0d02f632741048cc70002321417a82f92156319480487f30cce429c63f900f001600ec66d837519d60af425782b701e1082e0ca8d0d02f632741048cc70002321417c8013000e017402c8ceb18fe0dd41bf888f19b6341440090830fea0a148048c6508fa034a104c20904160654686420b998e000464285770b3a082c682874d0b92228444f87f50cce40248538c65119631fa105c59d000232142bb8cc70f0e1e0c3c282f90416319414190090fe61fd433388a1214e43442108c7f1a3a1ce441884b1209e1544396420ba156015c623420982f632720f6ccdb1a26000464282fb0a32143461381ed080e072c3c64079801e07ac0f480791f65060e18c87b081eb002c83240299c0e3d0c7fc401d84962e2200bc4370a85003e1248209001e086400b820b24ae28442918182802f003c0148017003a09cc07a4247862649a426891e881eb092407a826b0306148c12342198492082407a821905de0cc49f0843f0b950cc61248a17135e0bc62908e0285df0924104820b135e14840c14247943a281c99b89348413060c12485230a3a1ce40078029002e0074213809d1fe608243c28f5d0a6e091c2a188871e9209ac2b842098492109c27182090a85060e00782490052005c00e8427013a) (ReplayFast.packedGroup 6 0x76e8d6812083ab3ebc7fc41c783b60bf20ded2210ea63e3c30c8030836b16cc7c785f3006506562f985b50061064e1d782e11bbd064628f853e83133bcc79a82911d61061e1e7841f24a506163aa853c808301043c783550b1e1e72007c00f13cd05f60078a4882f7003c0ff4179801e4b9a0bbc00f053d057e00781d482bb003c87a4159801e4a8a0a0c00f036904fe0078722827b003c938413b801e427a09cc00f242d04ae00785cc8253003c8c240f1801e49ba06cc00f251902e60078712816f003c8fe40a5801e47ca044c00f0b9d01de007861280cf003c8f84051801e3e82026c00f206500f600790268077003c3714033801e3faa018c00f0ad9008e0078022805f14dc38b87a8804f148c1f840258f121e0c2c08630802300040088c81190609946254011a03a098c1338c508017002c55f86431589002e327864717ad000e01280111a1a000c675800b004e00bc68240278016000c67580111a1a060464e85a9000633ac02a8025002234340058001190a1e140cb8193181a061c659802706fa16148438cf9116e319461381c500621fcc333815d20ea07c468c868f014500c60008c850f0e1e0c702813b1a3a0964106402f8702065c606402580223434005802f001e002c0018ceb00223434012803d0f121e1c3c280311a3216ac0c98cb3006615b401d899a807b1d843b58d1f092a341201dc4910f0e1e143968139132100ce2d58001190a1e242c285810bba336c2c98d128063003c31e815300223434005878905f61e1c17a8785032632cc10d81f9122e2a943219363153d00960088d0d000633ac00580251a3200c442b88070302327402a9075032632ca018cef7005f060464e4025802234340018ceb001616ac3c487850302065c0c98c9d181a32cc2d480551dee215c403815d03e202b4331868f19f100460018ceb0656002c0008c850252144c3c285170aee0044682837f005e34640128d1f096e12543a08b7116da0b5c32186490b862c8a012c00319d60044682837f00161e1401880b7193a06242a880250e620a2c1558177009d00960018ceb005e34640088d0506fe00046428577243a32cc2cd800b09223bdc0c88025004e3032018c37f0b36000464285770e721d742e48d1d1142227c3fa90111c0a42f46328c7f188e02e4155805f0ffe03c464e849102fe4864606402f800633ac0088d0506fe166c00587870a261e1428b802f193a16dc0188f55055205fc3ae8737181a3474248921920ee22c2018c00f0f0e1e240018ceb002234140178c9d204e16dc098837f0b82002c16085130f06145c68f84b7092a1d045b78b6d0eda1b7c358829f0b1e2ba45b18cdb08ba11848b0824505ae2c8a017c37f000232142bb8055005e347c9099077210900be02a8001190a0dfc2cd85770b66062439c842102be227c145901102f500460018ceb0b36000464285770b82002c17d87870f061e140088763016e32740188c0d00660dd41bd8cdb19f240640c8920f1a3a32cc68981e90cf6071c01d88db0516422440086670fea227c017813d0b8a319435f86c308fa296a01dc001190a32cc68981c705f607a464e82f51a32086c34c81f9145100ce0188c0d001600443b180b7193a00046428577000633ac0c485b31a3248740c88cb28063002c0088763016e32740018ceb0b3600046428027070606242a885b31a3200948869218804b000464287890f06214c42a87f5114e22140f981bb0cda19bc3198d128023000c675859b0016000464285130f06145c68f8025181a009c1c1801118fe130424d889111322dbc4298855193a05e43fa88a7196644a4442924703e606f445f4011800633ac0128c0d0706000464280271a3e166c2bb85c1065604a43c187850022327401d905703e61ce404480330cda0a2c0189089009e344c40088070dfe1be43fa854f170a1804442403b8706166c44f9011243212446ff8c468067000c675838300023214013859b0aee1e14019803d0e0600ec90c9013027d00f602786ff165500ee0dd85c101121ce41c18001190a009c2cd8577065604a43c187030df6486442988550fea225c45381410c0207cc12c8d130cda3e7a019c7830f0a2e143808b288063000464287890f0e1e0c2c491c10dd206ec22b847b0be2336a008c00319d6002c153801102f232ca008c00f0706166c0008c850aee17043c3801120ae07cc04486750cf634642e68d1280230e0c0008c85014e309c013859b1142227c3fa9011110a48640dd81c7092202b46898011267e0fe467c40259a3e002c012803302fe00c2019c191001500c60018ceb193a015402c800b000232142bb878905f632cc01888471a3200cc66d815919f242a461381e703da489c8a1868b07b61fcc101902e806701640008c850aee170480c8d1d0112491c3ff88a101721fd40178c648063000c67583750076336a012cd1f000633ac0058001190a0bec28982f505f2145c63f84c10936009464e82bf11320a5c1ba837b19b633e40c8920f196607a468981c7147d00960bf800a8007002c01e8d050062000c6869067210e31fc632819701ee3032001c031007a34140528d1f0016000464285c10aee1664019804d18ca00bc3fa88a1000633e41ca8c0d203202240c885c50cfe32ca001c00b007a34140188001190a15dc0268c65005e1fd445087f7115a))) (q (q (ReplayFast.packedGroup 6 0x473a09ac1ad02a9049e11282e480230aa41988127002104c61778e328023088c5da85fd026604bc0f3809705ae0044499890f12360c04294879311ae217c1e9892680230bec1488559026a04c42b58115283e0a4c37581f700220b2c62141f783ee30ba008c5590ad61bac19a801112850cd6098833512ba0046169801085f704d40988015003e03aca0f82fb067e26044b1896906220cd219fc309067e04c450c89b113e20cd62908334867f17f406e8309069a148c09087e91e9a0cfc1a28942869b04c44fc86f303f237421a2c3010f250bee499891b12260bec4938529067f10bc16e42d7844604cc09781e7022a507c16b8321067b311c7b44135826604d43c2831905f90cee3c182fc866b088c21782ef0f450cc6154813102660054097822306da3af40f342f5863e0bf2154c2230019049e3c18f6905520cc42b385610262005400f812f06420c8c18b8315271a0bd4a0f8663022a0b5c075812705de382c74880f91cb5049e18b812685530c64154433185520c8c00642fb81ba244a17cc68b0d2a087217ac133025e079c00642e59ec23fe216bc135025e0a0a15ec5230999096e167825a855701d46b942a79f16387a14fc4d703210a16271827b8a4614fa0c4c4d9032103961e181970781026e213853c803714d408d400d857a006c16c812f003604d414182850ab215ac07287bb00360bec0978335026a0a142b58319062a1584397809b0262003400a801f0dce03ac03a85e907560efc02d84bd136e062204dc01b066a0c5c18a8319026a04bc478891305b20bec1428283013609ec373822512ca25cc3dd800d002a137419f89131302159c2b085590cc625bc2f68645077e3b3a13dc5590ad6039606886e881370cd400d8135025e0c5447882d9050a0c5c48983191302159c2b0855901361b6c331896f05ea18cc76d409b85be0aaa00dc0e5066a0c6418b890b062a260400a801f01d6037449c80150036026c1fe40e581ca0cd418b829f057a007c19a8315002a03ac18b801b01360c6418385610ad61cbc13d88f112e624f411282c9064237b213dc131054e089413d88ec854f37946fd82971ba50a7e4758315062e244c487877d002a007c07580dd053e1fa4999429f862a0c5c48982c3048a0bfc18388210f9e46441908e6a84f709c448140e5866a0c5c18a8319060e0a240728907143225644bd829f1265039619a8317062a0c64183877b01ca2574485898112720c040d382e481cb0cd418b80e5024f243c18a83171226005400f80eb01ba0b0c1908e8081cb0a9c29180e50e720cd418a8307024e005400f82d70f422254351859f0c9609ec36280eb05f223a441f84cd171d0be609882f91d460a5c73c42f9826207e406e8e6885df37f40fc8dea84f70cd418b8015003623b404d827a85af23943f78500854f0cd418b831506320c1c47d89f912d2249c14f894a85131ac494040e5866a0c5418c830701ca242c476890304e223c2072c0e5066a0c6418a8317060e0a244aa8a1312e624bc14fc77d048a05bc3f4850085131ac418b831506320c1c14487990a3a14b414f82a7127a251438084d724c90a9e17f86c3123a0cec4b2429f92ba1b0c4e6428993f225a4493833d1295039619a8317062a0c6414f834501ca17f418c8315062e0c0c1a882890d7e25748a988df1e9a1e4c29182ca85130d441818955069e284a072c56b06320c542b0872f062e0a9c16b80e506060d443028f39069a2554509892f048a0a22072ca1912b225ec0728932854f0c6418a831705de0c1c17c82a7068a0b2c1a8833112ba1afc509435192e61afc49e43318a460c0c18b83310d7e0d3e49781a7069d0cc61988954869f1dec1838245107a239c703433189be47ba177c52f05dd0be617786b105f210e41a383370806145408a848c85f315ac2b0872f068a1dec18182f90a52182c79c834d12aa25cc4978245034e0cc21a6c6bf12ba1c0449e42f985f2250a1a2ca19141a25644bd8933067b0bfc19dc1a71be90cde21c92aa866b3da4001833527be4dcc28987830f0a145c19b82ef0596148c19d86bf142647ec014892e867725544ae84e3270214fc4a4888709ce460219bd3730ab215ac7b4878327be1bac68e43359ed24f7c3c18785143228344f8833389c60a72198c83522890bee16c93f485f31afc4d542f592f618144b742ef85de28344ac86c3138d0bbe17789450d7a2552177c6bf0d8e270216bc95113fe1afc50242cb93d6252c35f89f0856f0b7c985429385aa04c400a801f026a0c5414982b6857b0b7c098800d002a04bc8dc93f4856f04c409a83de856b1c2413942b38d6209b2155c5e727e90aa63c18f68854f264449f86bf132d0a7e48188ed0d7e241a149c3e3056d0a4618a8f6884e70914a0b426b8c2209ac3d785071f1d09ae1798f8f0a1617ea132c13f1fc5098e20e916c84b705847ed42499b0e348469880a71b1508669c08b5c841b18bc94e420b8866150a104d3271f4601a20f6cb4b084e07b444388891e923e4c7a68ff9152a0c5c4b78123264e48041708b5716861e148e7853716a61eb43d785b30c7a197425f93ef08262d5459983cd22ae14cc28d844d167907fe268853e836b06d43d641ed8a86150426c81ed167907ce3928721006107b62918b5509c61b645a941e385fa1a9c3cc41df8a6a475494081bd04b5) (ReplayFast.packedGroup 6 0x27b40ae8067005e27b413d817900ce01044fd8fff00ce00bc4f6827b09ca262c02089fb0a6e14bc3c2844d0a36130c4b5830b01ba0b1c0ca831913e61dec09080c101a2253412286bf060209b440f8827106a09cc0d286f505fa478425b835f1f4d0486033852f008227ec0ca89f3005e27b413d84e50242262a0bcc4d513a50106033827b005e27b426e89bb09aa274c22684e51316130c194817913e6016c066894d00820b241cd92f1068e10e408a8f071dce36cc05583251d8105e6033831302f20eac4d2417980ce0e3a0aec4dd13750486033844d04f6130c97882ea80830e0c8af402f80ce00bc4f9835513760fc429380c7076d00be033802f261a016a017c06706aa26ec194832f06560cb44d28375008200bc4e9812113f64a048ea836d0d9a1b5c7a48837199205e4376929912d50486033835504f600bc4e983750efa0482017c35506ea019c4d289bb23aa0db47c9838313f6057401783fd0c7a098c4f24383865e0cb43be883686db47542fe92810d620ca4197832d10b221ac1f48471010a030400d435580ce1b644f982eb00ce0db429783550732046a1aac3af07060d54494439986da019c13d84c3083210a421189e5131617941a392f107960e641e0436d822a0db2175c9a50736107c175436d80ce0db41ce93e112510e76195832d1ff20e0c3f6841908461f144c58417200218f432785111fe227ea1b6c9a506da24a418783c286db26941e1835586260c2c4fd896b0e32495402d406784f6019c1f1853b07b9019e033827b06aa13644e7435584f60db4033839d06a90576017812f011217cc0ae439d88420f1c1d0408f811e025400a435589b22722033c36d04f6019c1aa86d914361344206406786da09ec03384e3141d019e13d836d07ea0f6c1fb84e11326019c4d685210efa0f4c197832d21dd019e0338a010c8610941ce83fe87ef138c13d43f589c613444ed43db8a5e138c2688a0f142a06544ed43c789b213444e781f713710ede194832f0d8e460c80d847087430e844ed84d713710e8626784c513850486197832d103a0c4c090436d8a461dec197832d084e43bc2a042898a5e11341fa427b84f60a241aac31306d90a2613d83550512274a103c44d0a5e100c373932b01a21c1c103848c85130e844dd8289018e0fc21d0c3b70efa0e8429780cd129a0c4c1e391f907b50f1e297811b0626107421a92ed07ee262c0388423078d1076297832b09d2139c23d89ed131610744f9839b0d7e0fcc1fb80030946108c78943b781820a244dd80d1129a0d4c1db896a886b0f0c4d243db87b6262a1dbc02908690e3e98683b713c90a263be8329071e27cc144886b1e923ff44b58501086b4714494438f865e0cb4293910506520cbc293846a84f70d5413d838f13e6274c4fd84218a6a065220ec01b0a6a46f43cb44038a6a113437380d107eb139c244438f884e0fd41c7427b880609ec4fd85371fe23ffc31e896b06560cb420b88670fe23ff2206c1f713bd100e13d89d287ff0cac196840c87fb195c01743f590c2150a1cdc5230a5226921bac375137614944d243758a3e14844cf436d884e0eba13dc32d065e1dec29187dd111209ea153c523054e21ea1aac39b06e90a26144836c808314d4020801b008a43a41aa858b0f2d0fc6066894c87df0b84934439b873621da1f1c77d07430cbc19683a087070c3c1d742eb865e0cac19683af05d60e0a1f0c61700450f7e0cf832503390f7618983ae87b7108c1d741218242126493c43c786520cac6b98f0d214a3c021e1c41f075d0ede8b98865076d0efe35887930bfa4a5a1dbc32b065a190c9f443af86560cb47d8812287574c9c3f687c506560cb420f840e873b0e7443343a18a0a0e763f8932687371fc49004121865e0cb428287f102410e66228808f012a017400a438f86560cb42074383a00620e21bac32f0656037c24e436d88de13ec239436b823e3e8c8b4426584ca13f42bc4367847a050c99d433d8bca10e41e542a9a306235c42f8188852713fc5888bb90d8e2f92132c311084e193c3d141f38a420f4a0e8c1a7044a07420efc3190a6200320dec0cd15d506d60838d3a801b00340da4195801a0a4a0bec00d055105ee006826482f300340ca4177801a07ca0afc00d0379057600681de80f3003403c4159801a05f209fc00d02f504f60068178827700340bb4133801a057a097c00d02b904a6006815881f3003409f40f1801a04f2075c00d0275036600681288173003407840b7801a0362052c00d0171022600680b680ef00340524067801a0222028c00d00ed00ee0068066806700340284031801a00ea011c00d0065007e0068030802b0034011401181f604146a1400d867a04bc099800d03ce04540088015003e4f6c6598e4301d63da473c832101f23afa19ec2350ad615642b385610efe0c8c19e435d9ff20d5e7a48351910e027a1a7c437076d0d3612287ce868b051c9cd433f8d3e17cc3504039834200e40cd4337873a19a213ec27d07f502fe12880be80fb01f41f78ed6866b08cc7b343318a461afc461887a85f714ac19b41c78002071a177c2c31cd90ac618a82b085cb186c88d428d86120a3209ed28302790b5e18f905884e30c2c138426f861609ba165c24127bd0aa629b81f30f590a4e29b8319036b06d47f84291884e203c8b441f78632)) (q (ReplayFast.packedGroup 6 0x2edc19d4265878e09945e5445187b2478c5e64429884e10a45e5437181160dc2227ca63044e2b02101c08b040509ae32d826b2392141c92a87150e1e113c03b93dc889f03ac71844358a3e14845c3431f83e6150c2718b968127024c00a42038c0e0f9a0a0c44f063e1e0c99184352502475436686d7040604a40a086ed24a2095c60f801a886b4a04314812f0d9a10d2227c75302be488421ac1290e2a38c2065c451019510763158619003d105e1ec84f31da90ed61da8229081b2f5c8b18b4288074fcc99d43ff87ca299a1fecbd70456299a1fbc3f7157e08ac51243f78452089453043f590b64b821f8cff915510fa629185411f16220a1f2ca630e0228fa1f1c6f504e90f765608a631cce2e5a1dacac515821c041da43db97362e5c3808b2e87a71f247fc43c7886e4c5a1b8c41f06e10f0e3c38fdc87573d241d543bf80e24ca2017c02f0d6900160178004876f00bc3de43af805e225a1d6c0ad1a71002e051800b1c650eae9938ffd16910dd67fc837483a7022c0d3822503a50e8611f93ac873b087ca12439ba64e0e666a880b086e33d84993436d8156364219ec34709da0cf209ac23302690d5e04b93188673021419c83e4866b1a1c4328e06866308c419a42bf9f1638d2146c4e305920cc2132c437085e2e52100c42704c9049e11f837080d30efc3c84027804e01a45e8812700b607f60668b070472495437a825f27b62d02093c06900b601a455e80a1048201a40138bd11ff22f3c0668b0706021dec9d682c127b60c3c5a080ef074e07f2034c02700d2049c100828d046a502c291831706ad0a362918bd7086e0d3c2a08a67110e3d247fe8b49038308c40e0420197aa2f7411a843728162f6471a88871e923ff49ed8b46824f01a40138127057e0db411183250476148c1468abf04020c3c87291de851b0a041a78a2484031dec55f8a611ff20c3c18181a70fda2044100863d04ea1bb482f80a1168603741468dd486db0c64291940b06af0d5c19393db06d90d5e06e8e7105ba10dc87242bf958a0a045eb412795862f545ee8ff9086e3d244438e3517b20a3c1138a6480d3009c034812704720afc9d692550dea148ca0593db05b20d5c2718e7106d90d5e5a2825f16150afe291831704720b2c5ed84e31ce22d240e0c2d32689049e11c8bdd275a495437a93db05b22d1c12f8b0c80d3009c09382410a460d74562842700d220cc44480dd1e9a2a4417682ad038107f612281cf1ba5049e0138ac317ba0c3c0508427024e299411f940b071e2f62093cff90fda1f5c1128e67024e02d45cc808500da01c4120824908722dba013c02703fa2f3c15f8f4717950afe0668b07047e00a455e8317026a2e4c29493b3119a21ec1658bcc83fb0afc1a881fc8383070456042bf804e0afc1ab8351a7660d421abc23f026a2e64182d3b3110e07ca15fc027057e0c141ab850106eb3ff454843058a4608fc176809f110e22247a48f411e9a14049999279158221ec06a86f500422a0215fc029158505be0a18f5f022a0eb2013c02702de47145a0922927c22f320b7c0291579009e013816f046a009c0fe852302de0afc1a78375060a47145a19275058639c44438b0909b213840f98bb316d638245ca43758a462f4c9148285168622242088f4d10f62c22182c34f0a4647145a180ef01ba4da47388e7905ba233426c84e1085e02b41828bb316d62e542458452857f3b3453041fd9e8e2f520b7c16f03fa0d3c0148abe83fb289499b8a6082df2b0c99b8bd4804f0904013412d81ba2d12013c16f004e0b049bb402783fa009c189812d07320afc291830306ea1df45608b450a02069c146439985820c541cc830307362b0414282c9110e0074540439b86261df428081a722ce1bd4984439986260b045ec8a6515860b240d385011eee2c320fec2c105da0c9c077830703fa148c16083991cf204048ef439986ce179c06e8e71275641720fec0ef14ca2b0c5a3822501ba02846e9416f82de4f840fe438f89c647aa1c1d3b3110d07f68e281fd057e148c181838301ba39c49b486f305ba1f54466863d083217a434d87928707148c1898b4506eb138c8ef436d8a462d1414282d91112457456d42bf97b248a45a341fd947e48a453141cd8a4612b4142416f86da05bc5608ac309c648a41898523050a1d2c9328a911112035437a8f4d0042070643d8a8082df0db4013816f01de39e428080dd1e922d1c1ba8b4482df0db4188812d004e0c540d383110efa104428087e90fda459c6fe88110dea23140fe8153057e090c0e6816f06062c32096ca651bb2480a013c02f0efa0c4c1c1892115822b0c512828509c6148c181888711121d2c6939265004e3d3406b859f0dee18040e0860910f620fc41a922902590e0e11293b314ca298c1bac88705090db617680ef06da0b7c75f436d86ce037416f8e8086cf28fc1128a90839f1fa43f587cf1056073a1aac5e706ce1dd20a7c73d059a03e40a792d6853f455c7c5829e866b0b6c9a2432f835a0c7c32d823324aa3dd410f86ab0b76036419a432d84464f6a195c2d90bc50ca614d85e50d423fd434f85b301b10bae0d6822f0419032e06592f0850f0bcc5c4427b847e0bb2131c5db0d4105e629680310f3905763708286824304ec3b785d9089e007a033c71b0e22007a020c65304d500be13d8067005e) (ReplayFast.packedGroup 6 0x14dc8e4422f847a4e9a0acc4e317590296298815881230f3c20d840e809b13a438d80a4802b0134048801484231e140d682f4841b136455b414b886e052a0fec143047a07a20e2c5350e36057a05dd1e10ee219a420080bb080d0616316861b003d0136026801482d719ac34c412987ae00ca089c1ad045e079a07ac6bd08d9034e2e985df003d02ee3138440814b113409d806706963b72026c04d010500de01b801a81330d8c0b585be811b034c00a808d0035006600c84552295024e046809280f7138c26c8bc6801b147c0064013835a08cc0f3400d8a422e42004c09900260034111802700124a0429a8f8f22d64c343c193db014a4ddc16c8113183e09f409681a500f603d4106842f01762e6c57a8271165d044e0048027014a4ddc16c8317001a088c9ed8099002614d4940916b0f06006c8fb81fc81d702e410d4099802600341118027001214d47c78611250245ac986878327b603bc052937705b203ac60f827d025a069403d809901ea00d410681290176138c0898b49165e0c4c29091de82271cc418580dd1d1a061429083da81d7002401380a526ee0b641608317001a088c9ed80130a6a3e3c940916b0f06006c8fb8fe124a20bf40d281b301ea083405d84e301d601b40538d331b6e3f7c34983de81d70304271811307561f7a05dcb0b14c62d145ed8ffd05fe0914185877d08d102960138009001a088c9ed80ef002614d47c78611250245ac986878306ce071418582c701ba029460f90f325de04b46ea40a58f06006c06090e923ee3f8492880a506420bf4954842b014e3612052ce7d1b36398473d84e509ba171a009c009004e003411193230a6a3e3c052801b07f6004a052c009004e003411192810a6a45ac8fb8013a7c20292006c02700124c3429a916b01d6307c9408f8f001a4ddc13e8013083208e4108878327b60b64096807b0175084694080890ece196434f41fda4a20bf40d980bb81ea109c1064013804e002494085351f1e03ac009937704fa08e4986916b183e18443c193db27c20b64096807b013200d407a812901760832094d3e1047213cc27b813f0bd205940ce40bba7c208e430880bb033a059409f841681eb009c9bb85351f1e18449409255025216b40114013804e0024986853522d603ac60f93411f1e4a0487980f5038a1e0c12093db025a004a0e2c3dd179904b619082d92259004e12093db0c224eb4398801309e613dc440813f0bd20fec9e681a30b6e442434f40f581d6009c00485351f1e4c8c1fd8241014903ae013801b00124a0407a8fe1001a4ddc13f823927b603ac0fe820c81d708e49ed80ef01d604b473c41298472495432d90c50d3e0be47a583de81eb00240068317059503ae2718ed480273ae43498eca800f004c00380d281cb03ac32b8274801b003495f40bb8bd21a4c3ea8ec6814b4f6c36c82df0bce10b499d819b20de1dd434f83bb09e1003612080098852009c29a8f8f001a4f6c02d80a50012006c07a80bb0252039404b826482533b2c1fc827881770024013801b001a029402d85351f1e0c649578ecb01ea0fec74e93ad05824a042c481b9038a02ec2a188c70d623c9427984f708f6115c369836f1e0e04a42f8827504561bd43a88bd2838b4a042c485350f06186493f81dd03c6007a0dcc0a11c4903d69ed805b11020b642798451275a178c39880f5076a3cd2072c1b911ca217c2a180bba1ca08ac6ec40a5801a009c004801b27c20bb416f805b014a025c1fb842901e9013e07b8e46801b08d40138009003614d47c785fd00b6088c0428429014202cc3e887d31e92216c87f83f107f23892004c009062e009c14b8327009e4a047f085351f1e003402d81150f064f6c92882fd211a06b40d991f7038a120c23c813f006610a429c82110a361f5405d836101c907163988451082e3a7c6e08f35038a0ffa14bc23500110846108854283730ff40dc83e524f109e61068265863e08461d58886841b2f445e68b0704e22d020dcc3fd0456103493c40bb87da10fa027d3e1001100360048317022a009c29a800d0f323e3c2888589001605048fb80bb0c2e08d402786d3090604fc094840104ea05ec16b84410b5a086c0ce8073036600ca027c0270a6a1e649d6827f028202ec0058fe11f1e162418b878308a247b437783e103c638c410982111a66436c01b80d300263e6403a836f1d1e3ac478d8f35052e013a05dc0270a6a1e6418b8f8f0b1218d432e908d04ea09e405d912b054a178a0a0c535062e1e0c0d693890676078c05d83c6801714d40a040098182009c00482f3062a0c8c19080ef00b64a04052820d07ee002c7f08ebf1cf2040476a400b8db24c8c07a843716122d0c005835281eb03bc1ba8f49110e3afc73c81010a85029613283751e92221c05286d9063d029621a8540801713645d940098142002c23180090142045401385350f0600343cc92571f1e14447f083f70c2e117405280f50906100422081b91bfa0c942eb8be28373113c5e940f58b2a47dc1fb8fe1004e14d47c780a1085211448f68df31c3237848df827f08823f441b785d71c1a20a45f18e270afe435a052cf8f07c242543d54009804e14d43c186d926463e3c097862924ae4a0430b845d01a6002407a81b905fa44ac16a80a502d20aea231c0a10852118621f8e2488bb006405d9122878f)))) (q (q (q (ReplayFast.packedGroup 6 0x43e262819081e31e2c01340e7862a40a206cc4cb021d024e18680928173004c00440b38636096a051c23701e1024e07082b480f3148428f8b8a8093037428f82dc807f022c112939e806f04f400d403582a2010c01f801a804b00d401b4015833644040d04013804a005409a801527120b6411893db035a0c5c0129249046619b40f881bb09224e2c03a854d055e18f43db88c101260dbc2f4816b01721e1c17e812d0d82004c05184190d160ea403c8085022a01240318289097a1aa4261853d110e22347c987d7016608b440b8667202210548a0835b0b4a3aca051c0a30291004e0d6939103163af400940a380c63af4089818b1b4d024e21d842706d23b2c78a8eaf045a40848a04075a49206b40b9816300264e6c049825501b10096012801527120c5c11881ad10fa4f6c16c92fb012e4a74089861b0002071c08c8fbb04ad009621f8015014601d418b81ad0f6e039c84682fd067600042b980250c62044c2c5935281cf4e2416c823127b60c5c360822104ad01d600a8317046206b403a8015087e028c11893db1182109c0bb40a384624f6c0d6831727120b6417a8ff30a9a16dc0bf817304920ca433087850a6e475a041c78323aa14d40af404f8ca60462022c04f1d0100666c480a71a5d005600a823b0032051409883190146025c17981e70142020c190816f25f614cc9ed925702760b9403983bb02ea106401980e7008904c600a823b0032028419382d9012e4bec11d814527b6495c09d82e505c601cc1d283bb02fe10648d88fa5097a039e37a813101cd051631393e48033005400c80a10476055404b835705e60c9c0c5813a803308ec00a84410142025c172401584764cf411d8019236200540d8814b271617a413e869f02d6028420c93db038a06e4226852f09ce068c03983b123f212147d28144834704ec623811503ba079414481a3281a0f420dcc6a9041a06e42a041c59f2a0e940ce81e50275052e0508015003246c411d93db029611820d8c0a10876063e2138e2482fb13842718aa082ef501c08a8e5282bf078c20e4019814200620a4c3c9078a05240ce401984764f6c00c85ab244608ec0af868f02ee19ac0d881e9031e0c7a0bbc3190ca617740be415f85c60cc200cc23b27b6006208cc31902f9006611d801502ee0b8c9c58019084e07142718543110e3d240af40198f0a14dc18c93ad0f5a195c329818b0e42036435081ef08760464039801901250b8e0518319064e0b8c0c5832882ef08ec00a8331271605dc191833685f314f44438f491f264fbc17c4337884e0c7c21d81c509c638b42a184e70373221c7a48ff903710c8e16c9284838b1b740e2417784760cc49c580150f0a14dc18c87ad0cae194c390817701b2051c35081ef0832475c22684a50d520c8a198c0a3087e1e1429b831904920c9c17191d705b21ab4982432983624b7a191c20d1c590c7e71283ad1bf90be67fc8ffd15190b96712836d1bf9052e21b842f029607b49148ba885c7028c916822084af0c5c11881ad04ae3dbc1ce82ae807b06b40b183450126095401e405f80be3e9a106c4e3041909de3c28340849f148428f8b8c841b0f4c106422f8a6e4c920f5ce711671071610483d315ad06d62bd854282bf3fe416b82a4828b413c25e40e7854a148c54c825f151101ae1af816700d502fe07380be826735cc6db80a71d8d034e3ba80d30eed01d69c8807521520514089412780c2015c0d040998bea0b8c08481b4811b35640808d42802b00540e288b3002a08ec29a815f250207148ea925726461b649c581f70886049c3b4876527120c9c17989e3013250744398b0f01190266051809900ea068c1fd8248824f005429a815f038a007e16f89f6802b4f8400a812709d609ec00f82db06a9007e00a80a1024e1794275823f05be0c9c194829b1fea0bcc09981eb0232045400f91f9076234fc77c8e2c84531a7c19f866a824f005411f822905b6049c179816e8453005411f82df26ee0c9c05082f302aa10ec12784e90d0208a403a805d00b208bc09984bc849f005411f82df064e0bcc0aa843b26ee07dc2f3822f02d61a7c19f81330cd640d43b742298a5e13a4226843b0492045424391771e9d06e62a188871e923ff453e8a8f05522a6209dcdfd1a72029c6c840d38b22019a064c1051b8d01367288d7301ee3a1a00fc4eb05da22cc98585eb080500560fb804d0662093c16d823b014604ec04b92fb237e0b9405080c904ee00549818067003e034c2208427063d034e1b184eb01a6363425e413b809a0cc40fb823b11a61aa4213843f0142104411482a48177019c3ba404da7c206e497d8097014208ec02684e9000e0be2026c23b037207dc05182e525f614cc04b80bb009a0b7c3b887750baa04ea05dc2ed03ee028c17280071f4a0b7c19380bb05e60c8c03340bb817647843b88775097a0e8c19b840083734f840dc432383d616340f341b9884e10fc0dc431f9d9634ac4398e2485f313ac8558441049101160038fa50142478425e8f95008a11041d183a5034101162008405049201141cf917e830b0f0c0c2416d82da03a428442f58a2e1ab417e42d78a46148455742a58a82221c7a48ffd052f082454d4229884e0f4c6f885230a4208a45d3427d847a4fe213ccf79095505ae31085530aa208f41a2816a84cb0e5c1c58d628467) (ReplayFast.packedGroup 6 0x2aec0708a9a84cb138c2688ac084c701c40dac3bf039206d2022cd3f008900e60cd803913f902ee27580ba81c3111c0708703093d096e213841281370c2404d42578872098a0e3c1c70bf2039a04dc225034e109c82a87c7102613f442f809a84ab14646fb424f869e288a11dc7d7007d01a67a68068816702cc5ac410f8416043c5518e091571082e270820a839f03740e7811c846f09141848458846b192432683ae84230844110c22104ca0792110c38507220e4c6b3421f9aea1e9c1bf8d6a84230e1c6b9420da586364a008c45b002238e407f8d3a840b114426a92ea8407008c2dd821c83f74e940bd41f385fe20848d387ce8063010403c803082f3113413b40358a6a466401a4023808249548e48507004500c60208179006218740f9807683f30bdc143402f8c8218fc01741f381f243b207ac44701e907be3d787ad215e16cc9168733094a17da0f5d3a10a0107a63a7932683cf176431086a083cb3c0c790838d1ae9078e180834c835f148c0eb41a383c613ec73840798aa201e20c8c2cd0e320bb437682050bf2071a0afc1af09a2109c2a188871e9248040d74093884e0daa03cc65702f50036002819100f22e6c0498b3901c213440af8b39000a2e6c0f584fb001a078c36c8bac82e70c3c23a4093800a064403c80931736037c2688ba902e613ec21b8543110e3d244388ff9093e0b4c0d18ab082e72e6c18a80db15620b4c7c2415f800a064403c8b9b175e0566291817681671344186870902b213ec93240798166024c0d7819100f21344218843723d101e6096938100f21b645d240b38322024c002815f0a462e9c5cc80df0165024e0c8809302e6148c5d7800d0db22eb40028b9b09a213ec06f81e300562ce20f1c30b0e063fb2049c09302e6147c27d8191000a078c36c843509a2037c1898fed0e1200ac59641e3800a0644004802b26a24e0459a409382e6148c35484fb012505668aa80e102b1024e00281911732134406f83131fda1bfc3848bab166e487c0c88afb000a2e6421887eb1056024c0158b3682e7057c0c88005173607fc26886cf02e62ac20f0c3150595048638c86ed1c1e0b443298657024213c48e841dd89da0ada0e3d22d0cca16dc15841af800a00220a7c6b1001d05361978210801f0c743c2824b05fa06bc98282cd029a053c007802100ca3f6a0e2c65f043d06e6297811b067212320a1c24b059e050c14189a722dd068e37a81a28363037c0884191800a0024290817789a2203c29f4175818205120afc005025a00220acc70910e9051626893e6825b0c4c26640db861e1332059c6430de5001600293e10259001600280db002606c40a284270166057c71a88871e923ff40ac8b39069e06420afca53175a0d3c2108baa8167001406d81b1087e109c0968013028a0a2c0af8e35110e22347a487d7016608ac96c811f01fa08d41698eb4816738d44448f4d14ae10843948a550a4602cc0bb414597522e940a28a510f0a14dc2718523050a0c0c14f8e7111122e2c5998f4d089a14bc11781750a36449438341b18626001406d8f47071e2e920c9c2851f1607820c8c421166d05de0f0887b146505d60a291b715f1036e21380da82e708e40b940db825a0c5c16580da82b33ff451e40db825a08cc11c800501b605642a18173910e3d247fe93db1671036e0968013000a082428f817325024754308861d0326036c12792291659036e103803501b505ce2918bab2452471459b413b8c7a08ba089c2370cb24ae206dc239062e00c40bb86590ba2067410e821b0123015c83581b30066006a002c521085e150444688b5000a14dc096809101b6181c115880d0d09036e0968013000a02447ff84210a4210bc2a088871e923ff409d81131489024629b91c90a4210bc2a08fff02e500160f98191002604b41c1842f110e3d247fe888910b614840f88005012205d41e7820281230c5c4438f931e924fbc08f863d01aa08d4169816125ca49da002c42f111a1f5c444885b110e3e4c7a48521141229d41e7812327de024404582e9023e02c42d083e70f9a036c06b806f0ca222bc00241a3a396035408f4191832207ca0c9c1930259064621788871e923ff4444885b0026148409681910a6a3e3c2fe838303264a84523419384724f6a0c8c12d0472221c7a48ffd00260e0c9ed8b5d07d2291a0bbc165027d05d67668a4682e7221c7a48ffd03d905be9d9915e826313ac098416389b2120203fc3110efa01fa096c12d02de058c28e8aa705ae1b640ca8aad06662ac20b1c12d02de082455881f71ffe2ab40b18a8c82df05ac291812d040205bc0fb800d0db22eba0b7c201025a05ac27e8427061e47ac0ea892502b105160a28535174d04c638f813082d7109c1e9415f975a3ffc59a4145974e06545d4413185aa0a6a096c42f002604b4290813102be07dc1828f970289057e178812d002604c40af85371fe23ffc31e816b02de138c8a68ad482df148417c416b8a4228ac510816389c639c20afcad9229a28b20a5c4e11709052626c84e3156d051656c8883145905062258816808b01146b0413d9be207e46f4413b8c06181c522412d885e04b2098c52107a504b6290842123aa0284712843f0d2a1a2c6fe8e33025a4f6c152412d83f6499a035c07300d504660a0801a822710dc0c9400b84d6002a072c55b01c9)) (q (ReplayFast.packedGroup 6 0x3d611292da81db221c7a4929903d902d621380b480b313440d84025825e175416f83150e3a05a40bb942107be01641288025201e03d40764015824e0052065c3991ff901762f28439067a0d1c27680cb07820174047900102524e3a0c9ce231bae126c7094191a3aa07dc18c878505da0b5437687190e161a3414a922302ee067c02c80ec810707140414181843a06040bf86990d3e0fe421c84f71a6505f69b6825e82f73ff45724177857605a40974171863a01043d781fb02f6141c30e879c8217062428f86c3218e042a0b3c61f04ad05761ec8204829f130c11041498e0a4a9a03cc55b00f103962a880e48287000c541402184b2008201ec215007904c61048a78821f0b14122878081eb04bc314879b0c2e174c05d401b803603849a08ebc81cf023c08d40e18cb6080c71840b389c613845c040a584b20cac01040a3835a07f430a80a280d30df478b40519a5237ca01dc1650bae0682010c02109a2000c0af80510816036c291851f00d20c54052803b02ba0382034c0df0922468a01dc785007601a2028c4d1061e037c06d84fb1fda1bd4028831504960b3405282b1082205c4141405189a20c3c9348f49110e150c20c80df01b613ec7f686f50a3e148c0af849101de03d498680e700a2043c0598bf0821f068c10c405186323a3c13a87ad09ee195c28882fb20020144879912081eb134418792691e92221c2a180db0a4603d4440810f034610dc5f5410f886e2d5207ac0df09a212442798e8e81cf2f140d18b3e81a339e41928e80814b0304187849101b6037c27d81db1fda0b0437a91191b063f6a010c021001101ee53b822717d500860018021000601ec0528005261a3fe47a4888702d6148c1058029170a034497940a580060014986807b01ce05aa03dc5371fe218f47fc87ed0f8a05ac27e825a804300840508013000a01ec06892f3084e1104712407b86ba03d2010c207000a102c052807b09fa147c0108647084a075203dc6cf041201ea052c005014a14cc29b81f706321e14087844d1f9e1c1c06883f303de3e6a087c0050a6e077c1ae810e8243109c933410f802603d618781231e92221c0c48bc1044e296a073c5230a3e03860148bc8804300a45e1401d886e0f4a007d30d02bd000e001815f003a2a149868a890a46003c0bb8a80801f000c00781f71516057c00e8a85261a0d44544401d8006007454084d101be00840d78a888043000c06f84d1001e1b6453f851f03ad0076007800303ee2a2c00e8a890a463b3200ec003001e07dc54586d914fe147c766400f80062a1c00e8003150e057c007930d1512138c2918e7114fa3ffc1048a8a801f000c543800f003b0a44540400f80062a145438491001e2a240c980b9143d003e001815f0a6206545458f471509000e00780f50006057c073801c80070384248815f0a66007446980b90a46000c01084d904122aea010ce71052d000e16d8315049604c438f82550006008425391d081eb003c23b80e181c2057c205801d01ea134426c80270172234c1278ab481eb148c29f8e71111221b407a80b9252a04b455d8143153503d6291853f110e3d240fc831324ca4ccc37a80d500422a541a78a20803b102c16d8ad9003a221c0c4810f1572234c561401d9e923ff454c83150039038607081f701cf056407840e182be07dc2058ac30f0a043c4438f491ffa2a64034c19101cd00ee7ff8120801f057c007930d00762b542918069145608fc05c8627254a4eb40968ad680d34c3456a8523060601a454b824b059a038444388cd031237349718ab681c30c547a48b8915ae3ffc07040698a4603747fe8e7105ba1fa4261817d02921064034403b80760a144438f4901ea480405c40f580760a144448f4d110e03d418a824b059a2e241ea8523145a0c0c6e6829f0d6240f455d40f580760a1444687d7110e3d2427185231ce22884181829f151e1c1c06880850142109c08f80b101ee373a01dc4e3261a00ec54c80f5053a2b6207acfff038d00ee2718166806f0b649e7400f82be00dc0078acf15aa10dc1a785230a8228ac443888901724a5497d8f4910da04b455b80c125322b5c8ec814f152d003e01d80b9252a4bec271806b018214fc443888911163d247a0887110da3d343f092991c5e03d403580df099a051417081b70d621cfc0079263157506de7ac8791157103d654c80f5151d00ee27181b703f248a401d831504960b345c48887050a150c21b8ad083f328b4569834f15b106de0db81c78522009a0d1c0df09c6068a0dbc4e3014a00ec0b3c42723d23ff2070d201004d02963c281c7045d01ae291851f157100ee54c8a2103262a5201bc037159e00ec7a38ad6807714c40ca826511020a1a01bd2571102052401b81890a8610dc55a403782920a1c3c188871e923ff401b851f15762a3c16681f901cd00de444880b110e21c47a48149050e0b6401b800901be10c493480e1145a2b4c55d82e9060e0b8411592630dea0ac488c816701da411412691af003500de16c88871e923ff4444880b0f06477c18382e1062628b45698a9b086e08ac12580e7051600ec05281b7110e3d247fe8a9b111a1f5c050811f11260efc06a8085154a01ac01b403b8f0617f430b803b1ea50a2e395816905610a1e2988783032a1e6400484f30f361b9406f86171d1e03bc0e3817a81c3) (ReplayFast.packedGroup 6 0x4adc025834f1ffa2d5a025c00b1a9e39c4523402f80260c04154852300160034001815901e202e400b84270a8222244468f4d0fae46dc3c887930d624adc220802f069e2dfc2708262805f002c00692b70a6629e46a78a4d05aa3d3c274807102da033c155401780162f0c1a78a5c8027004c213800f001600ac00b4013884e002c0028013002f2d7412282c3001600342998ffd02c61fa47a48bc91042221c1058543170a13441a380b9001247e453d92b701820bfc159401380064f8400980090016005c5f6845f16ad005e001800b001a0bac00b8189041638d45c18a79178e2d6c00ed2b725e60bfc16182451ffa1ac412e40178006002c00682eb110e3d247fe8b5b12fe00bc52340138006002c00682eb09a2150c4438f490922002c0768ffd01be03bc5ad8a4705920162002c2a10007005c00e8013009601bc004800500060c4c035805d00f60ddc551406b80d601ee291812080d70e3c56a40038026005c025800300162b6429181cd00d60482037c06f0626057c03d805d057a2a8c219824680f704b49c0852315a901be001800b15b2134406f8523054e1d2c035cad7060e0b2a025c017003a004c03d8009000a3fe47a4888700960174014800b084e15042a185230295012e7fc8f49110e0c3c00b8029013e002c1c78bf0803b005c00e804b00d60822025c01704020076005801d00062b641548aba803b002c7fc8f49110e062404f8bc8802f057c9868013814a004c00b8313003a01f403791eb09c6012a03ec013003a005c0128ab480df0d44568404b8db22b3a012c51f041100767a380178026000c0af800b15a624dc00b8abb003a02e451681f9005e1b6456b401d8026002c00e815915b10076009800b02be2b4c00b8abb01be1b640498ad6802f10dc00589370006147c2a088891e9a460c56c8017017228b401a84d909022a6c012802f15ad005e0058003086e147c2a088891e9a460c56c886d110e3d2494c8a9b002e3d944d392fa802f002c001851f0a8222247a6918315b200d4085802515ad004e100830f0016004c0b5851f0a462f0c5f786d9071e2fb2009cff90fda1f1400e843709fa208a005c017001606b41188319014a020c005828f0096109c0058013004e13442a188891e9a221c7a4815f002e06b411880f50a464a742fe83ef0f25002e00b807d03ee002c037802680fb021c025807d0136148c0528017069e28dc2718e71054228ba03ec04b00fa026c29180a5002e2c5c2718e7105422b7a04dc0a5002e01f458c8b1d086e38d44438f491ffa0a84571404b8096021e210800900df1344213812e80b308ac068404b80960a3c02580590171012e00b93e101b610dc025809b0a4610dc00b834f0a82221c7a481188097016401380db086e012c0948b5904be3ff406e86f50fda0b740c187c509fa12ca025c4371c6a221c7a48ffd025229144bc802f84560bfc21b8e35111a1f5c4448821110e3d2416484e323d602d4987811f05ce03dc037804b010e035c134826d076e072c017858682530a8400b41199ffa0a84521405981b610dc02c40db81b6009c213853702be01f43c281190a460aa40e68541177e221c0908fcf1f260c2c1e68413027607b208cc01700fa2fac27191eb06160a840f640db89a2036c213854281b701f400b82a101d9020e0418118804306b40c283a8802f0084001801702be077c29b800900f71344213854302e6221a010c01702be077c29b925704b201f40508021001200d40c880ef26ad00860108437002e057c0ef853700120166268812e8043005c0af925704b200d40ef85370012028403e80df0042024c567402181be134400b815f0a621e643cd807d01b60c3c27d92691fda1fac37a87e104ea42bc911812b07be01b46f1805904c2043200bc02100fa01ec001812903ee009c2688ff90d9e3d242918887002e2c62094c07b0006008403e81290a46007436784e3162d04a658c843d163901ee03d828f00f6004c013807d02b2004c01384d102be04a421b8543110e222c7a487e11ff22b54164817525f504a65688beb061e4bec16480c103e901ee03d81f7004e056403d81f7004e13440948437025f203c2a1412980fa2b4418791ea80f701f403d812f086e026c1a78128825f148c0e6816b159d01ee03e812f028a01ec56a4145886e0b2471a88871e9210f47fe8a9905a61282097cad117d60c3c1c74129850228aa04dc2bf236d01f618c82cb001e01f4009814d01420e8411f815f0c4e0d5c0c681290d4101f6052807d0466002404d815901e9026e03e9377058208cc00482390cb6057c268809b0a460c040ff888911163d343f087910f2617f47f4869d087213dc0c68e9f04ce051204dc0a500fa08e49bb82330012057c26882c124aa1bd432d83190f0a00ac95a81770302109c3ca87b70a860544360888b05fa1f0c0d9820f069202742e0805707bd01f6052807d000604bc7ff91b10c7a0d7458e8a3915c6138c04d412f801204bc07ac291163901f618c81691ffe46c429b863d0f5a1bd403e828d01ea097c54b40f581ea097c521407d82d23ffc18c85370f5a1bd403e817784be2d6203ec0050a6646c4027861f0aaa0c6429b87ad1ffe029405084e3059238b470584a5064a09dc2ee82550d4244f403e811a82d302840af8129031d04be29180da825310e427b87d51c59))) (q (q (ReplayFast.packedGroup 6 0x6c986800b0026005c002938b0f3e4c3400f8129037a04aa00fd38b003e1b640ce814a803f097c37a8ffd0fd21b6403f80d70902130c00f400582d605cc0b685010fd2202c9c591d501ea17f400240178036002c009930d002e3ff43f480230172047c03f938b019d008e138870107d6050a00bc16b066a05ca005d37705b24ddc16f938b006a475430885fd04720c5c00d879f261a005c005813f0cb2044c0b285d1043602441ef401782c6005c08f400b801605ac07a814f011614940f4400b9ffa09c43f481290256048442d808b0015006e01f801b02b2004c0e3401ba3aa1874940937704720c5c9c5930d04d608cc32d925501c2008c00d86a5218a16b484e8fe104fe086c34f86ef036610ec02b8032807f090400981c5007e04b4a058159038f005c08541c581ba06442108158807f4c3401f816b02e60c3c08e938b0fda08ec07a403f8616047416387ed0fd61f5c3e287e126de0284120930d038a02cc04d808727de00fc2f4863d1c22024a0e2c0132716108400480ef0812374c0a18225025504b69868163017205dc18580dd023a4e2c3f6823b019d04660af801302320714052831904be1bd43d68537025a1c0c165817a838b057c06e801302320b0c7fe87eb0fc2097c37a8e6d025a09c40bd81c50bce22cc3ba80b509862f820e2c15f01ba0c2c16f817b0e024e1413941b1821648a408f41af8fd21fac415829922a21f3a0a8c2f7208d01a60a881af00d206c46b641bd821607440a141b79b56366c07f8d2480f701ec03e86bf016906d63be877b014906c60d7837b1af506be0a8806907220de46b74069872a0e4c0344151843e1e9c1cb83811e1d03ae120802e8113365c6d681071b79005e16180dd061609147fe825f0fd61f84415829902a6067400b8be1022201b407581510e02022403e41518112021a0a2c1310e020512075c6d90112054200bc25f0dea130c00f819d048a037418582c31ffa1fac415829902a61f843f48535005e005c7c78799261a187412080eb04e24dbc04980870166022c044806d083e032a075c30b048a051404f80cf0da61df417f807f0f9e02e40d2831701d5067612280dd06160b0c7fe87eb10560a640a9825f0dea115c06384810856130c036801f0292022629a802f002e17a412080350339007e017801f0111068e8e3826e833f02cc049914d0149000e0018292832b000c0de419180060e9a0c7c00309fd055e00181568313000c5d041858006289a0c1c0031595060600189e882f7000c5f2417780062e7a0bac003176105ce0018a9282db000c56e416b80062cc20b4c0031649058e0018b4c82bf000c5a7415980062d420a8c00316c9053e0018b3a8297000c559414580062ee209dc003177504c60018bbc825f000c5b4412d80062f3a095c003146904a60018af68243000c57f411f80062c4208cc0031625042e0018b1481eb000c52040ed800629b206dc003149d035e0018a58819f000c53540cd80062aaa05ec003157902e60018ac8816b000c5bb40b380062e8a052c00317d1027e0018be68137000c5664093800629ba043c00316f1020e0018b5e80fb000c5ba407b80062baa037c003153901ae0018a4a80af015c95e405d80062f9c5a882c51629016e0018b0726a22b7202cc211029e01640f283891e1101661ca8bde8093355475a80a91b45005e0018016805f000c02d4025a56a413a00ec5290fd21fb47a687c509564f549f74017a2d6016a009c0030199003e180877b048a11a494c400d80064d52005c5252315001617f81d28007000c1a8801d000a004c052800b001a005c27184e1001e2c7402e8aee802f0a74001c01d000a004c052800b001a000c27184e1163e01745784003814a000c005800d000a04d40098a3b001e2c841818523003a14fc444888d1e9a1f5c6e687930d62009400492b7002e2bc2012c013014a002c002800f02b22c8200ec005003a0d44002801d00260294007802516050076001800b001a04d400980a5160a28ec00782390a3e13645908e7106060a7c57282ed163d00160028351000a148c00980a500162c6c21b834f0a8228ec4438f4927da05ea002c01d0026029400280490db2004c052829d09c63d1c58b4005803a004c052800b16362c8421b86d9163e38d44438f49000a05ea00ec02f003901267a38b18805f029400980251e8e2c0200ec013014a002c58d8b05086e01240028ae480270164017800f0006002c0068135062e004c035807b001201bc14e82cb09c6002c0068b590166007453b407b801e000c18b82ef270247141658b5880d7004c189802f001e000c18b812123d6147c27182cb178900be01780598a460824009402f8026002c006805900f6134427184e1001202e4035802f03da0b0c12280830db229cc03e8b7c81070914161800b001a29c45bd807d9ffa0bfc9b8804a80f7004c035806f03da0c348f540598006016427184d900d64f845df406f80064714009406b9e8e004a02cc29d0025012e97980bd256d00be8e28002802f01c421381b48027000c0098017062e056407882cb0006002c0068135055200bc1808523001600340e68131084e027c444888d1e9a1f5c3c887930d624adc5c18d3504c500be00581cd178d005e00983010552148c005800d005e056407880b9002e109c2a0888711123d247a687910d62) (ReplayFast.packedGroup 6 0xfc002804f006a04ec01380ed02f6111c12082ad0992063c31d804124aa1bd47f74041830602841128df8806b0c7403c804f008205c432d80a100aa01a48ea86230c3a01dc07c82530f5a143c35784f3006901a61b284ef0169015634491d4807f001403c804f003a0d9401e803f261a013c277800500f20d9409d802702f603ec12082ad00f6063c31d8f18807f0074002803f231e1bb401380ed03060284348822500f637ba027c04f1ffe0012027c0130f1614dc0fb80030c760c641208ff123923ffc005804f0f5a1bd402a8053014200f42ed8df91c421a84112801f0c42097c07a4055848218ec001816700a702840a484f91c5100b66d680ab1dda029c6af83a51dd20ef477a859b07623b941dd8ef1005a014c248849709aa39fc1a190db1c89014e1d28ee9077a3bd42cd811900a6015473f80691d4900b642988551f1a229c01684dd200d01fe038846680eb3af4040840680e7044c038811080df0b24035405f802a1052022c41f016500f600e843a803f107c094401d84824f6c02280050f16090401e85e9003a10e4a0592bf0466196c92a92b525ea007a022c241007a17a400e843900de028402282df00bd01166f680451a5a0eec0398df3020e04046e18fa51ba501be21c801d007a0c5c165805f80be033c0bb8371013d017e002878b033e48a40b5914d01e900f62f4801d0872106411e806f062e4e2c0a680a30596070403a863d0d1619541d483b9068a4e6c05b9377007a0454043818b025a153402f940d0d56356c73c80f700fd01be00e823d257d01166f6806d01fa040c0d08dd3234a370a016c575005a047201bc76f0eea13b4378401d865a0072012c2d302c201ba00ec005006e10e420c80e1004a05ac1e7801d02e601d415c80f4803b0094009816d087205ac070800504463fe42f4801c804b004c002878b006e10e405d81291ffa1fa43f6885b0f8a4b849f7812b00ea050c327810b00ca46c4022802504e902ee002877b006e10e41118301048a0b0c05d80cd062e043606e8ffd061606ba066c77b1ffa02443f480cd07ea061205dc2c3048a0014180803700ea02842f48013000a09f43108615021a0b7c05d819101de3752086c77b0122002a03ac317055e01d42f140e180260384358800502da1afc363816303ba053a070c6b101c201160098439025200147fe87e910b64b8409587eb0fc20f3c294877b0fba106406e92530f1600dc08680272362042c9148045023d04362228439002604a401b8419088e124c09081b9018209f408685fd014e0f9a070c013000a1e2c01b86c701c2009c2f482c3048a1ac4470825f0dea09d405282c3048a238412f86f504ea1db4276813081c319b400286b90d8a1afc35880130f161dec01b84390832011400182890182038412f83e3013d03860c082c3048a1e7c186812d0c9e08d47fe88190fd207cc116404589d60ada01bc0450872106431e865b006d0196111940a806f00dc111832d000a502c3bd800b00ca00ac0b58129058e036e1228301012101960158176808b1a3c31e843908320114196812f0259011620c843901c21a3c3458223007e0bb416f8327060e18f409187ed0f8a011406d822527de0332022c01305be076431e822322b243f40a38085022a04fc03681a10b6e3eac032804509d613b483c940481c31a3c31e843908324f8418b822301c20c9a09fc39b016202cc9fb87d081c304b4169812e81b7036c0708092825f004c09780df8362037a097c223025e05ac13880b2825f001435f8157003a048a096c09f02ee03861e7837281bf004c0b640d7822a011205ac0df016a386c06b8e16816b02d40708e1281bf386470a80df1c4d029604f810b0d7e029205cc0ad1c41002e05c800b0285049607f8d98823b0dbc861411986de0d6a00ac4230029044e269801481f7131c00a40e186fe005206fc37b0029035e1bc8014816b0e4400a400f8616003a010c3170041024618481ce811b0c0413c408b89b60052043c1ad062e0bf2038c071002901a686988c0809301a402440838132020c034c06913b1020e04180ad014e22f2041c087020e020a043cd3d0156348a041ca5f026501f6046810901fa39ba026c04d00fa03ec0828d4880fb394471d80ff1a79016602c83cb002901ee1ac801480df0c6c10d821d03663d8c0a8406b82c60b0c08f4069815a029c6d44033879201a400ac02f048200cc0ca801500fa48a42048087025e0c640be401580d60654017930d016a0c043bd824127c20054037406b812201bc18b802f0106065405e852900f601ac0a6808702de0b2c03e407b80260c5c165860b011614a43c5807b232a217446a40bd81d602f2048c02f048200bc041809100d6233c05ed3db000902460ca830f271602d43bd85290602005403e809102d202f406f812f1ffe07ac04340bd80fa4e8408e4091832a03742048125023a04bc04387eb0a6e0c6441581a2802b065418782ed02d2091406e82c3023a073c3f5882b0532054c16f85e7002a37b203fce5d1cbe1cec72c40578a5205ba01fc78b03c2001201ac20d255900ce9ed816880570f3c0ea401f8c721a62005c73904b2008c0058173003e0c648dd825f26da02f2011c0eb27b5007e04d802f245200ac0b9401b828a053a00bc00b044a03d409582c5019d002e0b980b9058a050a002c02f0232)) (q (ReplayFast.packedGroup 6 0xbc002877b0016002418b81f10006004c1208001000e037c00680f10602003c0b180cf048a114c06e825f03c64b8408680c3018a031c14c81a902ee18f400d80470096017a007c02f000a002c008801301be055c09187e91e9a005400782410d7e3d14806863d0bfa1a7200ac01102ae00143c5877b0016000c009805d02b20294049810b1ffa0bfc3f487ed000220840f187d7281246440e180ae802300bc007802f0482002432d869f236200040c880ef275a065c2f480151a91002e9f080098006004c01180050ef6015400b800300aa00bc0078013048201942f382df04521a8434f85b70071000e017824127b600bc001824105960bcc0aa93e10bce0b7ca0580050f16004c050803d03ce1a8419f82290d3e15742d985b50272010401b800901de00540c94003805e0904001814d275a002c0508357012e003c0c58248801700bc001814d002209049d6816b083e00f4009800b005e09040508001005634c40bf813c802300bc0028013000605340058035000e1dec18480dd1ffa000429787ed08561f5c06092fb0236021405780b1004a007a006c491032203bc00687311d29000e000802f0482004401e800309220644077800d0e623a2473b8d4b0156376c9648da0802300bc002801301be0c04003877b04824bec1ab813502aa030409b800b034a08dc0144003800a004c06f800302c605ac02b8158800700bc33680050026037c18080010ef606ec00186bf245201140598ffd021e00c49c98529079e097c3f880c7018608b428286fb0281000e017866d0026037c1228001000e06ec0bb815701ba3ff420f81870fd604b49c9882b1b620a62000c0eb0006000400c80ef003a008408a80108043014c038401d800200640778021000601c4029804d00da0ecc0538d9c8033000c16980190212040c00e811500b2444c6e4401d82060424010800300da007408b803300fa029c6cf401d80da02640538d9480330b4c001800100e201b401f8027007600640248033118a00742998117038218dc0c4802d013100ee16980270006000408a815b1c0204146e240338006000400c80e30235009e010800300da034406b80a7036d0086001800100da035407e819101fe0b4c07580d716e63ada001c023000201c400180ad01de0644017801d1d15000e000803f01d6004c077819100e2009c0688003000e016ca05810a800703bc0c880d1000e0b0c276940b00060562003c06f00d60b1c0b6400380b6057c06c814e800300840038013004200cc0008021007e000c31d80eb0076014c27c403b817237e2000c021000200ce273807080030084000800789d601c2000c0a1062e004c01f8003004213e4075806d005e08cc00e85e9000e4f6c2f186a10d3e001416085fd0426085c06f83df026e00041fd811b05fa1474121808c800f2144003809c8043004c0758071009e00cc036803f05a6008401d805121a606640d080432385014616980eb00e201b402c809901d2029c028903b0e6a05849ec4051810600740c48637011100ee019804f03820282010c2d300a2025c050803b0041014629982d300a202fc08d808f012a01848e6812680a30b4c028804320a6470c4fe812700e9014616990d30331013e038802f04820074027401980da34cc0848018806703ac019805080b301c4075801100a70074017405180da00f402788c10022045402692730266029c07f8d9c809b02a405681251b490046036804d015a0042019c02f00a61edc009806d00a201c42f485330066016403183471fb2039a029c0eb009e00bc028c43900e1006603680191bd9013e036824900a2045406480ad020a370a01ec03d087d00fe3c580bc804b0c04012400f84824f6c009800f007a4c340da8241000a055c09187e9007e05540d282f3035a014c0f1804e80a70b2c06f403f801e055c09187e9003a01c4009803d083200fc09580f50126032c1618453010a0304962403f800a0c0c00e8071001e055c009803d261a06d420c8f4d007e1f3c9358005044a014c18b82cb01be09140ac816307361afc0e4900c80a705cc1228142807f208400e8071002600f4986800f0832069c01f81bf00a64f841cd809a80a706fc06f806f23220e6c052403f803a01c40078157083249aa018c0dd004a0a8c2814025848a0b0c048400f801e0094002878b003a08e411993ad0322009c160807308921f7a012c00f0cb608e4012400f8062003c9f68004801f00f4018862700aa088c9d692fb06ae063434c863d018205540d282c1261a004c00e803f0832014c00581e1001d014e297830f03aa0f340bc8027022603ca007c143001605cc0fb800f004d00c602a80530061015605080eb1bf9014e3bd822300ca004c9ed80178016005c112812b01b603d2018c01d007e1064002803101da060c112807e809f05cc014c02902b10106033819b01a606ac3b7403586320904009803f003a00d43c5804f064e01040ae80030c7613cc7918ed1015602b46df8d7d259238a2020c241003a179416a87270322468a01fc013009e00d43c5803f008213bc18c824100e2000c31d8d7d00a60c9c32d817f26290106032804f09e200fc01a878b009e009c12080e506ca01ec761403f809e022c0898174806b00d49c58005006a013c09d8241055a09ec001863b09e605ec26e814d014238a201ac00503c2) (ReplayFast.packedGroup 0 0x8c008815702461fac41587ed0f8a1fa442d8821002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31006 : (runProg 6 (evenMask 217) (s31006,get4 s31006 0) p31006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h64 h72 h76 h79 h80 h84 h103 h112 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u80 Z777 80)
  have u78 := (R (R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u112 112)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have good : Claims4 f s31006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1172 u7 7),Z4711,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1972,Z6004,Z1972,Z1972⟩,⟨Z2743,(R Z7121 u7 7),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,Z5515,Z1353,Z1353⟩,⟨Z2180,Z6360,Z2180,Z2180⟩,⟨(R Z2862 u64 64),(R (R Z7352 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u12 Z575 12),Z4356,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1507 29),Z5634,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),Z6644,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3006,Z7741,Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1024 84),Z4510,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1827,Z5786,Z1827,Z1827⟩,⟨(R u113 Z2549 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1199,Z5419,Z1199,Z1199⟩,⟨(R u39 Z2035 39),Z6088,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2773,(R Z7149 u7 7),Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3794,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1385,Z5548,Z1385,Z1385⟩,⟨(R Z2214 u47 47),Z6456,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z2892 u128 128),(R (R Z7565 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4397,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5652,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u45 Z2331 45),(R Z6713 u7 7),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3037,Z7797,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1040 84),Z4596,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1849,(R Z5809 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2587 49),Z6930,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 (R u84 Z1245 84) 96),(R Z5449 u112 112),(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z6156 u7 7),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R u39 Z2793 39),Z7235,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z459,Z3857,Z459,Z459⟩,⟨Z1413,Z5574,Z1413,Z1413⟩,⟨Z2241,Z6520,Z2241,Z2241⟩,⟨Z2961,(R (R Z7651 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R Z907 u20 20),Z4432,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1735,(R Z5693 u112 112),Z1735,Z1735⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6766,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3060⟩,⟨⟨Z1099,Z4662,Z1099,Z1099⟩,⟨Z1865,Z5848,Z1865,Z1865⟩,⟨Z2628,(R (R Z7021 u64 64) u128 128),Z2628,Z2628⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,Z5495,Z1321,Z1321⟩,⟨Z2151,Z6224,Z2151,Z2151⟩,⟨(R Z2834 u103 103),Z7309,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z522 12),Z3883,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z5595,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2260 12),Z6580,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2988,(R (R Z7686 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u84 Z967 84),Z4476,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1801,Z5759,Z1801,Z1801⟩,⟨(R u113 Z2514 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3087⟩,⟨⟨Z1134,Z4688,Z1134,Z1134⟩,⟨Z1943,(R Z5864 u112 112),Z1943,Z1943⟩,⟨(R u84 Z2669 84),(R Z7088 u7 7),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1178,Z4717,Z1178,Z1178⟩,⟨Z1976,Z6020,Z1976,Z1976⟩,⟨Z2752,(R Z7126 u7 7),Z2752,Z2752⟩⟩,⟨⟨(R u8 Z259 8),Z3759,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R Z1358 u94 94),Z5519,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2185,Z6408,Z2185,Z2185⟩,⟨Z2867,Z7375,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z585 12),Z4364,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1564 29),Z5639,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z7748,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1028 84),Z4568,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1831,(R Z5797 u112 112),Z1831,Z1831⟩,⟨(R u113 Z2553 113),(R Z6890 u7 7),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1211 8),Z5427,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z6103 u7 7),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2777,(R Z7155 u7 7),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z366 8),Z3800,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1395,Z5553,Z1395,Z1395⟩,⟨Z2220,Z6472,Z2220,Z2220⟩,⟨(R u113 Z2933 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4403 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5670,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2337 45),Z6724,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3044,(R (R Z7807 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u29 Z1050 29),Z4608,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1853,Z5813,Z1853,Z1853⟩,⟨(R u49 Z2591 49),Z6984,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨Z1278,Z5464,Z1278,Z1278⟩,⟨(R u45 Z2096 45),Z6172,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u39 Z2801 39),Z7254,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u78 Z491 78),Z3866,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u12 Z1429 12),(R Z5578 u112 112),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2245,Z6535,Z2245,Z2245⟩,⟨Z2968,Z7662,Z2968,Z2968⟩⟩,⟨⟨(R u84 Z924 84),Z4446,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1750,Z5697,Z1750,Z1750⟩,⟨(R u49 Z2495 49),Z6771,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3067⟩,⟨⟨Z1111,Z4667,Z1111,Z1111⟩,⟨Z1869,Z5852,Z1869,Z1869⟩,⟨(R Z2652 u20 20),(R Z7046 u7 7),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,(R Z5499 u112 112),Z1328,Z1328⟩,⟨Z2157,Z6248,Z2157,Z2157⟩,⟨(R Z2838 u103 103),(R (R Z7331 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z558,Z3927,Z558,Z558⟩,⟨(R u29 Z1474 29),Z5611,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2271,Z6596,Z2271,Z2271⟩,⟨Z2993,Z7700,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z971 84),(R Z4494 u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1814 u103 103),(R Z5774 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3094⟩,⟨⟨(R Z1143 u94 94),(R Z4697 u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1949,(R Z5868 u112 112),Z1949,Z1949⟩,⟨(R u84 Z2673 84),(R Z7099 u7 7),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,Z4724,Z1187,Z1187⟩,⟨(R u39 (R Z2000 u7 7) 39),Z6036,(R u39 (R Z2000 u7 7) 39),(R u39 (R Z2000 u7 7) 39)⟩,⟨Z2762,(R (R (R Z7136 u7 7) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1369,Z5526,Z1369,Z1369⟩,⟨Z2189,Z6424,Z2189,Z2189⟩,⟨Z2876,(R (R Z7394 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4372,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1568 29),(R Z5644 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2319 109),Z6680,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3028,Z7771,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1032 84),Z4578,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1835,Z5801,Z1835,Z1835⟩,⟨(R u113 Z2557 113),(R (R (R Z6900 u7 7) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1229 96),Z5433,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u8 Z2046 8),(R Z6124 u7 7),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2781,(R (R (R Z7166 u7 7) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z3823,(R (R u8 (R Z375 u7 7) 8) u16 16),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1404,Z5558,Z1404,Z1404⟩,⟨Z2225,Z6488,Z2225,Z2225⟩,⟨Z2946,(R (R Z7617 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4412,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5675 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6740 u7 7),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3048,(R (R Z7829 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R u93 Z1077 93),Z4614,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,(R Z5838 u112 112),Z1857,Z1857⟩,⟨(R u113 Z2605 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),Z5477,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z6192,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2809,Z7265,Z2809,Z2809⟩⟩,⟨⟨(R u78 Z504 78),Z3875,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1443,Z5582,Z1443,Z1443⟩,⟨(R u12 Z2249 12),Z6548,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2976,Z7670,Z2976,Z2976⟩⟩,⟨⟨Z934,Z4454,Z934,Z934⟩,⟨Z1761,(R Z5701 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z6809,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3075 u64 64)⟩,⟨⟨Z1118,Z4672,Z1118,Z1118⟩,⟨(R u45 Z1879 45),(R Z5856 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2661 84),(R Z7055 u7 7),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3392⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3716,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1332,Z5503,Z1332,Z1332⟩,⟨Z2161,Z6264,Z2161,Z2161⟩,⟨Z2844,Z7337,Z2844,Z2844⟩⟩,⟨⟨(R Z562 u76 76),Z4322,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),Z5616,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6612,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z2997,Z7713,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1016 84),Z4500,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1819,Z5778,Z1819,Z1819⟩,⟨(R u49 Z2523 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1148,(R Z4702 u112 112),Z1148,Z1148⟩,⟨Z1956,Z5872,Z1956,Z1956⟩,⟨Z2705,(R Z7110 u7 7),Z2705,Z2705⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1195,Z4730,Z1195,Z1195⟩,⟨Z2030,Z6064,Z2030,Z2030⟩,⟨Z2769,(R Z7145 u7 7),Z2769,Z2769⟩⟩,⟨⟨(R Z296 u72 72),Z3771,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1381,Z5530,Z1381,Z1381⟩,⟨Z2199,Z6440,Z2199,Z2199⟩,⟨(R Z2888 u128 128),(R (R Z7530 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4384,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5648,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2325 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3032,Z7779,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1036 84),Z4584,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1845,Z5805,Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z6920,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1236 96),Z5441,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2068,(R Z6136 u7 7),Z2068,Z2068⟩,⟨Z2785,Z7176,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z5570,Z1409,Z1409⟩,⟨Z2237,Z6504,Z2237,Z2237⟩,⟨Z2953,Z7637,Z2953,Z2953⟩⟩,⟨⟨Z901,Z4418,Z901,Z901⟩,⟨Z1712,Z5679,Z1712,Z1712⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z6747 u7 7) u64 64) u128 128),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3052,(R (R Z7848 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z1091,Z4651,Z1091,Z1091⟩,⟨Z1861,(R Z5844 u112 112),Z1861,Z1861⟩,⟨(R u113 Z2615 113),Z7011,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R Z5489 u112 112),Z1307,Z1307⟩,⟨Z2144,Z6208,Z2144,Z2144⟩,⟨Z2820,(R (R Z7282 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u12 Z515 12),Z3879,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u96 (R u84 Z1450 84) 96),Z5586,(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨(R u12 Z2255 12),Z6564,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2984,(R (R Z7677 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R Z957 u20 20),Z4462,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u39 Z1770 39),Z5705,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2510 113),Z6822,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3080⟩,⟨⟨Z1125,Z4682,Z1125,Z1125⟩,⟨(R Z1920 u103 103),Z5860,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2665,(R Z7062 u7 7),Z2665,Z2665⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z5507,Z1343,Z1343⟩,⟨Z2172,Z6280,Z2172,Z2172⟩,⟨Z2852,(R (R Z7342 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u12 Z568 12),Z4344,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1495 93),Z5621,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z6628 u64 64) u128 128),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3002,(R (R Z7729 u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R u84 Z1020 84),Z4505,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1823,(R Z5782 u112 112),Z1823,Z1823⟩,⟨(R u49 Z2527 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3105⟩,⟨⟨Z1155,(R Z4706 u112 112),Z1155,Z1155⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z7115 u7 7),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1173 u7 7),Z4712,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1973,Z6008,Z1973,Z1973⟩,⟨Z2748,(R Z7123 u7 7),Z2748,Z2748⟩⟩,⟨⟨(R Z244 u77 77),Z3741,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1354 u94 94),(R Z5516 u112 112),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2182,Z6392,Z2182,Z2182⟩,⟨Z2863,(R (R Z7361 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R u12 Z579 12),Z4358,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1509 29),Z5636,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2309 45),Z6648,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3009,Z7742,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1025 84),Z4512,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1828,Z5787,Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1201,Z5424,Z1201,Z1201⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6092,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2774,(R Z7150 u7 7),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3795,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1386,Z5549,Z1386,Z1386⟩,⟨Z2217,Z6460,Z2217,Z2217⟩,⟨(R u49 Z2895 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4400,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5666,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u45 Z2332 45),Z6714,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3038,Z7800,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4602 u112 112),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1850,(R Z5810 u112 112),Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6971,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,Z5451,Z1254,Z1254⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z6160 u7 7),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R u39 Z2795 39),(R (R Z7237 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u12 Z462 12),Z3860,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u12 Z1416 12),Z5575,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨Z2962,Z7653,Z2962,Z2962⟩⟩,⟨⟨(R u84 Z920 84),Z4434,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1736,Z5694,Z1736,Z1736⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6767,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3061⟩,⟨⟨Z1101,Z4663,Z1101,Z1101⟩,⟨Z1866,Z5849,Z1866,Z1866⟩,⟨Z2649,(R Z7041 u7 7),Z2649,Z2649⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,Z5496,Z1322,Z1322⟩,⟨Z2153,Z6228,Z2153,Z2153⟩,⟨Z2835,Z7317,Z2835,Z2835⟩⟩,⟨⟨(R u15 Z524 15),Z3884,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1469 29),Z5596,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2261 12),Z6584,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2989,(R (R Z7687 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u84 Z968 84),Z4478,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1811,Z5768,Z1811,Z1811⟩,⟨(R u113 Z2515 113),Z6840,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3088⟩,⟨⟨Z1137,(R Z4694 u112 112),Z1137,Z1137⟩,⟨Z1945,(R Z5865 u112 112),Z1945,Z1945⟩,⟨(R u84 Z2670 84),(R (R (R Z7094 u7 7) u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,Z4720,Z1181,Z1181⟩,⟨(R u39 Z1983 39),Z6024,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2754,(R (R (R Z7127 u7 7) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z263 8),Z3760,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1360,Z5520,Z1360,Z1360⟩,⟨Z2186,Z6412,Z2186,Z2186⟩,⟨Z2869,(R (R Z7376 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4366,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5640,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2315 109),Z6668,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3021,(R (R Z7753 u64 64) u128 128),Z3021,Z3021⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4571 u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1832,Z5798,Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R Z6893 u7 7),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1217 8),Z5428,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2043 8),(R Z6104 u7 7),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2778,(R Z7156 u7 7),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z369 8),Z3808,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1396,(R Z5554 u112 112),Z1396,Z1396⟩,⟨Z2222,Z6476,Z2222,Z2222⟩,⟨(R u113 Z2934 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4404 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5671,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3045,Z7808,Z3045,Z3045⟩⟩,⟨⟨(R u29 Z1057 29),Z4610,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1854,Z5814,Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z6985,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R Z5468 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2107,Z6180,Z2107,Z2107⟩,⟨Z2802,(R (R Z7256 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u78 Z492 78),Z3868,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1435 u20 20) u32 32),(R Z5579 u112 112),(R (R Z1435 u20 20) u32 32),(R (R Z1435 u20 20) u32 32)⟩,⟨(R u12 Z2246 12),Z6536,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2970,(R (R Z7666 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u84 Z925 84),(R Z4450 u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1755,(R Z5698 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6777,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3068⟩,⟨⟨Z1114,Z4668,Z1114,Z1114⟩,⟨Z1870,(R Z5853 u112 112),Z1870,Z1870⟩,⟨(R Z2653 u20 20),(R Z7050 u7 7),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3361⟩⟩,⟨⟨⟨Z139,Z3707,Z139,Z139⟩,⟨Z1329,(R Z5500 u112 112),Z1329,Z1329⟩,⟨Z2158,Z6252,Z2158,Z2158⟩,⟨(R Z2839 u103 103),Z7332,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4314,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1476 29),(R Z5612 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2276,(R (R Z6600 u64 64) u128 128),Z2276,Z2276⟩,⟨Z2994,(R (R Z7704 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z972 84),(R Z4495 u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1815,Z5775,Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6848,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3098⟩,⟨⟨(R Z1145 u94 94),(R Z4698 u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1951,Z5869,Z1951,Z1951⟩,⟨(R u84 Z2674 84),(R (R (R Z7106 u7 7) u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1190,Z4726,Z1190,Z1190⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),Z6040,(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨Z2763,(R Z7137 u7 7),Z2763,Z2763⟩⟩,⟨⟨(R u78 Z290 78),Z3764,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1370,(R Z5527 u112 112),Z1370,Z1370⟩,⟨Z2191,Z6428,Z2191,Z2191⟩,⟨Z2878,(R (R Z7396 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4374,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5645 u112 112),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2320 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3029,Z7773,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1033 84),Z4579,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1836,(R Z5802 u112 112),Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z6909,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1231,Z5434,Z1231,Z1231⟩,⟨(R u8 Z2048 8),(R Z6127 u7 7),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2782,(R (R (R Z7169 u7 7) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z3826,(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1406,(R Z5567 u112 112),Z1406,Z1406⟩,⟨Z2234,(R (R Z6492 u64 64) u128 128),Z2234,Z2234⟩,⟨Z2949,(R (R Z7632 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4414,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5676,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6741 u7 7),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3049,(R (R Z7831 u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u93 Z1082 93),Z4616,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z5839,Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),Z5478,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6196,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,(R (R Z7271 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z509 u76 76),Z3876,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u96 (R u84 Z1444 84) 96),Z5583,(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨(R u12 Z2251 12),Z6552,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2978,Z7671,Z2978,Z2978⟩⟩,⟨⟨Z936,Z4456,Z936,Z936⟩,⟨Z1762,Z5702,Z1762,Z1762⟩,⟨(R u113 Z2507 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3076⟩,⟨⟨Z1119,(R Z4675 u112 112),Z1119,Z1119⟩,⟨(R u45 Z1880 45),Z5857,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2662,(R Z7056 u7 7),Z2662,Z2662⟩,Z3393⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3719,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1333,Z5504,Z1333,Z1333⟩,⟨Z2162,Z6268,Z2162,Z2162⟩,⟨Z2846,Z7338,Z2846,Z2846⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4324,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1490 93),Z5618,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6616,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z2998,(R (R Z7717 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u84 Z1017 84),Z4502,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,(R Z5779 u112 112),Z1820,Z1820⟩,⟨(R u49 Z2524 49),Z6856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3102⟩,⟨⟨Z1149,(R Z4703 u112 112),Z1149,Z1149⟩,⟨Z1957,Z5964,Z1957,Z1957⟩,⟨(R u113 Z2708 113),(R Z7111 u7 7),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1196,Z4731,Z1196,Z1196⟩,⟨(R u39 Z2032 39),Z6068,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2770,(R Z7146 u7 7),Z2770,Z2770⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3773,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1382,Z5531,Z1382,Z1382⟩,⟨Z2209,Z6444,Z2209,Z2209⟩,⟨Z2889,(R (R Z7538 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z4386,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u93 Z1590 93),Z5649,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6704,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3033,(R (R Z7781 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1037 84),Z4586,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1846,Z5806,Z1846,Z1846⟩,⟨(R u49 Z2578 49),Z6921,(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 (R u84 Z1238 84) 96),Z5442,(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z6140 u7 7),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2786,Z7180,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5571,Z1410,Z1410⟩,⟨Z2238,Z6508,Z2238,Z2238⟩,⟨Z2956,Z7640,Z2956,Z2956⟩⟩,⟨⟨(R Z904 u20 20),Z4420,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1723,(R Z5688 u112 112),Z1723,Z1723⟩,⟨Z2446,Z6752,Z2446,Z2446⟩,⟨Z3054,(R (R Z7850 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z1095,(R Z4655 u112 112),Z1095,Z1095⟩,⟨Z1862,(R Z5845 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1309,Z5492,Z1309,Z1309⟩,⟨Z2145,Z6212,Z2145,Z2145⟩,⟨Z2822,(R (R Z7289 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3880,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u96 Z1452 96),Z5592,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u12 Z2257 12),(R (R Z6568 u64 64) u128 128),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2985,Z7678,Z2985,Z2985⟩⟩,⟨⟨(R Z958 u20 20),Z4464,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,Z5706,Z1789,Z1789⟩,⟨(R u113 Z2511 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3081⟩,⟨⟨Z1128,Z4683,Z1128,Z1128⟩,⟨Z1924,Z5861,Z1924,Z1924⟩,⟨Z2666,(R Z7066 u7 7),Z2666,Z2666⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,Z5508,Z1347,Z1347⟩,⟨Z2176,Z6284,Z2176,Z2176⟩,⟨Z2853,Z7343,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z569 12),(R Z4350 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1497 93),Z5623,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z6632,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3003,(R (R Z7731 u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨(R u84 Z1021 84),Z4506,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1824,Z5783,Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6863,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1157,(R Z4707 u112 112),Z1157,Z1157⟩,⟨Z1967,Z5992,Z1967,Z1967⟩,⟨Z2731,(R Z7116 u7 7),Z2731,Z2731⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1175,Z4714,Z1175,Z1175⟩,⟨Z1974,Z6012,Z1974,Z1974⟩,⟨Z2749,(R Z7124 u7 7),Z2749,Z2749⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨(R Z1355 u94 94),Z5517,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2183,(R (R Z6400 u64 64) u128 128),Z2183,Z2183⟩,⟨(R Z2864 u64 64),(R (R Z7369 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4360,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5637,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z6652 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3012,Z7743,Z3012,Z3012⟩⟩,⟨⟨(R u84 Z1026 84),Z4556,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1829,Z5788,Z1829,Z1829⟩,⟨(R u113 Z2551 113),(R Z6885 u7 7),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z1204 8),Z5425,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u39 Z2038 39),Z6096,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2775,(R (R (R Z7151 u7 7) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3797,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1390,Z5550,Z1390,Z1390⟩,⟨Z2218,Z6464,Z2218,Z2218⟩,⟨(R u113 Z2921 113),Z7583,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R Z4401 u112 112),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5667 u112 112),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u45 Z2334 45),Z6720,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3042,(R (R Z7802 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z1042,(R Z4603 u112 112),Z1042,Z1042⟩,⟨Z1851,Z5811,Z1851,Z1851⟩,⟨(R u49 Z2589 49),Z6975,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),Z5452,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R Z6164 u7 7),Z2083,Z2083⟩,⟨Z2796,Z7243,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z473 12),Z3861,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1417,Z5576,Z1417,Z1417⟩,⟨Z2243,Z6528,Z2243,Z2243⟩,⟨Z2964,(R (R Z7659 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u84 Z921 84),Z4442,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1737,Z5695,Z1737,Z1737⟩,⟨(R u49 Z2490 49),Z6769,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3062⟩,⟨⟨Z1107,Z4664,Z1107,Z1107⟩,⟨Z1867,Z5850,Z1867,Z1867⟩,⟨(R Z2650 u20 20),(R Z7042 u7 7),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,Z5497,Z1323,Z1323⟩,⟨Z2154,(R (R Z6232 u64 64) u128 128),Z2154,Z2154⟩,⟨(R Z2836 u103 103),(R (R Z7319 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u15 Z531 15),Z3885,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1470 29),Z5597,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2262 12),Z6588,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2990,Z7692,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z969 84),Z4486,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1812 u103 103),(R Z5769 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6841,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3092⟩,⟨⟨Z1140,(R Z4695 u112 112),Z1140,Z1140⟩,⟨Z1946,(R Z5866 u112 112),Z1946,Z1946⟩,⟨Z2671,(R Z7095 u7 7),Z2671,Z2671⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,Z4722,Z1184,Z1184⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z6028 u64 64) u128 128),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2755,(R Z7130 u7 7),Z2755,Z2755⟩⟩,⟨⟨(R u78 Z281 78),Z3761,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1362,Z5523,Z1362,Z1362⟩,⟨Z2187,Z6416,Z2187,Z2187⟩,⟨Z2870,Z7381,Z2870,Z2870⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4368,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1566 29),Z5641,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2316 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3023,Z7769,Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4572 u112 112),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1833,Z5799,Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6894 u7 7),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1223 u20 20) u32 32),Z5430,(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2044,(R Z6108 u7 7),Z2044,Z2044⟩,⟨Z2779,(R (R (R Z7157 u7 7) u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z372 8),Z3813,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1401,Z5556,Z1401,Z1401⟩,⟨Z2223,Z6480,Z2223,Z2223⟩,⟨(R u113 Z2939 113),Z7607,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4408,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5673,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2361 109),(R Z6736 u7 7),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3046,(R (R Z7811 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u93 Z1070 93),Z4611,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1855,Z5815,Z1855,Z1855⟩,⟨(R u113 Z2603 113),Z6987,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),Z5472,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z6184,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u39 Z2804 39),Z7262,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u78 Z502 78),Z3873,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u96 Z1440 96),(R Z5580 u112 112),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2247,Z6540,Z2247,Z2247⟩,⟨Z2973,Z7667,Z2973,Z2973⟩⟩,⟨⟨Z926,(R Z4451 u112 112),Z926,Z926⟩,⟨Z1759,(R Z5699 u112 112),Z1759,Z1759⟩,⟨(R u49 Z2499 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3072⟩,⟨⟨Z1116,Z4670,Z1116,Z1116⟩,⟨Z1871,(R Z5854 u112 112),Z1871,Z1871⟩,⟨(R Z2654 u20 20),(R Z7051 u7 7),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3363⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z1330,(R Z5501 u112 112),Z1330,Z1330⟩,⟨Z2159,Z6256,Z2159,Z2159⟩,⟨Z2840,Z7335,Z2840,Z2840⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4318,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1477 29),Z5614,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2282,Z6604,Z2282,Z2282⟩,⟨Z2995,Z7707,Z2995,Z2995⟩⟩,⟨⟨Z979,(R Z4496 u112 112),Z979,Z979⟩,⟨(R Z1817 u103 103),Z5776,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),Z6849,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z1146 u94 94),(R Z4699 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1953,Z5870,Z1953,Z1953⟩,⟨Z2675,(R Z7107 u7 7),Z2675,Z2675⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1192,Z4727,Z1192,Z1192⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),Z6052,(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨Z2764,(R Z7138 u7 7),Z2764,Z2764⟩⟩,⟨⟨(R u78 Z291 78),Z3765,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1375,Z5528,Z1375,Z1375⟩,⟨Z2197,Z6432,Z2197,Z2197⟩,⟨Z2882,(R (R Z7397 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4376,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5646 u112 112),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3030,(R (R Z7775 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1034 84),Z4580,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1837,Z5803,Z1837,Z1837⟩,⟨Z2575,Z6910,Z2575,Z2575⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 (R u84 Z1232 84) 96),(R Z5438 u112 112),(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,⟨(R u8 Z2049 8),(R Z6128 u7 7),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2783,(R (R (R Z7171 u7 7) u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z3829,(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1407,Z5568,Z1407,Z1407⟩,⟨Z2235,Z6496,Z2235,Z2235⟩,⟨Z2950,Z7635,Z2950,Z2950⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4416,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5677,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6745 u7 7),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3050,(R (R Z7832 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u93 Z1083 93),Z4620,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z5840,Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),Z5479,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z6200,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2817,(R (R Z7277 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨(R u96 Z1446 96),Z5584,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u12 Z2252 12),Z6556,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2979,(R (R Z7672 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z953,Z4458,Z953,Z953⟩,⟨Z1763,Z5703,Z1763,Z1763⟩,⟨(R u113 Z2508 113),Z6818,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3077 u64 64)⟩,⟨⟨Z1120,(R Z4676 u112 112),Z1120,Z1120⟩,⟨(R u109 Z1905 109),Z5858,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2663 84),(R Z7057 u7 7),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3394⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3722,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1337,Z5505,Z1337,Z1337⟩,⟨Z2165,Z6272,Z2165,Z2165⟩,⟨Z2847,Z7340,Z2847,Z2847⟩⟩,⟨⟨(R Z564 u79 79),Z4332,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1492 93),Z5619,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2292 u76 76),Z6620,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2999,Z7718,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1018 84),Z4503,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1821,(R Z5780 u112 112),Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z6857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1152,(R Z4704 u112 112),Z1152,Z1152⟩,⟨Z1962,Z5968,Z1962,Z1962⟩,⟨(R u113 Z2714 113),(R Z7112 u7 7),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3559,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,Z4732,Z1197,Z1197⟩,⟨(R u39 Z2033 39),Z6072,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2771,(R Z7147 u7 7),Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3774,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1383,(R Z5546 u112 112),Z1383,Z1383⟩,⟨(R Z2211 u47 47),(R (R Z6448 u64 64) u128 128),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R Z2890 u128 128),(R (R Z7545 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4394,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u93 Z1592 93),Z5650,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2329,(R (R Z6708 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3034,(R (R Z7790 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1038 84),Z4588,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1847,(R Z5807 u112 112),Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6924,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1240 84),Z5445,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6144 u7 7),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2787,Z7227,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z5572 u112 112),Z1411,Z1411⟩,⟨Z2239,Z6512,Z2239,Z2239⟩,⟨Z2958,Z7641,Z2958,Z2958⟩⟩,⟨⟨(R Z905 u20 20),Z4422,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1729,Z5689,Z1729,Z1729⟩,⟨(R (R Z2457 u16 16) u47 47),Z6756,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3055⟩,⟨⟨Z1096,(R Z4656 u112 112),Z1096,Z1096⟩,⟨Z1863,(R Z5846 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z7017,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1315,Z5493,Z1315,Z1315⟩,⟨Z2147,Z6216,Z2147,Z2147⟩,⟨Z2828,(R (R Z7291 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3881,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u84 Z1454 84),(R Z5593 u112 112),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u12 Z2258 12),Z6572,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2986,(R (R Z7681 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z959 u20 20),Z4466,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1799,Z5707,Z1799,Z1799⟩,⟨(R u113 Z2512 113),Z6831,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3082⟩,⟨⟨Z1131,Z4684,Z1131,Z1131⟩,⟨Z1936,Z5862,Z1936,Z1936⟩,⟨(R u84 Z2667 84),(R (R (R Z7067 u7 7) u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3737,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z5509,Z1348,Z1348⟩,⟨Z2177,Z6288,Z2177,Z2177⟩,⟨Z2856,Z7346,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z573 12),(R Z4352 u112 112),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z5624,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u45 Z2299 45),Z6636,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3004,Z7733,Z3004,Z3004⟩⟩,⟨⟨(R u84 Z1022 84),Z4508,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1825,Z5784,Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6866,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z1169 u7 7),(R Z4708 u112 112),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1969,Z5996,Z1969,Z1969⟩,⟨Z2734,(R (R (R Z7117 u7 7) u64 64) u128 128),Z2734,Z2734⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1177,Z4716,Z1177,Z1177⟩,⟨Z1975,Z6016,Z1975,Z1975⟩,⟨Z2750,(R Z7125 u7 7),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z250 8),Z3758,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R Z1356 u94 94),Z5518,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2184,Z6404,Z2184,Z2184⟩,⟨(R Z2866 u64 64),Z7370,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u12 Z581 12),Z4362,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1553,(R Z5638 u112 112),Z1553,Z1553⟩,⟨(R u109 Z2313 109),Z6656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3017,(R (R Z7747 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R u84 Z1027 84),Z4564,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1830,Z5796,Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R Z6889 u7 7),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1205,(R Z5426 u112 112),Z1205,Z1205⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z6100 u64 64) u128 128),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2776,(R Z7152 u7 7),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z365 8),Z3799,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1394,Z5552,Z1394,Z1394⟩,⟨Z2219,Z6468,Z2219,Z2219⟩,⟨(R u113 Z2928 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z830,(R Z4402 u112 112),Z830,Z830⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5668,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u45 Z2335 45),Z6723,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3043,Z7803,Z3043,Z3043⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4604 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z5812,Z1852,Z1852⟩,⟨(R u49 Z2590 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1267 29),Z5453,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),(R (R (R Z6168 u7 7) u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2797 39),(R (R Z7247 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u12 Z475 12),Z3863,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1423 12),(R Z5577 u112 112),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2244,(R (R Z6532 u64 64) u128 128),Z2244,Z2244⟩,⟨Z2965,Z7660,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z922 84),Z4444,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1749,Z5696,Z1749,Z1749⟩,⟨(R u49 Z2492 49),Z6770,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3066⟩,⟨⟨Z1108,Z4666,Z1108,Z1108⟩,⟨Z1868,Z5851,Z1868,Z1868⟩,⟨(R Z2651 u20 20),(R Z7045 u7 7),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,Z5498,Z1327,Z1327⟩,⟨Z2156,Z6244,Z2156,Z2156⟩,⟨(R Z2837 u103 103),Z7323,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z554,Z3886,Z554,Z554⟩,⟨(R u29 Z1473 29),Z5608,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2270,Z6592,Z2270,Z2270⟩,⟨Z2991,(R (R Z7696 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u84 Z970 84),Z4492,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1813 u103 103),Z5771,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),Z6842,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3093⟩,⟨⟨(R Z1142 u94 94),(R Z4696 u112 112),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1948,(R Z5867 u112 112),Z1948,Z1948⟩,⟨(R u84 Z2672 84),(R Z7096 u7 7),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,Z4723,Z1186,Z1186⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),(R Z6032 u7 7),(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨Z2757,(R Z7134 u7 7),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z282 78),Z3762,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1368,Z5525,Z1368,Z1368⟩,⟨Z2188,Z6420,Z2188,Z2188⟩,⟨Z2872,(R (R Z7382 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4370,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5643 u112 112),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2318 109),Z6676,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3026,Z7770,Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1031 84),Z4576,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1834,Z5800,Z1834,Z1834⟩,⟨(R u113 Z2556 113),(R Z6898 u7 7),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1228 84),Z5431,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u8 Z2045 8),(R Z6120 u7 7),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2780,(R (R (R Z7162 u7 7) u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z3821,(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1402,Z5557,Z1402,Z1402⟩,⟨Z2224,Z6484,Z2224,Z2224⟩,⟨Z2942,(R (R Z7611 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4410,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5674,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6737 u7 7),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3047,(R (R Z7826 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u93 Z1076 93),Z4612,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z5816,Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z6989,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R Z5476 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z6188,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2807 39),(R (R Z7264 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u78 Z503 78),Z3874,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u84 Z1441 84),Z5581,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2248,Z6544,Z2248,Z2248⟩,⟨Z2975,Z7669,Z2975,Z2975⟩⟩,⟨⟨Z927,(R Z4452 u112 112),Z927,Z927⟩,⟨Z1760,(R Z5700 u112 112),Z1760,Z1760⟩,⟨(R u49 Z2505 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3073 u64 64)⟩,⟨⟨Z1117,Z4671,Z1117,Z1117⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5855 u112 112),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2660,(R (R (R Z7052 u7 7) u64 64) u128 128),Z2660,Z2660⟩,Z3368⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3710,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1331,(R Z5502 u112 112),Z1331,Z1331⟩,⟨Z2160,Z6260,Z2160,Z2160⟩,⟨Z2841,Z7336,Z2841,Z2841⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4320,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5615,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2289 u112 112),Z6608,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z2996,(R (R Z7711 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z988,Z4498,Z988,Z988⟩,⟨Z1818,Z5777,Z1818,Z1818⟩,⟨Z2522,Z6850,Z2522,Z2522⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z1147 u94 94),(R Z4700 u112 112),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1954,Z5871,Z1954,Z1954⟩,⟨(R u49 Z2682 49),(R Z7109 u7 7),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,Z4728,Z1193,Z1193⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),Z6060,(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,⟨Z2768,(R Z7139 u7 7),Z2768,Z2768⟩⟩,⟨⟨(R u78 Z293 78),Z3767,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1380,Z5529,Z1380,Z1380⟩,⟨Z2198,Z6436,Z2198,Z2198⟩,⟨(R Z2887 u128 128),(R (R Z7521 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4382,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5647,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3031,Z7776,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1035 84),Z4582,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1838,Z5804,Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z6912,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1234 84),Z5440,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u8 Z2050 8),(R Z6132 u7 7),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2784,(R (R (R Z7172 u7 7) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z429 u13 13),Z3830,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1408,Z5569,Z1408,Z1408⟩,⟨Z2236,Z6500,Z2236,Z2236⟩,⟨Z2952,Z7636,Z2952,Z2952⟩⟩,⟨⟨Z883,Z4417,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5678,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),(R Z6746 u7 7),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3051,(R (R Z7847 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u93 Z1088 93),Z4650,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,(R Z5843 u112 112),Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z7009,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,Z5480,Z1304,Z1304⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,⟨Z2818,Z7280,Z2818,Z2818⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3878,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u84 Z1448 84),Z5585,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2254,Z6560,Z2254,Z2254⟩,⟨Z2983,Z7676,Z2983,Z2983⟩⟩,⟨⟨Z954,Z4460,Z954,Z954⟩,⟨Z1765,Z5704,Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6821,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3078 u64 64)⟩,⟨⟨Z1121,Z4680,Z1121,Z1121⟩,⟨(R u109 Z1906 109),Z5859,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2664 84),(R Z7060 u7 7),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3395⟩⟩,⟨⟨⟨(R (R Z218 u7 7) u13 13),Z3724,(R (R Z218 u7 7) u13 13),(R (R Z218 u7 7) u13 13)⟩,⟨Z1341,Z5506,Z1341,Z1341⟩,⟨Z2171,Z6276,Z2171,Z2171⟩,⟨Z2850,Z7341,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z567 12),Z4336,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R Z5620 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6624,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3000,(R (R Z7726 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R u84 Z1019 84),Z4504,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1822,(R Z5781 u112 112),Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z6858,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1153,(R Z4705 u112 112),Z1153,Z1153⟩,⟨Z1963,Z5980,Z1963,Z1963⟩,⟨(R u113 Z2719 113),(R Z7113 u7 7),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1198,Z5418,Z1198,Z1198⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6076,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2772,(R Z7148 u7 7),Z2772,Z2772⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3793,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1384,Z5547,Z1384,Z1384⟩,⟨(R Z2212 u47 47),Z6452,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2891 u128 128),(R (R Z7551 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4396,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1594 93),Z5651,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2330 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3035,(R (R Z7795 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1039 84),Z4595,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1848,(R Z5808 u112 112),Z1848,Z1848⟩,⟨(R u49 Z2586 49),Z6925,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1242 96),Z5448,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z6148 u7 7),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u39 Z2790 39),Z7231,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R Z455 u77 77),Z3855,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,Z5573,Z1412,Z1412⟩,⟨Z2240,Z6516,Z2240,Z2240⟩,⟨Z2959,(R (R Z7642 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z906 u20 20),Z4430,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1733,Z5691,Z1733,Z1733⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6763 u64 64) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3056⟩,⟨⟨Z1098,Z4660,Z1098,Z1098⟩,⟨Z1864,Z5847,Z1864,Z1864⟩,⟨Z2626,Z7019,Z2626,Z2626⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1320,(R Z5494 u112 112),Z1320,Z1320⟩,⟨Z2150,Z6220,Z2150,Z2150⟩,⟨Z2831,(R (R Z7292 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3882,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u96 (R u84 Z1457 84) 96),Z5594,(R u96 (R u84 Z1457 84) 96),(R u96 (R u84 Z1457 84) 96)⟩,⟨Z2259,Z6576,Z2259,Z2259⟩,⟨Z2987,(R (R Z7684 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R Z960 u20 20),Z4468,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1800,(R Z5756 u112 112),Z1800,Z1800⟩,⟨(R u113 Z2513 113),Z6834,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3086⟩,⟨⟨Z1133,Z4687,Z1133,Z1133⟩,⟨Z1937,(R Z5863 u112 112),Z1937,Z1937⟩,⟨Z2668,(R Z7083 u7 7),Z2668,Z2668⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,Z5514,Z1349,Z1349⟩,⟨Z2178,(R (R Z6292 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2859,Z7348,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z574 12),Z4354,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1505 29),(R Z5633 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2300 45),Z6640,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3005,(R (R Z7740 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1023 84),Z4509,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1826,Z5785,Z1826,Z1826⟩,⟨(R u49 Z2532 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z1170,Z4710,Z1170,Z1170⟩,⟨Z1971,Z6000,Z1971,Z1971⟩,⟨Z2742,(R Z7119 u7 7),Z2742,Z2742⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31006 ok31006)
