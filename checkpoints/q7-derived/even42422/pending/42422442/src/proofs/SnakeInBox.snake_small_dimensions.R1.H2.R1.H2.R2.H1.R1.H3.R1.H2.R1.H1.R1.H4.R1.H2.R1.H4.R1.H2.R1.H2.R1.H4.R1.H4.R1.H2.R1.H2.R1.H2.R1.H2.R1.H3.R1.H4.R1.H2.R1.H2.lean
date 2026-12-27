import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s29876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 18144022470681) (lf 7527046286976412385308) (lf 18144022470681) (lf 18144022470681)) (node (lf 12685058205) (lf 747687708499165220) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 9076689879462610255894) (lf 6241820701) (lf 6241820701))) (node (node (lf 9740205143286557491204) (lf 3424633) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637815461) (lf 116558836432926) (lf 15637815461) (lf 15637815461)) (node (lf 14430052551) (lf 747672307484590088) (lf 14430052551) (lf 14430052551)) (node (lf 15638241477) (lf 7674593222366639472676) (lf 15638241477) (lf 15638241477))) (node (node (lf 5436219425) (lf 783720904101576748) (lf 5436219425) (lf 5436219425)) (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 1062926485121400844) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 8707800060372300988486) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715326495144419672198) (lf 1144030862041055299) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 738675560167014408) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 9076473705580984451092) (lf 134705007206597) (lf 134705007206597)) (lf 3195139))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 4362346521) (lf 7822284264148849655836) (lf 4362346521) (lf 4362346521)) (node (lf 12953575599) (lf 891809493645049904) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 1107975676205760544) (lf 6376054815) (lf 6376054815))) (node (node (lf 3020136461) (lf 878307490654584856) (lf 3020136461) (lf 3020136461)) (node (lf 11745468587) (lf 7822320301741961707564) (lf 11745468587) (lf 11745468587)) (node (lf 12101424440460528091144) (lf 7231916385199915925512) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6912794663) (lf 7674737337554715590692) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 7896125297933001785398) (lf 12953460911) (lf 12953460911)) (node (lf 16040681615) (lf 9076842996352382992396) (lf 16040681615) (lf 16040681615)) (node (lf 8523800631) (lf 9076897092324469669996) (lf 8523800631) (lf 8523800631))) (node (node (lf 31338296188937) (lf 7084261376612771282968) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639449) (lf 747682759690207244) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 7231952420594004721684) (lf 14430036119) (lf 14430036119)) (lf 3195157))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 123155772080156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389105) (lf 1044949473161969744) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321425) (lf 882806686598234144) (lf 15101321425) (lf 15101321425))) (node (node (lf 918828892453707908) (lf 864780749122306076) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90673421238059478307602444) (lf 8264952088618760306734) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 7674737322161552801800) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 9076861025044543668262) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339626117) (lf 918839888039215168) (lf 99516339626117) (lf 99516339626117)) (node (lf 33538930286629) (lf 123158187999296) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101206733) (lf 1062927584633028622) (lf 15101206733) (lf 15101206733)) (lf 974953)) (node (node (lf 253979) (lf 100065759117336) (lf 253979) (lf 253979)) (node (lf 499755) (lf 936833944174329870) (lf 499755) (lf 499755)) (node (lf 1008923978503880856) (lf 747680004065984534) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3440927))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 11745419399) (lf 7527091324072197799966) (lf 11745419399) (lf 11745419399)) (node (lf 46734412161093) (lf 5534689829625983565832) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1062958370958917664) (lf 1925283) (lf 1925283))) (node (node (lf 5435940877) (lf 810737553727979550) (lf 5435940877) (lf 5435940877)) (node (lf 8707709976289488437388) (lf 8265105211006091182126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827885064449117683724) (lf 6493893502061884063756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676909) (lf 9076689898154307928120) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517438318590189256710) (lf 13423108168) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 117661435084876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544200348022960848916) (lf 8560081961807954444302) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 15839494332)) (node (node (lf 990878240020267148) (lf 117657945423896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564827) (lf 96760244731931) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 8560027923010472411158) (lf 1827037) (lf 1827037)) (lf 3375405)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 2214846489) (lf 8264925057125391384604) (lf 2214846489) (lf 2214846489)) (node (lf 1548445) (lf 891802896575283236) (lf 1548445) (lf 1548445)) (node (lf 1843421) (lf 8707908120375079010326) (lf 1843421) (lf 1843421))) (node (node (lf 13490004101) (lf 3416479) (lf 13490004101) (lf 13490004101)) (node (lf 12416589961) (lf 9371954882630858309662) (lf 12416589961) (lf 12416589961)) (node (lf 8486466154191170060422) (lf 891787497707929608) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 7305703376888051138596) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090458612383752) (lf 878307491996762156) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 8781442908838841073806) (lf 116560312827956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 6493992581253686394892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16309182643) (lf 9076843028238220197958) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900678) (lf 15033172035) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 882790748243132424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 882786895388737556) (lf 1761367) (lf 1761367)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 7527172387765978988572) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 1098975076504469552) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 936839987327189024) (lf 17114603743) (lf 17114603743))) (node (node (lf 95118293049483) (lf 10939990040) (lf 95118293049483) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 7822338316140471222316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 8707655911099364409352) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 9002947946860493013028) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159878) (lf 6051207674188580175886) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 140204310421687)) (node (node (lf 10330428900450345582600) (lf 7379472332187444281368) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416639157) (lf 891797947766325260) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 9076680871163843870740) (lf 135804116164759) (lf 135804116164759)) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 7527046288075924013086) (lf 15369347237) (lf 15369347237)) (node (lf 106115624304816) (lf 630578716770140168) (lf 106115624304816) (lf 106115624304816)) (node (lf 106994141370981130044981282) (lf 1062950674377408544) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2080497671) (lf 918841536836894748) (lf 2080497671) (lf 2080497671)) (node (lf 130303739125925) (lf 7896026214343152943150) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012041) (lf 8560226073697495678984) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 9002893910262034235440) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822122132367603810436) (lf 963875879145463872) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 7896125307828606435400) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 6125057700878335901710) (lf 1728595) (lf 1728595)) (lf 958521)) (node (node (lf 1269907) (lf 105563317338136) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 85222083526676) (lf 516139) (lf 516139)) (node (lf 123159531028632) (lf 891795194289324054) (lf 123159531028632) (lf 123159531028632)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 9371765731446508404766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 7305577260705321746440) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1071971067906097184) (lf 1876069) (lf 1876069))) (node (node (lf 3288604687) (lf 878307491057238046) (lf 3288604687) (lf 3288604687)) (node (lf 61026184060943) (lf 9371954891426951331886) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724082885) (lf 6493920523659648335884) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493627318318) (lf 7674737355146901635140) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 100615582834835) (lf 1008918473160097859) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772796967) (lf 117661971955796) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916741) (lf 9076689875064563744782) (lf 14295916741) (lf 14295916741)) (lf 115457101795695841518534718)) (node (node (lf 1302559) (lf 6346391615862070296604) (lf 1302559) (lf 1302559)) (node (lf 855787295240175770) (lf 107756703186971) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827027) (lf 7305703369191469744150) (lf 1827027) (lf 1827027)) (lf 3408175)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 6509830175) (lf 98966515908636) (lf 6509830175) (lf 6509830175)) (node (lf 4362592287) (lf 792724804284579878) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 747687700647411744) (lf 14832803997) (lf 14832803997))) (node (node (lf 1006739467) (lf 734172511369134104) (lf 1006739467) (lf 1006739467)) (node (lf 828759099600830600) (lf 7379508371979579588652) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 40136939708425) (lf 1071931485487104008) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 9076590807967389319204) (lf 1892455) (lf 1892455))) (node (node (lf 5570224147) (lf 11543273516) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (node (lf 14966988999) (lf 7674638245168773726220) (lf 14966988999) (lf 14966988999)) (node (lf 16443662549) (lf 9076843033735778336848) (lf 16443662549) (lf 16443662549))) (node (node (lf 13745439023113) (lf 17046683715) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 1071941932593037320) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672278) (lf 1098959680723746836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 7896125283639350624284) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 891820488761327684) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 828759092217905184) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093893) (lf 734173611149213724) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926672416805) (lf 116559775957036) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012103) (lf 7674674271766769500168) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 9076843009546522525732) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 7896107289032050409536) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065127054) (lf 738668406630514702) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 135805189939383)) (node (node (lf 10268893321) (lf 95667712540696) (lf 10268893321) (lf 10268893321)) (node (lf 12416639129) (lf 698139315632504846) (lf 12416639129) (lf 12416639129)) (node (lf 14430150857) (lf 8560226080294565445652) (lf 14430150857) (lf 14430150857)) (lf 3375389))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 8264925058224903012382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 8707493781512778776584) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 891820483057057824) (lf 1876163) (lf 1876163))) (node (node (lf 11745222795) (lf 1008895937198424092) (lf 11745222795) (lf 11745222795)) (node (lf 103915728511117) (lf 8265006131814288850990) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925323) (lf 9003056017858387312648) (lf 1925323) (lf 1925323)) (node (lf 1071986469458493610) (lf 9076689893756261417008) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822230220957885309060) (lf 12886237248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 9371900862525073948744) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 7305649321597894688782) (lf 14295916691) (lf 14295916691)) (lf 1040507)) (node (node (lf 85835946946058649289785356) (lf 7896107267041817853976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1007667) (lf 882786899080019988) (lf 1007667) (lf 1007667)) (node (lf 1007709) (lf 1071939182068498454) (lf 1007709) (lf 1007709)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 12416589991) (lf 105563719991326) (lf 12416589991) (lf 12416589991)) (node (lf 8412670170696942895236) (lf 675614713043927048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 1108013059601661984) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288440841) (lf 963857187447791646) (lf 3288440841) (lf 3288440841)) (node (lf 91277957943850287122169894) (lf 100067638165556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871693) (lf 738667307118886924) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 9076689904751377694788) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171548823) (lf 1144026466477916236) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 123159664394326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 8707908115977032499214) (lf 117112149942421) (lf 117112149942421)) (lf 140203706269886)) (node (node (lf 86441664369572614550798358) (lf 7822131141761518780444) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 108859906113568) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 7305739397988488773654) (lf 1728667) (lf 1728667)) (lf 3375413)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 53328528777241) (lf 100066027552796) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228243487) (lf 1044926383417786406) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 891802890870751264) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476787339) (lf 774708756306296856) (lf 11476787339) (lf 11476787339)) (node (lf 1044936280432230536) (lf 7527136367765052981292) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874309) (lf 8707601867903835865096) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 8560118002699601379364) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161191059) (lf 864786790463569966) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 9371810780636921724982) (lf 4362477613) (lf 4362477613)) (node (lf 14966988943) (lf 7674737324360576057356) (lf 14966988943) (lf 14966988943)) (node (lf 16443416757) (lf 8781713156148537688168) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759301641) (lf 7379400274593406222360) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 698139315498287116) (lf 4362543159) (lf 4362543159)) (node (lf 14430134423) (lf 7674584206371291693076) (lf 14430134423) (lf 14430134423)) (lf 3375377))) (node (node (node (lf 4630814725) (lf 3440973) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 8265096193911231774748) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 1044942876092203076) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 1044931877552914464) (lf 1843297) (lf 1843297))) (node (node (lf 918820095354028164) (lf 878297595318222876) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 90671650296583557193433100) (lf 139649520484396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 7674728314962298044424) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 8560226090190170095654) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 12215148598) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 8265096213702441074752) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 882783596853854222) (lf 6510223437) (lf 6510223437)) (lf 1112522164304265398)) (node (node (lf 12416393365) (lf 98966247473176) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 747682759824424974) (lf 12953526425) (lf 12953526425)) (node (lf 15101239497) (lf 9076843000750429503508) (lf 15101239497) (lf 15101239497)) (lf 3490077))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912193109418018) (lf 8264952079822667284510) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630403) (lf 7674485120582419595272) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1098986069003108384) (lf 1892547) (lf 1892547))) (node (node (lf 783713206178758790) (lf 13087506460) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936768500368374268044) (lf 8265060175009817395246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 9076861008551869251592) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 8560172056890246201400) (lf 15906726093) (lf 15906726093))) (node (node (lf 47830836387863) (lf 918844280247222339) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 139651399532616) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 9076536752677232869390) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443613373)) (node (node (lf 85837127663780156267462668) (lf 8265060162915189489688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 738675561106538518) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 6789140491931134230550) (lf 680011) (lf 680011)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 15637880999) (lf 109961766567966) (lf 15637880999) (lf 15637880999)) (node (lf 47833655336967) (lf 7305586267904576503816) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564517) (lf 6494001601647080685604) (lf 7852564517) (lf 7852564517))) (node (node (lf 5436219405) (lf 10603749406) (lf 5436219405) (lf 5436219405)) (node (lf 97318524477583) (lf 105565196386356) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 882782497342226444) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 8707908145663846449220) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 1008922871206674499) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 698136016694919176) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803989) (lf 6789077440436839301140) (lf 14832803989) (lf 14832803989)) (lf 8523620417)) (node (node (lf 999886538786652302) (lf 9371657643955939688476) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 134150821412896) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 8707745990788493377558) (lf 6510321749) (lf 6510321749)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 2214846493) (lf 7895981168451274506268) (lf 2214846493) (lf 2214846493)) (node (lf 1548469) (lf 792723704772952100) (lf 1548469) (lf 1548469)) (node (lf 6241755165) (lf 8560226081394077073430) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268778631) (lf 3449251) (lf 10268778631) (lf 10268778631)) (node (lf 12416491657) (lf 117658348077086) (lf 12416491657) (lf 12416491657)) (node (lf 15503794375) (lf 792708304429383688) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 8560036937906308562980) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035244966473235529736) (lf 878297596391964716) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 131404458745999) (lf 9371846808334429126708) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 1071933684510359564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 9076734941847163109446) (lf 16443662515) (lf 16443662515))) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 747682759421771784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 747678904554356756) (lf 121510330671253) (lf 121510330671253)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 8265006121918684200988) (lf 6509830169) (lf 6509830169)) (node (lf 12953575583) (lf 936845489918836784) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 792724797103849504) (lf 8523603999) (lf 8523603999))) (node (node (lf 5167620109) (lf 918817891968114712) (lf 5167620109) (lf 5167620109)) (node (lf 11611234443) (lf 7896107278036934131756) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 7305703361494888349704) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 8560181053094384680996) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004465171) (lf 11678277678) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 8265060179407863906358) (lf 12953460909) (lf 12953460909)) (node (lf 14966907023) (lf 9076861010750892507148) (lf 14966907023) (lf 14966907023)) (lf 7986667575)) (node (node (lf 84626873552489231146975240) (lf 7379409281792660979736) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362543129) (lf 792718755963994124) (lf 4362543129) (lf 4362543129)) (node (lf 16577650839) (lf 7305739396888977145876) (lf 16577650839) (lf 16577650839)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 9371954881531346681884) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869299194305118384) (lf 1071971070926241872) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305041) (lf 891813885987192864) (lf 15101305041) (lf 15101305041))) (node (node (lf 1171471) (lf 864776894858919964) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 98967723868206) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077641) (lf 8560181037701221892104) (lf 15638077641) (lf 15638077641)) (node (lf 1925227) (lf 9076626843361478115376) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670533) (lf 918839882200670272) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339638464533) (lf 9371954901322555981888) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 1071934784021987342) (lf 15101206729) (lf 15101206729)) (lf 974905)) (node (node (lf 221203) (lf 9371765728147973521432) (lf 221203) (lf 221203)) (node (lf 499739) (lf 1044920335231418382) (lf 499739) (lf 499739)) (node (lf 123159665344664) (lf 792716001010778134) (lf 123159665344664) (lf 123159665344664)) (lf 3473695))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 15503581351) (lf 7896026205547059920926) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 666607513789169672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1098987168514752544) (lf 1990851) (lf 1990851))) (node (node (lf 2214715401) (lf 819744752982736926) (lf 2214715401) (lf 2214715401)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 7674485122781442850828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 8560226100085774745656) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546404981246148614) (lf 13422362691) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 123158993305676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509879316) (lf 9076590795872761413646) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 134156258083004)) (node (node (lf 990895282651873428) (lf 123155503644696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 96767425511456) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 9076536757075279380502) (lf 1810643) (lf 1810643)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 35736342749209) (lf 95667980976156) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 936838892849070116) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 9076843001849941131286) (lf 15101304989) (lf 15101304989))) (node (node (lf 13490135177) (lf 3359103) (lf 13490135177) (lf 13490135177)) (node (lf 15637881009) (lf 139648580960286) (lf 15637881009) (lf 15637881009)) (node (lf 1646665) (lf 936823494652723208) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 7674638258362913259556) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090458612367368) (lf 900827139401121836) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 8781505959783715651726) (lf 9371900851529957670964) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027415751) (lf 6789140486433576091660) (lf 14027415751) (lf 14027415751)) (node (lf 1108019665060905138) (lf 9076861042636729712710) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026205551422750854) (lf 15033983072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 891797947497889800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 891794094777696276) (lf 65426780905495) (lf 65426780905495)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 7822320292945868685340) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 1107982273275625499) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 1071947978161569824) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093899) (lf 10201096216) (lf 112710479093899) (lf 112710479093899)) (node (lf 1417261) (lf 7896125292435443646508) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 9076590792574226530312) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 9076734923155465437220) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801187861) (lf 954862082686738484) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 123157516910646) (lf 3557187603) (lf 3557187603)) (node (lf 999913480043151502) (lf 6493929531958414721038) (lf 999913480043151502) (lf 999913480043151502)) (lf 140204310323415)) (node (node (lf 84122774184073) (lf 8264916047727113371672) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 936833944040112140) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 8560181044298291658772) (lf 135804116066455) (lf 135804116066455)) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 94568603549726) (lf 12148056197) (lf 12148056197)) (node (lf 106115624272048) (lf 6493884492663606050824) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892581) (lf 1071957873766367264) (lf 1892581) (lf 1892581))) (node (node (lf 3154239495) (lf 954852741669879836) (lf 3154239495) (lf 3154239495)) (node (lf 130303739125901) (lf 8264961095818015064110) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 8707800026287440527368) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 9076680886557006659632) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309074) (lf 1008911880586788928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 112163608428616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 6493992582353198022670) (lf 5839167571) (lf 5839167571)) (lf 7852597305)) (node (node (lf 1269899) (lf 9371810764144247308312) (lf 1269899) (lf 1269899)) (node (lf 1007679) (lf 738675560972320788) (lf 1007679) (lf 1007679)) (node (lf 778333) (lf 936831191234117654) (lf 778333) (lf 778333)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 11879637157) (lf 7527136360068471586846) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167502018) (lf 8559955857719852957704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 1107999865461932064) (lf 7315726437) (lf 7315726437))) (node (node (lf 5436088335) (lf 918821190502998046) (lf 5436088335) (lf 5436088335)) (node (lf 34637770711055) (lf 139649654702126) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 7231790286609372577804) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718443) (lf 8560181070686570725444) (lf 17114718443) (lf 17114718443))) (node (node (lf 118207768879251) (lf 13691543628) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 123159530176596) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416787) (lf 8560226076996030562318) (lf 16443416787) (lf 16443416787)) (lf 140204243271902)) (node (node (lf 18144022421519) (lf 6641539521041959993372) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575925) (lf 107762541953056) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 8560081966206000955414) (lf 1827019) (lf 1827019)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 7084369465202851627036) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228309039) (lf 882796796832153638) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 792723697592205344) (lf 1810637) (lf 1810637))) (node (node (lf 9597722763) (lf 878287699444989976) (lf 9597722763) (lf 9597722763)) (node (lf 1044936280432230564) (lf 98967589650476) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874311) (lf 1107960283042938888) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 7231952429390097743908) (lf 7449944167) (lf 7449944167))) (node (node (lf 82814444134824463330082835) (lf 810743601377476654) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622125) (lf 7896071254737473241142) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730823) (lf 8560081960708442816524) (lf 16040730823) (lf 16040730823)) (node (lf 16443662517) (lf 8781713142954398154832) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301653) (lf 17047249022) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 1098963530357309448) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104419007622332438) (lf 1107966880112705556) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3408201) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 8265060165114212745244) (lf 1368227) (lf 1368227)) (node (lf 9371810785588483047582) (lf 936856480001851419) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2089183) (lf 882802288551657504) (lf 2089183) (lf 2089183))) (node (node (lf 112711552835717) (lf 711654507528044572) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416781) (lf 117659287601196) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512009) (lf 8560117987306438590472) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 9076861023945032040484) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 1144013272338382900) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 747675606019473422) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1144050111280365782)) (node (node (lf 12416393367) (lf 6715425574329711493144) (lf 12416393367) (lf 12416393367)) (node (lf 12953526453) (lf 698140415144149006) (lf 12953526453) (lf 12953526453)) (node (lf 14430150809) (lf 8707800032884510294036) (lf 14430150809) (lf 14430150809)) (lf 3391773))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 9076428662987640897544) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 936856480001851424) (lf 1876131) (lf 1876131))) (node (node (lf 10671480967) (lf 1008913529384468508) (lf 10671480967) (lf 10671480967)) (node (lf 130304007577741) (lf 105564793733166) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663115) (lf 9076842994153359736840) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 9076843016143592292400) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 117661166649416) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 7674584203072756809742) (lf 16309215443) (lf 16309215443)) (lf 1007731)) (node (node (lf 85837127537679366701088780) (lf 8265042148516679974936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 94905178124558540946620442) (lf 891797948303196180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 1107967979624333334) (lf 778323) (lf 778323)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 11879637129) (lf 9371810767442782191646) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172895966150788) (lf 6124994647185017716744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 1108015258624950304) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435924489) (lf 1008895937332641822) (lf 5435924489) (lf 5435924489)) (node (lf 91277957943850287122169870) (lf 9371765743541136310324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301381) (lf 747674506507845644) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 8560226106682844512324) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879239) (lf 1144026463994478659) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 139652339056726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 9076842997451894620174) (lf 134704470319253) (lf 134704470319253)) (lf 1148553160883421374)) (node (node (lf 86441664369572614550798350) (lf 7895918118056491204636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 114359611818016) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 8560117995003019984918) (lf 1663131) (lf 1663131)) (lf 3391797)))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 4362346525) (lf 9371765730346996776988) (lf 4362346525) (lf 4362346525)) (node (lf 8523341871) (lf 1071947981182058534) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 936838887815544864) (lf 8523620447) (lf 8523620447))) (node (node (lf 13624270987) (lf 783715955561054232) (lf 13624270987) (lf 13624270987)) (node (lf 1044936280432214152) (lf 8265006130714777223212) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120437257) (lf 9076536749378697986056) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 7305793448880598712356) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013723795) (lf 900827139535339566) (lf 12013723795) (lf 12013723795)) (node (lf 1369129474381430828) (lf 7896107283534492270646) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040730767) (lf 9076689873965052117004) (lf 16040730767) (lf 16040730767)) (node (lf 1103514964915290292) (lf 9003074085033454960744) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 18143619751945) (lf 7895909108658213191704) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825655833) (lf 666609718919331852) (lf 3825655833) (lf 3825655833)) (node (lf 14967038151) (lf 7231916391796985692180) (lf 14967038151) (lf 14967038151)) (lf 3408145))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338053) (lf 116558702215196) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362543137) (lf 936857584546742342) (lf 4362543137) (lf 4362543137)) (node (lf 6510338081) (lf 1071953475719790624) (lf 6510338081) (lf 6510338081))) (node (node (lf 918828891447050372) (lf 810737553593761820) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90673421238059478307651620) (lf 6715425586424339398702) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 8560172030501967134728) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258185) (lf 8707800042780114944038) (lf 7047258185) (lf 7047258185))) (node (node (lf 117108525703317) (lf 12214362166) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638579237) (lf 116561118134336) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223433) (lf 891790796242812942) (lf 6510223433) (lf 6510223433)) (lf 1144050110474928310)) (node (node (lf 12416393353) (lf 7084369463003828371480) (lf 12416393353) (lf 12416393353)) (node (lf 864792845495992472) (lf 792718756098211854) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101239449) (lf 9076861015148939018260) (lf 15101239449) (lf 15101239449)) (lf 3522845))) (node (node (node (lf 1543626759) (lf 3440987) (lf 1543626759) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 98966650126366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 8559928836122088685576) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1107993268392067104) (lf 1892515) (lf 1892515))) (node (node (lf 1006739465) (lf 1144000075715338268) (lf 1006739465) (lf 1006739465)) (node (lf 8707709976289488486564) (lf 112161863598126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 9076897037348888281096) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 9076680890955053170744) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447000599) (lf 918844288233209928) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 8265096220299510841420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 6494001589552452780046) (lf 1744981) (lf 1744981)) (lf 16376496348)) (node (node (lf 103914386137229) (lf 112160387203096) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 792718756635082774) (lf 1548443) (lf 1548443)) (node (lf 1007699) (lf 7231862349700968775702) (lf 1007699) (lf 1007699)) (lf 3260711))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 7896125284738862252062) (lf 15637733513) (lf 15637733513)) (node (lf 12027736542807803314182) (lf 8559964864919107715080) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778560549) (lf 6789149506826970382372) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288604681) (lf 13087522846) (lf 3288604681) (lf 3288604681)) (node (lf 131403519221927) (lf 7527172400960118521908) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 891789696731185164) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 9076843027138708570180) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 14227767363) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669479) (lf 698139315229851656) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 7305586274501646270484) (lf 16443416773) (lf 16443416773)) (lf 794689)) (node (node (lf 999903581552459926) (lf 6420241642551826022428) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559197) (lf 135247849324571) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 9076680872263355498518) (lf 6510321741) (lf 6510321741)) (lf 3359031))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342749213) (lf 8264916049926136627228) (lf 35736342749213) (lf 35736342749213)) (node (lf 12684992669) (lf 828752501791981604) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 8707800033984021921814) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490004103) (lf 3187075) (lf 13490004103) (lf 13490004103)) (node (lf 15637880997) (lf 9371909846634584522782) (lf 15637880997) (lf 15637880997)) (node (lf 15503909063) (lf 828737101985218568) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 6789194542823244169252) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389081661311385608) (lf 810742501865848876) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 7010555477762724118670) (lf 8265060178308352278580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 1098955282677235724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 8707908146763358076998) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 1144031961552699459) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 792718755695558664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 792714901499150356) (lf 134704470204565) (lf 134704470204565)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 53330676293657) (lf 105563585773596) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 1044931880975925296) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 828753594659684384) (lf 15101321431) (lf 15101321431))) (node (node (lf 5167751181) (lf 918841536568459288) (lf 5167751181) (lf 5167751181)) (node (lf 15772000427) (lf 109962706092076) (lf 15772000427) (lf 15772000427)) (node (lf 13490512069) (lf 7674638242969750470664) (lf 13490512069) (lf 13490512069)) (node (lf 16577798375) (lf 8560226089090658467876) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004497941) (lf 13087653934) (lf 29139004497941) (lf 29139004497941)) (node (lf 105564995961004) (lf 112162400469046) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040648847) (lf 666610812324053006) (lf 16040648847) (lf 16040648847)) (lf 69826975031351)) (node (node (lf 10330428900450345598996) (lf 8264852997332330070040) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11511056563710617616408) (lf 828747552983023628) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804116164807) (lf 8560117993903508357140) (lf 135804116164807) (lf 135804116164807)) (lf 3162391))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 139648446742556) (lf 12148121765) (lf 12148121765)) (node (lf 869299194305118384) (lf 1107999867945271376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958095056) (lf 936849882931986464) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 2080497675) (lf 878307490923020316) (lf 2080497675) (lf 2080497675)) (node (lf 97318390292621) (lf 9371756733043346669614) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399305) (lf 8707754990291166740488) (lf 14027399305) (lf 14027399305)) (node (lf 7449976939) (lf 7305793455477668479024) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136348821) (lf 918841539252813888) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864357) (lf 139650862661696) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 1098956382188863502) (lf 123709085556937) (lf 123709085556937)) (lf 7986815033)) (node (node (lf 1286299) (lf 7379562404179991855128) (lf 1286299) (lf 1286299)) (node (lf 1007677) (lf 1071941932995690510) (lf 1007677) (lf 1007677)) (node (lf 117661972889752) (lf 828744798566613014) (lf 117661972889752) (lf 117661972889752)) (lf 3490079))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 12282290311) (lf 8264961087021922041886) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 6789068426640514777096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 1107994367903711264) (lf 1990819) (lf 1990819))) (node (node (lf 3288457225) (lf 864780749256523806) (lf 3288457225) (lf 3288457225)) (node (lf 26941189316623) (lf 9371909855430677545006) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 8707502790911056789516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1067481769849749676) (lf 9076843020541638803512) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546408279781031942) (lf 13423370312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 9371954907919625748556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308434414017740820) (lf 8707745986390446866446) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089087)) (node (node (lf 990895282651873420) (lf 9371954879332323426328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 96765278027808) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 7305658333195195957270) (lf 1810635) (lf 1810635)) (lf 3457325)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 53328528793625) (lf 7379508363183486566428) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592311) (lf 1044925283906158628) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 9076861016248450646038) (lf 14832804045) (lf 14832804045))) (node (node (lf 900803497552822404) (lf 3383707) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15637815433) (lf 8264925065921484406828) (lf 15637815433) (lf 15637815433)) (node (lf 44535120453701) (lf 1044909887320227848) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 8560081973902582349860) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 1008900880973979692) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 117659824472116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730827) (lf 7674584201973245181964) (lf 16040730827) (lf 16040730827)) (node (lf 2007157) (lf 8707908152260916215888) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1144037459110920259) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 936833943771676680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 1044916484389994516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 109961632350236) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 1107982275759226928) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 1098969576328445984) (lf 1827031) (lf 1827031))) (node (node (lf 112711552835723) (lf 13087473688) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964965) (lf 8265060173910305767468) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 7231952413996934955016) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 8707908128071660404772) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980840614172431630340) (lf 1008905283517022260) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 9371954895824997842998) (lf 12282405043) (lf 12282405043)) (node (lf 1071971074081079438) (lf 6789077437138304417806) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 140204310323383)) (node (node (lf 101715094462613) (lf 94568200896536) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 1044920335097200652) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 8707754996888236507156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 6641611579735509680158) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115490054320) (lf 6789032397843495747592) (lf 106115490054320) (lf 106115490054320)) (node (lf 1925349) (lf 1098979471933243424) (lf 1925349) (lf 1925349))) (node (node (lf 3154370575) (lf 954848888547205148) (lf 3154370575) (lf 3154370575)) (node (lf 97318390243469) (lf 100067235512366) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679563) (lf 9076734907762302648328) (lf 1679563) (lf 1679563)) (node (lf 16040943819) (lf 8560181059691454447664) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230218758660702340) (lf 1008911876090257472) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593222676) (lf 9371864833728054919240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 6789140487533087719438) (lf 14430150867) (lf 14430150867)) (lf 860217)) (node (node (lf 1286173) (lf 7527172385566955733016) (lf 1286173) (lf 1286173)) (node (lf 417835) (lf 792718756500865044) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1044917583901622294) (lf 761939) (lf 761939)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 11208532105) (lf 7822284265248361283614) (lf 11208532105) (lf 11208532105)) (node (lf 7822338331541218279556) (lf 8707529810309797806088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 1062977062656868384) (lf 7852597349) (lf 7852597349))) (node (node (lf 5436219407) (lf 918841536971112478) (lf 5436219407) (lf 5436219407)) (node (lf 61026049777679) (lf 7084369478396991160372) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 675616912067182604) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 8707755023276515573828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421443301511) (lf 13690830915) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508519) (lf 9371954912317672259668) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916693) (lf 8707800029585975410702) (lf 14295916693) (lf 14295916693)) (lf 140204243271870)) (node (node (lf 52229017165847) (lf 7084261378811794538524) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362575917) (lf 107760394469408) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 9076590800270807924758) (lf 1826971) (lf 1826971)) (lf 3506479)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 2214830105) (lf 7896026204447548293148) (lf 2214830105) (lf 2214830105)) (node (lf 4228309023) (lf 891803996086911014) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 828752495148040224) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476770955) (lf 734173610880778264) (lf 11476770955) (lf 11476770955)) (node (lf 1044931881714614408) (lf 9371756731943835041836) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120453641) (lf 6493992579054663139336) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 7305739405685070168100) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 10134659219) (lf 10134659219)) (node (lf 3288719405) (lf 8265006136212335362102) (lf 3288719405) (lf 3288719405)) (node (lf 14027382927) (lf 9076590794773249785868) (lf 14027382927) (lf 14027382927)) (node (lf 16443547861) (lf 9003074071839315427408) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143619768329) (lf 5829873772398985314328) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825655861) (lf 1107970729612066824) (lf 3825655861) (lf 3825655861)) (node (lf 14430134471) (lf 6493992585651732906004) (lf 14430134471) (lf 14430134471)) (lf 3293449))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 112160655638556) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 936856485035114564) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 891809487940616224) (lf 1826975) (lf 1826975))) (node (node (lf 112711552966797) (lf 774708756574732316) (lf 112711552966797) (lf 112711552966797)) (node (lf 59927477723173) (lf 123156845821996) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 8707691939896383438856) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 8560081975002093977638) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670547) (lf 1144013269854871604) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308953267) (lf 7822338327135587500096) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 792711602964267022) (lf 1712209) (lf 1712209)) (lf 1144050111280365750)) (node (node (lf 101715094446217) (lf 7084360455804573614104) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 85221680873486) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101255881) (lf 9076734914359372414996) (lf 15101255881) (lf 15101255881)) (lf 3440925))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (node (lf 56628540203047) (lf 7084360459103108497438) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 639585916024897544) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1044942872669356064) (lf 1925351) (lf 1925351))) (node (node (lf 11745222791) (lf 10940022812) (lf 11745222791) (lf 11745222791)) (node (lf 130304812884133) (lf 7527172397661583638574) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 8781713103371979554824) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 9076861030542101807152) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 47830433718291) (lf 13087801408) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702591025317) (lf 9371909869724328706120) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 8560027918612425900046) (lf 14430134419) (lf 14430134419)) (lf 1007723)) (node (node (lf 85837127663781805736280084) (lf 109961363914776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564861) (lf 936833944576983060) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 6125057705276382412822) (lf 778315) (lf 778315)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 15637815463) (lf 7527172388865490616350) (lf 15637815463) (lf 15637815463)) (node (lf 1630279) (lf 6789077433839769534472) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1108016358136594464) (lf 7315693605) (lf 7315693605))) (node (node (lf 3288604685) (lf 1008893184392585246) (lf 3288604685) (lf 3288604685)) (node (lf 97318524510351) (lf 7896071253637961613364) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 792710503452639244) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 8707800059272789360708) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782161559) (lf 963886874261880899) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 139653010145376) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804037) (lf 9076861011850404134926) (lf 14832804037) (lf 14832804037)) (lf 1040481)) (node (node (lf 86441664369572064459407374) (lf 8264852999531353325596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094009373) (lf 127553751547936) (lf 4094009373) (lf 4094009373)) (node (lf 999920077649821850) (lf 7305793441184017317910) (lf 999920077649821850) (lf 999920077649821850)) (lf 3424565)))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 6509830173) (lf 7379562406379015110684) (lf 6509830173) (lf 6509830173)) (node (lf 8523341855) (lf 828759098861748272) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 1044925280483049504) (lf 6510338079) (lf 6510338079))) (node (node (lf 7453250302387237781643) (lf 819744752580083736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 105564659515436) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 7305658325498614562824) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 7674728330355460833316) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161207443) (lf 918841538044854318) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 109963377180726) (lf 11879702701) (lf 11879702701)) (node (lf 16040681671) (lf 8560226075896518934540) (lf 16040681671) (lf 16040681671)) (node (lf 2023543) (lf 9076861061328427384936) (lf 2023543) (lf 2023543))) (node (node (lf 31338296188949) (lf 8264843990133075312664) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953542169) (lf 85221546655756) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038103) (lf 7305703368091958116372) (lf 14967038103) (lf 14967038103)) (lf 3457297))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 117658213859356) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362477601) (lf 1044943975603830854) (lf 4362477601) (lf 4362477601)) (node (lf 6510223393) (lf 1098975073886666784) (lf 6510223393) (lf 6510223393))) (node (node (lf 918828892453707914) (lf 810733699330375708) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90673421184014633310388236) (lf 7084360467899201519662) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638012101) (lf 8707745983091911983112) (lf 15638012101) (lf 15638012101)) (node (lf 1621353597059760200) (lf 8707908129171172032550) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516071190661) (lf 1144014369366499382) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 117660629778496) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513262256791060552) (lf 936826793187606542) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 7986913385)) (node (node (lf 828746454143238280) (lf 7379517368183718068248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 882790748645785614) (lf 516157) (lf 516157)) (node (lf 15101141145) (lf 9076897043945958047764) (lf 15101141145) (lf 15101141145)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3473755) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 9371756724247253647390) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 8707502788712033533960) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 936857579513495584) (lf 1990891) (lf 1990891))) (node (node (lf 2214715405) (lf 774708756708950046) (lf 2214715405) (lf 2214715405)) (node (lf 8707655931444491223180) (lf 8265096203806836424750) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 639588115048153100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 7674737348549831868472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 954873077803057219) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 116561923440716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 6789194530728616263694) (lf 64327135043605) (lf 64327135043605)) (lf 16376496316)) (node (node (lf 121506572181645) (lf 8265096191712208519192) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564851) (lf 90170355646496) (lf 1564851) (lf 1564851)) (node (lf 679963) (lf 7305649325995941199894) (lf 679963) (lf 679963)) (lf 3309863))) (node (node (node (lf 1677795335) (lf 3539315) (lf 1677795335) (lf 1677795335)) (node (lf 12416589989) (lf 8265060166213724373022) (lf 12416589989) (lf 12416589989)) (node (lf 98531217821732469624815622) (lf 8707538817509052563464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 7231871364596804927524) (lf 15906709733) (lf 15906709733))) (node (node (lf 5436088329) (lf 1144003926154002462) (lf 5436088329) (lf 5436088329)) (node (lf 131403519221903) (lf 7822320306140008218676) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 936825693675978764) (lf 121509793800333) (lf 121509793800333)) (node (lf 111830139851395719213236274) (lf 9076861041537218084932) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118208171532423) (lf 14228676692) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 698140414741495816) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295802005) (lf 8559964871516177481748) (lf 14295802005) (lf 14295802005)) (lf 3162371)) (node (node (lf 999903581552459918) (lf 6641602571436743295004) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581245) (lf 135250333057056) (lf 1581245) (lf 1581245)) (node (lf 6510321693) (lf 7674737329858134196246) (lf 6510321693) (lf 6510321693)) (lf 3408183))))) (node (node (node (node (node (lf 1106053) (lf 3277113) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 94568469331996) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548461) (lf 882795697320525860) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 9076734915458884042774) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 15637717129) (lf 123155906297886) (lf 15637717129) (lf 15637717129)) (node (lf 15503777927) (lf 882780298318970888) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 7231916400593078714404) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090458612383756) (lf 819749701120606252) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 8781505959783715651750) (lf 112162266251316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 1107962482066194444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 9003056051943247773766) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 15033720928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 828747552714588168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 828743699054985236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 6510092321) (lf 9371810766343270563868) (lf 6510092321) (lf 6510092321)) (node (lf 12819292335) (lf 1071953478740197424) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 891803990382395424) (lf 1843423) (lf 1843423))) (node (node (lf 42334217805837) (lf 954846689523949592) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772016811) (lf 9371846803936382615596) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 8560081958509419560968) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 8707800041680603316260) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190542357) (lf 1144009973803499566) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 16040845455) (lf 675618011578810382) (lf 16040845455) (lf 16040845455)) (lf 140204310421719)) (node (node (lf 10330428900450345598984) (lf 86871619387416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115288719541) (lf 882790748511567884) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 8707745989688981749780) (lf 118211661586583) (lf 118211661586583)) (lf 3277079))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 7379472335485979164702) (lf 11611185285) (lf 11611185285)) (node (lf 106115624304824) (lf 5239505895649074839560) (lf 106115624304824) (lf 106115624304824)) (node (lf 876647) (lf 1044936275599491104) (lf 876647) (lf 876647))) (node (node (lf 3154239499) (lf 918820090991370268) (lf 3154239499) (lf 3154239499)) (node (lf 130304007577771) (lf 7379517380278345973806) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 9076689871766028861448) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 8560172052492199690288) (lf 16040960235) (lf 16040960235))) (node (node (lf 6641530511650192507012) (lf 954868679756505152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64325255864341) (lf 7822338331533634011208) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 1107963581577822222) (lf 123159329734856) (lf 123159329734856)) (lf 958569)) (node (node (lf 1302683) (lf 8265006119719660945432) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 698140415546802196) (lf 516147) (lf 516147)) (node (lf 123159665246360) (lf 882787994900365334) (lf 123159665246360) (lf 123159665246360)) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 15503646887) (lf 100066161770526) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115943859833552900) (lf 7231790284410349322248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1044949469739221024) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5435940873) (lf 864777994370547742) (lf 5435940873) (lf 5435940873)) (node (lf 61026184060967) (lf 123156980039726) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 666609712812425228) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 9076861034940148318264) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301523) (lf 954875276826345539) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 139651667968076) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509764628) (lf 9076680867865308987406) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8523800687)) (node (node (lf 8117414155484147122316) (lf 139648178307096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 101165472088096) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 7231916392896497319958) (lf 1810587) (lf 1810587)) (lf 3359023)))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1597573) (lf 1597573)) (node (lf 4362346527) (lf 8264952078723155656732) (lf 4362346527) (lf 4362346527)) (node (lf 4362592303) (lf 1071946881670430756) (lf 4362592303) (lf 4362592303)) (node (lf 1810645) (lf 9076897045045469675542) (lf 1810645) (lf 1810645))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 15637880969) (lf 95669054717996) (lf 15637880969) (lf 15637880969)) (node (lf 57729259987013) (lf 1062924286098145288) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 9002803831672416895012) (lf 15369543845) (lf 15369543845))) (node (node (lf 1543675923) (lf 11544059948) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415695) (lf 8560027917512914272268) (lf 14027415695) (lf 14027415695)) (node (lf 7852433461) (lf 9003056057440805912656) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143619768341) (lf 17046986878) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515577) (lf 1044920334828765192) (lf 1515577) (lf 1515577)) (node (lf 12617996332616565440534) (lf 1062930883167911956) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 7822338307344378200092) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 936849887965347896) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1107976775717404704) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049477) (lf 1143997876692082712) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 112161729380396) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 7305739390291907379208) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 8781695104366632828964) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657363) (lf 12080930868) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159822) (lf 9076473702282449567758) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 140204310192311)) (node (node (lf 10268893333) (lf 7379481339386699038744) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719513) (lf 1071941932861472780) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101255893) (lf 9076689878363098628116) (lf 15101255893) (lf 15101255893)) (lf 3522841))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 6715398556030482104350) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 7674476113383164837896) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1107986671322202144) (lf 1990885) (lf 1990885))) (node (node (lf 10671480971) (lf 963856087936163868) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577765) (lf 9371765740242601426990) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 8707908112678497615880) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 9002902917461288992816) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957683957892) (lf 1008913531800387648) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322573461) (lf 116561655005256) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 7231862345302922264590) (lf 16309199059) (lf 16309199059)) (lf 1693418338862825528)) (node (node (lf 18143888187405) (lf 7822320290746845429784) (lf 18143888187405) (lf 18143888187405)) (node (lf 417819) (lf 882790749048438804) (lf 417819) (lf 417819)) (node (lf 761931) (lf 1062931982679539734) (lf 761931) (lf 761931)) (lf 3260709))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 15637733541) (lf 8265006123018195828766) (lf 15637733541) (lf 15637733541)) (node (lf 8412634141899923931268) (lf 9076464691784659927048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1099005860212703264) (lf 7047258181) (lf 7047258181))) (node (node (lf 2214699017) (lf 954852741804097566) (lf 2214699017) (lf 2214699017)) (node (lf 91276186993368266130636814) (lf 8264961099116549947444) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 112713566560397) (lf 9076473701182937939980) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 9002902928456405270596) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985504407) (lf 13691805772) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633159703) (lf 139652204838996) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 9076734911060837531662) (lf 134704470319301) (lf 134704470319301)) (lf 140204243140798)) (node (node (lf 86440483642843358226989070) (lf 7526983236581629083676) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362575901) (lf 108862053597216) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 7231952421693516349462) (lf 1728715) (lf 1728715)) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 35736342732825) (lf 8264961085922410414108) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341879) (lf 936839992360697894) (lf 8523341879) (lf 8523341879)) (node (lf 1810589) (lf 882795691481792544) (lf 1810589) (lf 1810589))) (node (node (lf 13624254603) (lf 878288798956634136) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279761125512) (lf 100067101294636) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 7674584199774221926408) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 7674674287159932289060) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 4362477615) (lf 105565330604086) (lf 4362477615) (lf 4362477615)) (node (lf 16040845521) (lf 9076680866765797359628) (lf 16040845521) (lf 16040845521)) (node (lf 16443547829) (lf 9076861048134287851600) (lf 16443547829) (lf 16443547829))) (node (node (lf 31338296188951) (lf 7084252369413516525592) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737953558553) (lf 698136016963354636) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650899) (lf 7231862348601457147924) (lf 16577650899) (lf 16577650899)) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 9371864809538799108124) (lf 1466531) (lf 1466531)) (node (lf 35737953509409) (lf 936856482887630916) (lf 35737953509409) (lf 35737953509409)) (node (lf 17114587295) (lf 936845484885409824) (lf 17114587295) (lf 17114587295))) (node (node (lf 774704907278172292) (lf 783715955829489692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926403915789) (lf 9371954890327439704108) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 7305793433487435923464) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266164902) (lf 7674737338654227218470) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657349) (lf 864791188510081078) (lf 86321931657349) (lf 86321931657349)) (node (lf 8929043885775664726162) (lf 112163071557696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 828740400520101902) (lf 5436448841) (lf 5436448841)) (lf 1144050111280234678)) (node (node (lf 10268876937) (lf 7379508360984463310872) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 738675560569667598) (lf 12416622745) (lf 12416622745)) (node (lf 15101255833) (lf 8707908119275567382548) (lf 15101255833) (lf 15101255833)) (lf 3473693))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 7379508364282998194206) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1614019) (lf 6493893499862860808200) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1062957271447273504) (lf 1990887) (lf 1990887))) (node (node (lf 11745353871) (lf 10469531676) (lf 11745353871) (lf 11745353871)) (node (lf 130303739076749) (lf 109962840309806) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9003074032256896827400) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429720636300764741676) (lf 7305793459875714990136) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 30238650343447) (lf 1144019866924638272) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025301) (lf 123158724870216) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 9002749776382260445198) (lf 16309182611) (lf 16309182611)) (lf 16443613405)) (node (node (lf 85837127663781805736280076) (lf 9371846792941266337816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548467) (lf 85222217744406) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 6493992586751244533782) (lf 778267) (lf 778267)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3244399) (lf 13355901063) (lf 13355901063)) (node (lf 12416508041) (lf 7822320294045380313118) (lf 12416508041) (lf 12416508041)) (node (lf 56630687899719) (lf 7231799291609604079624) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564549) (lf 1108019656671526944) (lf 7852564549) (lf 7852564549))) (node (node (lf 5436088333) (lf 10940039198) (lf 5436088333) (lf 5436088333)) (node (lf 131403519221931) (lf 8265006135112823734324) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724033677) (lf 828739301008474124) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 9076734940747651481668) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488019) (lf 1008922875703066708) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 698134917183275016) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482325) (lf 675621310113693716) (lf 16443482325) (lf 16443482325)) (lf 1040449)) (node (node (lf 855771350710796430) (lf 86871887822876) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 130852286480416) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 8560172038198548529174) (lf 1810525) (lf 1810525)) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 53330676293661) (lf 7527136358968959959068) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575607) (lf 882802294390292528) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 1098968476816801824) (lf 8523604055) (lf 8523604055))) (node (node (lf 1155085) (lf 864780748853870616) (lf 1155085) (lf 1155085)) (node (lf 3154485291) (lf 7527172396562072010796) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 8707610875103090622472) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 8560172045895129923620) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 954858789453594670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 9371846809433940754486) (lf 106114751783085) (lf 106114751783085)) (node (lf 13624729743) (lf 9076734909961325903884) (lf 13624729743) (lf 13624729743)) (node (lf 8523800663) (lf 9076870070726705397868) (lf 8523800663) (lf 8523800663))) (node (node (lf 31337759285257) (lf 85772107743256) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 738675560435449868) (lf 4362543157) (lf 4362543157)) (node (lf 16577650887) (lf 8560081965106489327636) (lf 16577650887) (lf 16577650887)) (lf 3358995))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 9371909845535072895004) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 96716463925156082222497824) (lf 1071965573368102982) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 12986944728738600452128) (lf 1107982273275625504) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7527046286980775231620) (lf 819740898585133084) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307651596) (lf 7822230230848925761582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490495625) (lf 9076680864566774104072) (lf 13490495625) (lf 13490495625)) (node (lf 15638241481) (lf 9076843010646034153510) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136316053) (lf 900827140743299136) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 9371909865326282195008) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 1044913185855111182) (lf 14027432137) (lf 14027432137)) (lf 7986913337)) (node (node (lf 237595) (lf 8264961083723387158552) (lf 237595) (lf 237595)) (node (lf 499763) (lf 891797947900542990) (lf 499763) (lf 499763)) (node (lf 123159665344712) (lf 738672804677025814) (lf 123159665344712) (lf 123159665344712)) (lf 3408159))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 12282355879) (lf 7379517371482252951582) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 9076437670186895654920) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1044943972181000224) (lf 1925315) (lf 1925315))) (node (node (lf 3288457229) (lf 783715955963707422) (lf 3288457229) (lf 3288457229)) (node (lf 8707709974640019669132) (lf 116559910174766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 6051171644292049518604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 8560181064089500958776) (lf 15906676941) (lf 15906676941))) (node (node (lf 84022336846697872777953286) (lf 963880277192015939) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 8265105227498765598796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879364) (lf 7674638246268285353998) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16376365244)) (node (node (lf 846763051944411276) (lf 116558433779736) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564843) (lf 91269867290656) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 7674584207470803320854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326247))) (node (node (node (lf 4899151881) (lf 3252619) (lf 4899151881) (lf 4899151881)) (node (lf 11879620745) (lf 112160789856286) (lf 11879620745) (lf 11879620745)) (node (lf 12027736550504384708614) (lf 9076473698983914684424) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580645) (lf 7305658340891777351716) (lf 16443580645) (lf 16443580645))) (node (node (lf 5436219401) (lf 1144001175226966046) (lf 5436219401) (lf 5436219401)) (node (lf 131403384971407) (lf 8265042163909842763828) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 1044912086343483404) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 8560226107782356140102) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 1144030864524427348) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 85221278220296) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443416725) (lf 8707538824106122330132) (lf 16443416725) (lf 16443416725)) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 7084324429206577840156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 135248185573408) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 8560181045397803286550) (lf 6241820749) (lf 6241820749)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p29876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ce115810f03260dac12e907182c641be3ed836590f21e9a1b0c36507ae0d82836c6270c893e462178f90831312e434086c0830b06240098184a0d713342955069822a051a833c4c50c891f9643d87e4813714c4294809b01b141964368885104e408a831c29f05e541863478250a0bf15c42fa505d812602da0fec3db07aa18ac0fe505b819e008a134c429085a09a282cc9c9041e269a82bc427070541563328022a0a704540c150518c96193437b4a33814a28ca827c423088d1dfe3bf886c9d6f1a5c34c8eb6848308a401882b7048140de08a814ca05f40bc81b8ce301ea357a826c09301b1412e31685f4a093024c05d473b8dfe1c6a39bc7370cae1cea823c42308913d760e38f5d0be9411682289e30422269a822c20904462a1a821c2330d6609a27e9cfd3042a267c10189a69fa317842f2852883f718d40fd49a59fa22692820c3d907be40fe191844890270f4c40e88128fff220c3ff49c38e461c7c4e149a5a07e267410189a4a07f082410a89f4a07b40f481f82270422268281fd03d134a083c4e3503d8412088c1108a6e85470b6c17082a301713e4e2168f9283cb07140f2503b844e088c10e8996a07340e4110820f0436265281cd039132e080c4d05039841208544f6503781d203746885035812602e2819c1cb038a02e2818c5210be940be07580f702023382816c2350546008a815c36d04b940a63c8877f8efe409e413847aa04b005433350238d4211ee228847aa0431144032847ca03f0cb41f44c5b81d6316a80ec04b0291406e11986af0ccd406679d8790a02f04742cc8558a02b0f6c2fa50138c4e14aa3e5c7cb110e1e4a808c6bd04b6403e79d886c8fdf22143f7500d80ce14aa422c8831089402e37a80d90a55402622b84bf200f010423850058cce1c142fa5003897a1b02800ca4104062a1a440c3a307362c5a3c4c7891101118e227846299d700c401c8cea9fff1f247fec885104d3fee2f385f30a093fe611482409fef01a40464ff581de03f407d8d109af3066c0ca81a11af13fce033806d0a552f1e5e38b7d031e2dea5e3c19b032a2f1a7f8c6a30d813fbe227866f0932118a7f6c4cd0a093fae38085f49fd30d0c3388035048520163ea888510093f9e7f380f901be34f27f3ccdd01da33f27f2c7190ebd030631b84310ee102f605e800901813f8e29c8211020d3d062148f409fc318bc397876e9fbf070420a815703e13f7638a87110ccd3f6e0e381fa8b9f1094314876f0d560ff430487610d8e0542273c6291fb1138627085cf09cd3f6621287709faf16447eacf850f813f4e4cf820913ed3f46111821d042226527e7c6130ec1113626886330dd61dc41ef86d082a31d7c3b086ff0d0a199a0a5c14b00160542225c44d07aa112a3c1c04b08d91e0600287830f0113ae04b84eb01753dbe18f8f6e8f5b220c3d64fcd885e1dca7e5c68108d53ece02a805700b2014c02880ef01e23ecc69d8dc91c6a389c17c82751cbe3f2c3598e650e8a09c47214fcb84ea397c119827104d2390c1c087451cc93f2633882409f6703bc079805500a63ecc6e585151a4d3ece07880ef01e6015c02980511f6638dc69e8e2905f209d47c782711cce0e0472287451cd53ece077805700a601447d986b51f4311647d04fc788561db27e2c57f0b853f0e2cf84889f8315bc2c085f49f7f1bfc1be87389f7b0cb41c24fbb809605327dcc3471d513ede15583249f6b04540c3480790f2201a7d9c5151a653ec627985f49f5f115c118804d00453eb630685f49f57221c3d045a78a1614442d385f4978b2f142fa4fa99f4a21ba7d3c68f009a11ba411c85f10453e9644387ca9f471bfc39c4fa18b4212ac24447d3822e0fa23c3c7870fa502760e5809c9f3f028c0528a069f3b181c26685410a091ef612380228287050c3de4f9b846609a27ccc11503013cae3058f2a828722344304135828604d40114f979846145461041e38c22078a7cac38f08893e4e31a81c701ae07f27c1c1c51f053e4631986f50ee13e3e11986b504d13e061fe844890eb07147c047a390f21e8a3fcc87f10e91e363c687f89f1b182420187609f17221c4104f8990c22136446884c9f0f1ecc43147e391121f8a429c86710a53e163c488509ef307147bc4f838c2a3e061fd81e49eff208c42f87d08a13184c2844f2d8c2a3cb27bec7f511061ed27bcc6171ef13dee410888710dd3de620481e49eef0c847b64f7585420c1a7b9c6a50d813dc635587349edf0fe42214f6d8772110a7b5c3e3061d3da611a823707d13d9e20386e30ec53d962068f428f171e2c3ce81069ec720643d9c8890f653d861dd8e309ebf09141ff82d89ebb04740fd4f5b869620643f9c8890fe53d6622d845d0be93d5e2a585629eab152c2c8424d8166093416f4f53865a3d4615083ff07d13d3e2ac85f49e9b10047a5c1391e453d261078a788f1f1e3c42685909e8f088410d89989e8b07940f0840102992b1e207840d158d3d0e19483729e83071c0b781fa9e7f1a2c2384f3d8f923cee44287d49e73033469a48698efe21a432447eb90f61faa3f3c88d0fcd3cde08a80229e6b071c0fe4f33902e3cc644687bc8f8b219c3e2488b911a222a797c3b307ee110a796c1c5016a3cae20281e49e5306fc05081d71e4f041c792c7b311121e6a0f1c1c50276078a791c1c503c5) (ReplayFast.packedGroup 6 0x1a4c35e50af8e7a3aaa856c6ff0d16432a855c74d021942a639e8ea8a1231bd47e650899f46428a839ceab0e820436844810c8ae301dc2b84ea58ada17d2291c5230be916ae22c80770b561222253c06120e504360868ea50cfe42b2086c10d1d4a1a9c4de84a69a1b19fc360410d9d4a424464b828f1d4204348488c9700d63a0435080691bbe01442288ea51d2e1a7c3ef88151062343435290f49a1b3a5c7528d0d094e122c3608ea4a123043475084a709163a942488e9d20ca1e847548d9921221aa43528e811d561cfc74b90ab1d1641c48548ddea15b3aa43a48e968a6313342fa452d8a5a17ac298410d821a4226752828b211142ae1458ea490ef21fc43b50899d4a0a3c74582f585ea325a838c0590322043c4d75019836643a24d7c36f0b1641c4858410d9d423a944d7810d051a325a086cea1094e3a942488e9d0f42043480c4fb98af617123d0c6812155043675090af1d023a9425384911d3a1a0474b90ad00ca122c6cc819f2122196c3528eab20561f5c44387a12112115c023809308e2008c2ad857b021a3ee409650919d423a9484884a6937b122c36049afa15e42dc64b84a7091643cc85790b7192e26bc0d88e97094e122c75289bd217206c435285a30b8a171c30290f70dfe1c142c350f78e6643b63148644937b010404649afa15e42dc64b8e811d2e0194253848b1d4a377c34f87d7110e1e8487689af21e636624d7c67f1d521a0474e8193137a00dc4d750eda15e3a040328e971bbe1a7c3ef881510621a8422890ed21eb3aac2c5847ea1db129c2458f731d4943663198f58a16f01ec14850ab8afa42aa404c88d10120f4a857cea504f63a9435484a7192e42462488e9d1aa71a0480149af821e4242253cea5094e26bc85780731aa601b464b80e5216d430e35390c2a15f3a5c35384b10d82343633f90ae935f129c75289af051e3432869c425089134367528d0d094d42a603780e51aa5429611590a49a1b325c68689aea11b1bfc3994d0d8516434a4dec6810cfe436474e49af9a1a020c035806700d2377c74b84c9211a3a0474b8ddf06d6354c4de828d1d160b9487689ae9a1b3a8464b8e9700a2343403a8e81215a42a484c4d0da15a3a5c0288ddf1a1a43d47404d0d8332343287ac0712031438e33e90c4868f0d1c2ae812ca033438c6a94d0d8102406434fc36b2161129e75284a7192e343414785711bbe3a5c3538459096a12242c48fc31d5643cc6cc827b1d02018434f9072a1e706dc70dc03d011934362538c971d4a0a3c879828d1d163434264808c9a1b00ec68680f51c3543ce75090f30362377a75bc0651d6e42c2879ce9700c609ec740822b0d420dac75b825c8b9315fc2e44eb79d6e1f7a878c45708e143be30881e0a1db415c21383e306091fbe8268d528fab1fbc3ea50eb883e0e0c1eb84428f4b22143d244a7894e3a9286fc457008e437a874c5a306fa0612873c35721c315fc38d5099a1320202815c22b2055436e36286d6a1ab1c1c1f441fb83f64132253c4a700ae435474044a7894e422668680ef1c35129e86d8ea1094e438475590d51d0242242b88ddea1131a7c115836f04ba1f544428791211115c6353845921cd129e35384591816009401680291d3a366434084a708de11c427e84ef091215c482550e7896241ea872c6590cb6008a871c0e31c35438686d8fc31d41437e27f846ea1bb13f427785f4a1871a0486150dba1aa3a0402b82f51d1642641458e97215a42a404050d98aba3aa27e1c4590d4a12c47e150d78d3611ea86ac27521a73a2c17ac0fb1c350b1e17a82c701320aa2868c05908f5433e38183e8a19b17ac32250cb8b0a0d5c38d50c99b32066c70d50c78456015c815c69f2055431636386e4a187129c36050c1889e00b423250bf8d4e12c485ec67d0d813ed60d68fb4a1770aac37250ab88ae42aa85cc7431d5542de1458e8aa16b1ecc3df50b3854e0fa2855c04b215542c611586a104b942be3a48ea8a15b009401680291b323a742be84570d0242ae25e8470a153068470d50a585ca096a84dc82f2136096a84cc7971d6f2054418902285a30b4470d8eb72132038c24b8d5300e63a8275bce1b05a23adc84ccc9700ce354c0748e8b21163aa43a590a49d6f386c02880e31aa601c40398eb71d42409e813888510da1af2843c4310c6e3f6a832c007002e1a2c2bd847085a3014474e9065192e00b424e8e1b01c6354c038807300de3adc7508ddf2132065484342c585a20b141f450a79f1620a2852c2891d2d428e3a38ea8a143001c009906f8afe0d5c0a6415f8456065c1b5815f20de0972832ce9d00da3a840358e811d6e0144832509f8e823aaa84ec7370e721aac273509b90be1f72832c48f20ca426624786bca12f197437b4ea7800e00443358ea68b3b0b4c2ce4ea79d4e19bc1698e9d0b3b13fc05d45998b3a16642fa50959ffa21b2849c2e704b542461a3812ca00f11642549006a11f172424085c2a11b065c70d508b8d1615ec8044f3f88ae3cfa844c081105b065470d436586de41d2013c02b004e34320b0c45108fa05841b2882ca10f21c4842c0812107217c3ca438b8d6201b4244438987120f741c55081807641227f4c2291fd141d61159074a0ff061c005808ca0fb198c32b907b8b42122283cc00b000e060283bc007030541d634c806104b9)) (q (ReplayFast.packedGroup 6 0x3872848c63503f135666ac8d550e8a3532844cdd903d6385283fc36b06da378a83ec0691105337e66f8026a023009c794803b19bf337c69880e119e13dee7bd906ea01f403c8374e9ba0223a8c24c8e9aa0f741bc337803710de3e2c232507580ba432a839c69904b541be33786bca0c31ab4244505f9aaa124c6a850239aaa12646a7501789b63fba808c493091a3a7a7b2c05f1ec93d167a28eaa9fc31d147104fcb822a220a7e4c5e90bde14aa7dace1d092638627d3c62b1e693e8e30581e099bf03ac07b8cde9f43181c3224f659d561a841728f4590621f7c12d4f2980d206c404649af8e8a3a42446c5c50b8e181483648898c4e41aa442c63508623cd2441c183030e10a443fc6351e6921f635a848890f703ac0808d4a90d71a9c24448219eb220822c0c4a90b01057e34c815e90cf01bc83f485f838a3d1242ec3f51e511e9e34c87a690b719ac35e47ef8d561fba42cc69b2135215e03289ae85c3115c1704849837241ba34fc0650d3d20761148fc88b9f173c27341d5837e07520f7c1c103dd07ce0e081f2847f08a411f42438452090a0ebc1bf03ad07660df81d883a306fc0e841d3837e074a233c44f08cd0e461c88f6483eb07040fa41f1838207c212bc22b04ad11f6228847c84b708ac12d4259845609623b4c7510ed111fe228847e9007207440147c7903a1f1a3ddc81d0f751ebe40e87ae902b219c4244797902a1e5a3c2c85f0f0920be42f882e907721ec41d479d90f61e723fac8830fe92036444880c8efb22243be4837911220da407c88d101d044e44681128ff722343fd483f90fe20fa002c88500091bf643e86fc8c9321ac32445df90b6177a408c85d0bbd203e42b85de901b21642ef43d390220f4a405c80d07a51e7e40783d28efb202c1e941138f3e044a002c77d00091e163c280049f1f07148774f6f837242827b3c07720f93d4e03290b0871711641c54269846609a27a7c23120c1090633a82409e57117480b4eab80ca408a675c03519d51e0e22b87829d5310847b74ea788ae3f2a750c0771f413a760e28f2a823f072408f42a9846a0aa20efc1c503bd07860e281e083cf07140f3425184620942236c45708d911ce22b8472891311642444337846e0cda2acc45d0ab107e60e381f883ff071c0ff41f7838e07da237c45708dd11ae22b846a9d2f18cc84845ab8d6216aa0b0c23502c13a2e2158fe09d0301e47c74ddf88ae3e9a35dc6131ecd11c602f80651a910b8627b846e82cf0f8c1ef8384804f009c750847100ca1aec740410d82ce008a013c0271bbe043216ec2dd07b20b822c0c04108b21a2c803846f0b0215bc2984ddfa13e366625984590b3e0e2a64bc5e10bca14aa605c68721bd221e2138f528f731ee41e98867102121e619c814c8fbf20543ef44719d42009c0868471091e3a7484590a290e7133428344719d4204348518027211611c474e47a784561e9a238c10d0cde1a5c23886bc8f4f0b9c8084795a01e1af2238c47102191aee8558277004d11c634b877e85eb17bc2d642d1899a14a2013cc97021a000c245849d092e3a747508457004e014402b80551d02377c35a907a804f325c0868003093a3a7422b84971d42122c6058873004e06e42be804b0f0611c4327864b0d163aa4168859f215d0b467a785c0804f21cc64b810d0006127474e8457092e3a8424580270366168403b84890d623aac7dc90a8804f325c6cc8873021a000c24b8ea105ea3a2c6ef810f03220b442c4859f1d56009c0b187a710f21f6c83a879485a3325c001810d093a3a7424b8ea109161aec8398457021a1ac4168848890e7000c2458c97021a127474e84971d4221cc74b48439112210a439c457021a1d2c3a28ea91d5641942cf86b1091120b67b1843e90433fac2fa811d0ab11fbe84b87328b07160c82f402786de1e52001c10d004e43a4001402785ea3a2c64b90ab004e015c3cac2711d01097611582ed04b5009e086909f04ba000c4168ddf00ee42ac64b86b106fa4324013425d800620b46ef80772156325c08687930f2a1fbc443885f1d0220843ee822b0d3209741b38fb51b3200a483980771f6a366408686b10b563e8c2528ea91d3a19b42ae8465889e1192416cea71d56325c8558873021a1cf4754882d0102009c01486570c96439c6cc4ea7992e21cc00186b1105a009a439c003021a1e5c3ca881510be21cc3ee87ef1d021a641b290751d560d9c3588fa31d52209e33686bc8fdf435c85540278006116417a8e8b192e0434040802d004e3a742528ea709110b1e115825c8007043484480030b46427a001cddf192e3a8402c90ab021a1a5c22890890b1211f4417885f0fba435c740822b04b620b400141618d960b1a001c2e3021a1a5c2288c9700b211f441388850f220204001802702c243ec0f480cd0fdd435e17a82711d1542b620183e8a11341cc85590ad06fa4224855901906fa030439b50c99f6a432284dc22b21ae0bb484d50ad9d42377c64b882d21f242ac64b8059021a020401680291d3a366485690a2a11304343559088a0531a5c81450aba1563a5a87dc2f51d160434753cea705a143e664b80590f2e2054418810d21ef1a5c23d50f581a2008a849c22b21253d3e3038489002613343138f4e90a316342ef88511106216a874c59f213d432e34c90a4a173025c2fa50b78cde) (ReplayFast.packedGroup 6 0xe9466c848b092a124485043a58fb6201c785806d00760e9477381bb09660232403c3a51dce201c34b90ee900f0e9477390ef0fb600ec1d28ee7201e3b5487e8807002201ac0338ec11aea41d43eb8f3b1f4a21b44028f17098a0a0c7598e93091e3bf427b846d017615f41558dbb006a2072749d00f1daa43f4403806b1d82019c6ba879520e9201e3ed803b074a3b9c0dd808d21fa122c26284bf1e2e3bf44028e9320d221b23edc3a51dce09dc760900f1daa1f6c7068061051e3c7434c82831d66348c01882af103a1f2479d90a51aea096c1738f1f1f4a21bc87e85251e164204402c4930d791f6e69183a51dce403c76a8283051e09dc7598f1d1d8219c434c91050f923cec83a8d750fb603e478b47db898a440474a45c7883e3cba1d2c5c71e2e0e946ba900f01da3b521d2cfed09923dec8078ed500ce1f6c01d827b011a43cc73982871d8206340d88dbb086e3acc706834306d643fc40283a48fb7171c78b900f1daa03e469145c7a01e3b542e38067215235d22e3d00f1daa44247608fed09923dec2e385411bc643cc77e8dbb0e920a1c7908eb30cfe19ec36091030d4e1a8c3e48f0b1e3e3cec03290928b8f171c8658d748b8f403c76a91091d823fb42648f7b0a2a146c8798f0b1e3e36ec03282e704b61f6c3ee8807105e11fc2c485c7031a06c47398e0d086e0dac1d28343050e3aca884c27b1fd9441e3d287c8a14f135423d90a708c5437e86f8462a0d31f7c7604e93893221ec691906f10da3ff423d805f1d2635d27bdcfed1ef6441c78b4f7ba0d21a8434e8f7b1e15441e834900f1daa1a8434e8f0b1e3e14940768d74a20b00c41578ff8a20700dc1a18242a203019403481b1201e3b540468025007e00ec7598d23055e3fe43e48f3b1ffa3d4c1b388670b1211fa87fc06106d60b1a87ec66f0cda3bf48458f209d273a4c1368eb28bbf21142ef50d79f4a435a87dc54d209543e64128787048543be1478f1ca1d31f7c3e450df9f16435e43786bca197403c76a90a981d239ca850cf171dfa1a04170509b8ce21af2840c51b1e2d41fe28a8f16a0d309ec7605017807e0b72807c2891dce0a347f6c74d1e393dee2898f1e9d6f3e941ca82429d5f3e9412147cf8c6a3f6a3d1c7a30f9d3a962bf814c9d4704e42008e998c2a3c8a74ac5151e153a4e01c86710d7a21bc7c58fa508c63fe426a82ab210121e601c84650486156c43c4d0b8d32342a741c6a100ca0b9c7a24e7f9fda133473ec5e10a5139ee1808e1d8d5e3e6a43dcf7b1fc115e621483868aaf155c383811e858b15e4752415f82be0b14013827310f537861658ddd8d9635526edc7e50f3d1ba6196835a8d871b0c374415f858a09dc0af8ddb099238543a68e1c935f26bc7424ddb81d6009a6eac74d1d09355e2f685f30a5516162c284729aab02541544d5187f60fdc834487f884621fa6a7c4d91fdd352621583e89a5318243ad4d0f86ea061a238c421088d0b160af84c9004e0b142388d5501da3a32238c15f091612cc6878d491aa21a6423884bf2046353a687c02702be0b142598d0f01da39e2687c02709161a640768e891d5612fc7fe90171d0d342e8079074858b057c2458289058a342c7418e991ab212cc7514d0b82be342c144874d1cf5342e144848b0d3212fc3a68e930966417c74a42c582be122c1628d491aaa1a642598d5108e21dfc6ab4c9790da1f7e7fe8eaa858b057c24582c51bc2375434c84b31bba3aac7fe886d097e41bc6ed42c58512057c042808b0112122c6858d0f192e39f46068ea31d063a6402f8eab10b234a475b88311d5e0d9c1b687df030e0614758825b0032046c08e86ab058939f683f8e7f1cfa017c844c6972047408c23d507f9a521d3474a8e9320bf3aac811cffd202f21b483750118c6e3cd264bc4bf02bd0b161718c970c6a41ac2fa80bb0d9a0b1421886f69a1f12cc0af4d0b8512009c687874d01c2342a687c0e11a1d355e35e906f0cda353c8458d569fc300cc80b46778cee11927dace85032e384a43dc87b1a613a7e0ad847c9d370f541c64de380823536340846e82bf057c4464d298d321a847514a5f808201b4046415f9bc634c452f901102be009c694827310f534a66948d491aa206ec6ac8d4c9bc7297c0af90111bc6009c13980eb01da384a6f1c0270376378c0138e9b01d638546ac8e109d37009c0758dbe9c2f0fec7914de381d638626ecc42903ed35661b58eb694bf057c808802700da0e2c435887d037642446ac83891bb2297c0758dbf1c2a0dac7084dd9a112426c0758fe09b2f14bc2668a65812e02e22dfc32f023d057e0138a65202206dc0dd815f004e3a6c2968fc9192e365c2c3906d0b7d365e3518d0c82bf01b4435887d2046378c0af849901d63872532c02714ca365c82f8d31051a21ea6cbc06d10d6428266fc6a52119299666f868114ca42a266fca65004e03ac7da4a6599be00ec808802700da0e2c435887d20c21224848864b08de13bc29786270376422c1c48dd91b2e14ec0758a651c2a41fc7084d97a112426c0f590ca82bf39f402e8d971d3e385c749810f03d6057a6f1cde10932376a6eccde11bb21d146f150cb8e96387a864c62b03f142c63438872a15f161479f50ab80da21aa854cff10a59428e31b81fea14335540dd908b1a9a1d2c6ab509f981217d284dcde103d6))) (q (q (ReplayFast.packedGroup 6 0x47160e78be2a3870edc1ad51c18a36037c5de51bf81ea2dfa8decbef091e2fd2500c1c51402073c07c8bf2a36346c407f851b17553ece3e890831f6506263518188a37710e454e51b9a37201340208b80a3732e2401f8c06a36f14546214bd98392071c0c6819f032230145ec8379030146d602b8e92a3672ea428a91b181ca2e5a8d7c3db0bce1d8260dd1af05d20b9460d51af8be617b42f385f117720b9c5e251ad8396071c06c51aba1ae2072481c1c90396240c48080229fcb183c2018fe4a323089c8c851a9814e075a8d3c25f07620a62366c6cd0be946962fe9124a3473de40219164a34305e40be80228d1b0d64346519f8e261c5c333519d885218c40bf8fdaa337195c325871aa33317f410e9192a32f18c40b881f8a32b18c40b88fda85831a2c85090f10162079a15ec2c107820af217ac62d05ea14ca8c9c3f50142075a8c8c21d042227b28c7c21d118146367798cc909223bfa8c5c5970be9459630b9164a31318cc3b74f4987da0c4c7a451878c2e10243af51618c2e4582346c68d04a10c3630b8f4c84cb0ec4132829086130c341ef83089e930a7c15f4b5796ae3d24599472f8c1619120bac72f02e9059e12f8167060d46163058f4ca3071824876516588123c8a897c4091ef213e47e74b57a25e29e45ab91649e9710948bc42bb84720aea5abcaa523062d5c58083f704063d2c516518396ae0fc41dc81c108960c441908ad70406106414f8a2d07f6182c886917b075e027c5ac8b1d0ea20ca483f86d322f9047e2aa811e9eef10847bb518187fa0eba8bfc3fb075d45f61fe8760a2f7182c1fd8f23084a06e4223517987ee0ed4223417582ea0e1a8bbc425088d45d63178fd8a2e71d7c3b091718d0a420684086e4a2df166c29950978cae425a8b6c11922d71c142ac516986f201d47cc516787ee111a8b2c9d5041229e28b1c6331fb120561fd84468fef0c8422445dd86961fc43fb8809102a17742b1516188121d828afc4cd0a05457620481e2a2b31f8c3f99158a2b718943225159857e0f341a551578d0a4312897d12f14f14556191844aa2a70914197835aa2a3112c1fc9138a25f44bc1078b32a2831824203862908561d843b787710db645028a7c24506b5453635486c090971a1c878478d8f1a212a7a5c60b1e95452e304875ea293182c74e8f23008602a40978022a28f1054310815d0e4607d48a2c37322871ffc3e051418d56054289fc7bb109544f61dc844aa25f44bc5abc21116ad44ee21283f9089244e67bc861705a61d8289bc24506b944d61fc831f223d44be897820314592c6e3908b1aa267020c14d512fa25e0c8c30583f91e4644c60dc844aa25f08244ea512d883e1122895c72106e544a63158f40a24f3fac38d5125824a0752891c3e305b544862ea84e2a23f1084224511d88420c2a88dc56b0be944663058e16a22f056c1b95115865220220ecc12b03b1444e41d87b6a2231ecc3d5510f84be0c12886c60b10e93f8e30581e4875f107c1d784469bcb0294066831503e63f8c64ec79d0f8531ce6f28c9d00ca018c6394c9d9bca32740308c789bcb015402b80591bc942b633d9104a15706ac8295069896a42aa752c115035e010c7524f378086053c0e281dd0be939ee0378f3699b31a8412d48278e360cb485647db80e239ea1d2c3a519b2209c3ed851b20d13ece7d980808f3f1a6402b90730f3e0b1a885c7e905e51e7e194841305e61fac3cf51098d32426a33bc6290edd15762ae8676a1fb1fc41a550818cba1c6a83fc8090fc20afa811c3390372052a413c3a521023362347c68f104d21e633d88789e4318c479a4f1f8e060cda78ec04708d93c5e33891049e171a3c02684729dfb1b3c1544eb3805a020274ac42b0edd383608c85589b771974326871a9aeb19c434990d72209348e2d084a510f9209e02690f08fb71f6c74a8d22900f142c2cdc59b0b2a17d23edc7db1e3a0e9466c88070916127c24b849d1e2e3c2c77e804709ee39cc6ef846d0cd2192c3458eb30ab615f47508f21005636ec70683490322043c096c12d0485201e4138f0b100e35d478f907e900f0e944038cd89ef70bb48394f1f874a3dec66c4e7389460b82413c3a519b2016478f87db1e3a1a4c413804720463bf2413cf1f074a336402c87db1e3a1a4c739882708f53b9e2be8782904f43f478b83a519b2016478f87db1e3a1a4c418882f0f2e21c48848081034206540cd8ee71c1a36ec08a8849104e3c82884c3a519b200ac0168eb31dfa440634784b705c143f61d280fd19b143be2ba85690a1e14642fa4ed58d26409a3edc3a519b21f6c76a80fb1ce5432e33d84631ff213541559048a15f1a0425c82e0a143012c85742e1808e0b8284cc83b1021424e33c91048a47147c2914e938d3a424a368c3450da11f6e1d28cd90fb63a4c69150758cf6118a368c6790485133e26786d08f470cb41c3412d8f4604b2807c1151fb53b0634e825a8fb70a2c773900f1e3e09d4760869d074a336402b82811d6600ac83a90a104b60bb46ba85151e161f6c84c50a98fbe1e42850c3a519b200ac3ee908301021f6c8508f0a8fb70e9466c87db0922011c77e50a1874a336428a9081900e35d283ac3a519b241a67bd8f16a01f0e9466c81a11ce53fb630487609ef703f47394e95874a3364749c0ef1ce5201e0718e728fb7) (ReplayFast.packedGroup 6 0xabc6068c05091e10e449f48c99192242245cc3e7038a0f8418391ad183622e448180a7123906d65d581cb03922e840118459235e1ef40a788bb0be60f9c1ed85ed07c20b641368baf123606d450091c0975f2ebc28d80df17852ebe22c85f307ce17b41f081b4923711641f383e118520c1c8d68c1b175e246a614c4590a3625945d7c48f01be2efa5d5c1cb03922e84011865f08b246bc3de814f14020f9c1ed81c7174e2ea437282d9050e2eb42479026974346bc1f383db046219848ec4a018d0e010425d8c2893fb46f45f541b5860e46b4299414f8f7a06d41198ba1029e2eac8d78baf0d8e17cc2f3850511760f9c0e483db039609dc13682d91ff627f401186510dc927f60138c2f07b607141f2803d17aa0d6c5008343014627f20a7c8bb01f2053a5d2cf7f08c52e7e33890d69733124c24c8c30829f1ef40da823317422e9c0e3827b04ee09b45d68ba5173e12640a78089204d053e01c866f093207240e281cb004611645d48697100a21bc7c58fa508ca090c7f4855b0672053c5cc4baf8f7a06d41198ba1117607240e2905f04ee09b462291db173e2eb45d78ba7174a00e43388499216e21bc7c58fa508ca090c7f4855b06722e6401e814ea3b722ec3de81b504662e8482f827704da03e4622cbab186a310c6208c2f004e35d42478c3b1b321d14622510988b214a282fc7bd04f606d27fdcbab055e009a452c8a5174d232621e843917cd06d646481b523b622ec8ef80f917512f4e2f985ed0bce17c45d482af213d23268ed88bb01f223225d0c1c90396115c02080229193476c45d80ed172d06d61ed83e7036a0b648ed87bd117646bc07c88c8928b123461c48c988ea17cc2f68ba1173e23247fd8945175a13047f88528928b124c476cc97221123264648ba70d0e010425f846e91931a842468e83175e438c82f8bac914b0abc60341b58f7a17cc0e485ed039608c401f802308b214ac8ed81cb03923ebc2f985e70a0a08c43de803f004606d445d80f9174e2e8424686a100ca072c0e380d905c63d120dac4590f7a0f6c0e283e1038e2ea461884db119223b45f781cf040208145e988a5128a06d422151e3846200fc01151df87ce0f840e581c701b2149418351db975622ec07a8bf2a3b30b6437251d7876e0a427f8c67d1fe146fe5ab8beaa04f2d5c5ce47bda3b2409c3de91dea37712dc8ed47bda3c60f9c8df83db23760b648eb82310392072c22c87bca3cb439436051e387b60f9c8dd82d9237e0f848d6826f060d475e2f985ed0a6546ee8dd91d71175478633e86e50caa1b028ddc8bb237e2ddc5c883e707c246ec1378307050a09bc5c182e7170e0f6c1f0844508722b4a8ddd1e117020abc13c8b8707b60f8422291baa3c32e041578b9107ce0f845c1830705ce2a3a8efc8bb175a03c45c7468d80921a328eecb5717e9474e1f383e10dee146c18251bfa37e22ec28d91d2a37f409c8d791bf171d47560e391cca37f1a8c8e851b39716123c5c451b1a362127424f8c34a3632e3424c8b88a04f476481388bb2362125c07891b2a363409c24588bb235e2ddc06f8b790a2a2e2c2478b890d0e13d4235857b21a31d1c5c95027917646fc8ec902701e243425d9c05300aa3a845d950bb89aa42ea868c8bb2362072c0e48faf174e1a4c85b91d510da2ea47fe90d0a36346c45d74f978d0e3e5a813d1d9117646fc0789026a3b715ec2355027973e19c48ea8ba90d2e016481351d9917647648df4c01860230021bcc3790535476607f80f11755475e07d80f11739475628a88bb23a703940788b96a39b2d5c5bf51bf917646fc5bb51c980ca1e9a8e3c74117293e5e27a90c4939b016423e48a18d8e406a44bc1c5038e224c44b82051141256e3438c28917722ec612895b174627347cb8b85093e125c8e44f97808200f460f8bcd091e12646108be3039e3e5c5dd8087038a071c8e28bdb031e07ac4ca51c58392071c2d08182939b22ec612895b239600945d185f3038a179c8e38041007e00f48e28c1f18062f3461185051fc2136c412878704863fa460e81bb139a04940448a28939b02244e651c7a38e2e8a8e5c66f0ce2307c0268c0292b7256c45d8c25235e30b460f81cb0392472c0118ba308b2308424791c5238d472e8d7895b185a307c45d8c25174647342478c210a2a472a8e6c23104660a548e2c1c7098a473282ac1c90396198c82a4c2d8d0e12dc614c4f508dd256e6118ba301ee2f8a45dcba30be607242f381cb185a22ec011845708b2307c6108c291846141426d848d12b613248e94c29985a43948e891ae917730b487291af23a20f6c1f3823105b2198461691af0cfa2e8c2f985e71176141437248bb8462300c1ed81c507ca1e8425e8bcd21e215ec61483630692471445d51d381e62e12872c1c903964392840c4d50ab60ce48404c2d97460f9c1f08c2d0d461aa418391ad23972f8c06e8bba985b46bc5d18c2d007a472a616d1af174630b401f91cb970a472c8e8c67d20e3130c3604c2d985a46bc33e804f09921b02616d1af0cfa0134020804b097a1b045e68b85038e1a4435486a70d4a30446108c2d00ae41c45ed91cf0b120a440d9907906ce3d4c3ee882f08fd473e0e483e107ca071c0c1818b03660e128e6cb5717c5472e0798c22a3933084611851501b62eea7d9cfb30481471e5c280ef17c5)) (q (ReplayFast.packedGroup 6 0x2ee60038bc501ca2ee260bc5ed07c21dc2607c6c70d46474c37a8bc097b31a847a240fba35e2ec4001825317aa03fc07d8bf297ab001c2f985ed23a21a8c5e7c533178b0f9c1f0830723592f06006800f07b6179c3638c390ded2ec6001893fa17e46ba3d2c67b22051e1e07f8c16895b1a9c33e84ad0d81058e35390bc80a71f243d28162800701ec8d781b50006122c6058c2f00a6125c24e91b1176230c2001c00300a7014c612477f867245c21a9c65d0dc9014e07d8bf4800706d403d91af038a072c3bf84590f0e014c012802d005600a448d8d7506a602fc5e082d70005014e3c3877f178a06d43bf878700a6116449f891b008e30d460f8bb181ca14545de493f836a1dfc3c38053127e46bc0e481cb179e3ebc5e080271886308c60b867117612f3e8ef8c1f01ca2ef25e0c6871ce524fe8d78d75000e40ca029c7870efe06d48d78053000e01cc6028bc080a71e1c3bf8bc500a619bc3c3877f036a01ec49f8c231766011414a4bb3980a46ba49fd1df01ca2ee449f8bb180ae1e9a029c7870efe11640da891b00862ecc072805317aa14545d84bb3984614545dd80e317c5014e5e284591236011435a80790cde46bc0e280e5127e2ecc349886f10e241ec7c58fa521062f647f98081017a014c1558515103a009a5e2c5250a262f0661180e517812ece85b893e80a7014c5d98bc0927f17cc2f685e70be246dc5e247878efe06d43c3893f008e2f3a5eccbd917bb04a41214bcfa35e071407f80e7183e2eec2928c270d2641bc4378f8b1f4a3ea462280bc9797039c8ef8bba977f1bfc333493f8f0e06d449f91af038a072c07f8c0e927f1dfc22c891b036a01ec8d781c50396209605f82d705291e1e3bf8459036a01ec8d78025005a00ac014891b06a612946054353980e2f3c34482d704a20d4c14c477f836a01ec8d781c70efe24fc3c38025005a00ac01488250a6a2efc27f8bdc977f07140e580bf05ae301c5e586870afa11ca412c07b235e07140e58d75017e0b5c0018c2d180d1e1e03d91af038a072c5df80ff0172301405b8ff305560b5c412878700053fce26a895b1ae92f7626591be977f46bc0038bdd1fe613545df8f8b12b603fc6ba4bdd808a001c1558bbf1f4a207407d8bdc977f2efc41480fb21ee2fba5dfc1cb038e016402b8053182a2efc18080d89fe7071405e493f927e30827d4c4d509f213fc6118fef183d31168d782ab05ae2074601493f80b246bc0e281cb188a46bc0e281cb127e02e4607cc05016e135427f8c2305560b5c60f8fef180620943c3c787103924fe34b81c5008a300c49f8047183e472c34b90a68eff06d48d7877f1842309c02c8c0f187f17cc2f68c050a51303e8e58ed4927f02f41558c088eff46bc0e280ff127e016434b877f188613e460280bd004a01141558c0f181320747ff847a8eff1a5c8d781c50efe35d481980bd004a011c02282ab180e19c48d5477f8d2e01643bf90b6927f46bc0e28c3f187613e4602893f017a00940228c310556302485b8fa9103935d627c84ff18693116012802d0056307c60184ff05ae02fa61cc1510bda0f843b7495b8cde118a251c4a312b530be612849d183d30a616984f90179306e0e78b7e929f07140e5894e972f038c0778b96981b30f42488c38928b251462042f98396071c17c80d8929f0b4c05b48d3929e081410988d2929f2314103894e980b13e48194945928a30f25e9c77516cd2ebe33e86e4855f07240e582ae975b0f6c2f386e50d0a1d7a5d5c1c90396197c33080229753019c6ab4ba78be617b47f9814e825b19e41a4812c8f971f2c7f44ba38d1646ea5d0cf3d1ff124fe02384f720652476248847a923707240e5823300f2008a485c5f30bda072c0e380d905fa14a2484c1c90396478a464c62303e522ee40c843e9173005c00a86c7000e0f6c2f38251233e1d7a452cb8b092646cc6168b8c89af135c40747bda3662e3a36ec1eb16fd06d60da814f0dba2e8c07780dd170a019c5dd46dd81f603d40748b7700ce2e5a0dac14f17c62e7406f80f1176a019c5bf414f829e1ef426291af0f7a053c50083db07ce229416c824721ca09241189055036a1b743338459050e22ec45c8964914b46bc3de814f140222ec0e483e1039622941188689007e0a1c128802308b23cbc46488b9917203d44fe48c9927e0c6448548a59176229407a91af0f7a053c5008beb11761ef40a791af140206d4452890907ce0f8406f88c8921313545ee8beb120700e433d8ba5215923265da91ad0a361454183827b237922965ce88bb038e2d5c46491ad114923268d787bd029e28041f383e112060c2c18385151191240e8d787bd029e28041f383e10a36144c18288c984f622e20dac8bb119206d48d680f5114b03a45cb41b5838e23245ab814f235e0f6c1f387bd036a00fc16c88a5218a280445d83e106160c1c28a827b01ea22e2464c14f235e0f6c1f387bd036a00fc16c88a5218a280445d83e1173a240c18583070a2a09ec4fe88c8920746b406f8bb491932fd45ce8bdd1aea2fda45ccba7175a123c5d448a5a35e1a141ed85e70ebd06d60e481cb036a0abe3288653004506d68d787bd07ce07241ed81cb1742008c32f81b5050e47620dacbab039607245d0802308b246bc3de814f140222ec1ed83e1036a431445c827704da111446488a517a6) (ReplayFast.packedGroup 6 0x23147c580330dca197434985ed07c2071c3b8874d0e822e1c5ca90190e661cd45be85890b3e0dec07d847d1715157601280490ab9234e012804b04860d245bd403389ea00ca462c86f03162e3c34991af0d7a41bc3388b89237230b245cc18b171e1a4c8d786690d0e1a243428b8917022e4c36e886f20dd1b7601c88b916f607147c58fa508ca1b44121855b20462e1a34ac5a1239d15762ae8b7a855f062c5c791c7055e1b7425282af03162e3c5c488c5171a122c8d786c70006234c34c86951705234e0c58b8f0cde000c8d7887b0d7a2ddc43782d31f162eb426a895b004a253a3cac79504b5231628986dc80672e2426a84f912b600cc5bb478783162e3c00191af05560b4c3c346dd97160abc24586dd17063aac0c58b8f17161a5c2458003105e21c435e88978e9a19c45c3885984fa2e023c3c2cf16ee2e04018881c8dbb062c5c780030d2b1d341388b86855f1a548d786c703162e3c8ea8513055e46ca34ad1af0d8e062c5c786950dba1d1c4b28961177e2e4a36ec18b171e46bc36391b1055e167c830906521a11a560c58b8f235e1a1486842af88ae0f6c2f388a5001a05420c5d1af0cfa062c35189bd000646bc33e818b05022e0435186c7127e2e2c34a8b831d5620a415790031711062e34a893f1716000c2f985ed0a661b741458b9517061a8403281c907c20f940e38b87070a40ac3ee882f08fe16242c58b7d00de062a36ec93f0be617b429980030d2a2e0c5c591af0cfa072c0e386a50dba03640378b7d0d82122c1458d59170d1b76352893f17161a545c18065235e19f417189bd17b11a5613a8002895b0dac221c6dd149d10de51480a1153d0abe01c8f8b1f4a41d45e584d505562eba07dc06100c63052001c0fb08b2000c3c3806d0966246c15790e512121b040b1c08d03760a4a001c0fb08b2000c8d781c5036a058c24584ab096212945c68b8f171219bc21b891b004a010c0228b7b170222e45c98685088621bc85b86bd17221a54363901b0dfe2e52221cf8b1f4a3fbc5e584d5055602f221bc4a5171212c45c7866f170a122c5c186991a1641bc5bc886d1e7614940398b830d32122c5c281c9038e2e443d382e700c209642408b7d06ce062a0b1c437000606d48d78c0b170a03ec0b18b8f23622dfc28a80e916f110de00191d48603167c5ca40fb800646bc0e3844301f60c040da8c0b23664732180c0fb088646bc0e38787086e12b40a78c0b10b22d5c5f18859029e46bc5dd830090b32e6461d848f186912b65d484378f0e2eca07dc437000646bc5c7878701f610dc0018b8f088646bc2f985ed201a071c0a78c0b128a4772221c4370be617b42458443097e13143c384ad184a30f442c8c190a5617cc2f68bb10a51216644b81cb038e01947b28bc310b2036244bc06b00ce30647b28bc28f0f001c01d814e895b12b48d781c503962ee45d344ad974e122c2f985ed0f0e4034180c1c5039602e426a80b7055617cc2f685e70be2071c180866f095a427c0138697100a21b45db904d0fbe300429443018be617b40e38c31180e1a5c33886bd10da2ef43ef904d18260c04294482580ca2f62256c03909591e1e6018c1f00721e1a221c437000646bc0e281cb036a2e2c5c788970996110c02384ff1049225e34b8003036a122c25b8897171122e62ae834921f1225e33791af09f2071460280bd008a0aac5c090d71795110e5c78b8b0d2e08cc24591af039207140e584cb08ae1a1c02384ff004611cc05f80510afa0aac16b8b7b170200d4604443780062f1426484bd17122e2c5c284c3091646bc33e8bcd17062f043638437050a2e0401c87df0f92207c5e590bb20e910de35191af0d8e000c26484bd17122e140da848b0cfa07241ed81c507c2072c0e38b8717aa2f3c11882d7008a22e40118b7f088610dc47488c511a608042de889697ab06d433e829104620b5c022825117aa467a5e6c003178a132425e8b89098606d424591af0cfa17cc2f6826f04f22f345e785290dfe1b1c80d8bd5970e2e141ed83e1088a10e44aa4bcf970e2e0401c867b0be607241ed85ed07ca17c41ae8b930da21f4441184650aba156c79b8b7a979b09e42648003172a1d0c5c34bc5a35e19f48a691af1fe206d48d78bc5000e30fa5decc3501da2ef25dbc02701da2eda5e5c0390cf63fe25e2c003235e2f140a78c0b179600ec5ea8bc0979746bc33e91e4978b17cc2f68b85179e17cc2f680670a652f065c58b8d17222e245c1848d1d052ece5d981b4977707140e58bb985ae02da5d8c1cb038e0c0403880d88007000c0da91af038a072c05c86e3016d265600b90248f0f46bc0e281cb017202dc26a82ab05ae300c33d84ad88c63dfc7fc40fb980a06d2001c003235e001c0a7804701f6307c3c38491093630842568c228f0f001c0a7804301f62f340228c03008e307c01280030f0e30844ca8279183a087c02a857117b5265607d87871842001c00191af095a2f2c6114787800e053c02180fb179a01146018047183e00948d7800300b2087c60e827918221e1c3518bc110b30b8c5ec47879822309c5e288591775087e3d2819f210a1f4207dd1af00062ec407d87870be617b45dc85288427087c1098994932f081c4cb4bb98d5247423c3c00301f61aa45d891af0be617b45e0830123a214aa07dc0fb235e000c5dc8c0f0f0d)))) (q (q (q (ReplayFast.packedGroup 6 0x20125c5c4991a150b0634582c08f7b13343de4b898c323d52019c6790065247602c891c82eb10ac0ba4265810609925c3c2192349016e02d91b2970b101c89c4b8387e644925c0c3ff226d2df602b8f7a96f7046c687459d808e16720e1c05d2149044e0e181128dfb1d4c37e4263863a098a462c3f5118914be313852e8a63181c2984b79807241d25bbc06519b1293e03b91c494530ff48bb41ad835a45a24dec0692155253e03b8d22928b108c7d3493f87f6078a48dc63501ad09463448250822f0d3c08b42cf8d160b3a43ec3fd1fd901e603c887c921318dc060860d1e821aac39c48e989ea13a480a876091a7108c8ca4263885e1bc41318f74918b180c8d448b98c0620b48d448a583ca468c05d41359e4607940498134912f097c82b487b8c523a52297c4cd0a8214ba42cc3ed063210fa160c46b0c2a0b02408c601232512b630184ac81af10b406b81fe8b4b1ac42d284888f7b42c42824787880a45223a2c17f1bb11b767eb81f0821307cc64e81088d2b18840ac81f08d23109c887460d8c6e10c43b7458582de10a41c1455d87fe448c1ae4531899a150428344fb8a821912243c4870a5d12d63718fce895b028c0eb4487a09a01cc294444395ae0c5c59943e78862428a1b4c3cd081a0da421f43d1881a0c4c14f843f07a60da61b482ee84a3011416b8250879f13342fa84f30a5d0f0e27684fb0be90e361e883cf10210d961e283c31021045e08b8f1e8603015c83942f99f163e9443c42cf80961612157d0690c5a12d434090071bc618342a68530839700e433d84648317183426690fa81f701a408a81ab030d02fe5cb8b9d01b62ed202dc497093a30c2019c349048500be0328ed4804b062c5c78003112e00940c58b8f235e00cc00388a5005e19644628b910d56471a019c025171600bc325818b171e46bc0e483db07ca072c87280bf006646cc2478faf008e012c27a91b916ee2dec8dd8301172500ce01780bf000600945c5805b01f61a44019882908f500ce01786550c96062c5c791af1f163e9401987870dc902fe012802f0be617b429486ab017d03ee03282711705016e01780250caa192c32c86570be617b402d80fb203614ca07dc0251716016c5bc805f170e17cc2f68b831aae14cc012802f0caa192c0c58b8f235e1aac5ca902b0fae3e2c7d287871f2e1b943de803280b72e1c01790e5004a2e2c348818b171e000c0e581c701b20be41718b8300ca096c5ec87d72366123c7d2804b23723fa45bd4025805e121c01786b10d6a1a5401790e5004a1ab41f086b1172a1ad45c186550c96062c5c791af038a0f945be838d06de0d943eb8f8b1f4a1e1c37284d500b62de428a8b8d1fde28645c491b9009611a4338824316f604ac593405b97060dbc5c883e707c2071c06182ed061e110a017c18b171e0abc5c880fb091600bc5c491b10f7a113c28a8b791d422df42568b81045200e416786dd00b612242cf80bf8aba2e5202dc05b03162e3c34991af038a072c00380791ede2e0c5bd82ed021e096c3eb8fa50f021e1c0488b7709f202fa36ec4ad01f6062c01787bd0dba01e414b46dd970e00bc07d818b0f7a2e3c24584890b3e1d145ca42cf83162e3c5c982cf0e962e1a167cb93005e2e242568b81007203ec245818b171e46c43de851516f23a845be805b0cde0abc5c88693000607240e2827117060bb412d87d71f163e9440e824306720d245bd81b9059e051c2ad804308ce02945bb42cf839207140a48007059d12b6001827d01f6062c01787bd171e46c47508b7d0a2a2de41578b9100060f9c1f083e5038e2e1c1358b83061e0e0c17684ac8abb062c3a08b8e805f03ec245818b171e07240e5802f0ce219b45c08b9320ca3eba017c0fb0916062c5c7802f172615745c6849317164194244859f238d15768d7802f172611f627a8687237500be07d848b235e302c5bb845f07b60f94386802f2372012c0268b7b06030d8c1a481c518362842167c4890e7a0c02017c70d01f6122c8d78c0b16ee115c0c58b8f055e2e44349800307b60f94452884b0afa2dec017847d059e3d3c13e835e88fb2dec48d8b830e1a07241ed83e503962e041b18349125e090c01187c900a201cc79d887a81f7062c5c782af17221a4c8d781c9038a072c07d8b8d08fa22e45c9866d0d7a21bc7d2855d1712115c34386dd1702231446980231756235448788590dc9231634986bd10da3cec00380511daa2e2c48d8073170621ee12e8b788dbb062c5c786930d7a21b479d80030392072c7d7827d04d601445c38b831daa43fc5c5807716f915760c58b8f0d2619b435e886f1f1646bc36e887b17022ddc2ae8bba9173062c5c78b910d262e3423e88b9171221ec8378b7710de3e2c7d288e9118a2e02474c1c503961a340228b7b017e00dc26a8fee918b062c5c7866f235e1a1401c8fef08ca420412148b99172231223ec18b171e000c23e91ae918b15ec0e483db038a0f940e590a120ca28b45a78b7b1f5e04ac0938b012386275245cc5f30bda1294294485989fe02845bb40fb83162e3c1578b910d26000c8d780fb08fb0b3c3c38b9f170103ee1578b9103162e3c00191af038e23147c5803301f620bc438847d172619b43a58b8716fe2d5c25b8b890dba216223ec8b903162e3c34991bb20de2e2207dd1af055e2e4445c818b171e) (ReplayFast.packedGroup 6 0x3f5c61acc35057d3fce03781809fe31aa47cd4be38c6207fa4d5c42322f126760b78ff11356288c09f8a8d133a0e8c1928e3093573fc40b784030e321c4c38b8325135602847f98b9f168230647188be319ea307c05e842b104e37747e74b9fa04a2d024d5c16f064a2a6c09f8c19173e26aa806d04d000e41727f8ca29201a3fc280cc6012031136626c8b78a033049c2b3500d8846459a803c41308362cb27fdc6351e813fc6573871902de0d845438a4116ea2d6c3df87b31ce53f5e1fa881114713d8e7a7916295131c8c2a5815d0b21221e18a8ab486c3106420d8a8885431ec420d8f3116b505be150918707fe09141b0816f1fe10d861508361200e3d8c81282a10c2e07141ff842b1ed243644434f63a00e30647fd82a1183e2e147184b938c6e3d62443c32d07fe40642158c3e8ee71a8c3b9436186ae4592150ca411fca408c18e8003110e0ffc150824505b2401c5c986bb1ff63f5c3da87ad06c20e3c4f18b2b1ec606940ab8f93150d0d861228b8106c20cbc80650239fca401c60c83ef17261aec7fd8fd70f6620648118b81065a4042806c04302912e4e8068b9302df1b6c38b87131f2e05bc5a050258eee2dd20b7c77702de2dd2806cb930dc61c647fd8f971682306480650238752404280dc4e30bb2158a5c9c24507fe3fc425a8b92a03310ac1968717233e2ee45d44b93a00e1c647fd8b932019404660f8c01087d403657389e31482103c1d183ef105a3f5a803cf971681400e3918fff8a961b7631086dc9ff73e5c7f9c13f16813fc6150831d05b53d3e3758f4e9fdb44440d44faf8c023eba7ebc3ef1fae180451c4fe7a09a001c81a4b39a2ca0d5c8c349c7938e288c1ab87191b0a049c59c416d82da42427ebc3ef14720754256812713b13ece30083ef1f5f049c0ea4fa98c1a030431b86ab14853e5e1d991549eff0d5c0f34f7b824e3d5a7bac00f004205227b1ca41024e2daa7a8c6330ee21dbc3758bb89e9f1bbc8cf4f4587fe1c5c370875c9e6f0f742234f338146074a04ec0a901393b5676a87c08a5b034c8484483890614b2660c48f19813c9e19683829e3f01fc0d34ed58f5a069a5e0c069178138ee7ed806f1e6905061ff8141015e077a6afce231a6a0bb471d4ce181a607da62bcc5719c203cc6af4ea18bc217942994e1d98ae312c0708ca48ee71a943b94dd9807602326bac00901b1343e2ac85f4985b1fec3d84c2380e201d46934c0f80d2061a2aec39b138d093e127855c977f01ac70e4ba984ce0e125cfc3a31c612dc60ab837296db054c7ed4b658c463f7a55bc0c120221b9c06182f293171f943e1498781a63cd21e0c82d03a10a761e0843e84c718b403c41758e3a1b9c3b4413f8eee04fa0b7c263130d04fe186813f1f222dd209fc98b053a2dd41d5832d080605d40b78ae7027e2dc454387bf176105be21581c702de0304490c3e907ce1b3c616429d93162dd452083ab065a05d420184b518320fbc14e8ae716e22a1c5b18bb1216a12b214ec3ef0856100c1d5832d038e1614060860d0c6e3da41f482530d661b9c367829d148609145c085f706b6467c090892103aa103c61182f093170edc4c54a439eb205424c5cdd9175237644c58fe5177e3e445968a43156e2db420683ef087e3d8c408413f8fc61ecc2018bbf156a290473980a11a1e1c6409f8b9e931737645b28b9316ea262c6ba82630db61b842178be7181d2d966ec8ba916ca3e445214ba99f220e645964b6587fe376425a8be71f220fbc5b28ba9105a12b274ac71d1d2d37666ec8c19180229041f78e950f6620646ba843e9d2b3f94739cab510222daa687c6130c1e343a5cfc76306c21b4c5cf4de58e462d7a6ecca4107fe306460084b51aea37626f1c0a31e4d37661f7843f10321ecc2568b629aeb0e645954d23887e21641f78a049a1f0fbc51c84ad10222ab2685c3ef0959336687d8b5e993b06cc7ed4c45890214b2608c2371821310e1ee835a987f0a941f44b5b8c462d6a086c16d0219306e60d8ae6987b10c40619010984b10ac612478b8f161f0a069c0d320b530ee20c81f281ab035487a4bb1819a10645d84c399e9230d63f287b69647285c2568b22986328242568ad8985f41340039048985b033c1544c278c6e3d02612c6330ee1308e3f387b0984304cc0a08022983f0e8c1cc89be94a3103c2088a50983b1b1c16d4c1b819a2a1a60cc31715cd30561f183d906b9304e7ed8f5d030d1c2e198870a930f261c4c5866698230cbc0114c0f87fe3d447b483310ccd2ee63968bb8951b0c5c18c8a8c9803103c6004c0983ca3c8c0219048980f091414a4c059fce33d471b80e11a6930062068aca97b703cc67a4bd986620fa25adc0cd03e528e651c84ad16b52f56327864b0e710b7e16f8362979f116c8844bcd9e6610fa5e2c04708e52f0e319876a9783019c1f34bbf86322ad25c9c3ff06220c5c573824517252ef631b84310ee52eee378866697731ca433341358c2204d25dbc37d1fb52ece1218f3d058d2ec631081f2975f03340ab81ee975b1bb42674bab88520fa25d4c40f081a2ba44438b2c974f057431081f085bf0f8c16f4b9f84720af22bcc32d0af12e662008f22972f091414d4b9385420b6a5c8c4191bc92426469890891d3184c474402f892600ba42dc69910b500c60188fb2971b124c76a48058d2e)) (q (ReplayFast.packedGroup 6 0x1ecc2568fdb02a605c46f28372872312d415d418b87e618dc21881c7027e22147ed815303164044595881907221c743918bbd0a421ecc1f984ad1472183c66c418b886218dc71d81c70d76184c57483bb099a304c2fa818b156e225c6c340ad95ce103c0564b6b8862071c7b48c3d0ec102b61f98311073e10fc40c87b303aa12b45b580ad16c53db658a8b40815b10c40e380ac9bb70fe481f4ce187260dca61ec6db1f512c564438af705751fa621287e8960b104c88a4af787f20c8c8694887910e2e7a574cb0515d22bda582c39f072a2c5219ac3350709283e50780a316092f8600c800b01712ede00c80b8910f221c89a82ba910f2dd45208ae7110e0aec5db836116b61efc3d9813f16462d8c25683f3161d2ede4438a869647101c25a4a3987e6075451c4aef9fce33d2056cf690159221e4438b9e848f091c043829a8adf08c411982928aa330645a0450982563df2056c1c70c6a184c26685f51eb21aec37185510ade02b42844ab78ae6052a50bc14b024e361a504c3f9064644b2059c03b017102b605980ad02de33824eec4231ed9221e15d87f78646108c3f4c3f908910e4640b88190ff61ecc1c88b228f7305640d242bb85763fdc15d833f87fa0cf2091c60f0ebd044e0918112867b10843fb42bb956a2b9c3dc87e9064a290415d8be517c20a7c09f80a119ea403469a80cd14b229bc528833f103221644ee833c8fd3221c3f48a40910f221c57347e9827e2c3c3f48ae6940b04ac387834a8fd31ee450284250c661dc43738c1b0fd210645434a0596ea0a7c3dc8361156e1efc5ad8a868f731ee455a47e9853e2adc88547b98f720aec09f8325140a10c431b87e9141e2824511829f081e0e7c42c8e31102e22143f387fb01860bcc3738bbd0e3a2bbc1d88a1716da0e42577cbb707751fa609f87e9161d2ba61cc8aee8fd31fa45734acb873e10fa55bc0a10f660cfc2e891928fd328143dc82bb0fd10cf605083f5037e464c0e885d106791fa63f4840f16811fa606086e7053e028455b91930ba20cfc3f48c3d05e52ade14f84310f621f9c55b4a058f722e7a19ec343067a376c15c49dd87e2420244bc125025627723dcc3fd0f72071c2118f691ec6225c3068637148204fc1fe8b0f0846112405e8a0508460a2c1dc8cff1fb6278c3a381251a0a339c2d18fc48f731ee455a488f8dfe466c39a47b99482223c3dc90071596105c57447b9a0e6225c1dc8ae701420fd414f8b750ea206fc4f18b2b024a0ca43dc81d0912f0ff4827488f88460eb4348c3fd088d0cfe1fa81bf0f661f8c3be81d1060f0cfc15c4175883a188c190842104be0eb434887c5111e11141eb83d9070a05d41834691875a0c8420e86230e3207c40618153112e1a42851c3070762225e1f18896a0eb0eb483a499d933a1ed284fc333112d421617e83249dfb0bfc77e50818f621edc40487e5079a0cec15c50758642112a4dfc3a1072a26fa839c13f161d2b4620c8ad083ab0fcc300812b03a9417e01e8146974f10545d3505d82ba18841b9914303e13df67be834aa0b7006c00680b882f7100c59c8446827f04fc0bd8ff6a057039c641502593c62d945ba4ff79f222e7a0bdc3b302f52eee3a68cfe8ddb1bb45dd4e738d9214ca70ec0070291348e025835a9a23004400380ba983f007400780b69193188c20e81f08e331074464455d8aba1c625d2c3191c612ab62138a3387ee0e9c223455d983e15724e3d0791fed1c6660f8b1482f704fc1fb847082ef197432a873882df05ec0bb8022827f04fc1d4816f14663de409f8d111c3a0c9467a8a050c26100c3af8e1d02de0c9409f8d11205628cc7bc838f0e32271c6008d2310321ecc7398a40946704fc59c813f1c3a05bc1928d11017a28cc641861309aa100c19c8fcf0ebe13fc27c83551c6638dc709802d0cf6126c5d28242946705bc05e902b146600ec82e80b70022025c04686330a7e12cc2954a3382de38741928e1d205605bc09f8d11167228cc05e8a0519e928ce59c84030c261d7c81289c6940b28cc50280a315593bf604c8efca0570edc09f4e1d876604fa688c3b30575315e70e8c5701b6039c68850278c2e07148b08fa90d8e03027b1c6131f9e1b647d44a33814228ca6eecbc101192eae3919116965b15542fa49878c6a3d644c34ad19e621f9c0f782ef02a6094c1c14a9b8f8226763d681a4869f1c340908f56855318b4243413f855205bc192899d230e458454d82bb080207147bc8ddd168204fc8b28e31069e352460f4a9b85522a6c8128b4295371ddc1548b40951b10a41c2478989a602ea3a7c32d17550aee5468a9b15a10aa64ce8401038a185c8c382a9084a3da486c8f6285532674200904f150e05bc5738887133a461c389870d22c21a1436986171e9a3f94200904f038a2ad48138f6905760cb44138ddd0d960aa40f38011003a199c1338f27070a1cc482942bb86c20a7c4f180cd165a2cac3df87c30f821f8c3f587ad0ffe1e24177825316ea0e6c0ab829f0e421d3c1b981a70d720efc03d82bb052d409e4f180cd083e2cac0ab839b1ef234dc6e2806f2099408e7458aca87a71f141e941a38f821eb40d14baf85260a6c0358f9a965b2d6c5d78b2c9faf37741f4499d933a290254dc317062a2a6a4cec16f15ce100c4ce8fe50eba1d7c3698613156a0fd40508315053e) (ReplayFast.packedGroup 6 0xfec8274b87854e2eb2019c03500651fb61f98b8687a31fb41e8502b8c1245ca813c03921953fde1f8915891730fd445c424f8cfe093a69ec5a11a793fce00c814898bf0fd40eb461b8c36187430c8a8481d703f40758c5e9adf33340718d6e9abb104434a407580ea414a61dc0cd1875313e62b80e501be03b46274c4781fe03e462345e98bd2357269ec077091131560088007016d306660c8ff718aa03c466e4bc589fe2f124d0cff31342315407f8d3ca04b32b42478cae994f3b1c2488ecc99473b642488ede809b01342364ca1994e32842478ca2a047192c244501b88061d8a808c3dd07aa0d72806c019001602ea7fac11902910b6e11882da9faf185c3b1474f838e1d3a625c3ef03ad0b6e11a82da9863011c05c4b358bf617e459a4c218c2e302216fc68121e1013602682de98231c8450a4bdb8806467c3b140f797b630c47fa80f70202312a5edcfd717b5140e3098502865f0cbc1988d0e86bf1004608835f06ba08c461049e9846208cc14b424b814627a2027c24b009d401e18c8317120127b6020846e93433fcc07280ed19150026004800701b115de2bb911a932f18cc5de84310b563f6a112ce15056e3922109c213132e084c4d0821913d9084e1128212932f08344cb50058d0e11aa5e2c68717893fde07280df189103867fb80e119fa036c64540e181c2039c6245001828607c27fbcd3d19ba03cc62a4ff39a6a40ac71b4fe7814a02844f74d49865a352216fc3ff008e012c16f4fd79fae33f40788c8a9faf03e407f8c489f530f8c1ec836297b738dc5ed8c829c57122432b855893ff028c4ff42e985d20b947154f7d848a475a253c69d094d35762f78532983718642c641f58c4205740fa4ae98cc6194438d492188622482226c60f0c6611343ad87611fba0f5437787709483461c8ab9160932b0e3c223455d8c1e3f743af45098e1e14222a8c15915361a521b0c1c51f5102b62ae8311015a0d847c8855107f6434a2aecfd71efa29040568fe70aba0c345208f7d1fae3f9c2ae80ad230e458434281c506c218cc30b8f9115d23fcc3b586eb0dde265460d81b922c9306e5208c1b1ab926562908feb13293fce2ae868508121bfc7b0c1e30e35157681e855d027e3d827f3c3610c6602b40e2842b0ede1dc439686eb0812185c7b48a429faf3df405683fb21a60d827d4c617148526fe20a89be9efb3df40568361170a3e441924f7d815a461c8b0840906c210942238321064610240e283ad22ca3de408b8fd69edb10946004f63884a462210fc02d043d37961fd91769aeb0eb41d98336932b062c4ca866699b3019c6ba808c994b046c1f44c3d96ea3fca520c0ad06c20dfe21881c508120dfa0efc0af026e077a1bfcf69204d0bfe1be83ba82370dfc08d40ad815a0bfc5204c319fea313c07a8ca491a3234410d894a85ff0bfc57b8360983333d464180db1a692dd600c801301b12d7e7ac9004932b265400e80d8968318cc2898fd885ff0bfc52080ac956b0a4c148808b0d8124860e38f691ec50bfe1b082ff015a26941dc8a2885ff0d8421283fd038e18340608637145222147ed82ff1dfa0fa4600811b82362ad217fc2ff12412b9e1db824b010e0a42520cb410436290255ac707066d2a1e1948377882a417217fc37706fa0fa417f83e692430ddc1be892086c30d845ba49e38772111a0ecc3f303b10d861b08b9e83b318040ec4417877245521b0c3fd0ea20d844f183af1656105c1dc83fd075e2cac22584470622108c2109001150e2b9c8b08b851ef20c340e086d3156a027c587829f07e20ca483f49e3a08a278c10a85b3148129be30a813716bd288e0b4909e93eb288c10d820f13e9288e511820314dd2db631a8b6c98030ecc8b34b71970a29425adc4230f9d106e20d8b5a8347105c3118157034607c25afc0b103c12c56169832495df184487d4ae19a2237620b6c0d302da008a56ec6b120092b6629b810a959704a47ab4a7d94fa2d924dfc7c10ffe26fa560c5ff20352ade52c87be94fb1f043ff8721137d296614f83f10ef929461fd9046937f0ca41c98b70910f13148794361910e2e7c056840906c20c8c896913d027e2c3c5ba89bf14a10d862048a3906c210841908445071e0ee45ba8a51827e2c3c5438b2b13c64094194841d0e42055c8a2436194720d845ba4a3988120e42507c4d10dc90f4e1c9834a86c304fc5878b2b06521d4409f8ab515ce306c5878a8707e20a7c1b0871903820f4a4ecd16523460532443c0ad173e16ce8b0918708120714211904f1ef2459422483ad022e12d619083231fad0e4620f83ad088d02b60568f91110d0aee20383e8815b0aec2038a41015a0aec09f8f6d072216cc5608317096a04fc5608a59019a34d45078aee8b673db460c83911eda0aec25a8a5107de16ca1c8cf6d110e0aec09f8391161e0fbc4ec8c310f6a211456c8603073e2dac3078add02561c3c2848f570652408c57049d996d6183c51c83ef081e0c5c3d988191595225e038904c8a130fcc28440ad815a2902284c50903a902b609f8b0f162a02b418883f307222d0452885b395960fcc40b88191e621ecc2568c31147229f40668bb103e62d7c2e585b3170627620c5c01b002a0362056ca4120e6221c31b843105760c4458a813f07e63db40568c0103160e445748b2b087e0ca440b88190ff6))) (q (q (ReplayFast.packedGroup 6 0x1874800863e9a931ce46a4873299fb011c5e284730d161d8a007c00f1cf51136007844c86bf003c1af4bdb801e2f6a2aec00f0ab905be007816e82db003c0b6410d801e0432296c00f0a591bb600786ec996f003c7a74c43801e3d4206ac00f01a9034e00780d29773003c5dc4135801e04d2450c00f11411e1e0078786983f003c8d04c0d801e467a5fbc00f22812f3e007902c976b003c7ee45cf801e173a0a8c00f02a1199e00786668047003c01144d9893613625c9c45120fd2dee34c805700562dec1638b93073602025c9c6711d6e1e4a5bdc0570ce200ac3eb87dd1f4a420c12183a101012ba61fb8c42943b0b4c82449c5836612dc5d18fb909e613a42cc4993a1b21e42493c9170eee249a4bec57d1f7525be7a389c5042a28724b2c04108d9255601580550101249608a81ab007a0be2180c02b060220741718fb691f71a5c84d46738ce600e415891aa91b300f403481ab011922b6325873287c704647ae83d51e45074e09381d287b30f8c1ec835a8a2f145c6e28c850322361a28bcd7918ca063c63a401d801641da007c517003a264c3bb800e8607211441c400f801e255200ec01d182e0c0a449c6290ed5145e00785168f473f942e1476d88561dc2174c0c305d11a6e2c58e348cc73274827465f8c6e3f6222bc41f08ad19461d38fbc88bb38bc73a82ed1a8d0ba61748d5e801f003c056801d22c6469222dc3a7145111661fa8fae88af0e9c3d1414f883a1a5202dcb7b07d10086212876c801f007422c845b001e190c73e40178926127c65b400f803a2f3c85f83fd08ba22b400e865108b2198c22b86411eb20f8400184470516439c0078bf717d62f245f789fd17ea1a6c83d855b029d003e0108017001e16f42da84c50306197c5e38892801f000c1458017001e2d5c02d81bb0119016e22c8457004a016c60648ad838a189c7ac45e1979a35720a7c3b315d102d61da904e803b02d40a7801d015a45cc8bb86131725007600e80b522ee053a00ec0b50c5244942f0800f003a2e4c3028607017223647a08f7512de25f445680a3024e339a2f0c14f016a19642f0465f91f6080445646598a6a460a2f0c0ad0c7a053a29fc5412305053e05a814f0c6644da293d1870afe459228bd19101590cfe1918b9686071824884414f829e236405680b5043a003c00e830320162e4c30980b912de028c67e4303816a1bd431988d9015a0874007801d0a360c0c29f80b912de028c442892519b90c0e32c865108b2115c2a389650d82184c4fe8f58829f02d437a814f0a36190c5c99109124a448c5da414f88ba402a05ac0b50a2e116c22c814f0a56189c19f414f829e145c2939137183d02d628b814f016a46a20a7c6590cbe1bdc0a785e10c4e02b432f8651222a44d4372917c829f196432f86f70a2e116422d852b06060bf40a78f590c1202b47c091148a2f196432f86f70ca2145c19f86430a823d641ed814f0ec20c7486251b1824e3cca19fc65f0cb21bdc19f9115015902d622d84570c2a02d428241f38f1607ca60fc45b08ae307c3098504a353116c22b86131646307c28251a58eea264a8c8c77b12a9455e2fe9156a2ef14d480551738a7225ba805c63308b2005c22d801d201614a265cc497197145a67d781271fd9451620387609e8318347a091449727071c5c951578432455a8b3c5fd043a21728acc1292149455e31f8f870fd9050e0a1863ea07b106481e51559e6230ea621cc430889453e300870f1ead40960ea913f0ac5328e8128ca3196545261d9844aa28b196433187390e6a450e2189194a04b409424b849d1dad44e6728858b1cb50dde19483950e460dda89bc1c50c2e3d6288bc32d074e107c1c1436386c606e41ae505d8432049c82e5033843a18fa22ec60908b6117488b4d039922340c06d8d42829f005c0079033029d314606e80e318a1339662e80ef19c944960e2860b2211445e0e39116924b23ec0668924a24723ec10188d89e43108c790511b8562432a88bc62b0be944564aa8779132535666ac8e4e979f189c5e751118c4e17d2660c49d1981443e19683ff229d442e3da88450ac144263148f588cab192c32a86e4994f01546534e9f9e763ff474f82c6994f00ac0cc80809943329c650490389b6240a85ec6752179440e01c8464a17f182485f50f78b623c2a3cac0570f29017e02f90f681f70d9c2c480faa1ff3ff487f4f899f1218fa87fc697123900a602c8029033e020287ac2230c7d439640f90d99ffa247286bc02d1a9d1ace3598732a18319bc24e90c0a1a30114166904895bb116456e4eb3893a3aca567c57d0d1d2b26564871f159d27d68c889f490cf12cc2d081b110cd432e35081c31e7a2f2a85fc3fd0ebd42f61588ff8a177190c2cd50b18d461abc14a47958d321e52856c127133a3eba855c21b0959429e31584231fb542960ab8fdf07262a6a7d6c4cd1f59427e1f283e107051f5603282e71d260c6e3ea831aa103019c04650218d42408283fc69b10d141ce29d8539169538760098e1ca0230fdc8088446a0bb074c829cf870c7d40fe1fe875ca07b2e0c85a8694889b133431b81c7089a030430686df0db21bbc5af502f885e1db2267c6d9099d3b1636f87150ec5329e653849d092e3b12544c62115113cce3018f32980b40bc6024d5d841635720fac41503e9288e1d88a22975b) (ReplayFast.packedGroup 6 0x4840929165116d247e30e82111875048e45a870d217e10941ea81230ebe183c3ba89330e1e25fa091c70d125a1c3c0918976916b08d411b83fd1169245e24c90de91df08cc1188294918308d411b83f9116b000c1f442db8dc6101c16d489f884625c2448c60709f5209e0ce8c608ed308cc00a801f046e060c54681868adf1da42b7889e8ed3088410a88c08adf086c44841dd83ba15bc47246798632243a2b7c21b11610e166288ce486bf0334491435d8c4205647dc4343801a006c05b8b2320b507761078203118103861738768817708dc11888b501c21c3405d840306b9076e1928cf4817724bc0ee80e1116a316411883390686022c1af81db0466003400f82370b62053405d83d5070a168c1c141db8462316445a80e106be07741a1801b001a02dc8b284c90ade006c00680b703b616144de8f9307220c922c2c65b0466199411b8383071210ac399435f99e20d1467b434383ba003479481dd001a00540468231116a038411982370b0a415c0c586790706107c62c800d00361c3c1af80cd11ca0d0c47746799a6e0d14698435f801a006c48b891f06870e7c8ae80b719ed07761188233116a0a5c0708c59002a0d9c0ee8cf119e633dc6248679068a00ac12187c91e763d4c8638cfb1f86341a0eec8b5046208cc148800d003602dc0e28409189e3382070c8b518b20d7c413841f0852109c07040bb801a006c05b8e99017503860c583d506860f540068015003615fc07080b703ba24a487984c9064a15ba494c01b001a2ecc05d40e18cb6194c119800d003e08c47bc8149036e0a5c83880e08687062c00682370462006c1ad9165016e33c467b8cdd19ce0d0c671482786be22d462c86530466003411a8665046e08c400d8367070a0e0c46580b719e233cc5ce8cf7104e156c2bf857b19ce33e4675867b0f4a1f243e88f3b10463d4c2328cfb091616aa465c1c5046a08dc20483e886bf22d462c800d046a005411b8231003634145fc8e4d1c3e02dc627835f1e7238f446583e903b636441a18905063224a2465c2331c5a10a4213818b1196351279cc00d0036316468280b7189e2fe42048ce199c23da2671c8e1019a244a5eecf930649232e80382e5122d22d61b38c5907520eb41d888cb11692ece3b084f9064a2682465c00d003602dc8c3800d003602dc8b2801f109122d67bc823319e608c46788653001a007c332814719ce00d445a8bb30692232c6828891113e1c6c095831919ea0a2c1448cff18921a6402b82c70fae3e2c860857b19f12ece1198cf3046233c4494831919ea0a2c1448cff189219c434c80571765232e1198cf3046233c411e8349024a04a468288c111960c6467a828b051233fc624869900ae01fc16387d70af62f7467c48b5920a226409288b4989f071462740bf838e062c05f41b5862a3ce205fc1b517ce02fc1448b7e92e30ff47b4494192821ddc4b84c5998b2243a159c2b70566384a670c4270649316662c80a111a9316604f8f7898af0f541c14c4f883e0fec7b44c4786523382395c72b20010c2e62b8c4f188e31640788ce2860b0c2c45083049ea3004400380b89e87108c3158e3b214e25140e383fd10fa3e04223816100b52cae0ae83950e4610547a144cf8c06049c0e984610f6e1ed441d884509be17642b042a7854e133a0f1c9391656078c560c77b162d24e630581e3162e24e43bb8b2f0c520dfc2049161230e299c7ba870d041e10bc5668f790a4e191459384f915822c944e085ff1ea13cbe21083211e5d078e2d98a671272185c7ee8b2b221a173c04f8b2f03c605ec7a68b39084227042258acd0622033480582090f861e740838ff78a6a41b20f1d1870c2e0fec7ee8b2b1e46045c8869161038a078c25a844883c7078c2258421159a0e3c30b83fb1fba2cac79181211272173c59785b314ce3fdc0dc89c09fef082480587c10f5a189c3228543035201fc58e41e388422b348b08fdd16564434578861707f624e42e78b2f013e1b4c2d98a6706222e1454b83f1053e0afc3f08f31201627040f184fb20553f762d98a6704223de404f9165024218748c3870d22c21b4c1fd8775165e1094514913b089205ec7ee838f152e0c445788ff70f7d41de792876e89f7189c27d4f3587f6182c7f190771e4504d631a8f351c7604d2881c775165d41fe3878562a0f71cac3938666981f303c0058f28a0ef429c00789449eaf028461a91989aaf3d5c6ab8694a05b146c0604ac184162b043d587bf1aba2ca42da8b1d074640b450c83ef00fe45a2816d165024201fc0d44ac184161ecc41b88431f6628648c18f7922ca461c8b08535013e13e4090870d0da62b0459250258c5210943b7500b8412106a800c62f0ed53f7661d8fbb9f222b327dcc20b08222a6e54d81f09ea316dc2de8b29163a152c5d884611ea13ede201875e8a5712042954f758c5218243b78f250ee13d76300812b20493d660ac8ffe9ea3157c6abc8450f812e8637786eb0ccd0b56015805717420b1a164c2c905aa0fa2485c90b1aad003e0498043001d3d3e79a83d503c93d1e03390f29e83182431584091e463f8c8d18fa71fb6024c0074f258d561d84363815097bb00d47c58fa517ba440a757c0350d7a41ec43781291d5d3ade0c889549cfb1b1c35686669adf39ac6a380e7192503ae0758d6e83af040c79281d69cf7)) (q (ReplayFast.packedGroup 6 0x39ac44f88a981e2341a44fc02b104642bc72d867b0fbe1f2440f80e51ff22de46a382ab09aa2262411ce7111da39c435083110472094c24584970926123c6498e6b1cb6208c02081631e2e019c3e48d471e76070a411ce71062208e41298d0711da122c24b848f1926396c01d84f702c63d446888f1d0c2210142be8f22847f08fc4768e70868b325c402423f9eca351c4118d0700761f7c3e4881f204e396c2608c0b074a0a3c33a90bd0562393c01a823f1b260d148508e7690473a0c73a89031cb6130487486a32126343473b40fb81f6364c3d287c90fa23ff44119021039616242ad81b10b8903ee3508065124a1f5c41482c701f6408244ece65051e35646e9489b81da351a184c5150611226682491a3017922563a58e4e903703cc10f8d07001e364a3fec4091fad11be23790f109e613a439ac5690be917062fa859b0c8217020c3c00b000e061a37ac4150e69074e30081d28d7704ac8a74665893233021a1c61d068519864658f408cb7085c7d94651883e194202fc49300bd194e3098ec48baf0fbc855458583c628622b7ce3b18250f4640d83d08a07071c4c34369877e0da21b7c3fd20550136802804c865f0f94197435f87362eaa1a1c2111721093e33e824e85db101c5b542e98856310a153c62f1f9a0a9c83d42db8c5e41ec3b742378c5e062e1fe842502d341dc7ec41239d2e1bd41538bb881c30c5444a40bf866605a482b40bb85d2357c6a182e71a65006e3699160802b0054070801b119602ec21882da8177005400d8f79015a027c46580e1113602ec21780bf1e5a226417640bf81c2006c7bc835f119602ec2178b150316005444d8123046e34d200dc01b01c200547c882da8037006c0c5801501c2140c1a1823711aa337405180a10add006e46a80e1002a140c05f800d003602ec1b78407064a02dc67a80a1121d02ee05d80150159140e4688227231d038600a80e1119602b421280ba81c3140c2c2832101c11616210831f1181140e00a80ad113a23dc44e89230a06062c48f80cd0f7e1ecc46a919906863374051856f92d62c8c4874503843a084445844fb814622521afd16106850bb64a888f712460c5c44a42db815a175c4a8423786be23da05dc775131d007e1f984ac802b0b6c05d88cb002a10bc35d401585b602ec204801506de1aea00ac237115208dc05d88cb05da10ac16d916109f61024304801f002a06043fe818b086a24e447b892302ae0d7c18b8d2d1a560eec58a8f7e89f7461c05d42ed8d760b6a11bc0bb081208dc8c342db85b60bb44a8437186ae0eea176c0bb0812232c30486610cb6006c44e8421084a2e140c586f70a5e229216dc0bb230e003400f89512232212422542378ca619948c28f60846b378c68541dd8ad23caa05fc00d00360c4445a812305b602e205dc6270c12194c00f8665046e08c432280bb0b6e16ec2ac80bf046a07740e385f50a1e07f4864875f035e06cc1ad871a846b182427d850311ba227a05fc6090c4e02ec2db86530c8a150c32d86c10cca02fc0d881bb0b0a1ce411a8e4f0e9a39c211ac7430e82391a05fc65b0c4e1824322854309f6194c36088ef11ba08c4119865b0ca6189c30486450a861b0414b82330cb6194c31386090c8a150c360800d09f611bc00a80bb0b6e12244778665003e16ec2ac818d036631cc05f823516fe2fac5ef8bef13fa2fd48548eb2846b08cc11a823707d217d4203850d0a1e0c3c19240bf8c1202ec2dd86530cca0f543af83b70e3502ee31386090c8a150c27d800d002a02342b788a911be08d430484fb0ade196c32986270c8a150c360800d002a02344f4837111ba02ec2038237071e140c18e80bf07d21d7c11988b70b8a14342878fe51a060eec2158941124e23540518cf305da337246fc65b0ca61b04006865308de258403f8c8d190e1d042478c930b3e322205dc6090cc2194c37280bb0ec2100c1dd48dd8cc2194c46e887c8adf182432984fb0a0619842b7887d113e237619186e4916f007c33285771a1d22d611a82310622227c091840705b1227e11a823107fa0b64070489d838e227a35dc777131d140e006801b016e02e437186bb05b6194c0068015003e199431384cd0a82140c2bd90f10b6a12942ac890b21b9226e44d88e5044e23ca44dc211041e252a44cc53912d5225648f80cd0f15222e1ff835a8ffb0e8c1cc889c85670acc67882b119e91fc630e8fde8ef30c4c21f436f838e0dba39ac15d200519e60ab90ac8baf1de44c74393814207421b8c65b0ca608cc006801504620234360829486df10c47b441e18c2e0782091c67912a103868a48123116a108420f84250846102c00a801f06de237447088fd11c6237c14f832907e2226c0c0889507261cd439080e10fe20d2c090812522ca22c2070c75111161fec40483710bae038239ac423083e238c1c9842511fa1d44194840b0cb6199439a8721185638fc6f68809031e43f21b7c36f116a10944c7436f824622d4210889b06de1ff4480436f9136007c45a841f002a108c0c0842100360364212840b0cb6199439a836f120e227418a80cd041234d21b7c233019a0dbc18a89051132082453e436f9ab6358c1b78d2a9137196c329823304620ee455a47fd883e108448a89130652102c44d8157072622dc3fe912a916f107c210891507260ca41f887f30696) (ReplayFast.packedGroup 6 0x15471780f91c7e0a246498497093e399473581b90afa014c3c1811909d213cc2e04055806a2ff413b8c93092e127c7328e6b0afa098c03c85950a2a144c1e78782805f39ac0178d6e80a7012c2be897d0f0605241a884f709e6079201ac0351c9e01bc73880fb00aa014c73280351c9e01bc7388d93211615ec649868f092e00a43e58e2080ab014c73280351c9e01bc7388d93091612fc64980590501014e01a8e4f00de39c425280531c421a3c2bd80fa80a700d4727806f1ce2014c0b18c9280a7014c01a8e4f00de39c402a8e2f04b62dea02ac0351c9e364c03d806f1ce23fa43e89083094a2ff44a7826300f2374c2ca8ca708d235bc289850b21760f3c2a34053806a393c02f8e3f00de39c46c986970d321a4c7328e2f1cea1294135894f00f209cc17d8e211ba616246498e811fd201540c8810f06ce014a01ac05f1c7e01bc738837900be38fc1578d9308fe388417084a3192600d40238d07025a39dc01987c901e6036c7358d470fbe1b0a096c035008e341c23f8e2105c2128c6498d9317fa04b40798eb71cd627146e9412d80de39c4338908310e21af201ac47f1c420b842518c93025a341c01a8e770d1615ec87882dd896e03cc735403580ae364c01987c901e639ac25b803505b904b623f8e2100de39c42518c93025a01bc738868b0af611cc27b8e6b005e08fa251c05f051238fa170c47f1c42017c71f825b0512324a12dc48b00de39c41298057092e127c7328e6b006a011c2898d0705c21f2479d84a704b50b866c98033048239dc23e83a4806b2ff425183a5006a0aac15b8d0705c213dc3258f1d1a2213ac2ba859b091100d60378e711b2600d4129881d0f923cec12d8513094f145422e447f80be09f471f446f8e8e39c21bcc699055f09c47174281a05200a202fc2af00be0a0471042c79d5638ba15ac2b319250abe64982b300be388407891011a0d08e63a68e4e80bf017c6a3806f1ce2364c01a82af04720e9415a886f1f4a3c5c40e8d070556011c27f9048856b324c73882b5058e399215acc931ce211a429282b48473324c07c8e2f1ce200d411c8311217a1f447d2908310de0b1c732846921363adc3498dd31cea0de43ed4469893e145473542c7892e23ea157c0f91c5e39c40b182771c9d04b63a38e7680bf01bc73882af1c4219c409680e5192612a425d8e651cd6017c84a8804856b39d4349909a825b0abc710806f1ce2364c01a812d01f238bc5fe80df1a0e0ad473282630b0239dc13b8894856b03e47178c0b074a42f43e48ffd00be39ac17082770d160ad2157c0e519260a060378e7105060aba096c0e5192501be0968e3f00de351c1408e6b215e037c6834281825a38fc037889a847f039c6a3412d825a0a34649412d80de01ec6b78d47215e036c683406f825a019c0388c931c5e01bc710818701fe08fc735412d825a388425e868f0af639dc14287491c9d061e1408e3e825b04b471782751c7e061c73590af1a0e09ec0788c92830f04b471782751c7e03fc13d8c92825b04b47328515058e39aa096c0f91c7e0a34649805704521a045fe84510d420b1c73590af0972341c28d8e750516393c09683a50cea0adc12086c505aa1f24434836706d63ff437c8dd30a32143c23f846f0b12061c234846b1e563ec2234c4690b76151a096c4b909ea43bc753406f81f238fc1468c9300561a04003806f1ba612f43d0906521e2364c73b855b0322043c09642c781f238fc0178e71051a324c1458e4f058e122c24a8e6510d614943d085a10b1239d46c984a71ba50b1e0178e7101f238fc1458e4f051a324c0158057058e02043c890c305bb1f7c73242c7833e1e846c9402f81f238fc01782dd19250ad607d8e4e805f12bc68380f91c7e024c2ce83a5008e1a6433880c317f62ff45ff80570056127c5bd885b0f2a393c437886d10e20b8c7d28f3b2106207412182c701020aac15a82ad0652104c824880b0efa1e7c27784fd0ffe20640178c47087e39940a9815b00e607ec22084a50b362cc2257c4af01e6324a257c0f91c7e0b7614482af9c9e058e84580fb8e9639da07cc0f91cb60b7464980fb1cca2ff41578041095201b4188823904a6058a07cc4af1a8e19ec01c82dd192603ec7328bfd0fb239ac07c8d07007621dc85e8bcb074a0aac82484d50a0213c444e8e750d3a245c738859b20d122762578d4701f614947324877895e351c07d8e650f923cec43b85251ce921de2578d4705ba324c07d8e650d3a0b9c749825900c20d9c4338dd28fb312bc6a380fb0d87145473244af807203ec73282dd192601b4188823904a60b9402e80df1a0e00ec0768e6b095e144c73a869d1d261f5c3ec8fa510ee42f45e583a5055613e40b1867d0d861b92411ce6b0a2a131e0728d4685bb03ec73280e51a8e1454159c0ff1cd5070e2898e7481f7208c07d81c3192612542488e6b1cb608fe85788a8838703ec24588230d42019411f8e5b007219ec2468e6b051e393c0e187d71f4a441485e8bcb0da2341c1d282ab1cee13e432a8d0c83873a4c0e18e750a36351a11fc8230d0203ec245804121e2156c794828f21161e846e98e4f1cee364c01a810f032604b207dc823062208e444f8c93047e39ac26380fb1cb6280485783a505ba0acc55240fb9046227c649823f1cd6131c23a889d01f60a3c727489f81fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb2118c015196d087e00a850283f7005417440d5802a0352069c01501a5072e00a8bb8838700545214187802a307a0b1c0151819054600a8bf6829300543c3412d802a2ed207dc0150b9d03e600a815081e300543334023802a008a037c1cb0cf643e202fd0cf0ebd015e16285c480ab18ac397405388061c6a01ac0a718722312018cf31123d00be3098762801b00347388239001a39c40178e5b0062127464984991cd6123c732806d091606ec1448dd91c7e341c06f812c806300347388239001a00bc01880531cd600d471f8e5b192600b4738805f00ae21bc4388f8b2106256c86b8fe109aa0e9468380551add015e006802f006a38fc02f8e5b20de39c2029c053095600bc72d8031192600347388e6500b2422201ac02f1cb600c4649800d1ce200d44368ffd01ca351c02b851b0a2a39d473286931239015e01882b480ab00bc72d800d1ce219bc02b90d1143a3acc71080431d5e364a029c00d1ce208e40378e6501f203ec0178e5b001a39c433780311926014c7c580f1074a1af44368f3b005a256c26a90c10ab63e9402a8e210ce62f2c1218e3f05560ce413885471c5e0dbc180405580de399407c8031192609f402a412d8a2a351a078c12d1cee03c4683800d1ce200bc72d8031192600b40298f8b12b63de40518a2c825b003423740f1801a39c40968e2101e208e2096c02f1cb60034738866f0062324c01680531f16256c26a90c10ab63e945e5824305561dfa02ac51500a903ee0068e710d26070a07cc00d1ce200bc72d8031192600b40298f8b12b613547d28e6b09b6353c68383a50e9a1d1c7278e7701e238845e582ab0eae1d646b78c09017903c61aa825080df00347388697005e396c0188c9300a63e2c860855b20de1a5c02c886d10e23ff484189cd1d6616240c685c480af015c157405380a638fc437802f1cb60034738874d1c9e41bc02fc00d06f239c2029c86f006b00bc72d80311926003473890b701ca39d46a385251cca1a5c8374031806238bc0068e7104ee08e2018c0311c4209fc71f80351cca014c7b28d4680a70034738802f1cb619bc0188e2104fe38fc01a8e65239239d4029851b1cd5014e0068e71005e396c3378344806b00c4710827f1c7e014c01a8d4680a700bc72d800d1ce219bc5c5805d1cd61e9c0e140358062388413f8e3f001a39c434c802f1cb619bc2928e750f4e42dc173806110da374c79d825906ce219a018c00d1ce203e471f8289047100a60d88c0e801b0034649803100a638ba006c00d1c9e00a41428e20805300c4717800d1c9e03e41458e3e801b00c47178057005e396c016800d00521f74841882f010206646e9857101f500360068e21005e396c248849b1cca39ac28a803480ab131c71f4029806238bc02b805500f600a4732806f0a2635ba02ac0291cca003471080311c5e149473a91b5030d00a60068e21046200c47178057005e396c016869f16ee3d4c6e982e306ce01544188797005202046c9818d0092045402f80d31879017e0068e21006b00d46a3405580620b1a006c0311c5e015c0178e5b005a19ec02a821f1b2600343c987911f163e947fe8bcb04861b4419d834100be39ac078851501f73aac73240f19cee19fc155802f1cb62de426a81cb1ffa3cec0188e2f0cf608ac2278bfb17fe351c03790c5074a0ab436a85131cca1a845bb902110d20bac2a588130df901be7178e7508ba3b0202fc02f1cb62de426a80311c5e03e471f80f309b2341c1d28043143a08fa006c0311c5e015c0178e5b00aa087c6c9838f005a01ec65380811ba6063408a85711cca017c7358d6f103600343b482f90b1220a4810405f806238bc0178e5b0cf6130c87482430da20ce473b8d0d0afe466a02ac0311c5e015c0178e5b005a122c248849b1cca39ac35385710a2a374c686836b1cee1b443e48f3b04ae144c22e4031805e396c13d8275192638fc01884910936208c732403180aa364c1378e2104f6324c13c8e4f04ea38fc11980f11a0e017c3c98fa500de00c202fc0e5194e017a037c02f1cb609bc71082751c7e09ec64980f11a0e00b485e8bcb074a0aac27c8899098d01560178e5b04f6324c13c8e4f04ea38fc1378e210f4a1f4484180e51a8e00a47328515006100a62488028806339ac64980ff04ea38fa017c02f192600c4738805504f638ba02ac0311ce200bc6498053851a0a1c71f80f91c4100c6018802f097e324a01ac0e5030d00be01a802f0f4239c2017c06f1cd600bc71780e71a8e01c4029805480df12dc018405581fe38fa017c03100f6015471084b7005d015602a827d1c7e03c4683806f09ee0aca037c0350afa3c2a02ac031091600d4727805516f638fc71082dd1a0e0b3434680fa80bf374c0078d4680ab00c425b82b280a708cc018803517fa014c73a86af05f612dc73580e71a8e03cc683800f03f609a4826405380a6399402c8031006a15f425b8e6b171a03cc3358d07178a0e92029c4a5006300d48508e770e9600d40188acf1c4100c67278035214239dc336804b00aa00c4717827104ee38fc649802b0afa1e0c42584d5074a42f415887cd1f4a1fe443786d70c8e1af2018ce4f01f238fc1448c9300ae1a6402a803500962ff40dc857d0f06212c1d2802f00a613dc27484f30232045468385c11ba609040188e651d3e1f2202ac03517fa) (ReplayFast.packedGroup 6 0x114c2fc8500824722ac0918159028a22cc0ad88bf08522db20a2c12302b605641a281450ef6054c473893708521f3a0a2c1590941048e1a2846902460f2c0a284a18b6623e20a2c469068a0f2c111814486e70da41b94145828a149c4a3414588a2115430c858f10aa1ebc8b28121034a0e740a243cb824623341e5877b11850f2e459877511b618dc1b0c60f03150cee31b81688247114422a86190b1e21543d787c703820d8410681f1174e23241e5833b0bee17ec09188db118611cc4634123841a232409189471302259c239c63302d1048e10681f10832102c4648991041a11cc49b891912861024329812288e7385c1fd8121132a0692167c4090c2e33f40f0804b059e11cc34387fc88d3156c2c481d90b850d160ec898885f7054c84341ed825217020ecc1d905f619b42ef81ed068a236c305910d1c2e027c09086d10607113c22a84530605076634682fb03b218841a284690942056445744a18bbe0bec0ec83450c4211a40ae9181127911a60f686010bbe113c22a84510b1e213c4218666868b03ec2ef41d991f20bec33685df03da108c2348345112245e44b98935014619cc88981d888d3177c4a281ed08a2429c0a9862b0c0211a4227845509ce40942ae871d0b26213c42185610a3619b40f6855b08d2113c22886451cba3ba430381cf1e3a34621a2c4a11e86177a17dc2fb0d1a07b430081bf0ce10bee44882fb0d1a19b42ef90bf0e1a21f4369861f03da113c22a845108a6157c4208847109a0f8c41d858f038213740a990a711d50bee34685df03da113c22885f70bfe22444638e17217e048438683451082213417d43e388aa114c3a8861f101d07b60f683e312a51a660208f2887c70f8c34c86c301f6236c250844f0b7622bc85f8f431fca15fc2bd88ff126a08040928d888da322444b946c387c603ec4c0469987c612842348527130245ec2e2466b8c82182c70b81c509ce163628682c487c70f8c293897a87c719ac1f185df0d32128422a8451119a233c459871f0b1a215440183fd1fca22f45958391117d19ae1f185df094209bc33588cc8d33128430f8623119e09bc47843e387c622444b64693883a080434a468d8942260a27ec41f14650f8e0df86030ce20f8c0df860309fa12840f689490ce31d4422a845108a6187c38f885087c71d44250846912be0f8c47844fd8c0606fc25090a702a613f44ba866b8b763d0a27ec7510c3e0cea181c5ff09be0c0c2b044a18bbe16dc2d7844f112219b433884fd12ce228c2508833108619ac30490bf118e385c3868121068913f6338866d0bbe16dc2d7844f09fa229c2508833106e19cc466910d013e1384369887c8ce7113c22980a30c06137a27ec66d09f919c633688910b5e11a44ac895d09fb17fc2ef844f08aa114c43e90bf0da61c3427e466d912211a44b1853712d919ae30085df089e1154333c3550abd191e16e8ba30eb5177e0f689528b9f421c2d1860c87c714dc3118603089e115422981bf01460f8a19dc45508a20cea2e0c70f068907b644881ed12d916063b986c08abb2214292899689b344bc8c144a788060de21a0c15d174e3f542c74205830e43220f6c7771322460c29a855d11ae180c2538983089e11542288453040a24ec0a8887b12221c7405384df106a20f442687bb0b261634625815303da421c47c420588d2157446b8603094e260c1a088ab0b7625ec26c88f9040a1bd21a0c9830e4610340c6821702b60d042e28fe512611286227845100fe12822b3c44f08a23bbc3a38eea8abb15742dd84a71156260c1b088f90acb10c4330455d88d2129c2e29185039a260c26c8931081223e41bc820f06ee1612253c5af0b6e11a4227845508a2258c455897b094e01fc2ff91870a6e1c34250855f108620ca253c4a711ad128e3b28367094514b6236846b000e408a281c46b200a1a2c3ad45018bbe1582253c4a7115513f626e83030abd0d8631083611faa357226cc4d9110913e6097816c89b340b48c144c787c20f6c13a44bd885e09d225dc60b080a3a740078f22895f1c3c7ae44a792f6113c22a8601024e442c32d44a38e6e1c94006433b8676213c2c7447fa27e3eba234c54308d111be304864488d31824836445d909a2102226c40904e90f8e84c84de828b25ec0a28930879f134c0114379885609d21b0c45508a205642c743558e1a42fa1a8c3f7203d0d162b285cd0acd0d065c18c2d188d0cee229845510190c062a0888882cf109c0b342fb8b9a172c38f858c85f31b6407842eb87320e6c1ca89b485d301cc435416f8c5605bc7ed42e78d42264c4aa42e18c120b743b0875b07aa100c345873b0ced0b7627a900480df00e403742db8c6a133430a80d305a307141f185f4859b10246104169884a0ff43098168827f04fc57f42c7880a079215ac3dd1ed50ace313854105a10ac615882b3133204ac4e742b3824a04a451542b1941a26dc0938afc84af1b1c739413585ca017412b4015802a04d20b4c01502d1062e00a818a846f005411b42af802a0b6a153c015054d048e00a8122801f005400742ad802a39f2140c015174109f600a907a84f300547924275802a3dd2137c0151e6909ae00a844c84d300545ed4263802a2d7a12dc0150ab9096600a8360847f005456e416f802a05ba0b6c01502d9043600a810c847300542964233802a)) (q (ReplayFast.packedGroup 6 0x2bdc00d4021a30e006c30b917d043e24fc7a6802105ee22448b842f78036087c8b28b85226100868c3861722fa1a1449f8f4d0e361bfc8b283fd075e045c43a81c5015a12d4210844900be0bdc010829c896b37841f4842505390d4e3278352843f006c30b917d230e21d48b2821f038a0ff41c88117096a14fc541820913c112d61fe8451084a12d229fc7370cd60032227c013000e053214ec77516e5087e30b801b0846385c8d18635201e087a09bd18722e2458200dc01b026e2cf41078a82826f006c14e868d026e10b41bf8f79081218ac0e3860911220b34452900d1a22432404b88830bea45742de85591c56425c2f44137803604dc14ecb3d043628f209bc01b167a088409b89e080372cf400d868d0a7e0a721e0c39d024a0f021e3c39f102214243d983c71175006e59e801b1f220a72216c42d0cc1006e59e868d0cc62d84571840f003628f41f785d70f66206421f8777073e0e645b98b0d094e2ca200dc62700360a763bb8b728037461c8b086cd08120dfc1bc8a831652033400d89e1061a113a00dc40f02ae006c14e81ee8d9b0e7c1d18b0d230a278214ec7c31e621c743f58817053a1daa2efc0130911113e2939171234645948c38149170a004c4248e30860f1f8c1f5840f053e0c1c52c423d815e008a11dc23b047a177a09bd165026e113c7bc46c38e0a04742ac40f18dc21b6c078468d815a19ce3bd8b3c847f2f540bb823e8ce30c4489e466d967e1c84589466b96e61c84594466786520e54284466395c60c5c59e44fb842214e427d465387f20c8c4ee40118c16077c20281491e46004427c41df880a077a326d16b0be9177e2e085de85b7304451f40ab8c6a29bc30a82db212202ac7a74649987618f685a91988c772b943908ac888d311a454245ff8bfe02940518a028bff2aac0508a3086e7006c0f7871d0f863cc444987eb102e0a76373829c803710441cb815703de1f0c3e08f310fd61ffc40b8372800b1f2400d80048bbf006c32445c180361e122dfc01b0f0113fe051820309fd164e2b48fac8b1f2c6c5aa4567853e0c5415f44cf8146085429b84ce8abf01fc56c45018f161c6227fc0cd020e1e643cd8f31106e448461d44ef880205ba00ac40500290276269809c853b0a74179433f87660cfa272cbd91a9113760ab8e7a88d31c8453144578862071c1fe865f12123bf486a860c88ab446430581c50c52139c81290ed0a1a19ac8b685f488a7115c03a865082df182c7f18f23008610a40b780931f4d11462128f80889f02a427c4345880e09d219dc9bf1fbd0abe315842307fa198c7a140ab8156043212dcbbd0a4a0f9a0ecc62f0a9a183c3ad87610e2a0f541ed82af0d9a1dc20a2c407164611ac802868b0eb904ae345846a80370d1400d821d028a0d140ec812b08d2109412d833b0c1a1c7437582af130625b430c853908a1096e47c8469084a0764095825b06831bac157425b93060d1430e8341025607ec49d41d988d2458c0a2c9910eea0d12095c64d0c9611a41fe825b03b2006c1a285fd089e11542298775132213bc4bd812b207e1b4c33e868709ba159c41c88450abe1d1c5a08ef282571934325846907fa096c1a2897b0eea264400d81bf089e058c345893109ca04ac10c863b028a2f4451481b911550766326864b08d20ff412d83450c7a07643ba899109de25ec21284d522c61394498816322f23d1481f90e30d0e423c2b344ef88d225b41fe86130dbe1d82234c4690689114600d83450bfa11542288f891835139600d8455095d12962a9870a89431dc460b83d5038617d41f1c6c90ec10e360438a230607020c01142c188120e34160830303c102c605580b100450f2e318854d0c2207140fc8f4f2172061a1c6c04b2142212c3fe401b868a1dd400d4303978a1ff200dc3450036235c18189910c220f2a181c77b0036235c227845508a60f8c4ab8981230e0d942fc870d11fe0c0c2af81c10c3a21041c6880e87c7006c46b8617079708dc234438d8c2e071422784511ef245945f68bf10afa166c27784a50f050d963188f2108463de48b2800f1fb50c0e30b82370606088c45743038c2e08dc469821111fd079e28e85ac8037006c4c281e70ef625220f3c8d70277185c09141338aaa05e409985be8037006c46b41238c66062a00dc12307960c0c00d915d0941006e0ec8969003604ec4a6401b8c2e113c2298e1710ea0d9404f88471076006a09dc1d912d2079c8b28137027604bc167838d038223d40d78238871b04bc09b81d907c626341c6862111ea034c442438d909a0764227845508a2114c407858f02a608e42728bec83cf185c2278453106a21041b281e700350d960ec844f08aa048409d856112f10c0e09183cb0606459430c844f08aa11440908137027604bc25082cf12ce1584420884d0b1e054c227845508a608e447581c104222fb4407430382461864227845508a2114c29c85fb22ca048409d81391ef2027c26f8303106a20e441d892b109a1fd41b2838d1836461c38687430695139610788f483cf076404f80a503ce101448644a183b212844bc85ff12d112862fc85fb12cd006e00d84e48683115422883408797048c0ec80ad0c320f2c234c77b12a50f2e8b0844f127e45947bc912f024213fc1e58469028a25ea234cbed0c7a30da1e5cbe90c7a30ca0a2c44f08aa) (ReplayFast.packedGroup 6 0x40fc15c870d00de08c4357406f918a1ecc43187b50fea1edc41d879d014a14e42af90f50952175459384df03b201ba2eec3f1065204a45cd85dc8a5708dc30b862f06c2011455889ad140e13ee29c80a30953049c18d81d30baa174c3db87b510762114271852b0ac50d963ba8b67008a1dd408f85390952021455c84fb068629141b28a8a89f70a7c27d8a8b08460fd415291670da6030c8be874517c6183c597815316de1a0e1cd90ac8c5b055c1cd8a9a8b932ac43338a968a571b4c29540a7918a029c61a45c18a72050a2a6c617046d14ae386903e8497029412545258b0a231454b44dd814602944fd44a9862a2ae20a1c211028505f62a6817c868f00dc1a342d780c60b5a0a0c0cf0281128e0e28aee86830d048b141d987e60762240c3ff22a50d4620f835087f319f47b943d18b12128a10fc045043d0c2e2548a5e85cb0fb41e842d78d423a7a070c21101c10a961fa8f56854717f48194299840240f2135c60f04d5096620482588527100c0b1875e8493105426e41e59fca2be20d6c4030e2e1d720c3c775139505ae2fd879b0f3a20dc43284e30baa18fa08fc11f008a1dec3318b3702820c9454e8ad3014a0d0c67a8a7106fe02f20a0cad3062a2a72067c31706322a3a064c62d06d6449a044c293053200fc046404582d644d4022405fa2c2185c02f40858eea279a022cb2302d61bb422583b307720fe42248423008a45d4067808916ea03242d889d901090326044816b0dda112c1dc83f90892108c0229175086a033c155818719b2050407b88970191050631c8546819303dc82680730da902260b586ed08960ecc1fc8449084601148ba80cf010a05ac376844b07f2112420f8423008a033c044848b0902311475081e51c2e13140a0868d01921b3469d8e831a65050624083b3077206b417285b1089d032634680e50d9a32047418c88811305ac376863908960ee48c385c922c902163ba868a80bf017c078404582d6105c3768003008a05ac0a0824901121fa422583f90a420a0c1d980850dee0dac8cd9187206a0322124c045028205ac1fc86ed208e33620a0c16b0dda112c022816b07f21bb489687db0a4a146c1248141099643dc14a424984921a8c0b586ed0d821fa48284249808a05ac1fc86ed225a1f6c067829504920d0428d9073212e3dc4733874100190116022841702d50a163ba8aea83bf168c3b740458c721bb40b583f908960c2c2a3804502831a8c14286bf06821bdc042c2a5183901160ef830b0c72151c0428f5102d60fe4376912d008a0b5c26286d0808b0c2c28986390a8e02140ef8f5102d60fe47cb86ed225a112c316800305461b4402282490682425c7b881410d0616c40be85ac868310941a0430b83be021437680cf13423d4431680b30076134c295808c854700ec15141df82d61bb422580cf18320fe414180c9a0820b62042c0c9010a1a8c37b86c722c10216064909720a205ac376800307f218e48968f7103be0fe48968a510c5a461c8b0861705ae22841568293052a0ecc042871b1f9216c44e385ac83bf425c82881df061614348c3916106d62284603871a83bf425c1fc912d20a22efc8c381e103be091487041df83c2461c873829281931bb43f4816a818b032406285c0810b151c28680850472077a376c32302d51abe4dc899f1382199c4ef436b8c1e43ea18dc5fd20b90b968218f9b0d5e0bd209ac2e506d60c6c09a46d78a722f4a29fc2990a7e0a420d6c683035a385a36ace371cba38a43ea8e688da30a548588f9a85470a0c1514683a0f23d4434146cd9a860394648468d9abe388c4128e34830f1dd40c3468b96ce2c445458aeb148a247c85a801e8d072edc0c043378332318a0a0c3f9084607dc0bc8337028107260e487d28cc33d446ec41438c3a050c48f400996ea00240a641718a9a05c21e9c53915b50766194812507a505ae591816b0ef6198c096c4070c1e07643af86db025a12d6377872a82d7033c3bd823d166a05ac3318f911e8a198453886830c6905ae3bd80cf096a198c745816b15f22cec5128667162d05ae0be8e8b0c5a07142028617230e17d48cd81c3200214742d6816b02e6113c7cc46838c3a050a25ac77b047a033c33180c1110a146c25a46638eea2d12175c2eb230e458439586db02c51986060860d0e4e0a0231acad3123e29c2126c3ff04990136235868b009917a613e90008bc71dd45b74555862e282a1f1c539146909a63098268846708cc15341c387c6070a0bec4070bc6154c3af817d0ec112d68a184b48a7f1a0c36044b5a33a12d229dc31715bd13e628e859a847307245964173880a3c8a0b5c17302d608e225ac2c7077639121efc31713610bae30b840504621bbc3fe80f104f21292163c2eb058d0bde18b8a5285d70bac1d1839f13650b1e17589bb07422bb211ec539166d08e60ef8f78844f46343328cb91dd102be05480ae830f14ec29c8b4c815f02bc0c341df815208f20bec6e10e3505c620285e30aaa0b1c79180af029905b61ef8e3b179d04ce10e821113ed033e06781330c724112099c417026505065e783e88267033c113821114e1033e067836505ed033e067811f844e088c4e4409d8266050411c80d302fa061c5e7809c819f0bdc0ef919507ba465c0b880cf02da13e408f42f78fee089c81d9143043a1dd4513421f853a))) (q (q (ReplayFast.packedGroup 6 0xaba004c0ad006a029c89a800913b6267c4d880fb13ce21f4369860903de1efc20d89a7038e251485382af05a7078c83641ef814618243d98837003e26e47f2906d13be14d42a184e108c227520f1c50f0b31002643e80a7221a0b4c7c0841f089644d459c826f223244340e290bf10fa1a1407d860920da150c29390e71d4a1714004888f212e201c17a40a7a17e21f434286d30c121b9432e86c70d92276c4d681e313620a7c0f7899f07ea0c5405341e381f6279c4ed887d217e1a1437286cb0d8e19741fe86090842078c26e87b11e623e4c4d3871901860c84182427183c607be1379119221a071431385f5058a4034617916f0ab1078e2108449088e3024138830e806b078c4e4831b135a276c3048f9113620c4c20781e7133e00d445c86d3073e1d8420189b883cf18a4304840922c2461c1bc86550d0a1b9436388930942165c0bb41e386c226c44e489db08b6115418b840f0c1218a40a8918706fe078c4d38399019a079c3e18f310fd6205c1b4843f228e0fac4f082eb1371079e1bf89a7019a101c3b086db0d0a07145d881ef13c2054c13e82eb0ed603240be81e688b727244d88455133e180c4e484070c120bb43b089a70da60c5c32c84fe84cf099c0b144558eee279a1b0c407097a0c6e4f3877713910c2637986b5061106b6812862909ce0714305845521da14348c5418b8446016c2af805b146a0d84037805b078a116c0d68637031617dc306865f0d562c945ea81770e72056c37f831b207e2c1c7cb86e486c301bc02d8b60835b18dc0c585f706c206b45b08b0717061ed442284e516b9116e02d8a35078a28a41c7805b00de17f427d81850a4a116c26d805b00de18e43d18b068a4b087c53d8b21017a17fc0ab8cec89f717f41c783a716c229fc583815909b7186c5c1431b86362e0a256c5cd0f1d116e0ad815914c106b6201874f0cbe0e9c30686cf0e5a072c0b181ad0d1230521e2c05b17a50dd626d87b0863704941d0899c84330e741f5843e83ef0fb4207877880b71dec109805b03ee0dfc0b541f783ee016c2fd806f144a2cf454e821908b507de02d821300de289459e861902d60bb43078b3b0a720c6a02dc213038e108c1fe805b175a2dc48b0918722ca3de48d1868520921b940fb86cb07d20dd408b405b844601bc1e28213095a016a26dc84d1ea912b610f86190c6e0d842fd84ad147614e487a8863108613947cb8a10895b087c30c863706c217ec29c84fb22ae3e5c58443c5844601bc1e285fb053a0d9414c845b8c321bf21e2c21f0c3217ec29c90f510c2218c3d9884305322e0c1e283d91fca178a1ecc77516210a663ba8a44842712b4109813b14e212b4109813b0bf614e40a1823715a5084e256845b042629c403785fb144a2cf41ec8f9115a6106414c869515f21efc7f287b310862cec0e9854b024e136c2b043d982b218742fd863f22ae39ec4308af908323f941ec8ad288b7116c10c820d13ed116e037845b150614e435f445b80de1bdc38281590c3a1bbc3458fe508b61bb43df87b30a4a231437a8ab08d171a34345470580de1bdc30e85fb147a2acc37ec8c50f66218c29c863e8def1bdc5418a2913ee18cc1b08a810a9612bc1d98a5a8d7f27dc30c85fb0c7e455c430886314b61ecc4218fe50d7d1bde31c8a29043e05641c786ef0f461a2a377c4250c663e441b0876f14161bbc51d468b8dee1ec43da8f310f5a1a543458419024a1be67c88ac28def056421285fb170618cc7c883610ede2b0c58486ef8e3a10647ff46ed9fbe1a5420c8fba895b12b40b591870c2e01bc31c8fc51c2d12b603785390959186e092899c895b186c14e81df0bf608340ac863f1cf6218c1de841d0f6612b452246e982b61c947aa46d5883e3e52368c3a91e4d1b360bb902e8d7f27dc1e28a808d5f0e9c37443d9909a2cec74a8b8880b718dc2188e3b210e22140e383fd0cbe28a477e805a85870b0c1ec468d871e28a21e2c1bf0a963ebc0e98127078913963878aca89af1aac272434f865a0ea4122835b069e2e021e2c561078a135a345c20d0f7117768d1903722c917563918a688b83056c0ac871f14d1157e3bd8b368a9b464c557406f849201bc3ba8f9116cd14ae3bd8a2489bf1dec54e424980de3e4c0378f910492021226ec9ad118a267a254c23913b10926111806f1f22077c0378f91049205aa18dc0a30635092603790750a7217ec3ba8249165d0d963ba8ab886a3052c67343418c2e458432a8292846f3e440b541798ef629c20b5c77b0cc5047e106861d22b101be08f806f02d615340228639134a10943178fdb02f23c840e383fd14523f643b78efd0e4e35d41f441df8eea2a2a0e4d16507f6071420f8351039227620b5c06f04460212037c06f15b605ac317811f00de17ec11b83610c2e26c402284dd0a72282c2548ade82d70a14037c11f00de17dc11b8364820f1dd451b406f823e01141b28e8b00de08dc30b8aaf053e0c544ed8b25146a464c15287b50da61fd41a0903f035a1c340ec8b0680df047c1b2862f1fb23a2c11b83610c2e14ac037899f023e01141b28e8b0c5e3f641b082370c2e02f4295806f062a029414f85c1084a0d044fb8a3b0b0a104c1cd8107207e06b43868a1102961772083c5390c5e1b4c0b581070186077c1f3406f862a029414f88c507ea0a943db86d30fca) (ReplayFast.packedGroup 6 0x45e4ff8a988227186413a40cb84920b6a022cb6502ae3b5201bcc551bb100c601b803106fe011400d8e8b0a56087c06086e709be2b040658237054d011630c8031006e0dfc29585fd043a0114591855f0a72414c00f40458062137c30c8031006e0dfc295821d0ef6072413a8b3b04d608f201bcf91006201148c391610d0a185c0e281130036087c0bc83390ef6137c5698343006e157a089c03102f2044c591855f0a7217ec3bd814315a5044e018804522c205e4108877b06ee137c31a8ad3162e0d0c3e180cd0832157c3f581cb05e61b9c7e340459f2200c429581790422011400d821f1d160c940a08be502f207043bd8b1709be18d40988ad2808b084430e80451646157c29c801f0f66218c15140458ef62b4c0c58a9c80630ce42128031038e183406086ab210e221408d83fd1452114418d83e902c201147df903e8197104c19483f3037e4664050829f062a1ec43db8b050fce1f942ed87530eaa0bcc17882b90186031c065822b04aa0f9c11d8153022500c62128ddb084a08b41fe8031024604cc30b918722c23c8c7bc811707d21b2c19e8d5482470ff431c83af02762692018cf91006204ec09189f7141617dc30983e3028500c67c883130246183c309803114ce199c54040318b9246641b687b100620f4a1b6c61d04e90c4e1fe839085cb08dc08341e5974e1f047c2815d0c321c8c7aa837703ca2cea125c71f0e462c62103c10d03f107de5d38f31102e1f0c3f587c502ba1044189829f03ee0b9417785db06da1b72098c4190495006600c83b7026212020c5c20703150f163b283c480bf101402f41c38bd6070a210c6011ef505ae0b58b9e845b0f6c116420d841a1fc2083c339020d0b9e24882e6878f0fbc1e3405f838a017a0e1c5e503850da625b864681ab12843b540c981aa0ad201bc4cd0191001601b8229000a1e92125c329156d092638f8723143504f61948395027908ce38f85d4831718f45d8416984963f9c524406f84c20a5a02dc33902d201bc02d91350491016e1b4806f1646016a037c233067205a4201845b00de0cb4556842f045a42cc1248341031501be119845b00de0ce40b4842106822904366442183163e440424233867205a431c8fe506d205ac11985c286d30ce47978168866f0fd461a8c5e84eb09d415142a983260cda152c61710421ff214ec15b14cd09263bd89c88427061c0bc4169820e1624210405b80b6157a083c187095a041c0b4824909aa10d410989e084933d2c14e4169895a041c5b0861302460a72083c4ad030e041c0b48211054905a6256810706c60aa4022816909aa092418685fb06d20d0c50342a9820e12b40c382a583be05a626a8f4b0491041e25684af0552041c1039179084a2f4c7518298820f0aa425784ad06c601140b482a5061a041c2fe8a34820f041c30e8c3b0f7e1ecc2a6436986ca033436b831510b90a960b48045076a379415280310f610a9651a85fd0a9905a6751816907ee12947e7829f062a0a9414c42a9895e12b41b1818705510bce18a90628553084426e806f0832187430984a522fa0a7c18a8c3b019a1b4c3e183690fd60a641798f83225e1b9c27882a889bb05a403744af895a061c53f81df02d318bc0b444ad86c6061c33981790c72011426f84ad13ea1dec30e8649144912b60bc91610c2e011426f816b0686157c36c84b5052511ce2fe85f914750d8e5618363054e3d2c14244498d663c9a1b1c2a713620a1409d847303150a9e3bd8ad284eb3e1c8cc4187854e09d40c3865306631dec57c42a784ea061c3bd83d9054e2be2164cff1052109d60c389b9059209d431b81870ef6062c0b48af885930dfc13ac3d9030f09d40c384ad07fe10c40e380c11e8a08c4140875d06620b241b14275830e12b4613914308061124060860d046209d2256c1870b9e108631c87a2878b1c7c3364187830e1dec4d58662830f0f143bd8403030d0f162118c00830f10841e28186894b2c8c1b2445b878a021222bc31506d10a9636982a488ab1cdc0068ac90e4618ea224c40312411086490816a86d30a7c152420b8822082a18dc1c70862030430688850636421a1b0c3a10695082e10585e086bb0f5c74d431b9dfa3292187c115203908b62f385ed045a305a0a3c007028d0c1e30f86e8860b107438f8f5885970f5c62b427d824a069413e84da854f115c442427d895a1ea213cc1570d0509d6375875d17aa1b9209ec6bb0f1a04f2134c7b318be07442e88306846709a436c86df046609f438984a484d3184c80d8b8704d21c5c37882a683971b6436f81ca84e31d7c3b0868503f508be1d1835c84330e747ad8218845b09e43b741f595123f540fa41e3a336423209ec3f3140904c6098813d004504de30b8f4d22ba04da0e4c54b095d0536116822f1011002600480ad04ea09c40a68945038e429c0bec6250c12078c237414d9fa609c42d78271029a18943058645035a446488681c510fa42fc5c288070596112c0e48b391ede3e64447817d0b590536312860b0c8a4464886804307f63024806814d0c4a182c0e2887d0682201c12b4271855e09c42938fd284e3182483685430b89025688690bf10fa1a1430483fd114a1b9404a80970cba1b1c13842eba12e156213ac00904ea272410d899f06fe115213ad059001107be2018274814f42d461d4035a33a)) (q (ReplayFast.packedGroup 6 0x61c508812716121a4c2d78b0c8317188c0c38a1103163ccc5838b23152606e61fa839283171ec47988b6518762bc40ba8ac2830f00c45878187031626e40dc8b110c4610740e58af922320fec090862d07222bc20e5c11f037300c40c589b9030e2c3c0d68af9081212f41bc8ac315e206ae1cb815708220c5c06683728317062c0088b0c831700c42db8b0e830f00c458782091372061c0c4c5b71619061e1048011137105f6101919282f3071c15790a702fa25120b5c9f9043629ca049c0930165058631081591eb2355c39f8a9a8293150c83641398402074a09bc3ef105a196a099c42f0ced03ce03684888103147c2cd402b990a38547128291052e0204720802b026e34da015ce15190a2f9c0158e45097204cc287851909ea0b742a386050e6900ae018802b092a3aac414882b01e63e9441f8cf7008e024c2ce8e490cea3fe4155904909aa14f209bc0e701b639148578cf681031a84248808121ca2de2040c1391a6e1a8486c84910cf6016401587910f92207c0408bcb0486119405282ab025233dc09b8d868273124433d8059005604e4232846309aa05243c887c90102036c5e58243031a33dc1558129201a361c0218878829312443ef41398d42439209bc0430922412400784d51b8a2de417382d7103d04ce70a8e490cea08a48578cf7044a09043e481331c9a1a0436081890d4a392c00686c50df62e4a099d0af19ee09043e687f90cea2e8c68684d50d46436c725412f8c162e62091c7771489047e3bb8b10822713dc78e40eb815a02c600885b700410046186801080df16f40564011815a16ec05680111ef2461c8b0919b04a2459409791871ef203ac09b80b10b7a3dbc68681b700dd03ae8c391610d0a459409791a302920c741308849156903863bb8a8a80bf097c8514011815a461402f801101c206b4562893f157e09bc5269119217e46044478abb0e3e07d406180eb225e044a070c05f015a461400880e1157a1ddc5624011815a00440d6805f22fe4614137893f024604cc08f40eb801a06dc075411f815a42fc43e893f04de461408f9170826702b48c280111e5a044a091ca5d1616048c5794011830e04e418b80110b1202b4894805f06fe1cdc8c29165234604bc19281330e3e034c0b0800c82672bcc3918399026500460568011027305ac056918500be16240bc813922ba3de48c39161013e466c369908d0316083c5d887bf0fc63d24006871f152904e6056918500be04e40c5c77714b904e60568e9d013e0c5c207860b0c42033409c4187815a017c0bcd18515f105ae05680e1a30a0382055d0c91fb60f54604405f815a017c055805f22ca04bc7bc915d0812182c3158589038a004416688a52192025c2fa82a506a615620b0d0c91ac606ac0718caa82870c5c207820f179a2ec202fc05f0672050c05680e10eee2baa0a1c05f0eee017c05681430672038454541438c4210247f1809f081e185c06683170273083c7fb81f280bf041c02f411f8c2a385c0978f83127e1d942c481c50271017e08f805f020f2244056405f820e02b48ae8f7922c20ce41288de1162a461c3b281372336052402f8265086504ce0dc8ec2820f041c09981431f06185470b812f127e16240e281390159050e1fd842513c504ce01881070c2a16240e2840902662d0c8ae8fe322ca04bc0188b430273133431385410bea0bac243413389b202b2091c0cd03e9041e083811f867202b4089d165025e468c8c3893f109245441b74107815a0ce45a280e1a2ba461c8b086850c2e07143149183233636ec38d82591fd6143444940ad806202b205ac4cd20950216251802080b70c644d6403180b602d4018821280b702d431c816b038202d401882110662100c02d8539046e157c1b181071646184c06684df04e22b040fb81e480b702d4018805b0abe17ec0a1808480b702d4018833100b62c8c26f81130a5604e40f0809f01c208dc1b14113816a137c018833102260b9205ac1330246047c1fb81df016a016a099c123023e3f94018805b061a0ed40b08365094a3aa436b813306c50586091811f00b60c3414c803123321ec4798891f1e5e0d8a099c4730285048e08f8f4b00b5047e08f8031030e296a08fc03107b23e440188363023e2c8c58385390bf6050a08fc03106c6247c3df87b307b2047c8cc813b1421047e0188a92810b3e441b140318c7200c4042816a82371aa41c44085806204cc14c8161006204cc14c811b07fa048c04282230c3a0c84238912d071e440c106811f02ae0cec20a87c10f5a1ffc390803122060ca4042822316de0d7c78f80210b622d62099c11b00620ff4091845b0c261d7c38680850fda1ed43fa832103b244b4881411b8062048c22d83fd050a046c14c813302c316cc0ef413380620ff4091845b02360a645918365062a0a7c1f88fcf0da6247c06684190f7e1f0c3e087e30fe61fac3d682bf05de027c12981e10242187401883fd0246116c309875f0e1a2c8c1b283f1010a088c1d0834b214a0694193910302a6107c1d68382824700c4091841706c9048e1fe8f7707e2048c7bc809f22c21b4c1fe803113c60a14211829f062a077c15f898b123d048e0188123043a0a62091c12302630ff47bb412380620a641fe8031050a046c5e9801f0f623cc448f81df0772413a08dc0311f9e2c8c369845706c9) (ReplayFast.packedGroup 6 0x190c2cc4137842e04da120c5b7015908f636f82f8845f0ea48874227831e37ca112c57d061d050e2d785b521e1005e0a182270cca005a111cdcf191e06446c741cb9b9a06446c6417b8b3638aa017c68f1a4600ba0a1c2270286126c2468cc2828732ec24a8eea827b43fc3c8402f909611b479f802e818b17948664045808a2d8411181ff16ce050c59b80c507a213f459240c5844a29fc09e8209001101160ff8b6702862cdc09e8009039616d45a5817914fe082403f80c5164a0e6c02240c5827a00240e58143166e16bc111860902f229fc104917d0da642fc3868b5d07ee07fc5b38367083e171c0bd8a35018a0c8c557422382862cdc09e8009039608bc0a990a714fe05640ab8b61164a107c30490bf22fa1a142d7871b0dfe1c0c111422f806207fc5b3813d0012072c1128a7f083a08bc51a812507e6080446487bf0f663ebc5ae85af16c208ee1d08550845f050c59b81cb223204840ff8b67044a29fc20e8031027a00241d0822f16c208242a8422fa346072c0a18b37223242fc304917d0d0a089409e86250b5e19141b789d9095240dc38d913516ea143428586ff05e908960e5814302f22cda109c45d1ea907fe0e5814301f62cda0a1c13d0012072c0ff8a35044a2d841178adb081e08ec01883a30eee2d9c1098a7f1aba050c3e083bf07da1ffc1af8aaf02a22c9211dc1ff146a0fac1178adb044a2d8409e8009073a050c53f877706fe2d9a117c24903fe28d40e5842f0899089612482251d162c92112c1ff146a04f40048221039610243bb8b67097a0dfc56d81ab14fd07fe12481ff07de04f4004822103963a2c59285af16ba09e43338a7f04a200c20ffcb61027a00243bb8b67045e29fc21881c7039618a41d181cd04420304306871d0c120bb40f78aaf017a00c40508319024a0724112824116ba054c20781ff15b60bf429082c519d108be0e5813d00120e8c1108d5d02b208bc3e08b5d0f5a16e478f8b4a827b08f409e803107ee08ec1d78b24847708ec0e5813d00623d2c5b383d10b6e2d8211dc1cb027a00c48c2823b146908f61218b61039604f40189185146a2cdc10d877716ce092c592823d16ba1bd453f8251886207ba125c1cb027a129c01842438b6e072a09ec1cb067204f412180b1043628d209ec1cb0b6e2cdc09e9181164904f65b0824b14fe16cc09e8a3484970ddc595880110a62a245ae893f040628d2121c243006104f611e813d16b9090e0e580b1146a090c53f9129164a08f43338b5c8487090c1cf81cb016228d41f58411087e20643d981d5047a2d72124c77716cd090e0e58319062e2abc56d877716ce10bc1a2424187de0f0211ec5bb039508ee1da83f70406413c53f422f824e08ba11bc031025228ea116c77716dd08ae1ff834e844b09f42e584da84470eb41c3421f89fa00c210ec6091f6d084e2008fe3025e2214007908684230f141258b3e841b143c2b741f18c46107476a81f083ef10647ac40a5814a02b206dc385191e340406d8d40814b0c84188832303ee02920aec60722bd029631384e715d62a3c1fe90bf10fa18240bc868514a60834448906d07222b6c37286550a6a150c23e8acd014a13442808ad70186095c69e815d08c22b7c2d7845482bb371c5f5815d21762b8a106c2030412282c4d880110b6e2b8a0fbc32103ee03ec57541f786421d94828832310fa1b1c44886e483eb380c77181931b6107ce28b81f3104e31c20f9c19f1af235da0e0c1590539069e5e38bc916fe06445eb41898e8600320a6c50b0be90446260804121e1031620e875103820fd40508601024e11643d887b70f6a3cc40a687e510761fd44228719119240642b181110bb21524062831101ca03b4001916909c61b5405a8b24818b02841fa8337057a0f3433d8039018a1f441b08242830f0cb420f83a70e622ea2018c1f30062296c08f817915f1047e08f89b9030e03ac508418783e6047c4dc818903e600c452d811f137244a45788399030e18ac2c4872304360f440068b1117aa10c48c19087018216f40d88c9d0b561aac58082e10d82328a08fc187161200c452d83a3034e2c3408f81f514220fbc3bb90ad05f62c420fac03114b607cc204837f02de2c441e88af0823f00c452d821714220dfc08f41a78746061c21a8221031a00c452d919d07762c240f985b51602069c50885dd22ca43247a3807f1909069e0c681cd142d061e08f8187137208840f9803114b60e8c21a8431068a421c44280c10c1a2a4c84282ff1749061e2dd81f28063061c508820303e600c458681a70b5e2c220d3c1f300622c340c38a1103162be41f781f516223a2c57883990cf2069a018c18b00622c440fac77715f100c6310818b15f2061c50881f30c5200c43df87b30bae2c1c7d0818714221efc3d985d7160e15040f9403198761be2004c031001104fe018813e83e700c458741e5806227920efc03113a5072e0188b62831700c4587818b01f62c420c5c1cb161a062c4dc83d123022bc20e5c031161e062c0d3c5b71371062e018818714222c3c0c581271612072c3e087ad0b722c040ef807f161a07940ac841f034e0e6c57841e58062062c0e587c11f0a1eb43df87b3030e28440938b090c462c3c1fe85b9160201fc0ef8b0d02b21c7c2c881a70b9a0e3c8c9844506462a4a0efc0310b5e2c3a0e5c031161e)))) (q (q (q (ReplayFast.packedGroup 6 0x4e62aa8a2480ff01fc00f40959122025202dc05b139104960e281c72071047e0ce81971af9020629180811c5503fe30480ac81a7328400f40bb803e123c6f340a9970604947f640178996005c00f4085864a3b0a038c461003d00d61ba8fae803f02145998035003e01c451680a9042a077a01ac071145a007c10a80ba803f02b40bc80ad01f6034c08f80ff0272007c59185af02e1007e0388a2d006a03fc056887d0da6007c55283f50142464c2b385cb22aa1f8209cc0ad023e00d40548071145a0a7479981b902720a8a00fc0ad023e00d40548071145a007c14e81b902ea04e65918aa103aa2a4200fc0ad01f6034c08f80ff00e228b409c8175024a2c0c00f8afa82eb00d40388a2d1e6606e456a9135153d05c60388a2d16b2107400f8afb1692049411d4139815a03ec069811f01fe00d40388a2d164609845ac841d02720494580413980e228b40dc8a9104762a8a08fc11f01fe00d405680a900e228b407d817102722d4409384591e662a9c5918b4c82e301c45168009139e2c8c40889a88273107431180ad217e1c4c43e803500e228b45a7812708b204e4182862d163a05c4591823d030e2a8a0b8c5c700e20c8c132411f89fa3db4130829881ff02a44d1803500e228b407f8a571fca29dc0938459148e2c8c7998a7481ff02a44d1803500e228b41f98b83024a180c0e88a75164602845234035815a00d40bc8a78806b02b485f870d01f61ed442287b11e6202a40388a2d006a3f9408f89d716a2049c30085630ba63f7c07f411f806a1ec479880a909fa2c745b289d4806b00d401840ff89fa2c7201ac0ff0f6a1fd405680a900e228b407d90bf0e1a00d41578b1d052229e41ca81d9150e274201ac0a913aa03fc05680fb16b200d453c87b11e62053c5a940ff80e228b43da87f5015203fc58e811f03b2275208fc355015903fe8ce8a7901523a2c3d88f3116b22754805817515ad034e05680bb827e02a605685b7230202b407d80ad05320abc5ab407180e228e4054407180e202a405681ad0b662d5c14c8625225e11ba038c08500e22d5c2d98b3280e301c4054c085166501c62d980ad07f6182c53c80d300e20aac60481b5223e2b5a038caa500e244d456b4071815a443455280a901a616cc53c81ad16b2446409083fb010a44b40758b1d13aa055c038839b034501c6066811f05c6182c0e2807b01fe01c44d08d27022a06140c08c23017614342cc4071a09a092c03980711b9637246e0851b0faa374208fcd350496370a069c5b314f202b40d68b59221a027c305831101a62a9418f8ad7019a3fdc28040d3815a0aac04a4085854a2b5c05680d30162062c04289d5089a10ac2188b1d035629e2069ca2d0316034c1528085015a10d459181bf00360a9c2078443154a05c43df88191762216453c839f086207bc08f41bf854a2b5c18b818b1d162c741cc82a5158e28b41f78085087e20640b8c0d316462a943d98085037e204408f8fe5169d034e06980ad02e228b43bb8b590aca29e2069c77716b2034c0ff41718eee0aa41588b1d07de0a9404280ad0bae05c43d98819054e103c18b843f074600248948a7885631ddc1f78085081a0e641538317087e20643d985d7055307fc5a642a795ae0a967c8818b8eee2d6209fc89100110216042822113a9021605680b1043628b200fc0850c460a9c7f2813f154a07a45ab913515ae30ec3df87b3003e149c516413f83d22d5c0c54085815a1ddc26a81e916ae02143df8765027e002459991810b6e0a6209fc1e916ae0a92042c41d055607a45ab87b3118a28b41548777166624fc0ef81e916ae04fc1d084090c2213548b28f79114a048404b855101090aa60f48b570f66231451682a7223215fc85f42a78eee2cca152c14f0b5e2d4a151cafb03aa2d1a14ec12122320ac2134cf9f145e028455441f38a2e07cc0cb82a881a7083c3bb80ad16b209a451680b1089a0024217842b01a62b5a134c77716b23e440b8cad70bae1ecc40c87b11e620fbc1078411086a0c5c5d8843f003602b41d185b70011034e0d58b1c813b07143138609013a09a425481710a46148406942998e6e0034148c58f0e3e1c8c58f405f884e017a142c3f70d5d07f63058fa31e46376403381fc84fb1d0469f427980ba3cec1024269a34618c41e585dd03f106fe0df83eb04d109d61d0803084d3028413442718b82270a137c29b229a0a42135c26b032a06446c5426b9b92066c6bd425d832a31b2124c64f1159085e30384cd2221081634e825c81a7085c214843108460f5405682b30b6a034c12480ad0482002431881c70a1e190c2fa8f230b2e09ac11c86430b5e00347918009040a09bc59d84cf008909be5098721144d08160228777148a133c5b740d3815a0924056821707aa034c0218fe3007a16d42148431084609041598631038e143c32185f50b2e0814135c96f001a2c743908b58840b190c7f1800900fe08e40068743040908e610a82211449081664283710ebd034e06980ad0c6214cc269820481a718c406980ad0c1208e4287906c822f3e7c08b80a1143d09967cf843684c316bc05642378062049411b425587660d6a128cdd9202d085e05686311fb6071c12885e5042e3f42128c0ad1f4e18c47ed80ad038e0b4a125c60b09762292015c02b1c8509267e8906c848736bc0cd8cc6842f) (ReplayFast.packedGroup 6 0x163388004803305d41078058800b006405680b101b2001204bccbf044a331a047cef71e0608ec66640659cce007c729406180ca0182002c0050622023c1db8099012e05041228b97049e09ba04cc0ad0b6e0264059808f076e03f433b813311260f740a086a31a1a2e02059cbd51ee5026604783b7015a16dc0028311172e05b40a0408f815a16dc00d80b10b760014188808f02da025e1d8825f234e14fc35286a302cd023e0188139039214ec59d4061990e32341188c8880bf396473182311cdd00160568087010606ec0d881b7062216ec2db80b10036017c04c86430c8204f40af8207000602cc00280df1a763664834827d0019001604b827b20d20a1c7138d8b1b92390c67d8e1900c2043c05c808f0009025e04b8bbb19ed025e05c8be1012e193400680c71c5617d2063c7431c8502ce18880030462084406f80b319fe373405c8be10b16025c326800c8167037c13d8287016633b46e08dbf017a0aac86540b3843a162c00683f901663924712911b1c2902ce06f80c70166363c88d8d828167043c05940c799e2384421c80bd055604d2059c0050f4a023c06387c901663cec5bb8cf2842308c46938d251a6e34fc13d82871a6634c434f8f3d0f49081e2a0809882bf020c02f8099027a190432185b7003602c42dd808703621504188800312ca34e46e380df19f202e45f080970bea05ec8b5913881a30a9c154409980be16dc058808701060c446028627013241846cb40998c4e41ac532901280bf16dc2dd8083037606c400c809900be057c068838d02db3e4407e415f816203441c68f91020203d439b80631a3e2244049405f803206c40dd80830b7616dc04c8f9100be04f6058801901b310f40ba405f862203f428d805e81332dd48d680d90132134c09e8627028218242fa85590e120aea09ec0d909a6026431391ad16ea413418883d502820b64136813d0c8617d42ac8701229504f6313918308660e243f7838b0a5104466cc82e480471cdc22a800d062e084200cc6710482006c7c98671028202b431581c7062216ec00c8609080e1d7c322876123361a1438d91d11fd6143c26981f9040e06cc123401986223e4c0568671028216242dd91290c56071c12283b7003204441238baf226605b401186571ebe156430490b88223044432b865d03b104461888f930ce205041db824f0032091405685890b7618ac0e385590c12014c2fa80f10b7a1aa41378ae709a60c0a07ec01b0e6e0034077c7230e3e2cba032c0651caa08ec72f406584ca007c72840638422086c0654059843627da016c5450159003e35286ff19be309439c400182223a3414a8001098a12ac25b8c951d123a1c02c800f031a04f4759400f852a00042628c9509563a2402c84b71d0e0444746800f005a19bc75980090f261354151400f9c2603bc071819b032a342416b8d4a800303f414a80ad0b6a16f401381111d1a12fc259815f1d0e3a243378697054a21bc4368f8b1ffa0a747f08d090002018c0328fef1bae39e426a800f04ee00246ca82e71d0903f664a80fd004d0a560888e8d052a0b6c013824b040a0b8216dc2eb1d0e0b6c14a81111d1a13dc6848e1301de32540dd8dd485d70a540888e8d003e08c4170cc951d1206ec17542db852a0b8464a81bb02223a3416d8e8704623a24175cd99135d0b9603c838885b70a541708c9503763a1408882db1d190b860888e8d04ca007c1028e891d0e009c5d18e8f05c214b42cf82e485c3300c2ba8569029b14440a6429585d6044414a81111d1a0bac64a8205004e007c74382651d12300c4a780791bae201c2ba84f300121e0c17042eb82223a341758e8721161d1c74742eb82223a341188e891b323a4408887411d190b9639e8e9085b7422c3a58e8e82230b6c74482e5192a132405682eb004e08947438111008216ec2d7908102bd0bae05682eb05e2150400442f185ca32541478e851c2613240cb819d1bae23646ca42eb85ca325405685bb02223a1c0db8d950362375c08781bb1d0a063426482db1d1209ec73c869f10ae1f5c7488fab0d4a0d1c6868e8e85cf067470942e581fa009c16d8e89098608ec74390af1a1203bc70942a39f160a8a07ec0fd1c250b860c88d9485b70b6c64a86a70962354c7438293004e14546a580e31c250b6e05690690b6e300c2ca8217001215c46eb828f1f690b5e6ca800f1bad0b4e6688f0f04aa3c1a166cb1702ae29c215ec63701810ae610a820913dd075e066810303ae1e642e5915483a30ea460a40c1a10e0304306888503a240c2158c4d70ee10a9e10182a682e3086c0b842af82e2083c4f742a99442083c4f842a7843629b2152c48b0d790a8e2458462853b122c23d401f893a007a14cc537003d0a4e24d801e8523126400f4265892e007a12ac495003d092e249801e8477124400f4231891e007a112c48d003d087623c801e843311dc00f4205893e007a017c403005d062e10d818a83ff0fdc12a41c38be6070a092c18d0249017602e820483df06bc11241df8d4a474200cc0130031076607f829283ab08c40df41d18b521b0a088c681022106fe10e80ac836b07bc05641a387d608620c5c319078d051e0098146830f03ec00d41818302323473380e71a7d06060c08d6b01c633220c0c0fd18b5014e3b080530eb505d6512820314e105c65358203143d)) (q (ReplayFast.packedGroup 6 0x46bc1268079193e46bc6ef8ee70a5a3264636831f0af615a4193852319ae17d462e80330a3a1f2413c8cd4826746bc102813504a20bec03c81071bbe3b9c296831f0af615a40a68db30322081423a91af1d76009c78a81330a4600cc3568d6d0f923c4c79d8b7c85f709442d081071dce04f2128c10703dd09361218569042d090e17f8217008e43c4327864b0477177c2ac41ef80120ce4120852c826b08148d78ef5026a073c05c82051dea03ac72b851521220d4c00c41cf861e0cec7b3850b062a17d400483391e5504d618791af031a045409a82fb1b4d05b60b68ef9197a0994776416d873e007c1188cc4822b37e472b8195197903d625f8964809b08c4144874d1b4100fe08a804d007e0634006816d0462073c77082891da203a46b49081007603d468d41cf832e06741d7416d831a05b476d8197033a0eaa0b6c2891d9603a46b39081007603d468b4115809a04540838964822b003401f81150afa05b40268041031e073c1258f291c01073e0208f291c0d05b66d7824b1b690456026908b008200fc1878f29022a0634020908121220234009800d0226217c7e94115801a15f43a38dbd031e383a026c03f01ba0134076c16d0462099465f40dd8606331c1028f02809b0034026857b0afa090c132874719b50136026807f198d013616e83a50d1e044c0068265172a314c64d82b701ba012c63781e1031e073c63f8a0701da013411b40ed80960cec18784e90bea166411b83931f52093206ec31508d900fe0c68f09007e334c11d82551df63c44187800d032a066c7058db903de15f402581150226217a01fc03f1e12063406e8efb044a0e3400680ed1c1601a446c8dd91b7234840ce8ee5051203d476940ed801a063c0cb8db91dca221c14480671da603a46b940dd8082212c794857d1c1609446dc403f9e12063401f8f11044a3bec02080dd1c1642046b9800d032e3b9407682891da509460c7800c81bb00fc78882250d323bea01fc3a5031a003406e8efb0762382c46c80691e5236e46ec803f033a34840f08eb11dca073c15b828904a2281a1d8c00d031e065c6dc8ee5110e09dc144828300ce3afc7698eb1223635ca06ec00d031a010479490811c1635cc0c781971b723b942be828901ba03a40898d12875f380446c8dae875737ec46c8da8824b0f841ed84470249025e6558ecb04763b42047c08f012e0a4c12a8ef082d7266c0b58a14874f0c7c19d8734873f3c1411d8cce873b03fc07c4395872a36321ccc6a305e10e5e69d82311a7d0e566c582311b110e4e2f8856b104105ae0ad815713e5004600880631ff605aa1c6cf031e2208c477b411d823a14542d3888285f701dc28a82fa841f088410a871f144d05ae38f816b041e080c513417181d60062068c17101a10e1e35382f082bb2a740508a2482871a040a140ad82ba02b2055c0ab01590e167c680ac83cf079c056437fa29602b20c3c1870159027604e80ac842f085c05641fd83fa02b20bcc17901590de68ad80ac86ef13bc0564143828602b2062c0c501590dd622680ac835706ac056412f825e02b20a4c14901590dce21680ac82df05bc0564371898e02b21b7c37901590db625e80ac85670acc0564301860202b21b2d11901590d8e85d80ac86c314bc0564355a30602b21a9c87d01590d3e88680ac82a30544056434b86de02b21a3d09d01590d1683380ac81f703ec05643439f3a02b219ec62501590cee32080ac867316ec05643318b7202b2193c62701590c7e30280ac863b18a4056431b8c5602b218bc54301590c562a080ac86271914056430f8c8602b2186c60701590a46186830f199a0a44669430f803e0a4c788430d9df632fc1028ef68607092c1328ccc85ff14c405642fda0da02b217dc5a71f950be611d8ede85e30a7436041ad8c660bc2058c86b000e353204ac5b50159015e02b80950159015e30b83fb0ebe0714056910d223206b405891a3170a112c7c08b39083e189c83685430afe3a9402b88490b8a223c08c85ac821301fc1048108855f13ac2cc417180e205c4157411b87620a7417a811b0d810bd614e8f7285e30a742c042eb886206d2173ccaf196608c416d42e59b9237341188dc685c301cc00b41a38652068a14cc5731c19093e12782988157182c31580aa85b732b476b82651db1015602a80ac85b308c463c41839ea22f840c142d798ca368c11d8da0852b0a5472942bb83620ac600e8f28855300e423342a7800a02e2152cd2901590a6614c8ef4854742fc056429d815a19f433f8d2880af142c403805685333c0411d8cca852b322c11d8e5c84fb321c12a8e5084bb0a64022424f849e089412a8cbc849f3bb41498cc4848f321c1488c8c8397091c73381cb04aa168472f4247833606546d88d7d04aa16846d542238526395210ec3ab0379084638681be840f37dc6ff823b18f507967868293199d05d6148801f199505b6663801f1de1059e7848efb0476334a0afc6570c96195402940ef81de19aa09fc265191504f6111813d0336063c63e413d84ba35fa09cc2b10edd01960328c8a8253049c09489ea826b32f40cd8e5682673c0469e8e04821f445c2d5865081fb182c05640d99c8639041188e46818f08c465740b9827e02b2059c3df1391029e0be8203014d026609f81e480b301c4643400580de0012008c0110041) (ReplayFast.packedGroup 6 0x17e0d8805e810f1694009916a80db1db418e830f0a16144c0364085820e03fc281406d8ed6305c11f405f80be246c12b831704ae0c54043805f1f2209040dd806d0e6e097c39b842720ae02fc0bd80c880db021419c80f5037601b4075808303120362036c24100be095c03c80f300da418428a8309056a09fc325865704ae0ce40db81bb061e057c203837f11161c6a042c24120d20bd414680db016207cc00d405f81fe017a041c0b10031017e120805f016203ac041832705fa14540fc8018810706ec0db83390482017c04180b1003604440e3831b1ff6421c7ed909106261cdc00883dd07aa1d7c098851b010a1adc8cd828706b5021600287610ebe0c4c0dd80b10a1e024c7f5843b01e20212049c31301d602c4083850f01263fac0788325022e3452098c26d1f360d6c8cd41118482017c06dc0b102e1022e17a83991785017e0dd808b04ae017c289811107162f0c119405f84ae022c0dd833902ce017c00681310e86036202fc1e30116095c0b3833b061e02c40dd81b70672020c04381e517aa05dc80480d9045e0c9413f80db0476305c131871b0e92017a131c6570aae0f3c131423b8d561ce4286855720aa193206dc88b05860ffc1ee83e501b507960f1808b04ae059c19d833908561db439481e5026208be002822283cb0cec18781bb067209cc84f83830666156428685f483c7022c12b8167061e06dc19c80b103ca1cdc1249009000a088c1928407045e078c3af41e58116059c0dd83390162006c006800503ca0c941398145071208ec06c41678162006c17a8399051a046c5e1802302cd095e07f82fc84771cdc0c4423381de0032098c31501e9012e025838700c902c61dc813100de0ce412082a304d61c4c05840cb8196080c1198468816303fc0bc83fd088e0f8405882a306a61a142258323047502c65ba832701620bf211dc0ff064e041c372815f0d92095c11d85f484d70ee415183530d0a112c19c8dbb0646041c3724265820e097212ac11508fa0182128c3d71e6d093e30180a8849b1b4c1c240af81fa071c05782ae83fb07f401e88d921024242125c31b210202340fc801320f9091e2a9854f0b89090e1cb8d38832b06540c78c6e833731fc0cd8d80844b2f141988c0a844738cc71c82311c69059e0f2800c815b005c0958ea7015904fe0e380c081db03b40b34115822a04fa0f9c00d000a0792025c04b0529072e67c8cfb046233fa0bdc7370d561ccc3838382815b02b43a6874905a504f607e8378822b045412a82051cbd002e18682430786212c09e800b000e05ea09ac0f303961952032c065026a091a09fce5d027e399a0f5c1eb04d607cc0c78c68840f21fc211820c83e737fc63c801f1be907ae2c5820704ca08c463b41e58d36370a0eec44f21e5072e0368dd9068506860e08b2902ae2a0a0ccc2070332068416c8c76833337c41328c748323368c6d282311b4105b6030816d03360674173411d833204746ff82051bf90226036906900f202220b9c27302e505d6211818482e70b2c1c8416d83e605b416b8061034231ac633823118d105b65278076815b02b40b68edd040a3b7a0b6c26504aa3b8a06ec0dd1e22334c12a8f08827b13b480241398e6e0a42063c0c7195904d60328205044504ce18f81c51f1e05cc2fa80470f11047612a82651c05046618f82fc822b32341258c888227071c43f850f0be9038e19d85690af60c7c47482a50ebe1a1c1ed8407141e17d206dc31d027102b66588caf049632ca025c27d044a0a4c6444033809602b4019824f01b63a9c16f804705fd036e18f804b05f902b60258033015a3314665824b199d02b6056820504aa3c12056cf0d04ca3c02025c033235e02b406d816d06760c3c02583150012090419c80e280970454187833b235e06340cd81131dce15f427b84e9009617d208ace6104ca39b2089cdb704ca36b206dc30f01b60ce417886570c96014a06dc0ad00fe0c5400440ad81b6333c1cc80db199e0c540568009191e3354104821504420bd41d28bc30ece2d1452285b31515036e18a80ad001200cc8d786b902da3b9c6ef8ba3027a31b464c8cd70692044c269850f0062036c0978c3082270c3c19d85f5074e0774327846a815b02b40898cce815b063405682f505160e943a18cb482270ce41878241062a0cec01991af0d7205b4071c11308da11ac06d800b0c9e02c62878d0e815b0a9c654404b8096046442f8ff4806700cc1c3845f0162038c8d7807718fa323c19d80ad0a1614548488c5d008a07ac0388a81058a0ce409e800880ef0c3c03b81cf029a063408e40e3803e39b407185151ae102c61c3803302ea0792056c30d062a457a019d1af0066017618a80ad099a0c9c18685930b36090a019c133235e0174285811506c646bc1288ddf0a2a144c03c852d01620934019411582660e1c77c405d80ba04cc77c8571022a04d477a81331df20ba40738d64822b090408a800880bb0c9c09a8133235e01740c8836b0f063a9c0e581ee832346bc296831f0e6901766ef81330a3e14740c880790a5a02c42bd8ee700673ab46b88f191d7a3c6c6db805d1e7a00ca0c8c1350266121469e82611dce07bc7538db703223822099c133026b04d465e425182560c9c2858fc0849b0c9c2858582826b04d42d0824d1dce04f40f7424d826a16548d78216826b))) (q (q (ReplayFast.packedGroup 6 0x77c5fa85f480670e8c5a24029885211242bc401f8426108200ec013000a1714071805e802b3e3c0e290dd0265004e00285c50032005400e8029002a006400f80050002018415d801305ca05647c8806c805300540118019003e001400080b3028200a403082bb05ca05640a8806c805300640028015003a171200ac0230032017c19d80050b8a00042148e3b1f26050400a803b00c237640e5831500c9008e00280b9003200140198023207206140d082e4804700cc00c805f06760004014908701ae1cdc01f8063004500a600c80050b8a00a40284033800a149c2e24019800a000418880b908960eb4019813b0e6e0062019c05f00020c4422583ad000a0cec187820700be0004188844b075a001419d830f0b8a00cc1a380750e6e091c8b190d30b0e0f6c2c6403380020c4422583ad000a061405c801f007e3d8c13880cb05c9007e00285c500020c4400d8187006602e42258711075a0d1c00cc0ef007d004e02d8b2300110006000805f000a171401c832300320184144827f003e221c2bf803d002640440e2905e803f0064030828901b2001405c8395032601a4172401980be001419d830f003e0a2422083ad009a0064106887e80330d9400280b900be0c3c2e2818500e617bc2c380752312006203ac6ff068d01ce002805f017201cc19d830f0b8a15dc2fa8033048e07ac1a3803e80e7071c0c281a6809b00142e280498afe0a8a00fc05f000a02e419d830f0b8a01340b6856d00921d3416d801f018d01260248cb305f20b6a024c05f0172065c0cc807300923544223839102e901ce14b811300e9013602f80050172049419185c504fe00f40268069023e089c0c8404d864609fc026800500be171405c8125007a1d340c8818f00d237c2026c05f000a171419180b9024a09fc01e823100e60674026407380be00142e280b9024a00f40c8818f1bde01a60bc82ba807b0cec0028887007a15fc162901109d60d3c0a34039800a171401c805180c200ee29380068073017c19d80050b8a0004144803900a207f4125803b039601a4014810700c901be00280b880d303647ed84291fca0b1a028c05f051200e406c80050b8a0aec29382e5017200140c983951fca051c4434039800a171400e800503fa001e00280388003034c00285c50446000422580071bb2386c7c78039847202e2003c0010896088c00285c501a6001c125801d8a4e40e2000c0050172034c000801d00d237a46f382311bd50076000822301a600e400e8dea8073000411180d3003a02ec6f4401d800a17146ec8e1b1f1e0234014801d075a0df4306801b041e00fa000c223000a034c0c780011c3636746cf82311b350006111818f000a171400080391b3a15fc3a38ece807300142e282311b3615fc3a38ec88003034c03380510446063c1418001045209dc00285c50ab6367c6b08ecd1d6a3b1c2bf867b007200cc0ad81551ea61f5c7c58fa50b7e0aa45e5809109aa0aac5708d1280db03845384065808a3e7c0518a250eee0544522405f800a2232029c045049e00c2027ca5502b22bd2019c2a3003500660658018805708dc05c4019832a066a00bc2090019004670e8e1a800b03fc17e83150676004400281af22ca03fc03780b100be0ce4120818d06d2005c06d81c71ff604fc0e780630e6e03b200bc06100ca01da008c241000a06bc8b280ff0366017c037833905e20bd414e83870cae1aa4029825706760b74083815f080e1d7c8cd82451efa222c614832f009e134c0868083001a1d0c015400b8d0a1bfc84681fb0e710016037800b01160044075806f0672002c1cc838705663a9c19382f10cae0bd402f8241002e0034047830f010642447ed80050a1e0f5404b85f50ebe0a2c14c81bc802f0904037800b023603ba008c241064e01bc00582f505e2046c1f0877301de071c07580830019002e037805f0022002c00b801900ca09041878339004e0534043800d01de01bc00b800b00be004400c803300cb2dfc5fa801f17d500ce005830f04820ce4037801700661d843af86850a160cec02f8feb029a0a6410e871a806701e418783db06ba021c0a640278a260cec036401980de0ce412083150a59005e008805f00de018403783390109004605882410016006c19d805f00de036c7fd908721223f6c00887370a2a0f54076830f00de0ce416e87608017002c00b802700be01bc12080b101d6006400d8ffb210e004439b80dc8017005c013805f00de0904058818d001607bc075801900363fec2ae80110271002e00b802700de02c402f833904820c9c019800b042e021c14880eb0032006c12d8010806702c40e381c50031009e037805f0672090408a80650a5a0c9c0058bf3040a2dfa00bc01700de099200bc033061a090419c806f00be02c400b80271e22399c620818100360044039808104b63a5c5ba4033831a090419c806f00be02c400b80271e22399c0f78ef301d6006c008825b01a1009e358848900e6060200bc1071dfe01bc05882410036086419c8cc9002e1a3c78e900508d6009c68e80330cd20adc0498f1117aa0d9c16a8eb906f6041c19c806f002e11ac12080931e222f5480280330d1e009c78e8d1d056e332477f80b100360864334836705aa3ae41c08ee70379024e19c806f002e041c0958f0f1dfe02c4120801b0b16380c0d9873f1dc5) (ReplayFast.packedGroup 6 0x73405e811700a63e440ed40539f220502028c1cd017a080c0f48051022e001c0298027166e2a7446287b11e621c6446480e5000a002467b82cd075200f2029c203039a045c12e8045153a23143db879d021601fc0374051840610440288777000e011445c8ab880a31ddc013404f862e095a00ec107003900f613a8052806b01fc12e8c8a803b095c01a801d0546014401a801d01f6080c0e681e9000607a4504800d81de0032001c35300061b8489a82a3009e021c01e40038646000a027c0b105e20c8c130919b07660914574801104dd00f605882550cc2336419180b2803b00140308407006a095c10181cd03d2002403f80450c06028c1bf8ba3000e02a400e8c4900b22cec7f28261009e060c638401d81fe001c203837f00e619845ce806319ee2cec14782610ad6053400e403580c20c5c1aa8005066202540048079226a00d45b48b730012049c101804515c60a847994035806a2dbc01a8203039a07a438f803d001901e659d803500350186030809900c201cc37086db080e0dfc1b6815106e203fc03c84350406022c04d8187000a04b425a85e9001205140b184f907460eec06c409b97622e9c56640798f7e1ecc2eb804480c3001407f8203001201841d183ef0eee0bf45b7831700fe45a2030c0090746080c198807f1fca014a01cc0f1050201e401c809a804b02540028315001201fc012808700c102ce0e5822301be090a057c281178502b619380d481570c9c16840a7864e096204dc327013502961938344813b0c9c7f54099862e0d5204bc261002500b6193830d005a0c4a049c0ff02bd024610d8234811f02c42294087861e201a01ac2010069021607585dc810703ac4ec408181fe0bb203cc317090501de18a887280eb008451e407381fe4512034c2210355005619385690afa0052033c1070179008e1c5802280cb0eb40b9405f880607443a7404d800e195436980bd031a01147cf804d04ba01fc031805f156228ec1fa88c500a61edc0ec879d0fca1b1c365810b020a159c188831901862b7c88e8b3a80bf4784130805f04c2038c62481350395018e2ad8071200a33e2026c045000e03fc36980bd012a0cc40268a3b140e28f40318a45063a03ec1b88a2507da0c6410580c113ed018e3bb8305144a05e44fb404d866202547cf8007009a2da455883f5118a1ec43db8f310fca159c56f8f9116de1ddc0a78b3b02f22a02026c6030662025409381d30f621ed479887ad108a06a402680e700b6152c0c3801b16e605e438c8a8280b741fc2b18211006101360e987b5108a1edc41d860309c617640c681270ac61c340df8350807f00142e2403b86c20c042668315061a141c28287bd055a0c2c01285530169003639b803b001a013405881c1004208540b5403b820e00ec39b80b1030a00fc703825d0662015c0268063014a0c8c15c80bd19de09a42ff81f702d100fe02b804d062a003402d82b8807702c40c287371bda00ec05881850e6e0c5c6f6804d089600fc147807f18fd00fe006803f0a2a03a4697406380b600ec6f6405b80ae0c8c05e8f9f19dd00ee7038101001900d63108159024e18040b083bd007642b439f803480a315ec095404d816202e2021c0431fe602da01cc06705c100be002805504c2468c7bc912f015e0274055402996de2d1432d8a44804f2ae418c8b44803f01046ee4017804e0072003c01704c2001405c8017000e3a2c3a6839b0742007c01482e3005e04ec7b1833d071e02542cf85a30b2e022c08e8b5b0072085c8358cd9171d00e612e80ad002207d2017cf63084a458c1c7850d067a165c1879015088d00a60188f2f1599007e1cd83a3002e001c7458b16800f007c00b8029005e001c019c0b101720e6c1d08585006208540bc8fe51e5e299c5938acd0c46049c300841b014e1efc01c8a96805f2d1459780b107360262003c00700dd00a600f80170052001c12089c88053005c1c780b1233a107c05c881507423f4c01885c7062200a44fb83531fca282405286d3150201345254029816202e41d080310b8e0c441968017233a0e3c20f88151fa6007c014841d0c4600cc50480a51fca281c20d80cd053e1f0c3ce87eb012a0bcc177807f021200bc3738253020614d412e810f013e39fa01ccb230f663ccc0224033802e007c0148623083a02c405c83a10062171c188832d233a0e3c20f88151fa62824052841b019a1efc3d980331fca02545588109005e074c12e809f068500ce05083f50372067c0eb4029871e2d140588099233a107c1d08a8b102a3f4c0188a451412171c1968ab90622029414f80a107ea03340eb8ad1033e1ec40dc401f87461ddc0028098802f01bc00b801f1101005e01c801f0e921d0c1c7806f074600cc13a8b3d0c3e3f940df8b3b0e26005c03682090609005e59e83770052005c512401f80721d243a180b101720e6c1d0821f003d0136300829f01420cda01ecb6f14762a0420e814f02b228243df86dd15621ecc2e6817c803f02c405c8b2f00622ca42c2861f02f23f940e0801f164d00e63468039000a220405c4039800a00e421581b4807711fc210403984ea02e200bc153003d001e1cd83a3162e0e843a1874d006203fc1c28403000e1cc407c86cb0e9e01b41048038800f100c003816f002e01b2003c007001900e607f833d062600342cb87310386)) (q (ReplayFast.packedGroup 5 0x25c830838b1779006e130800a802f005c293800a80270cc4005400f800a29c400283a30442002c00489f700da3f948b0918708120dd41b7836d00621b4c386840b0b0a0bdc52983eb004a10fc1948121102e20640f087fb0fc6027c1af8567004204b4525400b800a007400d80ff22c2461c3428713001e01b400581d5015e12d42cb80ac8017001400d801d001e01b408382cf0015003e8c3916101fe0dcc01780551ef204bc59c803f162a0d6405284c30535002e201836d06de0bac8c3871322c21a140ea80af02ee002c00783410d62004c18b8038803b006c0048005144a048c17589f680370014004801b003a27da012c00504421024004806d06ea0dbc1b6858508160bdc0d1401d838a041c07f801d230e45848cd8dbb22e203c4053809d1786143417e401d800a01b400dc0ff0036021404190910156143c062401b838e03fc15e80178012048c51240098012085400b80251676006c3d587b323622c8c022401b804a005c0048b3b01fe085400d87b52362074c022809f0dc601da00dc005004a08540048b3b024e005c5388081168a18044228f85004e00a400d802b1102025400e402b848a071c2038429065a05fc368805f187e099a014c30704562c5a013c005108a1fd400480251676049c00b82ab042a09d401881a9034a0fcc28481c90cce1c3c0f6807d06560d340b291071795009600b8009042a0e8c0128031004e18040e480a90036025403f4027800a2a04040822c804b001400b80090eee2c8c0df80450e1a175c3da87ad108a009454082eb16dd00961d18215024e1084012801c802f002410a81cd000e005c59d815d153a180409381d307ea45a43da807f108a016c2a58025812a006a00bc007001207341f78777002e2dbc0148027157204dc3db80a103160f243f28031049a0afa00bc009042a07340c68f91064a033c00b814b0056361200bc215039a01341c240098662046403f8215062a3f9401e4005800a0094003800903d202e47e9801701f60d4c522804f00ea056418281f114760cc403f404f804a0024522800503d23f4c05c8007012a01fc0f881570b0a2824026c1070099005e00280b901fe00940048a2505fa1ddc18b8a4501163e4400b8a0b1d1601a42c240258a4e013c07580b90412041c028808b22c20b04204837f01d600fc0f384b5027a009436d816303ba4592028c10701d602e402b804504ba01fc8b086d3000e3de48b2809f024206a43d5883709c201c41168b3a809f03f40a4401d80fe06a2004c01d009e041c02880b100120734101804d06a5014612e820300a2014c2088203000e3e440228141117202440668a8e80a7) (q (ReplayFast.packedGroup 4 0xcc4008835900120fdc827800f031a387400a801701f6024c006908d011d005e007802d002500560048f2f00020cfc50483230591004e7f2803e801f001400483f700220d5c827809506b2098403f8001031a1c5c13783230086001c626810702d1002e1d980088003000407f80a48003002c004818d001e0c8c1448273002a107c0008fbd07120cd415882610022466c1a9823d069500461518008800300540c6800f04fe002402b800104c21cc40088285054636ec1fe839c8003005c004800b031a003c1908cd9051a0c44124838b0026000200bc009002a0634007800b1d160ac4032401580120634007832100160a3466c801500ae09840088323006e09fc144807b00760024191825103fe0d2a00ac00d1ec62f54011838b00270c044f6400f831a002c004800f04c2004c0068f6301162f54011838b008227b4840830080270634005800f04c20ac400483ad011243ac0c6800900d609ec04680410031003e0048057000a002c540818d00f6002400880fb07fa44b400780131516299c019866722d200c41fa83b315d209145254013800a27da007c18d1fa6002e0bc80098016003c00b800908620cc400a81ad0aba025a004c013001228940c6800b001e005c00d801d00fe00241108081140e0c645ee8c82803b10c40d6801f1782) (ReplayFast.packedGroup 3 0x37800902f200240058365031a3f4c001800900160d94033800300020014003809500fe012c5bf80470286089401a805d0229001e008800915ee0032002c317000a00440058001001201fc6318007190a0ecc57b800f001a098454040038022002400583650002004c00a801701ee1fa40068261012a000a00bc01306460022001cb23028a000a00ac00900160d940c68fd2802700240058365031a3f4c12b80050012002c1b28001020e0c5c0b4807f1891004600483ad0012107c348400f800a002400583650251002e005818d001e052c0248008801f015c004400b8012015c005800f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29876 : (runProg 6 (evenMask 217) (s29876,get4 s29876 0) p29876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h56 h60 h64 h80 h84 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z778,Z5093,Z778,Z778⟩,⟨(R u93 Z1532 93),Z6350,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z7368,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3860,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1028 84),(R (R Z5294 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z1796 103),(R Z6780 u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2551 113),Z7493,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z373 8),Z4314,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1193,(R (R Z5613 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1970,(R Z6941 u80 80),Z1970,Z1970⟩,⟨(R u113 Z2927 113),Z7771,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z559,Z4671,Z559,Z559⟩,⟨Z1406,Z5974,Z1406,Z1406⟩,⟨Z2179,Z7186,Z2179,Z2179⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z794 8),Z5141,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1581 93),Z6458,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),(R Z7409 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u8 Z261 8),Z4080,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1070 93),Z5466,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1840 u44 44),Z6819,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2591 49),Z7531,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z4404,Z459,Z459⟩,⟨(R u84 Z1232 84),Z5674,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2019 103),Z7025,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z3006 60),Z7846,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z582,Z4926,Z582,Z582⟩,⟨(R u60 Z1429 60),Z6050,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2224 108),Z7238,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z906 u20 20),(R (R Z5183 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1637,Z6606,Z1637,Z1637⟩,⟨(R u108 Z2466 108),(R Z7434 u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z299 u72 72),Z4146,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1121,Z5516,Z1121,Z1121⟩,⟨Z1860,Z6848,Z1860,Z1860⟩,⟨(R (R Z2675 u120 120) u124 124),Z7625,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z502,Z4518,Z502,Z502⟩,⟨Z1318,(R (R Z5743 u56 56) u120 120),Z1318,Z1318⟩,⟨(R u103 Z2058 103),(R Z7077 u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4998 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),Z6138,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2290 108),(R Z7294 u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z968 84),Z5249,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1723,Z6748,Z1723,Z1723⟩,⟨(R u113 Z2517 113),(R Z7456 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4202,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1147,Z5572,Z1147,Z1147⟩,⟨Z1947,Z6889,Z1947,Z1947⟩,⟨(R u126 Z2778 126),Z7703,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z534,(R (R Z4574 u56 56) u120 120),Z534,Z534⟩,⟨Z1357,(R (R Z5803 u56 56) u120 120),Z1357,Z1357⟩,⟨(R Z2158 u44 44),Z7112,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨(R Z719 u80 80),(R (R Z5043 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),(R Z6301 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z7314,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z782 8),Z5110,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6366,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7383,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u84 Z183 84),Z3875,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1032 84),Z5306,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1815,(R Z6784 u80 80),Z1815,Z1815⟩,⟨(R u113 Z2555 113),Z7503,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z378 8),Z4328,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨Z1197,(R (R Z5634 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1975,Z6947,Z1975,Z1975⟩,⟨(R u113 Z2939 113),Z7785,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z563,(R (R Z4695 u56 56) u120 120),Z563,Z563⟩,⟨Z1410,Z5990,Z1410,Z1410⟩,⟨Z2189,(R Z7192 u80 80),Z2189,Z2189⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5148,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z6482,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),(R Z7415 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z281,(R (R Z4106 u56 56) u120 120),Z281,Z281⟩,⟨Z1091,Z5474,Z1091,Z1091⟩,⟨Z1848,Z6824,Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z7543,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨(R u29 Z1255 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2024 103),Z7054,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3038⟩,⟨⟨(R Z591 u44 44),Z4956,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u84 Z1441 84),Z6066,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2231,Z7255,Z2231,Z2231⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z922 84),Z5213,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6716 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2505 49),(R Z7439 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z305 8),Z4156,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1128,Z5526,Z1128,Z1128⟩,⟨(R u108 Z1864 108),Z6857,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2713 113),Z7649,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z507,Z4531,Z507,Z507⟩,⟨Z1327,Z5755,Z1327,Z1327⟩,⟨Z2083,Z7082,Z2083,Z2083⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5008 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),(R Z6174 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u108 Z2294 108) u124 124),(R Z7298 u80 80),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,Z5257,Z988,Z988⟩,⟨Z1756,Z6755,Z1756,Z1756⟩,⟨Z2522,(R Z7464 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z361 8),Z4212,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1158,Z5580,Z1158,Z1158⟩,⟨Z1951,Z6905,Z1951,Z1951⟩,⟨(R (R Z2810 u39 39) u56 56),Z7733,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z541,Z4603,Z541,Z541⟩,⟨Z1362,(R (R Z5839 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u108 Z2164 108),Z7143,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3237⟩,⟨⟨Z724,Z5058,Z724,Z724⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6309 u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2318 109),Z7334,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z786 8),(R (R Z5123 u56 56) u120 120),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u29 Z1556 29),Z6402,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),(R Z7398 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z195 1),Z4050,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1036 84),Z5433,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1822,(R Z6789 u80 80),Z1822,Z1822⟩,⟨Z2575,Z7510,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4355 u56 56) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1201,(R (R Z5649 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u103 Z2008 103),Z6974,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u126 Z2978 126),Z7806,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z567,(R (R Z4719 u56 56) u120 120),Z567,Z567⟩,⟨Z1414,Z6014,Z1414,Z1414⟩,⟨(R Z2212 u44 44),(R Z7199 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5159,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),Z6534,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),(R Z7423 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z291,Z4122,Z291,Z291⟩,⟨Z1108,(R (R Z5490 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u108 Z1852 108),Z6831,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2615 113),Z7555,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z488,(R (R Z4455 u56 56) u120 120),Z488,Z488⟩,⟨(R u93 Z1287 93),Z5711,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2028 103),(R Z7068 u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3045⟩,⟨⟨(R u108 Z600 108),(R (R Z4975 u56 56) u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u84 Z1447 84),Z6102,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 Z2270 108),Z7266,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3451⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z934,Z5230,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6726,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7444 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4170,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1135,Z5537,Z1135,Z1135⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6871,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2731 u125 125),Z7658,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z511,(R (R Z4538 u56 56) u120 120),Z511,Z511⟩,⟨Z1345,Z5773,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z7086,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z692,Z5015,Z692,Z692⟩,⟨(R u29 Z1479 29),Z6195,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2300 45),(R Z7303 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1020 84),(R (R Z5264 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1762,(R Z6764 u80 80),Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R Z7477 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z365 8),Z4231,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1170,(R (R Z5594 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1960,(R Z6932 u80 80),Z1960,Z1960⟩,⟨Z2831,Z7739,Z2831,Z2831⟩⟩,⟨⟨Z545,Z4618,Z545,Z545⟩,⟨Z1382,(R (R Z5853 u56 56) u120 120),Z1382,Z1382⟩,⟨Z2171,Z7158,Z2171,Z2171⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z747,Z5066,Z747,Z747⟩,⟨(R u29 Z1505 29),(R Z6315 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z7344,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z790,(R (R Z5134 u56 56) u120 120),Z790,Z790⟩,⟨(R u29 Z1567 29),Z6426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R Z7402 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1040 84),Z5455,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1830,Z6801,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z7516,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4379,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1215 8),Z5662,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 Z2012 103),Z7001,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u126 Z2991 126),Z7833,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z573,Z4911,Z573,Z573⟩,⟨(R u60 Z1420 60),Z6034,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2219 108),Z7207,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,Z5173,Z883,Z883⟩,⟨(R u64 Z1624 64),Z6546,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2435,(R Z7428 u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z295 u72 72),Z4136,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1116,(R (R Z5505 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1856,Z6840,Z1856,Z1856⟩,⟨Z2628,Z7606,Z2628,Z2628⟩⟩,⟨⟨Z497,(R (R Z4498 u56 56) u120 120),Z497,Z497⟩,⟨Z1307,Z5733,Z1307,Z1307⟩,⟨(R u8 Z2045 8),(R Z7072 u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u108 Z607 108),(R (R Z4987 u56 56) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u84 Z1456 84),Z6118,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2279 108),Z7281,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z958 u20 20),Z5242,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6740,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7450 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4176 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1142,Z5554,Z1142,Z1142⟩,⟨Z1936,Z6876,Z1936,Z1936⟩,⟨(R u126 Z2768 126),Z7691,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z519,Z4555,Z519,Z519⟩,⟨Z1353,(R (R Z5785 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2133,Z7093,Z2133,Z2133⟩,(R u126 Z3202 126)⟩,⟨⟨Z696,Z5024,Z696,Z696⟩,⟨(R u93 Z1486 93),Z6238,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z7309,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1024 84),(R (R Z5273 u56 56) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1774,Z6770,Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z7489,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4239 u56 56) u120 120),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1180,(R (R Z5604 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1966,(R Z6936 u80 80),Z1966,Z1966⟩,⟨Z2893,Z7754,Z2893,Z2893⟩⟩,⟨⟨Z551,Z4655,Z551,Z551⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨(R u108 Z2175 108),Z7177,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z772 u80 80),Z5072,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1528 93),(R Z6338 u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z7357,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u8 Z779 8),Z5096,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6354,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2338 45),Z7371,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3861,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1029 84),(R (R Z5299 u56 56) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z1797 103),(R Z6781 u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2552 113),Z7495,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z374 8),Z4316,(R u8 Z374 8),(R u8 Z374 8)⟩,⟨Z1194,Z5616,Z1194,Z1194⟩,⟨Z1971,(R Z6942 u80 80),Z1971,Z1971⟩,⟨(R u113 Z2928 113),Z7774,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z560,(R (R Z4679 u56 56) u120 120),Z560,Z560⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨Z2180,(R Z7189 u80 80),Z2180,Z2180⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z795 8),Z5143,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 Z1582 93),Z6462,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),(R Z7411 u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z262 8),Z4087,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1076 93),Z5467,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z6820,Z1845,Z1845⟩,⟨(R u113 Z2602 113),Z7533,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z465,(R (R Z4406 u56 56) u120 120),Z465,Z465⟩,⟨(R u84 Z1238 84),Z5675,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2021 103),Z7029,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z586,Z4927,Z586,Z586⟩,⟨(R u60 Z1432 60),Z6054,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 Z2225 108),Z7239,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z907 u20 20),Z5186,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1653 u80 80),Z6614,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u108 Z2472 108),(R Z7435 u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z300,Z4147,Z300,Z300⟩,⟨Z1122,(R (R Z5517 u56 56) u120 120),Z1122,Z1122⟩,⟨(R u108 Z1861 108),Z6850,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2681,Z7641,Z2681,Z2681⟩⟩,⟨⟨Z503,Z4519,Z503,Z503⟩,⟨Z1321,Z5746,Z1321,Z1321⟩,⟨(R u103 Z2061 103),(R Z7078 u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5001,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1471 29),Z6146,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z7295 u80 80),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z969 84),Z5252,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1735,(R Z6749 u80 80),Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R Z7458 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z358 8),Z4206,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1148,(R (R Z5573 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1948,Z6893,Z1948,Z1948⟩,⟨(R u126 Z2780 126),Z7706,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z536,(R (R Z4575 u56 56) u120 120),Z536,Z536⟩,⟨Z1358,(R (R Z5807 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2159 u44 44),Z7116,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R Z720 u80 80),(R (R Z5047 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),(R Z6302 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z7318,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z783,(R (R Z5111 u56 56) u120 120),Z783,Z783⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z7386,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3880,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1033 84),(R (R Z5309 u56 56) u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1818,(R Z6785 u80 80),Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z7504,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z379 8),Z4332,(R u8 Z379 8),(R u8 Z379 8)⟩,⟨Z1198,Z5637,Z1198,Z1198⟩,⟨(R u103 Z2004 103),Z6948,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2942 u125 125),Z7789,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z564,(R (R Z4696 u56 56) u120 120),Z564,Z564⟩,⟨Z1411,Z5994,Z1411,Z1411⟩,⟨Z2209,(R Z7193 u80 80),Z2209,Z2209⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5150,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z6485,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),(R Z7419 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z282,(R (R Z4107 u56 56) u120 120),Z282,Z282⟩,⟨Z1095,Z5475,Z1095,Z1095⟩,⟨(R u108 Z1849 108),Z6827,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2612 113),Z7544,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z478,Z4443,Z478,Z478⟩,⟨(R u29 Z1260 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2025 103),Z7056,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3042⟩,⟨⟨Z593,Z4961,Z593,Z593⟩,⟨Z1442,Z6070,Z1442,Z1442⟩,⟨Z2235,Z7259,Z2235,Z2235⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z923 84),(R (R Z5218 u56 56) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6719,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2506 113),(R Z7440 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z306 8),Z4162,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1131,Z5527,Z1131,Z1131⟩,⟨Z1867,Z6858,Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z7650,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z508,Z4534,Z508,Z508⟩,⟨Z1330,(R (R Z5757 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z7083,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5011,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),Z6178,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2297 45),(R Z7299 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1016 84),Z5259,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1759,Z6758,Z1759,Z1759⟩,⟨(R u49 Z2523 49),(R Z7466 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z362 8),Z4219,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1165,(R (R Z5583 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1954,Z6907,Z1954,Z1954⟩,⟨(R u103 Z2827 103),Z7735,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z542,(R (R Z4606 u56 56) u120 120),Z542,Z542⟩,⟨Z1368,(R (R Z5843 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u108 Z2165 108),Z7146,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z729,Z5060,Z729,Z729⟩,⟨(R u29 Z1501 29),(R Z6310 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z7337,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,Z5127,Z787,Z787⟩,⟨(R u29 Z1564 29),Z6410,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7399 u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1037 84),(R (R Z5439 u56 56) u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1824,(R Z6791 u80 80),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z7512,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z429,Z4370,Z429,Z429⟩,⟨Z1203,Z5657,Z1203,Z1203⟩,⟨(R u103 Z2009 103),Z6976,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 Z2979 126),Z7808,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z568,(R (R Z4720 u56 56) u120 120),Z568,Z568⟩,⟨Z1416,Z6018,Z1416,Z1416⟩,⟨(R Z2213 u44 44),(R Z7200 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5160,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,Z6537,Z1604,Z1604⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7424 u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z292,Z4123,Z292,Z292⟩,⟨Z1111,(R (R Z5495 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u108 Z1853 108),Z6833,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2616 113),Z7559,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,Z4466,Z491,Z491⟩,⟨(R u93 Z1292 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),(R Z7069 u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u108 Z601 108),Z4979,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u84 Z1450 84),Z6106,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2272 108),Z7267,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R Z5231 u56 56) u120 120),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6729,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R Z7445 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4172,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1137,(R (R Z5538 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6872,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,Z7676,Z2734,Z2734⟩⟩,⟨⟨Z512,(R (R Z4539 u56 56) u120 120),Z512,Z512⟩,⟨Z1347,(R (R Z5775 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z7087,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z693,Z5016,Z693,Z693⟩,⟨(R u29 Z1483 29),Z6198,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R Z7305 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1021 84),Z5267,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1763,Z6766,Z1763,Z1763⟩,⟨(R u49 Z2528 49),(R Z7481 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4234,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1172,Z5597,Z1172,Z1172⟩,⟨Z1961,(R Z6933 u80 80),Z1961,Z1961⟩,⟨(R u103 Z2832 103),Z7742,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z547,Z4619,Z547,Z547⟩,⟨Z1383,(R (R Z5859 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2172,Z7161,Z2172,Z2172⟩,(R Z3263 u125 125)⟩,⟨⟨Z748,Z5067,Z748,Z748⟩,⟨(R u29 Z1506 29),(R Z6318 u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z7347,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z791 8),Z5137,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u29 Z1568 29),Z6434,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),(R Z7403 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z233 65),Z4066,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1041 84),Z5459,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1831,Z6804,Z1831,Z1831⟩,⟨(R u49 Z2587 49),Z7522,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4384,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5666,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u103 Z2013 103),Z7007,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2996 u124 124),Z7834,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z576,Z4915,Z576,Z576⟩,⟨(R u60 Z1423 60),Z6035,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2220 108),Z7228,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z900,(R (R Z5174 u56 56) u120 120),Z900,Z900⟩,⟨(R u64 Z1625 64),Z6570,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u64 Z2445 64),(R Z7430 u80 80),(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨(R Z296 u72 72),Z4138,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1117,Z5509,Z1117,Z1117⟩,⟨Z1857,Z6842,Z1857,Z1857⟩,⟨(R u60 Z2642 60),Z7607,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z498,(R (R Z4499 u56 56) u120 120),Z498,Z498⟩,⟨Z1309,(R (R Z5734 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u8 Z2048 8),(R Z7073 u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u108 Z611 108),Z4991,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1462 u124 124),Z6122,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2281 108),Z7285,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z959 u20 20),(R (R Z5243 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6742,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R Z7451 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4187,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1143,(R (R Z5555 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1937,Z6881,Z1937,Z1937⟩,⟨(R u126 Z2769 126),Z7695,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z522,Z4556,Z522,Z522⟩,⟨Z1354,Z5797,Z1354,Z1354⟩,⟨Z2136,Z7095,Z2136,Z2136⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z714,(R (R Z5025 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1487 93),Z6246,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2307 45),Z7310,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3503⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u84 Z1025 84),Z5279,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1788 u39 39),Z6773,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2532 49),Z7490,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z370 8),(R (R Z4240 u56 56) u120 120),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1181,Z5608,Z1181,Z1181⟩,⟨Z1967,(R Z6937 u80 80),Z1967,Z1967⟩,⟨(R u49 Z2895 49),Z7757,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,(R (R Z4659 u56 56) u120 120),Z555,Z555⟩,⟨Z1395,Z5962,Z1395,Z1395⟩,⟨(R u108 Z2176 108),Z7179,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R Z773 u80 80),Z5088,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1529 93),(R Z6341 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z7360,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,Z5097,Z780,Z780⟩,⟨(R u93 Z1534 93),Z6358,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z7372,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3866,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1030 84),Z5302,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z1808 103),(R Z6782 u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),Z7501,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z375 8),Z4318,(R u8 Z375 8),(R u8 Z375 8)⟩,⟨Z1195,Z5620,Z1195,Z1195⟩,⟨Z1972,(R Z6943 u80 80),Z1972,Z1972⟩,⟨(R u113 Z2933 113),Z7782,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,Z4691,Z561,Z561⟩,⟨Z1408,Z5982,Z1408,Z1408⟩,⟨Z2182,(R Z7190 u80 80),Z2182,Z2182⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨Z796,(R (R Z5144 u56 56) u120 120),Z796,Z796⟩,⟨(R u93 Z1583 93),Z6470,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),(R Z7412 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z263 8),Z4088,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1077 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1846 108),Z6821,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2603 113),Z7540,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z471,(R (R Z4408 u56 56) u120 120),Z471,Z471⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5676 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u103 Z2022 103),(R Z7038 u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3018⟩,⟨⟨(R Z588 u44 44),Z4932,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1434 u20 20),Z6058,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2229,Z7242,Z2229,Z2229⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z920 84),(R (R Z5189 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1654 u128 128),Z6622,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7436 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z302 8),Z4148,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1124,Z5520,Z1124,Z1124⟩,⟨(R u108 Z1862 108),Z6851,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2682 49),Z7643,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z504,Z4520,Z504,Z504⟩,⟨Z1322,(R (R Z5749 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2067,(R Z7079 u80 80),Z2067,Z2067⟩,(R u60 Z3061 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5002,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),Z6154,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z7296 u80 80),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z970 84),Z5253,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1736,Z6753,Z1736,Z1736⟩,⟨(R u113 Z2519 113),(R Z7459 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4210,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1154,Z5576,Z1154,Z1154⟩,⟨Z1949,Z6896,Z1949,Z1949⟩,⟨(R Z2783 u120 120),Z7721,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z538,(R (R Z4576 u56 56) u120 120),Z538,Z538⟩,⟨Z1359,Z5810,Z1359,Z1359⟩,⟨(R Z2160 u44 44),Z7132,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3211⟩,⟨⟨(R Z721 u80 80),Z5050,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),(R Z6303 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z7323,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z784,Z5117,Z784,Z784⟩,⟨(R u29 Z1554 29),Z6378,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z7390,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3881,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1034 84),Z5426,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1819,(R Z6787 u80 80),Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z7506,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z406,Z4351,Z406,Z406⟩,⟨Z1199,(R (R Z5639 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u103 Z2006 103),Z6951,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2946,Z7803,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4707,Z565,Z565⟩,⟨Z1412,Z5998,Z1412,Z1412⟩,⟨(R Z2210 u44 44),(R Z7196 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5153 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z6486,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7420 u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z283,(R (R Z4108 u56 56) u120 120),Z283,Z283⟩,⟨Z1102,Z5476,Z1102,Z1102⟩,⟨Z1850,Z6829,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z483,Z4450,Z483,Z483⟩,⟨(R u93 Z1281 93),Z5701,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2026 103),Z7057,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3043⟩,⟨⟨Z594,(R (R Z4962 u56 56) u120 120),Z594,Z594⟩,⟨(R u84 Z1444 84),Z6078,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2241,Z7260,Z2241,Z2241⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,Z5222,Z926,Z926⟩,⟨(R (R Z1658 u80 80) u128 128),Z6720,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),(R Z7441 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4163,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1133,(R (R Z5528 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6861,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2719 113),Z7654,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z509,Z4535,Z509,Z509⟩,⟨Z1333,Z5760,Z1333,Z1333⟩,⟨(R u109 Z2110 109),Z7084,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z671,Z5012,Z671,Z671⟩,⟨(R u29 Z1477 29),Z6186,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),(R Z7301 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1018 84),Z5261,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1760,Z6759,Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R Z7474 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z363 8),Z4220,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1167,Z5587,Z1167,Z1167⟩,⟨Z1956,(R Z6917 u80 80),Z1956,Z1956⟩,⟨Z2828,Z7736,Z2828,Z2828⟩⟩,⟨⟨Z543,(R (R Z4607 u56 56) u120 120),Z543,Z543⟩,⟨Z1369,Z5846,Z1369,Z1369⟩,⟨(R u108 Z2166 108),Z7147,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z731,Z5062,Z731,Z731⟩,⟨(R u29 Z1502 29),(R Z6311 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z7341,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z788 8),Z5132,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u29 Z1565 29),Z6414,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),(R Z7400 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z226 65),Z4054,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1038 84),Z5442,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1825,Z6794,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z7513,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4374,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1204 8),Z5658,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2010 103),Z6980,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z2989 126),Z7809,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z570,Z4904,Z570,Z570⟩,⟨(R u60 Z1417 60),Z6022,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2217 108),Z7203,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5161 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z6538,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7425 u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z293,Z4130,Z293,Z293⟩,⟨Z1113,(R (R Z5499 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1854,Z6834,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z7572,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z492,Z4467,Z492,Z492⟩,⟨(R u93 Z1293 93),Z5718,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R Z7070 u80 80),Z2030,Z2030⟩,(R Z3047 u124 124)⟩,⟨⟨Z605,Z4980,Z605,Z605⟩,⟨Z1451,(R Z6110 u80 80),Z1451,Z1451⟩,⟨(R u108 Z2273 108),Z7270,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z954,Z5236,Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6733 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7447 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4174 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1139,Z5542,Z1139,Z1139⟩,⟨Z1924,Z6874,Z1924,Z1924⟩,⟨Z2744,Z7680,Z2744,Z2744⟩⟩,⟨⟨Z516,(R (R Z4540 u56 56) u120 120),Z516,Z516⟩,⟨Z1348,Z5778,Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z7089,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z694,(R (R Z5017 u56 56) u120 120),Z694,Z694⟩,⟨(R u93 Z1484 93),Z6202,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z7307,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1022 84),Z5268,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1765,Z6768,Z1765,Z1765⟩,⟨(R u49 Z2529 49),(R Z7484 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z367 8),Z4235,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1177,Z5602,Z1177,Z1177⟩,⟨Z1962,(R Z6934 u80 80),Z1962,Z1962⟩,⟨(R u103 Z2833 103),Z7743,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z548,Z4651,Z548,Z548⟩,⟨Z1389,(R (R Z5865 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u108 Z2173 108),Z7165,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z750,Z5068,Z750,Z750⟩,⟨(R u29 Z1508 29),(R Z6326 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7353,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z792 8),Z5138,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u29 Z1569 29),Z6450,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),(R Z7405 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z244,Z4074,Z244,Z244⟩,⟨Z1042,(R (R Z5460 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1834,Z6809,Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z7523,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4388,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1228 84),(R (R Z5668 u56 56) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2015 103),Z7010,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2999,Z7835,Z2999,Z2999⟩⟩,⟨⟨Z577,Z4916,Z577,Z577⟩,⟨Z1425,(R Z6042 u80 80),Z1425,Z1425⟩,⟨(R u108 Z2222 108),Z7229,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z901,(R (R Z5179 u56 56) u120 120),Z901,Z901⟩,⟨(R u64 Z1626 64),Z6578,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 Z2455 64),(R Z7431 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R Z297 u72 72),Z4139,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1118,Z5510,Z1118,Z1118⟩,⟨(R u108 Z1858 108),Z6843,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7618,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z499,Z4511,Z499,Z499⟩,⟨Z1310,(R (R Z5739 u56 56) u120 120),Z1310,Z1310⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z7074 u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z612 u80 80),Z4992,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),Z6130,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2286 108),Z7290,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z960 u20 20),Z5246,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6743,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7453 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z355 8),Z4194,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1144,Z5567,Z1144,Z1144⟩,⟨Z1945,(R Z6886 u80 80),Z1945,Z1945⟩,⟨Z2770,Z7697,Z2770,Z2770⟩⟩,⟨⟨Z531,Z4563,Z531,Z531⟩,⟨Z1355,(R (R Z5798 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2156,Z7107,Z2156,Z2156⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨Z715,Z5037,Z715,Z715⟩,⟨(R u93 Z1489 93),(R Z6294 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2308 45),Z7311,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3841,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u84 Z1026 84),Z5280,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1789,Z6774,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z7491,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z371 8),Z4250,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1184,Z5610,Z1184,Z1184⟩,⟨Z1968,(R Z6938 u80 80),Z1968,Z1968⟩,⟨Z2916,Z7761,Z2916,Z2916⟩⟩,⟨⟨Z556,(R (R Z4660 u56 56) u120 120),Z556,Z556⟩,⟨Z1396,Z5966,Z1396,Z1396⟩,⟨(R u108 Z2177 108),Z7182,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3317⟩,⟨⟨(R Z774 u80 80),Z5089,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6342 u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2333 45),Z7362,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z781,(R (R Z5098 u56 56) u120 120),Z781,Z781⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6362,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2357 109),Z7375,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3868,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1031 84),(R (R Z5303 u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z1810 103),(R Z6783 u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2554 113),Z7502,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z377 8),Z4322,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨Z1196,(R (R Z5621 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1974,(R Z6944 u80 80),Z1974,Z1974⟩,⟨(R u113 Z2934 113),Z7784,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,(R (R Z4694 u56 56) u120 120),Z562,Z562⟩,⟨Z1409,Z5986,Z1409,Z1409⟩,⟨Z2187,(R Z7191 u80 80),Z2187,Z2187⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z797 8),Z5147,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1590 93),Z6478,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7414 u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z267,Z4095,Z267,Z267⟩,⟨(R u93 Z1083 93),Z5472,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z6823,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7541,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z472,Z4418,Z472,Z472⟩,⟨Z1254,(R (R Z5689 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u103 Z2023 103),(R Z7053 u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z3037⟩,⟨⟨(R Z590 u44 44),(R (R Z4933 u56 56) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1440,Z6062,Z1440,Z1440⟩,⟨Z2230,Z7252,Z2230,Z2230⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z921 84),Z5212,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6713,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2495 49),(R Z7438 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z303 8),Z4155,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1125,Z5522,Z1125,Z1125⟩,⟨Z1863,Z6854,Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z7646,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z506,Z4527,Z506,Z506⟩,⟨Z1323,Z5754,Z1323,Z1323⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7080 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5007,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z6170,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z7297 u80 80),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z971 84),(R (R Z5254 u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1737,Z6754,Z1737,Z1737⟩,⟨(R u113 Z2521 113),(R Z7462 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4211,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1155,(R (R Z5577 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1950,(R Z6902 u80 80),Z1950,Z1950⟩,⟨Z2787,Z7725,Z2787,Z2787⟩⟩,⟨⟨Z539,Z4595,Z539,Z539⟩,⟨Z1360,(R (R Z5813 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2162 u44 44),Z7135,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u64 Z3216 64)⟩,⟨⟨Z722,(R (R Z5053 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1496 93),(R Z6306 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z7333,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u8 Z785 8),Z5122,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u29 Z1555 29),Z6386,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7395,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨(R u84 Z1035 84),(R (R Z5427 u56 56) u120 120),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1821,(R Z6788 u80 80),Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z7509,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4354 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1200,(R (R Z5643 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u103 Z2007 103),Z6953,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 Z2962 60),Z7805,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z566,(R (R Z4718 u56 56) u120 120),Z566,Z566⟩,⟨Z1413,Z6006,Z1413,Z1413⟩,⟨(R Z2211 u44 44),(R Z7197 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5158,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z6502,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),(R Z7421 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z290,Z4119,Z290,Z290⟩,⟨Z1107,(R (R Z5477 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1851,Z6830,Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z7553,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z486,(R (R Z4454 u56 56) u120 120),Z486,Z486⟩,⟨(R u93 Z1286 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2027 103),Z7066,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3044⟩,⟨⟨(R u108 Z595 108),Z4969,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1445,Z6086,Z1445,Z1445⟩,⟨(R u108 Z2269 108),Z7263,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3439⟩⟩,⟨⟨⟨Z87,Z3718,Z87,Z87⟩,⟨Z927,Z5223,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6723,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7442 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4167,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1134,Z5531,Z1134,Z1134⟩,⟨(R u109 Z1905 109),Z6869,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z7657,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z510,Z4536,Z510,Z510⟩,⟨Z1343,(R (R Z5770 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z7085,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 (R Z3076 u44 44) 60)⟩,⟨⟨Z682,Z5014,Z682,Z682⟩,⟨(R u29 Z1478 29),Z6194,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2299 45),(R Z7302 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1019 84),Z5263,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1761,Z6762,Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R Z7476 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z364 8),Z4226,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1169,Z5593,Z1169,Z1169⟩,⟨Z1957,Z6930,Z1957,Z1957⟩,⟨(R u103 Z2830 103),Z7738,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z544,(R (R Z4608 u56 56) u120 120),Z544,Z544⟩,⟨Z1380,(R (R Z5849 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2170,Z7150,Z2170,Z2170⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z745,Z5064,Z745,Z745⟩,⟨(R u29 Z1503 29),(R Z6314 u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z7343,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z789,Z5133,Z789,Z789⟩,⟨(R u29 Z1566 29),Z6418,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7401 u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1039 84),(R (R Z5450 u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1828,Z6798,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z7514,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1209 8),(R (R Z5659 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2011 103),Z6999,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u126 Z2990 126),Z7810,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z571,Z4910,Z571,Z571⟩,⟨Z1419,Z6030,Z1419,Z1419⟩,⟨(R u108 Z2218 108),Z7205,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5164,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1623,Z6539,Z1623,Z1623⟩,⟨(R u109 Z2424 109),(R Z7426 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z294 u72 72),Z4134,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1114,Z5502,Z1114,Z1114⟩,⟨(R u108 Z1855 108),Z6839,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2626,Z7597,Z2626,Z2626⟩⟩,⟨⟨Z496,Z4471,Z496,Z496⟩,⟨Z1304,(R (R Z5721 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u8 Z2043 8),(R Z7071 u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u108 Z606 108),Z4981,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u84 Z1453 84),Z6114,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u108 Z2275 108),Z7278,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z957 u20 20),Z5237,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6736,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R Z7448 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4175 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1140,(R (R Z5547 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1931,Z6875,Z1931,Z1931⟩,⟨(R Z2757 u56 56),Z7688,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z518,Z4551,Z518,Z518⟩,⟨Z1349,(R (R Z5779 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z7092,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u126 Z3201 126)⟩,⟨⟨Z695,Z5020,Z695,Z695⟩,⟨(R u93 Z1485 93),(R Z6234 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),Z7308,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1023 84),Z5270,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1773,Z6769,Z1773,Z1773⟩,⟨(R u49 Z2530 49),(R Z7486 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z368 8),(R (R Z4238 u56 56) u120 120),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1178,Z5603,Z1178,Z1178⟩,⟨Z1963,(R Z6935 u80 80),Z1963,Z1963⟩,⟨(R Z2835 u120 120),Z7746,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z550,Z4654,Z550,Z550⟩,⟨Z1390,Z5954,Z1390,Z1390⟩,⟨(R u108 Z2174 108),(R Z7173 u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R Z771 u80 80),(R (R Z5069 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),(R Z6334 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z7356,Z2329,Z2329⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z793,Z5139,Z793,Z793⟩,⟨(R u93 Z1580 93),Z6454,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),(R Z7408 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z247,Z4078,Z247,Z247⟩,⟨(R u29 Z1044 29),Z5464,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z6813,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7525,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z4394,Z455,Z455⟩,⟨Z1229,Z5671,Z1229,Z1229⟩,⟨(R u103 Z2016 103),Z7014,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3005 60),Z7844,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z579,(R (R Z4917 u56 56) u120 120),Z579,Z579⟩,⟨(R u60 Z1426 60),Z6046,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2223 108),Z7232,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z905 u20 20),Z5182,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1627,Z6586,Z1627,Z1627⟩,⟨(R Z2457 u44 44),(R Z7432 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z298,Z4143,Z298,Z298⟩,⟨Z1119,Z5514,Z1119,Z1119⟩,⟨(R u108 Z1859 108),Z6846,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2670 84),Z7621,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z501,Z4516,Z501,Z501⟩,⟨Z1315,Z5742,Z1315,Z1315⟩,⟨(R u103 Z2057 103),(R Z7076 u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4997,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),Z6134,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z7293 u80 80),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z967 84),Z5248,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1712,Z6746,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z7455 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4198,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1146,(R (R Z5568 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1946,Z6887,Z1946,Z1946⟩,⟨(R u126 Z2777 126),Z7699,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z533,Z4567,Z533,Z533⟩,⟨Z1356,Z5802,Z1356,Z1356⟩,⟨(R Z2157 u44 44),Z7110,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R Z718 u80 80),(R (R Z5038 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),(R Z6298 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z7312,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3854,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1027 84),(R (R Z5281 u56 56) u120 120),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1791 u39 39),Z6777,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2550 113),Z7492,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4251,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1190,Z5612,Z1190,Z1190⟩,⟨Z1969,(R Z6940 u80 80),Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z7770,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,Z4670,Z557,Z557⟩,⟨Z1402,(R Z5970 u80 80),Z1402,Z1402⟩,⟨(R u108 Z2178 108),Z7183,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3318⟩,⟨⟨Z776,Z5091,Z776,Z776⟩,⟨(R u93 Z1531 93),(R Z6343 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z7364,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29876 ok29876)
