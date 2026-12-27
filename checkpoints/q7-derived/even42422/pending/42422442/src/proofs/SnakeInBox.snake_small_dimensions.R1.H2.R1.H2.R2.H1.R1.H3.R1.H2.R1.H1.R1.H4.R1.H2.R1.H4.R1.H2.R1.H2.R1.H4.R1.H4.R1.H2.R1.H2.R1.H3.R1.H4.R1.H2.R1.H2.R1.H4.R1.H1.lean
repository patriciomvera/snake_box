import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s30835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211639) (lf 828753594659766310) (lf 57349)) (node (lf 35737416622125) (lf 12885491776) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 9372026969911710318676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211025) (lf 1071984265065775208) (lf 7584211025) (lf 7584211025))) (node (node (lf 1188989884648439812) (lf 17046683715) (lf 9002893914660080746552) (lf 1188989884648439812)) (node (lf 1548467) (lf 8855301933377975222302) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 1044920335097200652) (lf 1810587) (lf 1810587)) (node (lf 16577798361) (lf 8560172030501967134728) (lf 16577798361) (lf 16577798361))) (node (node (lf 1237015) (lf 105558351306816) (lf 1237015) (lf 1237015)) (node (lf 1728707) (lf 7822284274044454305838) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1044920335768289302) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 7231862345302922264590) (lf 3211529) (lf 3211529))) (node (node (lf 7046897703) (lf 1144031966183538774) (lf 7046897703) (lf 7046897703)) (node (lf 114912724082885) (lf 8265060184905422045248) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 138005219033136) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 936831191234248726) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3178881) (lf 8560181054193896308774) (lf 1204363)) (node (lf 1482805) (lf 17046683720) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1130484879457419272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 6051171642093026263048) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13758472325) (lf 783720896249823267) (lf 7969885260326791331908) (lf 13758472325)) (node (lf 4362575925) (lf 7822203208151649861676) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 828747553117241358) (lf 8389369941) (lf 8389369941)) (node (lf 1007723) (lf 9002947931467330224136) (lf 1007723) (lf 1007723))) (node (node (lf 156134677839884) (lf 112163272884296) (lf 156134677839884) (lf 156134677839884)) (node (lf 1026937276495052932) (lf 1080959575597367342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 1044925283906158628) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 8560181040999756775438) (lf 3473693) (lf 3473693))) (node (node (lf 11745452171) (lf 1144052852273938499) (lf 11745452171) (lf 11745452171)) (node (lf 43435743043599) (lf 9298239982621621616704) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639725) (lf 936856485035114564) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359055) (lf 7305658340891777351716) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 12886237248) (lf 1062950674377408560) (lf 9463472261)) (node (lf 134702322458773) (lf 131955623329876) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 1130517864806744072) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 7305649318299359805448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171597) (lf 1008900885470511148) (lf 9003056050843736145988) (lf 1171597)) (node (lf 1135012671898681516) (lf 8265006130714777223212) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510338079) (lf 747682760227078164) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443678942) (lf 738667307924226060) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 319523) (lf 963882483530252364) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 918833285130944564) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 936839992360697894) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359023) (lf 1098959680723877908) (lf 3359023) (lf 3359023))) (node (node (lf 90673421238059478307602444) (lf 98967589650476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192781) (lf 1080981565829988424) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 1044943975603830854) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3211609) (lf 1107975676205858852) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2617368583) (lf 14228676692) (lf 1044949469739221040) (lf 2617368583)) (node (lf 11437512784544570687510) (lf 8264916051025648255006) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 53332287332425) (lf 1130484879725854732) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664330421) (lf 891787497708060680) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013723795) (lf 1135002771931029550) (lf 8707836094666878156880) (lf 12013723795)) (node (lf 17114325167) (lf 1008900880974069804) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 1130538756333289492) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 8560172032700990390284) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 139651063988302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 8855446060660679245876) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 138001863180336) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 8560262109091584475156) (lf 3359035) (lf 3359035))) (node (node (lf 25841409253391) (lf 116559910174766) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 9371909871923351961676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203773485231) (lf 1130533262801600592) (lf 140203773485231) (lf 140203773485231)) (node (lf 3178857) (lf 8560181053094384680996) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 972868784883105830) (lf 155655)) (node (lf 62126769446959) (lf 117660629778496) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400518164) (lf 9372081014206750490710) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722695761) (lf 1108013062084804712) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 878296495940796446) (lf 8707755016679445807160) (lf 11476770955)) (node (lf 1564851) (lf 1134993975838048286) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 1071941932861472780) (lf 1826971) (lf 1826971)) (node (lf 16443580601) (lf 9076680864566774104072) (lf 16443580601) (lf 16443580601))) (node (node (lf 118208171532435) (lf 963875879145439267) (lf 118208171532435) (lf 118208171532435)) (node (lf 55531042086981) (lf 9298023799943902789678) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 1130534358420930582) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 8560027918612425900046) (lf 3195149) (lf 3195149))) (node (node (lf 7046832165) (lf 1135030259721961539) (lf 7046832165) (lf 7046832165)) (node (lf 121509793800333) (lf 963875879145553984) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478797) (lf 1130512370469748792) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162439) (lf 1107967979624464406) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 10603749406) (lf 8560262118987189125158) (lf 1597587)) (node (lf 31339638464533) (lf 123158993305676) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 1130493675550572552) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507124990160) (lf 7231790284410349322248) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 43432789794827) (lf 810742495423397932) (lf 9076689904751377694788) (lf 43432789794827)) (node (lf 4094074925) (lf 7527082324569524437036) (lf 4094074925) (lf 4094074925)) (node (lf 1024093) (lf 1130512367651176462) (lf 1024093) (lf 1024093)) (node (lf 2056427) (lf 8781623031379431981064) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 116553870278723) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848834) (lf 8265105211006091182126) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 1071946881670430756) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 6789077440436839301140) (lf 3408159) (lf 3408159))) (node (node (lf 26941055131685) (lf 98966650126366) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 954875276826345544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 1044942876092203076) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211601) (lf 8707610890496253411364) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 1335368) (lf 972885277557686320) (lf 10000375941)) (node (lf 9002839869819446395028) (lf 131955757547606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 1130531058946473992) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101521842143284) (lf 8707601867903835865096) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1712271) (lf 1135014320024813612) (lf 8560226107782356140102) (lf 1712271)) (node (lf 4362592287) (lf 918828887084433452) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 891797948303196180) (lf 6375989279) (lf 6375989279)) (node (lf 9408965512754617893054) (lf 8560027917512914272268) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1466531) (lf 1135019267223158860) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 1144013269854912564) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1130531060959739942) (lf 7047274567) (lf 7047274567)) (node (lf 3178801) (lf 7969822183543728963604) (lf 3178801) (lf 3178801))) (node (node (lf 130303739076749) (lf 11543363628) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771788) (lf 1135030259721961544) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 69826572574767) (lf 1130533262130511942) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473755) (lf 7969822192339821985828) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597689991) (lf 15033172003) (lf 1044953867785797680) (lf 9597689991)) (node (lf 466997) (lf 9371729702649489375262) (lf 466997) (lf 466997)) (node (lf 14564384981) (lf 1130494775330652172) (lf 14564384981) (lf 14564384981)) (node (lf 13798732086116386390102) (lf 1062924286098276360) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3556941843) (lf 98961281540148) (lf 9003056057440805912656) (lf 3556941843)) (node (lf 4362543153) (lf 8855392013067104190508) (lf 4362543153) (lf 4362543153)) (node (lf 1013431976714764496) (lf 85222217875478) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227907) (lf 8781587004781436207116) (lf 3227907) (lf 3227907))) (node (node (lf 95668720124038) (lf 1080980466318344259) (lf 95668720124038) (lf 95668720124038)) (node (lf 13758980235) (lf 9372026952319524274228) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 138002668585008) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 738672805482364950) (lf 3506491) (lf 3506491))) (node (node (lf 91276186993368266130636814) (lf 138550143057966) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 963886874261880910) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 1130537660848177232) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3178861) (lf 7969930278730879074340) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 7674674288259443916838) (lf 1138821)) (node (lf 7583834161) (lf 139650862661696) (lf 7583834161) (lf 7583834161)) (node (lf 119311307415701) (lf 9372081028500401651824) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 1099008061853302892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3020005387) (lf 86866250981406) (lf 8707800052675719594040) (lf 3020005387)) (node (lf 1466539) (lf 8855401012569777553438) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1130538755796418572) (lf 2056395) (lf 2056395)) (node (lf 135256306679992) (lf 8707754990291166740488) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117658348609682) (lf 1080969474624847936) (lf 117658348609682) (lf 117658348609682)) (node (lf 97926681079912863791333380) (lf 963865983540854830) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 90170355744804) (lf 1925283) (lf 1925283)) (node (lf 3211535) (lf 747675606690611214) (lf 3211535) (lf 3211535))) (node (node (lf 3825606665) (lf 1135039058432458864) (lf 3825606665) (lf 3825606665)) (node (lf 8707800064226900869260) (lf 8855392024062220468288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 1044936279022436408) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293511) (lf 8560172038198548529174) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 13087637548) (lf 8707908129171172032550) (lf 1409359877)) (node (lf 93089501971846011145191444) (lf 14227767374) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 137997836484616) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 7231799291609604079624) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961593105863866925062) (lf 918828887084204067) (lf 8781587035567761784900) (lf 9961593105863866925062)) (node (lf 8389107757) (lf 8855247897879028072492) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1130531059349127182) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054703836) (lf 8781695088973470040072) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960982613777367054) (lf 131954482479176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 126458200121538) (lf 7527136372163099492404) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638241477) (lf 91269867372582) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 7305649324896429572116) (lf 3522847) (lf 3522847))) (node (node (lf 59926672416805) (lf 10603839518) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 131948912164936) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 1071964473856475204) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375445) (lf 882795691481890852) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 13690830915) (lf 1098986069003108400) (lf 13221666949)) (node (lf 3825623063) (lf 138553498501216) (lf 3825623063) (lf 3825623063)) (node (lf 9076798002144061571222) (lf 1130534357481406472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 7231871349203642138632) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1712265) (lf 864786790463569966) (lf 9076734941847163109446) (lf 1712265)) (node (lf 1040447) (lf 1080958476085690412) (lf 1040447) (lf 1040447)) (node (lf 17114587351) (lf 1130517865612050452) (lf 17114587351) (lf 17114587351)) (node (lf 8523751521) (lf 891789696731316236) (lf 8523751521) (lf 8523751521))) (node (node (lf 3557072901) (lf 1144026463994478659) (lf 3557072901) (lf 3557072901)) (node (lf 57729796874309) (lf 963869282075787316) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1130534359494672422) (lf 7449927719) (lf 7449927719)) (node (lf 3375413) (lf 8560172037099036901396) (lf 3375413) (lf 3375413))) (node (node (lf 1062952877763674252) (lf 131952938975276) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206733) (lf 1080976068271784012) (lf 15101206733) (lf 15101206733)) (node (lf 69826438094895) (lf 1130537660177088582) (lf 69826438094895) (lf 69826438094895)) (node (lf 3408225) (lf 7305793448880598712356) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 1062977062656868400) (lf 10134610055)) (node (lf 12886417588) (lf 8855247890182446678046) (lf 12886417588) (lf 12886417588)) (node (lf 761939) (lf 1130504670935449612) (lf 761939) (lf 761939)) (node (lf 17114783959) (lf 7674674271766769500168) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136283283) (lf 1080962874132160564) (lf 8707908156658962727000) (lf 117110136283283)) (node (lf 106115624304824) (lf 9371909854331165917228) (lf 106115624304824) (lf 106115624304824)) (node (lf 827427) (lf 1130504671606538262) (lf 827427) (lf 827427)) (node (lf 3318163) (lf 6051198666989325418510) (lf 3318163) (lf 3318163))) (node (node (lf 3288653861) (lf 1144030862041055299) (lf 3288653861) (lf 3288653861)) (node (lf 59928820162629) (lf 963875879145504832) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040712) (lf 138004279394352) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408193) (lf 7674584207470803320854) (lf 3408193) (lf 3408193))) (node (node (lf 105015105872015) (lf 112162266251316) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 1008923970718318670) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1130531064315183192) (lf 1974385) (lf 1974385)) (node (lf 3162479) (lf 9076734923155465437220) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 7969876236634862157862) (lf 1138823)) (node (lf 12148170899) (lf 14362001480) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1130480481410842632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7583965233) (lf 6124949611188743929864) (lf 7583965233) (lf 7583965233))) (node (node (lf 9887797121270128132100) (lf 963857187447791646) (lf 9002983986652628320312) (lf 9887797121270128132100)) (node (lf 2056363) (lf 9372026940224896368670) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 747682759824424974) (lf 6510321741) (lf 6510321741)) (node (lf 134155989614776) (lf 7969930263337716285448) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1302683) (lf 1135014321366990912) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 918829986730311726) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 891802896575283236) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 972855590743572494) (lf 3277077) (lf 3277077))) (node (node (lf 1400875) (lf 1144046255204073539) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 9371909865326282195008) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091627) (lf 1107986673805738040) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391821) (lf 9076861016248450646038) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 12080930868) (lf 891813885987192880) (lf 2483134469)) (node (lf 103916265447589) (lf 16912449614) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 1130511267736879112) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 6125057697579801018376) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 107213927071788) (lf 8707836088069808390212) (lf 11745222791)) (node (lf 16980123837) (lf 7527136367765052981292) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 1130534357884059662) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 666609713886167052) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843359) (lf 112155421147203) (lf 1843359) (lf 1843359)) (node (lf 1035945575395639430) (lf 8265006135112823734324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 1130511269750145062) (lf 15906676901) (lf 15906676901)) (node (lf 3375405) (lf 6789149498030877360148) (lf 3375405) (lf 3375405))) (node (node (lf 90673421238059478307651620) (lf 131951999451166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434569) (lf 1080980466318344264) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167116) (lf 936857584546742342) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359063) (lf 1044925280483147812) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543577607) (lf 1597518) (lf 1062958370958917680) (lf 1543577607)) (node (lf 7986372631) (lf 139654889193596) (lf 7986372631) (lf 7986372631)) (node (lf 1777753) (lf 1130538755527983112) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 8560036922513145774088) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570224147) (lf 95668451000366) (lf 9003056051943247773766) (lf 5570224147)) (node (lf 12953575599) (lf 8265060173910305767468) (lf 12953575599) (lf 12953575599)) (node (lf 6510338137) (lf 1130531059751780372) (lf 6510338137) (lf 6510338137)) (node (lf 8389533761) (lf 1098955282677366796) (lf 8389533761) (lf 8389533761))) (node (node (lf 810742502000967812) (lf 123158389325902) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259970569) (lf 8265096207105371308084) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1130538757541249062) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 8781541973183208931348) (lf 3359031) (lf 3359031))) (node (node (lf 26941189349415) (lf 105564793733166) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 9298113888429124780108) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 1130522267685158992) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539297) (lf 8707745998485074772004) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 7674728341350577111096) (lf 13355901063)) (node (lf 1007679) (lf 864777995108745246) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 1130512367516958732) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365782) (lf 9002839845076273135624) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 116560313360530) (lf 105557948653632) (lf 9076861061328427384936) (lf 116560313360530)) (node (lf 680003) (lf 9298239971626505338924) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1130512368188047382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 7305586271203111387150) (lf 3482023) (lf 3482023))) (node (node (lf 3825606695) (lf 1080981571400237142) (lf 3825606695) (lf 3825606695)) (node (lf 100344827939109294114947140) (lf 1144019866924679232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 138004682096688) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 6789149499130388987926) (lf 3522881) (lf 3522881))) (node (node (lf 1071952929991475342) (lf 123157382692916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 1135039055815114830) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946225) (lf 1108004265991782488) (lf 62129856946225) (lf 62129856946225)) (node (lf 3482023) (lf 9076770951952484466724) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 882796790993518630) (lf 155653)) (node (lf 62125695688749) (lf 112163071557696) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 9371954913417183887446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584210993) (lf 1130534363923857512) (lf 7584210993) (lf 7584210993))) (node (node (lf 9195012228) (lf 17047249022) (lf 7674737348549831868472) (lf 9195012228)) (node (lf 1548459) (lf 9298023791147809767454) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130531059214909452) (lf 1827027) (lf 1827027)) (node (lf 16577798329) (lf 8707745983091911983112) (lf 16577798329) (lf 16577798329))) (node (node (lf 2080563219) (lf 107215269249088) (lf 2080563219) (lf 2080563219)) (node (lf 1613893) (lf 7896071250339426730030) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1130531059885998102) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 7305649321597894688782) (lf 3227913) (lf 3227913))) (node (node (lf 7046750217) (lf 1080987066810892384) (lf 7046750217) (lf 7046750217)) (node (lf 112713566560397) (lf 8855355995265201438784) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 882806692436803640) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 972859988790083606) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3211649) (lf 7969930279830390702118) (lf 1335435)) (node (lf 31339638579237) (lf 13690847308) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834291348) (lf 698140414741495816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367919587536) (lf 6124958618387998687240) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13758734477) (lf 783720904101576748) (lf 8560181070686570725444) (lf 13758734477)) (node (lf 4362575917) (lf 7895990184446622285868) (lf 4362575917) (lf 4362575917)) (node (lf 761941) (lf 882790748645785614) (lf 761941) (lf 761941)) (node (lf 2072827) (lf 9076734907762302648328) (lf 2072827) (lf 2072827))) (node (node (lf 156136825651220) (lf 10939383880) (lf 156136825651220) (lf 156136825651220)) (node (lf 8412670172895966150788) (lf 7896161322331974303790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 1130531060825522212) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 8781587005880947834894) (lf 3490077) (lf 3490077))) (node (node (lf 15772016811) (lf 1144052856904466556) (lf 15772016811) (lf 15772016811)) (node (lf 52232104501263) (lf 9372026958916594040896) (lf 52232104501263) (lf 52232104501263)) (node (lf 130307900154029) (lf 1130517868833275972) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408207) (lf 7674593222366639472676) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000343173) (lf 12885450816) (lf 1107986671322202160) (lf 10000343173)) (node (lf 6936804533563976614036) (lf 138552693194836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 972862740790706184) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936101522781798484) (lf 7674584199774221926408) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14026924173) (lf 1080958476085649452) (lf 9076843027138708570180) (lf 14026924173)) (node (lf 1564735) (lf 8855301941074556616748) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 85222083657748) (lf 6376054863) (lf 6376054863)) (node (lf 1148555360443678910) (lf 6789140486433576091660) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1351843) (lf 1008918479804039244) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 1008905279020531764) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1130517866820010022) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 7231952420594004721684) (lf 3408175) (lf 3408175))) (node (node (lf 130303739125925) (lf 105564659515436) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 1135024762163740744) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 1044943973456347206) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3277145) (lf 7231952429390097743908) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764852231) (lf 14362632278) (lf 1062963868517138480) (lf 4764852231)) (node (lf 11437512784544167936022) (lf 9297933719155262193694) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1549287205854937160) (lf 738675560435449868) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9298262528114529304756) (lf 936823494652854280) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14161207443) (lf 1144009973803499566) (lf 8781623070961850581072) (lf 14161207443)) (node (lf 17114325151) (lf 1135001672419491884) (lf 17114325151) (lf 17114325151)) (node (lf 15101305049) (lf 738675561106538518) (lf 15101305049) (lf 15101305049)) (node (lf 3187075) (lf 8560181039900245147660) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 963886874261880899) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 9298167918430513791028) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 108862053597232) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 8707836061681529323540) (lf 3391803) (lf 3391803))) (node (node (lf 61026049810471) (lf 117659421818926) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 8855446073854818779212) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 1071971070926241872) (lf 140203773452463) (lf 140203773452463)) (node (lf 3211625) (lf 8707755005684329529380) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 286727) (lf 3219847) (lf 1044926379994775590) (lf 286727)) (node (lf 4362477613) (lf 123158187999296) (lf 4362477613) (lf 4362477613)) (node (lf 119311307530437) (lf 9298240000213807661152) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722695729) (lf 1130538761970434152) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624270987) (lf 783713201077731358) (lf 9002902921859335503928) (lf 13624270987)) (node (lf 1564843) (lf 9371864810638310735902) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1130534357749841932) (lf 1728715) (lf 1728715)) (node (lf 16443449529) (lf 7674737322161552801800) (lf 16443449529) (lf 16443449529))) (node (node (lf 118208171532423) (lf 963875879145463872) (lf 118208171532423) (lf 118208171532423)) (node (lf 46734412128261) (lf 9371810776238875213870) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 1098963531296833558) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 8781388847497343172622) (lf 3244301) (lf 3244301))) (node (node (lf 3825508361) (lf 1135030264486920288) (lf 3825508361) (lf 3825508361)) (node (lf 130305886822541) (lf 1080969471202017344) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 936849887965347896) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211591) (lf 7969822184643240591382) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 8707836071577133973542) (lf 7158066364012550996100)) (node (lf 64325255864357) (lf 131955086458956) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232775720983) (lf 747682759421771784) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507124957392) (lf 7305577260705321746440) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 43433863667727) (lf 864785690951942188) (lf 7969930296323065118788) (lf 43433863667727)) (node (lf 499765) (lf 7822230229749414133804) (lf 499765) (lf 499765)) (node (lf 15101305045) (lf 936833944174329870) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 9002983960264349253640) (lf 2072701) (lf 2072701))) (node (node (lf 1288063580368977934) (lf 116561319460936) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 98531217785703672605851654) (lf 8855401021365870575662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 1130534359360454692) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 6125057704176870785044) (lf 3440927) (lf 3440927))) (node (node (lf 59926672416811) (lf 105563719991326) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465358) (lf 1008918473160097864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091597) (lf 1130531062973005892) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244369) (lf 9002758795676143108132) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 589891) (lf 1044942872669356080) (lf 11074117765)) (node (lf 9002857884217955877012) (lf 138552827412566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1062934733338279944) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549875) (lf 9002749773083725561864) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155209) (lf 1144008874291871788) (lf 8707800060372300988486) (lf 1155209)) (node (lf 8523358271) (lf 94563235069996) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 891794098334777364) (lf 8523603999) (lf 8523603999)) (node (lf 8523849841) (lf 8707601870102859120652) (lf 8523849841) (lf 8523849841))) (node (node (lf 1351717) (lf 1135019264605519939) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 8265060178308352278580) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1062940781927301158) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 9076626827968315326484) (lf 3211569) (lf 3211569))) (node (node (lf 846771849111306380) (lf 116559775957036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078771784) (lf 1135039055815114824) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856700463) (lf 1071965573368102982) (lf 62129856700463) (lf 62129856700463)) (node (lf 3539291) (lf 8560118002699601379364) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 1062968266563715120) (lf 10134560903)) (node (lf 532537) (lf 7084360459103108497438) (lf 532537) (lf 532537)) (node (lf 15101272279) (lf 85221546786828) (lf 15101272279) (lf 15101272279)) (node (lf 17114783987) (lf 1098953083654111240) (lf 17114783987) (lf 17114783987))) (node (node (lf 5704425491) (lf 954862082686738484) (lf 9076843033735778336848) (lf 5704425491)) (node (lf 11806208975238779568176) (lf 9371900847131911159852) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 82471626866710) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 9076734909961325903884) (lf 3260675) (lf 3260675))) (node (node (lf 126455515504802) (lf 1080980471888609364) (lf 126455515504802) (lf 126455515504802)) (node (lf 1053954476615417994) (lf 9372080995515052818484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9076870068535266164902) (lf 118757658394672) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522875) (lf 6789140491931134230550) (lf 3522875) (lf 3522875))) (node (node (lf 91277957943850287122169894) (lf 139649654702126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1008922871206674510) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 1107999867945271376) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3244397) (lf 8560226089090658467876) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 8560118003799113007142) (lf 1204357)) (node (lf 11216124835161333678124) (lf 13690830920) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134704738771093) (lf 85221278965768) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584161873) (lf 1099009161364930670) (lf 7584161873) (lf 7584161873))) (node (node (lf 5167489035) (lf 86866653634590) (lf 9002947957855609290808) (lf 5167489035)) (node (lf 1466523) (lf 9298122870339612098590) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 698140415144149006) (lf 1663131) (lf 1663131)) (node (lf 135256306548920) (lf 8781541966586139164680) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 117657878806662) (lf 1080971125838446656) (lf 117657878806662) (lf 117657878806662)) (node (lf 97926681115941660810297348) (lf 1080959575597318190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 137999715532836) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 7674593210272011567118) (lf 3244303) (lf 3244303))) (node (node (lf 7046897713) (lf 1135039055815114819) (lf 7046897713) (lf 7046897713)) (node (lf 8707854109071898132620) (lf 9371900858127027437632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630956) (lf 1130531062167699512) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342663) (lf 7674737329858134196246) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 9003074048749571244070) (lf 2483101701)) (node (lf 93091568025198314593337380) (lf 14362001486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 828747552714588168) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 7305586267904576503816) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961593105864873598982) (lf 918828892922937388) (lf 9002947964452679057476) (lf 9961593105864873598982)) (node (lf 1024061) (lf 9297969755648862617644) (lf 1024061) (lf 1024061)) (node (lf 16980353237) (lf 1062934733740933134) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703804) (lf 9003074032256896827400) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14966579351) (lf 138546787188803) (lf 14966579351) (lf 14966579351)) (node (lf 117661100425350) (lf 864790089736650804) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638241445) (lf 137999849750566) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 7674584206371291693076) (lf 3178789) (lf 3178789))) (node (node (lf 59926672416781) (lf 116558836432926) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 139646433083464) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 1130534361507938372) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391829) (lf 891802890870849572) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 13691805772) (lf 936857579513495600) (lf 13221798021)) (node (lf 3825524759) (lf 139653010145376) (lf 3825524759) (lf 3825524759)) (node (lf 9076770979996205891734) (lf 1098963530357309448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 7305658325498614562824) (lf 16980549861) (lf 16980549861))) (node (node (lf 114358739894408) (lf 95662344003630) (lf 8560262136579375169606) (lf 114358739894408)) (node (lf 4228243487) (lf 918828887218683948) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 1130522263658627092) (lf 14967038111) (lf 14967038111)) (node (lf 8523751489) (lf 936825693676109836) (lf 8523751489) (lf 8523751489))) (node (node (lf 88255274414894044026257412) (lf 116553870327875) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120437257) (lf 1008905279020580916) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 1098969578946330662) (lf 7986798663) (lf 7986798663)) (node (lf 3391797) (lf 7674737328758622568468) (lf 3391797) (lf 3391797))) (node (node (lf 8707709974640019669132) (lf 138550008840236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948557) (lf 1144026463994495052) (lf 16174948557) (lf 16174948557)) (node (lf 110621361578709332567834670) (lf 1107994370387132486) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3473761) (lf 7674728330355460833316) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 1071984262045827120) (lf 11208351879)) (node (lf 499763) (lf 9297969747952281223198) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 882790748511567884) (lf 1007709) (lf 1007709)) (node (lf 16577781975) (lf 7969822176946659196936) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283269) (lf 1135006073083625524) (lf 8781695132953935151192) (lf 117110136283269)) (node (lf 565315) (lf 8855446056262632734764) (lf 565315) (lf 565315)) (node (lf 942183) (lf 882790749182656534) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 6789068429939049660430) (lf 3326211) (lf 3326211))) (node (node (lf 3825524773) (lf 1144030866671910996) (lf 3825524773) (lf 3825524773)) (node (lf 44535388872717) (lf 1008911876090298432) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 129752774836272) (lf 16175145191) (lf 16175145191)) (node (lf 3440961) (lf 7969732112650693017622) (lf 3440961) (lf 3440961))) (node (node (lf 131403384938639) (lf 12080234548) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369477) (lf 1080981565829988430) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946281) (lf 1062968269717995608) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244399) (lf 8560262117887677497380) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 8707745999584586399782) (lf 1204359)) (node (lf 16308936883) (lf 15033172040) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 698136016694919176) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 7969624018563054534664) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11610988683) (lf 1008913529518686238) (lf 9003074058645175894072) (lf 11610988683)) (node (lf 2056347) (lf 9372080983420424912926) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 1130494775464869902) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 8560226073697495678984) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 1144019869408149568) (lf 1269907) (lf 1269907)) (node (lf 1026937276964839618) (lf 954858784151945262) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7315726437) (lf 891802894427799588) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 1107963581577953294) (lf 3375389) (lf 3375389))) (node (node (lf 3154485291) (lf 1144046259834699888) (lf 3154485291) (lf 3154485291)) (node (lf 61028331806791) (lf 8855446067257749012544) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873101) (lf 891820488761327684) (lf 132507057873101) (lf 132507057873101)) (node (lf 3440973) (lf 747687701318516772) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630618117) (lf 12080144436) (lf 936849882931986480) (lf 4630618117)) (node (lf 103916265447573) (lf 17046683726) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 891797947497889800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 738665108900970504) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745353871) (lf 954857684640227372) (lf 9002983993249698086980) (lf 11745353871)) (node (lf 12685058221) (lf 864785691690139692) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 1130538755930636302) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 6789068428839538032652) (lf 2089087) (lf 2089087))) (node (node (lf 1843393) (lf 112163272900684) (lf 1843393) (lf 1843393)) (node (lf 44535120453701) (lf 8855301945472603127860) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 891803996086911014) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 7674593213570546450452) (lf 3391789) (lf 3391789))) (node (node (lf 90673421184014633310388236) (lf 138549069316126) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192783) (lf 1135023662652096584) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 1130517868967493702) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408215) (lf 1062939679261065252) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617319431) (lf 14227767331) (lf 1071965570347876400) (lf 2617319431)) (node (lf 7986274327) (lf 7084324430306089467934) (lf 7986274327) (lf 7986274327)) (node (lf 53332287348821) (lf 698136016963354636) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 8707610875103090622472) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 107214061289518) (lf 9003074066341757288518) (lf 10134659219)) (node (lf 12953575583) (lf 8855355984270085161004) (lf 12953575583) (lf 12953575583)) (node (lf 6510288977) (lf 1062934734143586324) (lf 6510288977) (lf 6510288977)) (node (lf 8389402689) (lf 7674674273965792755724) (lf 8389402689) (lf 8389402689))) (node (node (lf 1026919682631049378) (lf 131954482479182) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333810761) (lf 8855392017465150701620) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 101165472088112) (lf 15638257863) (lf 15638257863)) (node (lf 3408183) (lf 9002902902068126203924) (lf 3408183) (lf 3408183))) (node (node (lf 26941189316623) (lf 11677532206) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 9371900864724097204300) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 1044949473161969744) (lf 140203907735783) (lf 140203907735783)) (node (lf 3162467) (lf 9002893903664964468772) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13356032135) (lf 16912449603) (lf 7969876246530466807864) (lf 13356032135)) (node (lf 417835) (lf 7822284265248361283614) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 936833944040112140) (lf 1810643) (lf 1810643)) (node (lf 16577896681) (lf 7305793433487435923464) (lf 16577896681) (lf 16577896681))) (node (node (lf 954862087049461892) (lf 107215269199936) (lf 9076870070726705397868) (lf 954862087049461892)) (node (lf 1614019) (lf 9372026947921477763116) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 936833944711200790) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 6125057700878335901710) (lf 3514795) (lf 3514795))) (node (node (lf 3288653833) (lf 1135024762163740739) (lf 3288653833) (lf 3288653833)) (node (lf 100344237589254090412032012) (lf 918839882334961728) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 134150821412912) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567))) (node (node (lf 1071961176664260750) (lf 131953475846196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 1144046255204073550) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211049) (lf 1130538760896692312) (lf 7584211049) (lf 7584211049)) (node (lf 3195253) (lf 9076843009546522525732) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 286725) (lf 3309943) (lf 891803990382477350) (lf 286725)) (node (lf 4362477615) (lf 12885540928) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632852) (lf 9298239994716249522262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 1099005862830047336) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1006739467) (lf 774708756708950046) (lf 7969885253729721565240) (lf 1006739467)) (node (lf 1548443) (lf 9371810767442782191646) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 1062934733606715404) (lf 1827019) (lf 1827019)) (node (lf 16577667257) (lf 8781532959386884407304) (lf 16577667257) (lf 16577667257))) (node (node (lf 2080563207) (lf 954868679756505152) (lf 2080563207) (lf 2080563207)) (node (lf 46734412161093) (lf 8265006131814288850990) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1062934734277804054) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 7674584203072756809742) (lf 3326217) (lf 3326217))) (node (node (lf 3825606693) (lf 1080987068958376032) (lf 3825606693) (lf 3825606693)) (node (lf 130306155323589) (lf 9298077853035035983936) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1130511270958104632) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 1044917583901753366) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 131954482479139) (lf 8560226090190170095654) (lf 1597579)) (node (lf 31339638579221) (lf 116561923440716) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 1130485978969063432) (lf 1761367) (lf 1761367)) (node (lf 132507124990184) (lf 6789041405042750504968) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 918828891447050372) (lf 878297596391964716) (lf 8707755023276515573828) (lf 918828891447050372)) (node (lf 532541) (lf 8264925065921484406828) (lf 532541) (lf 532541)) (node (lf 8389369933) (lf 1130511268139532302) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 8560262102494514708488) (lf 2089211) (lf 2089211))) (node (node (lf 156136825651212) (lf 5235081283) (lf 156136825651212) (lf 156136825651212)) (node (lf 1630279) (lf 8265096203806836424750) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1062939682415673380) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 8781623034677966864398) (lf 3522845) (lf 3522845))) (node (node (lf 8633859947400709554314) (lf 94568603549726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197523471) (lf 9372081002112122585152) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091621) (lf 972885282054144068) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457359) (lf 7969741127546529169444) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074084997) (lf 13087801408) (lf 891820483057057840) (lf 11074084997)) (node (lf 9002857885867424759972) (lf 139652204838996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1130522262853320712) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936101522781667380) (lf 7969732104954111623176) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1171593) (lf 1080971124496269356) (lf 9076861041537218084932) (lf 1171593)) (node (lf 532543) (lf 9298023798844391161900) (lf 532543) (lf 532543)) (node (lf 8523604055) (lf 828747553519894548) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443547838) (lf 7305649320498383061004) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1368227) (lf 1080976068271767619) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 1080962874132201524) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 972868789379727398) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 7305739396888977145876) (lf 3457327) (lf 3457327))) (node (node (lf 130303739125901) (lf 11543314476) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502292552) (lf 1144031961552699464) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1957999) (lf 1130531063107223622) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 7305739405685070168100) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764917767) (lf 14362001475) (lf 1071971067906097200) (lf 4764917767)) (node (lf 1515577) (lf 783713201815928862) (lf 1515577) (lf 1515577)) (node (lf 1549291054346960968) (lf 1130493675819008012) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2023543) (lf 972852292208689160) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 107214463893556) (lf 8707908152260916215888) (lf 7748434236364146507923)) (node (lf 1144019871287591070) (lf 1144008871808450604) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101305041) (lf 747682760361295894) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 8707754992490189996044) (lf 3195139) (lf 3195139))) (node (node (lf 385063) (lf 963886881576763476) (lf 385063) (lf 385063)) (node (lf 99740291179273090748661770) (lf 9371954894725486215220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 138001997414448) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 9076861015148939018260) (lf 3440955) (lf 3440955))) (node (node (lf 61026049810447) (lf 123156980039726) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309199059) (lf 9298167931624653324364) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788374758) (lf 1130534362313244752) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3228009) (lf 8781541981979301953572) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 1062940778772693030) (lf 77978150488493595035746308)) (node (lf 7583703085) (lf 131954281152576) (lf 7583703085) (lf 7583703085)) (node (lf 134704470319301) (lf 9372026976508780085344) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584194641) (lf 1071986464089030764) (lf 7584194641) (lf 7584194641))) (node (node (lf 7453250302387237781643) (lf 810734798842003486) (lf 7969930289725995352120) (lf 7453250302387237781643)) (node (lf 1564827) (lf 1134993975838097438) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1098963530625744908) (lf 2056403) (lf 2056403)) (node (lf 15638143161) (lf 7969885227341442498568) (lf 15638143161) (lf 15638143161))) (node (node (lf 86871553228934) (lf 963877535526600768) (lf 86871553228934) (lf 86871553228934)) (node (lf 97926681115943860034904130) (lf 95662746697774) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 9002749776382260445198) (lf 3293453) (lf 3293453))) (node (node (lf 7046897701) (lf 1144037461594194016) (lf 7046897701) (lf 7046897701)) (node (lf 8707854109071898132676) (lf 1135012667535769664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 1130517868027969592) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227975) (lf 7305793441184017317910) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 11544059948) (lf 8781623047872106397734) (lf 1089541)) (node (lf 64325255864341) (lf 138552156323916) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 1130494775062216712) (lf 65426915254343) (lf 65426915254343)) (node (lf 132506990739664) (lf 7674512142180183867400) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 9961448981879698046982) (lf 94568939323436) (lf 8560226106682844512324) (lf 9961448981879698046982)) (node (lf 8389107765) (lf 7896017206044386557996) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 1130517865209397262) (lf 15101305037) (lf 15101305037)) (node (lf 8389566573) (lf 9076770936559321677832) (lf 8389566573) (lf 8389566573))) (node (node (lf 1288081174635470870) (lf 117653516124227) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 98531217821732469624815622) (lf 9371909855430677545006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1107975678689460260) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 738671705970737172) (lf 3473695) (lf 3473695))) (node (node (lf 24741897609229) (lf 10603790366) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 1080976068271767624) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 1062957274601717828) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342673) (lf 9076545771971115532324) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 1597512) (lf 1062957271447273520) (lf 13221601413)) (node (lf 9002857885867424645268) (lf 139652339056726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1130533257969762312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662549) (lf 747672308155727880) (lf 16443662549) (lf 16443662549))) (node (node (lf 14026907785) (lf 1144008871808360492) (lf 8781587036667273412678) (lf 14026907785)) (node (lf 516143) (lf 963864884029227052) (lf 516143) (lf 516143)) (node (lf 15101321431) (lf 1130512368053829652) (lf 15101321431) (lf 15101321431)) (node (lf 8523849825) (lf 8560036924712169029644) (lf 8523849825) (lf 8523849825))) (node (node (lf 3557138469) (lf 1135019269370642508) (lf 3557138469) (lf 3557138469)) (node (lf 57729259986953) (lf 8855355988668131672116) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 1130533259983028262) (lf 7986864231) (lf 7986864231)) (node (lf 3244337) (lf 7305793440084505690132) (lf 3244337) (lf 3244337))) (node (node (lf 1062952877763674276) (lf 117659287601196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716473473078755400) (lf 1144046255204073544) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826438324303) (lf 1130534361642156102) (lf 69826438324303) (lf 69826438324303)) (node (lf 3318163) (lf 8707691955289546227748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 1071975465952673840) (lf 11208302727)) (node (lf 4362543157) (lf 810734799177547806) (lf 4362543157) (lf 4362543157)) (node (lf 15101272277) (lf 137998104920076) (lf 15101272277) (lf 15101272277)) (node (lf 16577880279) (lf 7231952413996934955016) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704687637) (lf 963869282075697204) (lf 8781713142954398154832) (lf 5704687637)) (node (lf 12953575609) (lf 8855401020266358947884) (lf 12953575609) (lf 12953575609)) (node (lf 876645) (lf 137998776008726) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 8707836057283482812428) (lf 3285391) (lf 3285391))) (node (node (lf 126455045701766) (lf 1135023662652096579) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 918839882200711232) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 138003205521456) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 7231862349700968775702) (lf 3350935) (lf 3350935))) (node (node (lf 91277957943850287122169870) (lf 105565196386356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309182611) (lf 1080980466318344270) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788341934) (lf 1130538760359821392) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3309933) (lf 8781587017975575740452) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 7305793449980110340134) (lf 1335429)) (node (lf 1466419) (lf 639048) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 108862054031430) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584161841) (lf 1130537662861443182) (lf 7584161841) (lf 7584161841))) (node (node (lf 5167489029) (lf 107212987547678) (lf 8560262128882793775160) (lf 5167489029)) (node (lf 2056371) (lf 9371909846634584522782) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 1130485979371716622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1108019664322756792) (lf 9002902895471056437256) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 117658348609670) (lf 1135012670153392192) (lf 117658348609670) (lf 117658348609670)) (node (lf 97926681115943859833552900) (lf 1135002771931070510) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 828752501791981604) (lf 1990819) (lf 1990819)) (node (lf 3326223) (lf 7969741115451901263886) (lf 3326223) (lf 3326223))) (node (node (lf 7046832137) (lf 1135039060579942512) (lf 7046832137) (lf 7046832137)) (node (lf 8707854107422429315212) (lf 8855401031261475225664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 1062950677531951160) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162443) (lf 8560181045397803286550) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 11677491246) (lf 9076861025044543668262) (lf 4630585349)) (node (lf 93091568025198314593337364) (lf 15033172046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 1130504670667014152) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662547) (lf 7674521149379438624776) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671480971) (lf 918841537910636588) (lf 9076734940747651481668) (lf 10671480971)) (node (lf 12953559221) (lf 9371756731943835041836) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 1130533258372415502) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054572732) (lf 9076861008551869251592) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8191210140077751713934) (lf 138551552344136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 126457193447558) (lf 7822284277342989189172) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443613413) (lf 828753601303609382) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 8707601874500905631764) (lf 3227941) (lf 3227941))) (node (node (lf 59926403915789) (lf 117658348077086) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434573) (lf 963886874261880904) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 1130537660042870852) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424597) (lf 936838887815643172) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 1335374) (lf 972886377069330480) (lf 1105927)) (node (lf 7986421799) (lf 138554572243056) (lf 7986421799) (lf 7986421799)) (node (lf 9076798002144061472918) (lf 1130537656016338952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549845) (lf 7674593206973476683784) (lf 16980549845) (lf 16980549845))) (node (node (lf 1543675923) (lf 918829986596020270) (lf 8707836089169320017990) (lf 1543675923)) (node (lf 8523341871) (lf 7822338316140471222316) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 1044920335634071572) (lf 17114587295) (lf 17114587295)) (node (lf 8523620417) (lf 972854491231944716) (lf 8523620417) (lf 8523620417))) (node (node (lf 99517413499013) (lf 116561319460942) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 1080962874132250676) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 1130537658029604902) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 7969885233938512265236) (lf 3424565) (lf 3424565))) (node (node (lf 1062952877763625100) (lf 139649520484396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16175079633) (lf 8265096220299510841420) (lf 16175079633) (lf 16175079633)) (node (lf 110620845065368920025317422) (lf 1130538759688732742) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3490145) (lf 7969876235535350530084) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 1108015258624950320) (lf 13355835527)) (node (lf 499755) (lf 9371756724247253647390) (lf 499755) (lf 499755)) (node (lf 778323) (lf 1130511268005314572) (lf 778323) (lf 778323)) (node (lf 140204310421719) (lf 8560117987306438590472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 98966046916740) (lf 1144013272338382900) (lf 9076861052532334362712) (lf 98966046916740)) (node (lf 581699) (lf 9298167914032467279916) (lf 581699) (lf 581699)) (node (lf 843811) (lf 1130511268676403222) (lf 843811) (lf 843811)) (node (lf 3350935) (lf 6051207674188580175886) (lf 3350935) (lf 3350935))) (node (node (lf 2617548809) (lf 1008923977362178134) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162573) (lf 1080969471201968192) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 138004547862576) (lf 16175145189) (lf 16175145189)) (node (lf 3473729) (lf 8560027923010472411158) (lf 3473729) (lf 3473729))) (node (node (lf 855780147877691534) (lf 116560312827956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 1135024762163740750) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584211053) (lf 1130533263338471512) (lf 7584211053) (lf 7584211053)) (node (lf 3285391) (lf 8707836070477622345764) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 7674737338654227218470) (lf 1335431)) (node (lf 16308920467) (lf 16107044936) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 1130481580922486792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 8559919828922833928200) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13758472331) (lf 1080950779504255006) (lf 9076861034940148318264) (lf 13758472331)) (node (lf 9224227824150015983770) (lf 7527055302971760164908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794717) (lf 85221681004558) (lf 794717) (lf 794717)) (node (lf 1040507) (lf 8707800026287440527368) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 1144021520621748288) (lf 1269899) (lf 1269899)) (node (lf 954875284410613892) (lf 963865983540903982) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7852597349) (lf 1130512369127571492) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 8560117990604973473806) (lf 3391773) (lf 3391773))) (node (node (lf 11745468587) (lf 1144052852273938467) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 9298167925027583557696) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873069) (lf 891820486613844036) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457357) (lf 6789149506826970382372) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 972878680487821360) (lf 4630683653)) (node (lf 101716973625493) (lf 117661971955796) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 1130512367248523272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 6789140484234552836104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206178758790) (lf 963864884029186092) (lf 8707908145663846449220) (lf 783713206178758790)) (node (lf 16980091061) (lf 7822284272944942678060) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 698140415546802196) (lf 6510338127) (lf 6510338127)) (node (lf 8523800687) (lf 6051207673089068548108) (lf 8523800687) (lf 8523800687))) (node (node (lf 15033958558) (lf 954875276826345539) (lf 15033958558) (lf 15033958558)) (node (lf 48933166964805) (lf 9298023803242437673012) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 891803993939427366) (lf 16443547813) (lf 16443547813)) (node (lf 3457325) (lf 936830091722620948) (lf 3457325) (lf 3457325))) (node (node (lf 90673421238059478307651596) (lf 139648580960286) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 1144030862041055304) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855504637150434525356) (lf 972886381565771846) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3424599) (lf 1071946878650023972) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764803079) (lf 14228414548) (lf 1098987168514752560) (lf 4764803079)) (node (lf 11437260579666500304918) (lf 7527046288075924013086) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 48934106603593) (lf 1130481581190922252) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443416757) (lf 828737101985349640) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013707411) (lf 954858784151855150) (lf 9076861042636729712710) (lf 12013707411)) (node (lf 17114341567) (lf 9371864818334892130348) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 1130533258775068692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7584096321) (lf 8707691942095406694412) (lf 7584096321) (lf 7584096321))) (node (node (lf 1026915284114751620) (lf 138546787237955) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 9371900851529957670964) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 138001057775664) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 7969930269934786052116) (lf 3424567) (lf 3424567))) (node (node (lf 61026184060967) (lf 112161863598126) (lf 61026184060967) (lf 61026184060967)) (node (lf 7718215763) (lf 8855401037858544992332) (lf 7718215763) (lf 7718215763)) (node (lf 132507192058031) (lf 1130531063778312272) (lf 132507192058031) (lf 132507192058031)) (node (lf 3195235) (lf 7674737337554715590692) (lf 3195235) (lf 3195235)))) (node (node (node (lf 7305658333200028598407) (lf 16913031292) (lf 8560172056890246201400) (lf 7305658333200028598407)) (node (lf 11585104751533025017898) (lf 7896071241543333707806) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810635) (lf 1130517865075179532) (lf 1810635) (lf 1810635)) (node (lf 16577896665) (lf 7674728314962298044424) (lf 16577896665) (lf 16577896665))) (node (node (lf 954862087049461892) (lf 918839882200670272) (lf 9076897092324469669996) (lf 954862087049461892)) (node (lf 1630403) (lf 9372080991117006307372) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1130517865746268182) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 738668407435853838) (lf 3547567) (lf 3547567))) (node (node (lf 7046832167) (lf 1135024766928781398) (lf 7046832167) (lf 7046832167)) (node (lf 100344827939109294114947084) (lf 7822338327135587500096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742795) (lf 138005084799024) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 7969741119849947774998) (lf 3178821) (lf 3178821))) (node (node (lf 1071961176664227982) (lf 138550545711156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 1144052852273938510) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856913489) (lf 1062977065811017832) (lf 62129856913489) (lf 62129856913489)) (node (lf 3277173) (lf 9003074047650059616292) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 936839987327270950) (lf 90119)) (node (lf 7583703087) (lf 116561118134336) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726246480931749908) (lf 9372026971011221946454) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584194665) (lf 1130537662458789992) (lf 7584194665) (lf 7584194665))) (node (node (lf 5033271307) (lf 774706001822973982) (lf 8560181064089500958776) (lf 5033271307)) (node (lf 2056381) (lf 1080950779504295966) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 1130533258238197772) (lf 2056415) (lf 2056415)) (node (lf 16443580633) (lf 9002893888271801679880) (lf 16443580633) (lf 16443580633))) (node (node (lf 5838725143) (lf 954870336271843392) (lf 5838725143) (lf 5838725143)) (node (lf 42336097181701) (lf 8855301942174068244526) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990887) (lf 1071941933532561430) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 7969732108252646506510) (lf 3178765) (lf 3178765))) (node (node (lf 3288637449) (lf 1135030262339436640) (lf 3288637449) (lf 3288637449)) (node (lf 114912724033677) (lf 954868679756595264) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 891813891691561016) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 1062931982679670806) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 10940039198) (lf 8781587019075087368230) (lf 1335443)) (node (lf 64324987412517) (lf 117661435084876) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254355) (lf 738675560167014408) (lf 65426915254355) (lf 65426915254355)) (node (lf 1085498367919587536) (lf 8559928836122088685576) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 810742501865848876) (lf 9002902928456405270596) (lf 1171471)) (node (lf 8389140541) (lf 7084360466799689891884) (lf 8389140541) (lf 8389140541)) (node (lf 761933) (lf 891797947900542990) (lf 761933) (lf 761933)) (node (lf 2056435) (lf 8707836055084459556872) (lf 2056435) (lf 2056435))) (node (node (lf 1279072875734794252) (lf 13086867528) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 47834058006599) (lf 8855392014166615818286) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 1130533259848810532) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 9076861011850404134926) (lf 3359007) (lf 3359007))) (node (node (lf 1417261) (lf 95668115193886) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 112155421147208) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 1130522266879852612) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178833) (lf 8560036937906308562980) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 589859) (lf 936856480001851440) (lf 13221568645)) (node (lf 9002857885867424759956) (lf 123159664394326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1044920334828765192) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724904574675183108148) (lf 8560027915313891016712) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14026924169) (lf 1135001675037114412) (lf 7969930297422576746566) (lf 14026924169)) (node (lf 4362592303) (lf 9371810775139363586092) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 882790749048438804) (lf 6376054815) (lf 6376054815)) (node (lf 1148555359906676926) (lf 7969732107153134878732) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1400995) (lf 1080976073842098252) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 1135006070465953844) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1044926383417786406) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 7674674278363839266836) (lf 3506479) (lf 3506479))) (node (node (lf 130304812884133) (lf 112161729380396) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716465226540220488) (lf 1080987063388209224) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826572574799) (lf 1062958374113345606) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391835) (lf 7674674287159932289060) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 1098992666072973360) (lf 4765048839)) (node (lf 4362543157) (lf 8264925058224903012382) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 747682759690207244) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800663) (lf 1044909887320358920) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 918833285130903604) (lf 8781695128555888640080) (lf 1220629)) (node (lf 1581121) (lf 8265096202707324796972) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 1130494776001740822) (lf 15101272273) (lf 15101272273)) (node (lf 3219847) (lf 8707800028486463782924) (lf 3219847) (lf 3219847))) (node (node (lf 127005338427527) (lf 1008922877850550356) (lf 127005338427527) (lf 127005338427527)) (node (lf 15772262603) (lf 9298239976024551850036) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 114359611818032) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 6125057705276382412822) (lf 3473723) (lf 3473723))) (node (node (lf 61026049777679) (lf 131953073193006) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 9372026965513663807564) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 1098992668690514000) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3309929) (lf 9076689887159191650340) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1107976775717486630) (lf 1106053)) (node (lf 62126769446957) (lf 138551351017536) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704738771141) (lf 9372081019704308629600) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584194609) (lf 1130534364192292972) (lf 7584194609) (lf 7584194609))) (node (node (lf 1155085) (lf 864777994370547742) (lf 8560226100085774745656) (lf 1155085)) (node (lf 2056383) (lf 9298113863140357341214) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 1130537656284774412) (lf 1728667) (lf 1728667)) (node (lf 135256306680024) (lf 8560181037701221892104) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 963857191810515078) (lf 1008911880586788928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926090784102505085681668) (lf 954858784151896110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 1130494776941264932) (lf 1925315) (lf 1925315)) (node (lf 3162383) (lf 9076536752677232869390) (lf 3162383) (lf 3162383))) (node (node (lf 7046733833) (lf 1144037463741677664) (lf 7046733833) (lf 7046733833)) (node (lf 8117504253868195217548) (lf 1144019866924728384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722466349) (lf 972878684984377400) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260743) (lf 7674728322658879438870) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 11543273516) (lf 9002983976757023670310) (lf 872488965)) (node (lf 64324987297813) (lf 139651667968076) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 85221278351368) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 7969660047360073564168) (lf 1990771) (lf 1990771))) (node (node (lf 9961593097067773902854) (lf 107213927022636) (lf 8707800059272789360708) (lf 9961593097067773902854)) (node (lf 499757) (lf 8264952087519248678956) (lf 499757) (lf 499757)) (node (lf 16980386013) (lf 1044920335231418382) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 8707908112678497615880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1288081174635470862) (lf 117660831105096) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 98531217821735768159698950) (lf 864790089333997620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 1130538757407031332) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 6789140490831622602772) (lf 3490079) (lf 3490079))) (node (node (lf 26941055082509) (lf 112160789856286) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1144026463994478664) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 1130533261996294212) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342675) (lf 828752495148138532) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074183301) (lf 13691543628) (lf 1071964470836232240) (lf 11074183301)) (node (lf 3825623079) (lf 131956428636256) (lf 3825623079) (lf 3825623079)) (node (lf 8191327264458147414166) (lf 1071941932593037320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662517) (lf 6789149491433807593480) (lf 16443662517) (lf 16443662517))) (node (node (lf 1712269) (lf 810743594935025710) (lf 9002947965552190685254) (lf 1712269)) (node (lf 516127) (lf 1008900880974020652) (lf 516127) (lf 516127)) (node (lf 17114603743) (lf 936833944576983060) (lf 17114603743) (lf 17114603743)) (node (lf 8523849793) (lf 882782497342357516) (lf 8523849793) (lf 8523849793))) (node (node (lf 3020201989) (lf 1144026466477916236) (lf 3020201989) (lf 3020201989)) (node (lf 48933703852101) (lf 9371864822732938641460) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 1071947981182058534) (lf 7449927751) (lf 7449927751)) (node (lf 3326257) (lf 7674728321559367811092) (lf 3326257) (lf 3326257))) (node (node (lf 1062944631225090188) (lf 123156845821996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 1144052852273938504) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438291535) (lf 1098987171132375110) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375457) (lf 9002839860469435924516) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 1098997064119550000) (lf 13355786375)) (node (lf 12953526453) (lf 7896017198347805163550) (lf 12953526453) (lf 12953526453)) (node (lf 123159866687700) (lf 828747552983023628) (lf 123159866687700) (lf 123159866687700)) (node (lf 17114783975) (lf 7305739390291907379208) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981059645083369476) (lf 1008905283517022260) (lf 9076861048134287851600) (lf 10182981059645083369476)) (node (lf 12953559225) (lf 9298122878036193493036) (lf 12953559225) (lf 12953559225)) (node (lf 942181) (lf 828747553654112278) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 9076861010750892507148) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583015338118) (lf 1135023667417153620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 954868679756546112) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161865) (lf 127553751547952) (lf 7584161865) (lf 7584161865)) (node (lf 3375425) (lf 7305649325995941199894) (lf 3375425) (lf 3375425))) (node (node (lf 96218744414351) (lf 12080185396) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 1144030862041055310) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144045712696983726) (lf 1044953871208480856) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342701) (lf 9002947946860493013028) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 7674728331454972461094) (lf 1597573)) (node (lf 434227) (lf 14227767368) (lf 434227) (lf 434227)) (node (lf 134704470204565) (lf 698134917183275016) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 1130538762775740532) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5167751181) (lf 954849988058832926) (lf 8707836081472738623544) (lf 5167751181)) (node (lf 1400987) (lf 9298239963929923944478) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 738675560569667598) (lf 6510321749) (lf 6510321749)) (node (lf 135255501242552) (lf 9076689871766028861448) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 963857191810515078) (lf 1135012667535679552) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377247941) (lf 1144009971320029230) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 936826793187737614) (lf 3195157) (lf 3195157))) (node (node (lf 7046897673) (lf 1144046257687216240) (lf 7046897673) (lf 7046897673)) (node (lf 8707854109071898083468) (lf 9298122889031309770816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623227781164) (lf 1071957876786708536) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3375437) (lf 8560226081394077073430) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 12080021539) (lf 882806686598234160) (lf 1409392645)) (node (lf 101716973740197) (lf 16107044942) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003799) (lf 882790748243132424) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880275) (lf 7969669054559328321544) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 94568939372588) (lf 8560262135479863541828) (lf 11745222795)) (node (lf 12953559213) (lf 864785691287486508) (lf 12953559213) (lf 12953559213)) (node (lf 1135030266232471756) (lf 1071941932995690510) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1139548160517701820) (lf 6051171644292049518604) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1581215) (lf 139651063988296) (lf 1581215) (lf 1581215)) (node (lf 1035945575395639430) (lf 7896071253637961613364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 882796796832153638) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 747678905225494548) (lf 3326245) (lf 3326245))) (node (node (lf 90671650296583557193433100) (lf 123155906297886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750412361) (lf 1008922871206674504) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127393965) (lf 1130538759554515012) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539285) (lf 972867685371478052) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1006706695) (lf 639043) (lf 1044943972181000240) (lf 1006706695)) (node (lf 7986421783) (lf 139654083887216) (lf 7986421783) (lf 7986421783)) (node (lf 9076798001593970114710) (lf 1107970729612066824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 7969741112153366380552) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570207763) (lf 918841538044854318) (lf 8707908146763358076998) (lf 5570207763)) (node (lf 8523341855) (lf 7896125292435443646508) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1044916485665652756) (lf 1843297) (lf 1843297)) (node (lf 8389533793) (lf 1062926485121531916) (lf 8389533793) (lf 8389533793))) (node (node (lf 125906229502117) (lf 117653516173379) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 1144013269854961716) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 1107976778201088038) (lf 16040927463) (lf 16040927463)) (node (lf 3506485) (lf 8560181044298291658772) (lf 3506485) (lf 3506485))) (node (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 131956429430988) (lf 8855392030659290234956) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203907735787) (lf 972891879123910736) (lf 140203907735787) (lf 140203907735787)) (node (lf 3514795) (lf 8560172045895129923620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 7305793459875714990136) (lf 11208417415)) (node (lf 516139) (lf 864777994706092062) (lf 516139) (lf 516139)) (node (lf 12765696389844770111562) (lf 891797947766325260) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310323415) (lf 8707691939896383438856) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 116558232961156) (lf 1144013269854871604) (lf 8781713156148537688168) (lf 116558232961156)) (node (lf 614467) (lf 9371954890327439704108) (lf 614467) (lf 614467)) (node (lf 876611) (lf 891797948437413910) (lf 876611) (lf 876611)) (node (lf 3449251) (lf 675618012652552206) (lf 3449251) (lf 3449251))) (node (node (lf 7046750245) (lf 1080981565829988419) (lf 7046750245) (lf 7046750245)) (node (lf 59928551661581) (lf 1135012667535720512) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033582820) (lf 130852286480432) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506497) (lf 747680004737122326) (lf 3506497) (lf 3506497))) (node (node (lf 1071961176664260774) (lf 117659824472116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1144031961552699470) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946257) (lf 1130537661385048152) (lf 62129856946257) (lf 62129856946257)) (node (lf 3309935) (lf 9002983975657512042532) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 7969885243834116915238) (lf 1597575)) (node (lf 1089970077883973778) (lf 16912449608) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9002984002601856041108) (lf 698139315229851656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 8707493781512778776584) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11610988677) (lf 1134993975838007326) (lf 7674737355146901635140) (lf 11610988677)) (node (lf 1548349) (lf 783720898397323308) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 137998239137806) (lf 6241820749) (lf 6241820749)) (node (lf 1007731) (lf 8781587002582412951560) (lf 1007731) (lf 1007731))) (node (node (lf 6241296397) (lf 112155286896675) (lf 6241296397) (lf 6241296397)) (node (lf 1026932878448541828) (lf 1008901980485697582) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 972867689868099620) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 8560172033800502018062) (lf 3440925) (lf 3440925))) (node (node (lf 15772000427) (lf 1144052854756982908) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 9371954901322555981888) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 1130512371275055172) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539277) (lf 7231871364596804927524) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630814725) (lf 12885426211) (lf 1044936275599491120) (lf 4630814725)) (node (lf 134702591025317) (lf 123159530176596) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 936833943771676680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 7231862342004387381256) (lf 2007157) (lf 2007157))) (node (node (lf 9597722761) (lf 963877534184423468) (lf 8781695121958818873412) (lf 9597722761)) (node (lf 16980091053) (lf 7896071249239915102252) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 1130493676355878932) (lf 8523620447) (lf 8523620447)) (node (lf 115457101795695841518534718) (lf 6125057699778824273932) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 303139) (lf 963882476215304259) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 9371810779537410097204) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1130512369261789222) (lf 15369543845) (lf 15369543845)) (node (lf 3522861) (lf 1062930883168043028) (lf 3522861) (lf 3522861))) (node (node (lf 90673421238057828838834188) (lf 95669054717996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418185) (lf 1008923970718318664) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368015970476) (lf 1130522267014070342) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3539287) (lf 1098968476816900132) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1543626759) (lf 14227767363) (lf 972891874627551280) (lf 1543626759)) (node (lf 11437512784544570687526) (lf 7895981169550786134046) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 53332287348809) (lf 698139315498287116) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664461493) (lf 882780298319101960) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 954870335063883822) (lf 8560262142076933308496) (lf 14161191059)) (node (lf 12819226783) (lf 963864884029276204) (lf 12819226783) (lf 12819226783)) (node (lf 15101321433) (lf 1071941933398343700) (lf 15101321433) (lf 15101321433)) (node (lf 1729451534465237056) (lf 9002839847275296391180) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 1026919682161262724) (lf 138551552344142) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874249) (lf 8855401024664405458996) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 107762541953072) (lf 16577847527) (lf 16577847527)) (node (lf 3473719) (lf 8560226080294565445652) (lf 3473719) (lf 3473719))) (node (node (lf 61026184060943) (lf 11677581358) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704933395) (lf 9298122895628379537484) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735727) (lf 1062963871671484496) (lf 140203907735727) (lf 140203907735727)) (node (lf 3309923) (lf 7969885242734605287460) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1122313) (lf 17046986878) (lf 8707746009480191049784) (lf 1122313)) (node (lf 1564861) (lf 8265006123018195828766) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 972862741059141644) (lf 2056413) (lf 2056413)) (node (lf 16577896633) (lf 7969876220142187741192) (lf 16577896633) (lf 16577896633))) (node (node (lf 116560313360516) (lf 918841539252813888) (lf 116560313360516) (lf 116560313360516)) (node (lf 1663171) (lf 8264952088618760306734) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1130522263792844822) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 6789140487533087719438) (lf 3178761) (lf 3178761))) (node (node (lf 3825524745) (lf 1144031961552699459) (lf 3825524745) (lf 3825524745)) (node (lf 100344827939107644646129676) (lf 7896125303430559924288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 135250333057072) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 828744798566744086) (lf 3195205) (lf 3195205))) (node (node (lf 3288719405) (lf 139650057355316) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 9371954912317672259668) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 1130533264412213352) (lf 62129856913457) (lf 62129856913457)) (node (lf 3309941) (lf 9076861023945032040484) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p30835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e8c0bf8fc68f831dfc7f587c10ff601ac0368f711f4647de341825b1fe11b9606a80370dc91fee7f5877f1c861fec8fb51bb8576092a3fdc7c11fba01dc7b887fb1fd21a0c22991baa3cb0e9490787dc8ff71a343e0cfc70f821f0e03692088f833f1c72187fb1f8e390c3e18055003e01dc7b88fdd1fd21f0472147c39f8e1f0c03b87fb82fe3e8a3e1cfc71ee21a043e147f58a5a15fc30d85bc8fbb153c1d2832a8f831f743e08fef0cf61f0e12b8ff08f8310bc17a91e508c61f043e1880b0fea1fec3c7832d09d613cc13486468fbb14c42978fd30fba3fba3bfcfeb22d247ec7218feb1fba485c34686830d123fa47f88fef23ba3e8c03391d70f16202c3bf8083005a011c22a8fd2884747747d1441f883e11ec21152179f8e4774904d2091f45485615b81caa36b010c04146e58aaa019c0a082f5010a076c8da86f30dca1db440587930e220cb408380aca4270bec19052118656483e058920d8e261e3227ec4fd0bd1482e2458485089948260bc8fb4a4070bec90152078af616522e9c55b0ba54816284850b0055480e026838b063d0e261c4838309290cde17e8559066d48062f291ff8cd6145a8fec05d23ad47ee7f591dd23ed1f7602c91fa8f0b202c3ee84f88de31bc43c251fb806a11548fcd195010147de7d1817b1f6947d601080a4a3cb0fc48f251f38afe16f28f8c1dd0ba947be1798035062547b62bf85e8a3d7186c2ab85e8a3d3186c8a9518b85f6462a8f3c61b0bd147961fc83fd1fa6462c79951e38e3a1ca28f0c1a3053946568ca877ea3bf00d422a51dd8aba45c28edc2fb0a620c828ecc0492305475e17a8553085a0cb28eac00f003e14ec2078320a3a7003c00d91d1882203da8e7d1330f15471e3c891c70ae14736242838ca39714342f351c98a1a17ba8e3c7cd0fcd1156179852707f20c4a229c453090611528e2c07b2299470e1f18450a38318cc29d8516a37f0fec18951bd8a76103c8c645ed85f617b28ddc42f143146e62a98439065946de0358082a36b017c042800ca3671b142f7471390061c4a8d8c013001e0432087c00f021d0cc617e8330849b01d419a4249849a0a04124480188860cc208ac4f90cd21f7440588008223045400d81108b87050c02581588b7f170c27e85be8d8f0a1c13f86c68e7b1fe439e473f8ef61cfa8d7c19b03d946b629f8160a35726ac13389a8a353036c08751a789f613f42f351a5a0c641942f9906082df159c0b751a385b2450a40fc2fb095612b4191476b903e09f43bd876a9037206c3aec8070eb946861f2863ca33f1f8c8cec80b0ff5466e2aa832b85ea0caa3fec7f50ff9466602880f6a32f05142b18516a32b202c380474d90061d328c9d1890f4d46461af83451879463e0ce81f48f6b201c3da518d85f6011c19046378a2e1a9c31b8494a3170144190431185e60c42194c2f5065146264048788a30f1204249838e8c6b1a9c31a518585e6147c1a883108c6b18d424a46618cc21ad28c1c0db01ed46061b1849906f545fe26a82e30d8d45f616980ab025d303e35184b30caa1ae2606c6a505ba1b1a21fc43f173f1bdc3954b9d981a2e7c5cd86cb173930366078c0d0d9e302a607c6d30db2303a8bdca4f14a21b6450546b7896a1ada07fc6a30d6a1adc31985350a2d03e607c801301fd45e60a180450a7a08fc0af46e7801a1b9c372433980f20ce2225c6a50cd61b14241863c86730bf42258565067145de17086c8a2eb14c418d51738a6615da8b8c14502d9174e17e9164882b1af42e9433788860cda206c40d082a12528b7c4b107251a5632e8694a2db0bf42ad83368ddb1bb43e184628d931a94364433385fa0cca3ffc2fb0286014c015444587c61252004c19d03950006004800108891c5e40587168fe320243f846f18de21ffa65bccb9196e12528b5c53f00a60c7a894c7cd0f091116077912908c50cce2228332a2d3156c8ae51678da627528b2c445066d458e1fd8a168e6f037414e46f58dea1cda046c11d011945863fa87c2a2bf0bf4199515d85fa0cd28adc56903ed453617e914ca28b0b641784727a28a1c9a8acc3a922af1be439651558d4a1b1a8a9c57f0bc9454636b8a82a29f1a940b785630ace1b228a6c5690669452e2b3816ca29305140b7514781b604328a2c8190f9d450e0ce81faa28312c420d513f94ae1b5c52c513d85fa0ce289dc2fd0ad20ce289cc1450ad205ba89bc7810e17200c38547a190321e8238cc7f50e311fae40187eaa25344a438b51358d461ada899c80b0efd44c63f588030f011ef63e787b990321ee23d2c71d0fa11be637c87a48e77203c39d46f78dee1ef2897c2b7222d44b6231912b8efe44a640587c0a24f1d54403871e8d871a9436151258efe202c3f151238eaa201c4085121833a07da88fc5070a1a179288ec4fb09fa1792409c6fb1025446e2c39116a233051c0a4829ca22f06740e84779858a1de288ac7710e3b203c38e4753901e1d4a889c2ff06021252888c2fd0ac201e419a510f833a0aec14e47db8952048a3bcc21704c117b629d83208bd717ac28285ec8dfb1bf43bc46e38dc61f6c27c47458ff21d123a0c8190e81443606d802aa2170f8c20e480d901e2032884c76f220f20643935105903a1cbe3eb872e902f206440b46fb8df61c8a881c49d054a048a880c367071943fe2c282970929) (ReplayFast.packedGroup 6 0x1c6690e87188f5b05b4760922d246e1f7c915805f019648f491980850d061eb41a1839d1f4a3fe42aa81db087202c4906832e8f5b1a0c7d0825b1fcd1c561e487150f5948b60b6922d0e324906023923f80de020a7bacf671eea05f47b44fc59f8a0cec7e1523d9f6e0d0c7d9523b820e2c728e7c48309d145b63fd8fcb1f3a05f47d74fb589d60c42374c7130dd13db601d85491e0a473c1964ebd9d7a3dd47b78f6d0a920e74031803b1f6a3c127ebc7ab0f011c6638c806f22da3f5c7ea83511fe548e603691709fcb0e7c1ce8fe4882f105c2f6523780de457a91ac06f22d948ce76283431d8d48b6916922106863edc0bc8fa4a463135409a522f899e13a2916cfc506863f22915cf7306863dba68ec3690119346668c8d1d092948a67ba83451edd489e18884eb0655489629692238c3615da910cfa11f8a05e47d952098d0e10828fecf0306763c02760d1b7002601ac08940b39e123bec0be8efc815f018c8fe878d0e2602bc059808503b63b02901cfe11f4205f47d9480f901e3f841a88fd09faf0d6c1a78fd6a3830db41e34fe99fd245fa8dcc5490655464e7e583451f89461678483451e0546067d983451f71453e78483511e0143fe2a4861706563fa68c983ca9e173c1c1ad8f0890133ecc404861b0c322872782c3732309206634c86330d2d202676288091f65203e1a2833b1fad202e29b831e9013073c7f181b31389201e2ab915290070e741cd8f0a8fbf1f7c7ef83451fe51fee3fd8fb902f23e9a3fdc18103263e6a3fcc56322911c6638c8fdf06763f5238cc34f06863f42006c71900191f7e1ad83431fc10fbe88983ee8faf01dc78247d580d245723e6c145229d1f2e35490fe86430bec19047c98bf21fea3e3c2fb23811f1617a91b88cc31a8c33047af87664602357c69b0d5d054e09f8152861b0bcc186430f85e60c3a18ac2f306291de61338778865b0bd419646bf8d3a1afa197c2f5065d1dee1aa8fe88e631dec39847258ef61c923b6c7d70fa91bce3b686f28e9f1db43a747158eda1c52382c76d0e091bbe3e686ee8f231f343c8470d8f9a1c323cec7f90f391d5640387548ecf203c3b346eb901e1baa3ccc80f0f311da640c87688eb320643ac47ab90061eaa384c80b0e110d9640483648dc3202437044f98fbe13e223bc7cb08ed1e563e484768ed31f1423b47678f8e11da1f0c7af07c10d963ca836484fb1da413e47658eca09f23b1c76704f91bae3b1827c801b1bac00646e98dd20032370c6e100191bbe377800c8de71bcc00651fd8aaa019c1ce832aa3ef158419847dd80c61f728d6c34b23f9093617e824ca343050c8d6519b8d4e46828bfc06723351b1e26786c68d6f1a8c35b517d899245f2199c079066545d617d9174a2e715748b940e58236039231ec6a70c7906960a381a48d831a9436046c58d4a1b120b5c14502d50dae17f836a82c3050c0b0415f8286057a0adc14302b505760a1815c82d305140b4431d85f60c72191c2fb0645161635485848d6b1a8c35a46b38d461aca358c6a30d61087e0a4821e82b3050c0ac4135823204d235cc6a30d710c7e17d831e86370bec18d516b80ee452a895c07723b93fc6352917e9fbb01ec89c44ed85f645aa1c3c06300ce3bea190c387063d05b61908fdd02da018c2764f05828a044405d81689c870f8c22643219c860c82276d1f71e09075627685d4816b02d401541cf839e0a0c0ea4fef88aa119689584649fdb17cc2b84e438ad2390c7f5c06f22b93fa601e8fea9f8f15848ae4fb5a39e0caa7d1c53724051c8e391827d0fae1da27b8c5ff0ae12016036914a8cd30da41c9416d82da0c867d1832102fa3ed20b6c3211fba1524721806d22963fc47b88fe9069210b48eb87910f9a1f9c4028e4300da452c7f88145064205b42b18fed0bf61af42b884ef0cd13dc6721806d1fba0c847b8833f24113dc67e38fdd1c8601b48a58ff1028a0c842a482f524423dc48dc87910f9a1f9c0b685631fde3fb2910ce4300da0514190854905ea05a40b685631fda4884212832d0f221f343f38fef8d163fbc28e85fb0ae148860eb8111025202ec78287dd074a1e3438980b2a2ef13448bb521f8abe15fc28b521d808e486e0368082a43327dc19389f29f8f3ed419081931f8d485e373878aa3ef031472151bf8e0202028b2c1450ace05aa3c4c78910121bfc040514b828a452a400c56510011ece40787b29fd70bcc28f91be9fa74454175463585ea3f4a1f7c635092a038c1f74e439c863ed2189c2f3062505be03b814502dd390e721819506413f4e217832c9e670bf42b49164884704e4088433580f644ea190cfb508463fac190855b05fa05ec19a8e428ba701e42e944239fd60c842ad82fd08463e8a3e1c4b108390cd603783348eff156c17e842380f60cd2190cfeb08460c84721806b00da3dc47d1877f23ee3f1a3bfc42306421f0c72143218846003c00f8fdd0efe3fac1a583411fd23f4c34686810d0e14c43e083211f8e3fc47f78f33049211a4116817f13ee3e8c21c80771ee1108e7ee877f1fd6108c3468fe906960cf472192099fa647ee023808288473f1c7da8feb02f2108a8c5c52707fe191a387c8090e1d1fce40187f28ff706cc2918377240d1f06298841123151d8640c876104f91dfe7f5877f0f8201ec03c8fa31ee247dc037807b1c86)) (q (ReplayFast.packedGroup 6 0x437602480fca18b01dc8b84241809e14f4120815ea13b28dc1d98a4e9f331eec21d4f65809a0c72793c53f00a60c8a02bc5f11e4e41d429591fd21f2187c877805723b91c5e02580d280af480c84e912b1f3246040308eb500ae003c03d90dd068e0e740c38fff0a66453c0af80811eca088411f87010e06035487e87170f5603bc1e383f107fe0db419190c4a40701840c88eb4a3fb01840ca8eb4a3f7036c11e80faa383014c90951a986da13b2190c53f0641464e273846ea30b14c4190441780a2105a190c04d06411e561be879d0f2946060308eb5005a00cc0188fff1eca453e299913b847a057a89bc07922d143fe1b38584a1eb156c2bb4eef80ea45a2295c52b1ff643e400780611d6a41d40bd91dd206914ae0308eb50a5643d47778fff0a66057c0ae80611d6a41d47e2817b206a43ee2ae816a9ddf01847778eb49ff701847fd8eb4a1eb43e47fdc19520e93f9e2a7805d005e0e6c798c789065514ae0308eb50a563ffc777c18720e914ae0308eb51dde427429590351e5705ec83a4eef80c23ad40c890748a5743ec83a852b019e43ba295c0611d6a065487c853323ba057c02a807b00e608f486e8f271eca0d1c01887890fb901860658f3120ea14ac7f3909d00c2011c041806d206a05f434690f880c341d47778f2b1f324314179803b06e60314793808500be3fec037806d21ba40d419d839d00c13fee7958f991dde41d48da80831eca011406a8fff027e06bc370870701313cae83a91b7008a3cac7ff4ff9884a0cba7f3d0751fce05e481a4fe7a0ea3f5c0c990f89fcb14f40af4f9f88f2114258fc4fb22b914ae83a852b163e3e7c87c4fc58576445a7cfc17d238a40d258fc3970a57032c7cf852b1ffe01147778b1f02be0aec7e24b1fa1ea437458f90f9069215242958fff008a14fc29e90c521fa00ec22a877d231216048db8f989f8b3e7c88b8b1f21f241d47b5817d20693dae0368168963f3e7c86e852b1ffe011487a90750a66057c15d8fd7206a15540338f6b067a0d0c86290ef09da031c06683d307a23c9c77791170aee076c042855721f60e940588b1f0e26117c3c6832e9ed73dac798852b1ffe0114299815f1f3e43740a180cb1f893f5e03691dc9f8b0e7403182bb20ea3bbc0e880850522067c78090fb0aae15dc2f88f05218a0bec90985171f5b19748cd4f9fa1ba14ac7ff804521ea41d406280d101963c9c8778eef00c60d0c1ce8f9f21f23eae299815c9f3f152430b832b1e0a1e348628f6d8f5647042764f6b818a3c9a295d0750a563cac7cc4f6781960e4a295c0cb0a553ade1ce90fe8a570344295814b20ea3bbc0e781af21de490408090f521ba114c2178343159914ae862803f0a5643d483a80c501a2032c79390ef1dde0d3c0d78373010a3ada798c0d121dd3cae0c4817121f244ac81a4f0f885e0d0c1964f0d8a7e057a785c28b03a11e3e29f815c8ddb1bb43c747f9808a05621cbc06f22d10e461c8847d072d02d606d80b5235118d60f987f88b03019431a41c58c96145a044c1c50b020222783c36d0b713c1601d83731e051d8e39e87629e070f1c3d487a7226646249134f0180c61f740ef920e9dfb068c28b4efb8fc615c277ad1c70655069628285b8811302240d24ef1a24a15c2764c65d08313afe7eb880e9d7b148c042803b03663ade04c9137062101860ed8061010a00ec1b980b10e221c3c38487a7013208341e348478252202626b813c8ff712bc35847198a3618248e3454b87e203e2059c4ad071902be0b68ec10a9602bc036913b01663bd47818083008e01047808eb70e323c2450c8439085e1fec787471980ca3db421c914b1e1d02ce057806d2276152c0b680b30106010438c839d10123f9238cc54b142902ce057806d2276152c760816d0166020c01680470082010c38c805f1fc23f447628f3105e6203c04280d50efa211c370483781e20392407c03b1e0902ce036913b0106011c0208ebc815f3b0405780b31dea3bec77e880f0d06096c787480f9df605e477f47fb8d023c1a059c54b02da02cc38cc39d14290f162938312816705b42a580af246a02cc7f280cb101102ce05792351f423ecc0ed8ec11ede017c0b6854b1e16032c7ef8ec5010a3b24058870f0f4e136c1e240af8166152c760816d246e032c057839d240502be7ba920322da286421c842f015e1c647d240af9432041c05747198d0a3eb2374cfb708623f022a5c54b0e3205b4374868d0a9605b438c86e9246a47f43e08ef1237a3c347818eff049208b490c46e9a30a49048a7454b8a9601b48ee854b00da44ec0b691fb101d152e38c854b0d1a05b438c92370a963b0406587fb1e160cec17a805f0dd23e747cf8ebf237a14c43e080851f564634795824907e2035401b822d01de20dc00646e982da1c6491b854b1d82032c3fd8f0b06761ba47e281791f611ba60b6839d05ea1f0437486811ecd1ba60a0805f03b605e47618f2f010a035401b86e901613d9e12d8fc09e171a3491047158e2a02c2764c36d06e61f7c7e847fb9ece3da40bc868d1ed51f7e02387ad8a620c7a2a5d2370e323b040b6922900be1f7c2a587fb2326032c3d69181240602140ed817d073a02c4389878d065e10e43428ffa8a97152c2aa8fe08fbf3e841a28fa68f5b3b241a28ec48e3305b438c87ad1e163c1c91a83431e05) (ReplayFast.packedGroup 6 0x132409787290e3a1d9c1fb8122a5830a5c14688b9257f03140fd4aab87fe08bc55552bd818a313a56ecadd00a6011c6134add986e011468b48b991722b7495e8c27255e06548a4855d1a414af656e88b9255e061c0c491490aba311a959c0c918352b7645c8add18c606240b88c812562319a56ec481092622140238395050a0a5c0e888b925664a9402392bd1a2e0ddc54e81dd15ba343295ec047031205c44e383771b524ac469b52b39a5206240b892b2a57702f465b48b9910a011445c8c4f02f60654959cd4f1c024ac62ae914891731204249811d02361ffc1ca8885008a0a1414b81d11172305c0bd8c6722921574706c195190122e608e8119036622e41bb8a9d15ba02f495b4add953a122414691490ace1b2456e85d115a522e661b817b1a6e45242ae88b3832a36a2442c285052e074494d8884911303240fd4885910a0a1414b81d102360a3408e92b325624a94459888903f607dc0a2802b05f622e417d8c851a4a36b41b98ddf018e22960c38c4a91134a9408d811d114a222470681dd1a960514015850922912226452811d023202f408d811d256e051401582fb11114a9695c92a519094ac69598885050a0a5c0e8849302360a34240811d072a0bec015814503ee4ad495b88a525724ac464252b9835e06cc69252b7a56e077c0ed8d4ea56f124c2448481091e32640ee8cb6a56b047408c80bca5672214142829703a2124c08d828d0902047408c8d7318d635dc68892b5036a0e5417d802b028a07dc69888a503ce02f464e4885850a0a5c0e884930236120408e88851ae631ac9598d11256a0e4c1ca82fb00560514698850b0a0605dc1e28d6ea56b34440da811b023a22cc1bb8d5f05f600ac281831ea5670a1414b81d125354ac66338c5b18c6076c0d888a4a537046c08e929aa553319c0b8817d18c63eac6404885a5520a1414b81d10236047444281b103664a6c63152a78676248294dc15d028614040154885850a0a5c0e892a725524a6c2408493072a221445988b9819222da459c11b023a22cc45a802a916f22dc1ba837118e522de63d83771b41221614b811b051a047408c81f5114a222401588b7110a4ac44594889823222e445a8889256302ac651837718b54abe9578171030e30aa957cd0d02f6309a955d2ab031205f468652ab9a4205c46a3529b850a0a5c0e8811d02360bec0158503254e124c240831f07264a6c2858503031205c41e28d46a537047408d87ff1a1a032408e811b05f600ac3ff828d2536325c0ed88a4a5530a1414b81d1254e046c08e8d4b255200ac0a192aaa5530a1414b81d1254e352c95492ab82e23492954c50102b94a9e249811b090204740a2802b05f614041ca92a7190a4aa40ae8d24a5530bec6d685010ac606bc45a83731bbe4aa41e28dfca5530bf46e382fb1b5a0cfc45752a78902124c17d8395254e06c445a92ab25524ab60c48c80a553120424982fb072a06c445a92ab18e60dc49548c7aa55706c417d837706ea36840c48da92553187c30788c4a54f140417d92a7036622d41bb815d1a2d4a9e0ae8c62914b046c08e88a5114600aa952c1b118c5198625982bd0cc11bb621686ed23ad4a8e11f815aa543025c092529f8b36169c28b529d8766126404b8125241e4a523b9c75d0ee54a6e0a3814503e903ce079865d083d4a66084810b00554a5e17d82ff07194a5624c9266a52716942cc851684eb194432f8516838312ec25f8b988377070413a81baa52342b474d8341219147ce30e91f2a51f40dc81e83571cb94a3619d83531cdd4a1e1518201250d4a2e17081fd8ce2134436241f983fa0a2c0fc528983fe4a1e0cd81bca50b16ac1c652838bbe49fa940c4cf24ff0b848aa527d8c8208d293dc2b9226949e60a682308263132c16b8667026149de039816884671d5411951cb8a720572882c507239506a60d482309037206c35f4131820e1afc8828130a4eb1d8439c81b8a4e7195c12241eda4de07b2938c53902b549be3978746a4db05940f45123a24608ca935c19b040606f2934c591094a1aba933c36306f9499632b86b4a4c716a42ce8516a4a70afc929409b813e026c0155261890a0e4a92fc38f24bb14dc909525b857e496625786b4a4af0d8c1bc52558eba1caa929c4af248d49462b1816aa49f01cc0fd524d82ea402a3dbc7250f6d492e0e5853902bd49261f1844e87570d8c1d5450d89fe1432923c5ad226949162d780a303a120468ab83aa8ed71a7433382170ed51d5e2b283308df70ab432080ed046a1d5c3aa86fb1022049c3579243811e161c0e8523d8992041c1939159026148ce14881cca45b0f8c20c522b851607323b5c76b0d7d48a611381bea44f0aa424f809701da049a910c0bb03f5487688e92198aae15da907c79d0e4148360228082a40714f40ad51fd8f3a0df28e0c0511015143628685b89dbb013c0ac4e1f812e164470f8ecb03163b728c0c53302b5453e03c915ea25b0fec01e912d0625443629990f9808a057281ac07122193cae17184d50d893ad626786c48a5701d47e343c58c3e15da030c3ff0789015e02b852b0c6a018481a463580e618d2030c0611e563ad283ac2e10d893ffe3b0873903793fee29f91c080af41d402b903500c205ec75a405780c23ad483a80571ff643e40c38ffea1fb013c8a750ef8a6215da7ffd1731ffd))) (q (q (ReplayFast.packedGroup 6 0x229256ec621155714b42bb4aa98c4214b42bb8297051a155c2ae855b1aee34c40fb8d6300b64ad464e808514bb079c8f248a586ca357c19b8c2f0e6a35ac1ab8c6b1ace461c1b98d671ad6122424084e909b62eaa39ac337185e0d946af80870e6a359c1a98c6b06e6461c244828d01a6229491286811aee45546bf88b18d7a2eba452c297051a047408c85570aba1f560fb80bc8e6b14b4310868d0aee356c2ae817f1a610cde1b280870a5a010c3ea8d6b066e18842bb85570e690cde04383650faa35ac6af8c6b1ace461c1b983371ac60cec50943378ba60cdc3468ce91afe095c6ad48858a0a17023eacd5f0086330c6358481091e11641fd841b0faa359c8c38373069e2ea23eac4590a5a122424786210aee156c2ac8d631afe113419e842d17691f2e2ae85768e6b35dc6618d5f050a122414684810526123c34386810d1a35ec21091551afe356c12383ff0d7a08b45ae436580a6011c6888365185d1cce14284810c420e1434386b50b7d1c3632a841c86cb05d43864087910a021c1b28d5f008e30bc0298d11031e05d46b7870da3ba34c21b2c08718d635cc44284930902123c181852306ee0e541b281b51a2201140278c2f19861c346b5841b06ae0fec5d4470d808a30bc016870d06b20d040748d6e8e1b0c443c387050102017402d80591ac634c47998ce886cb12042498303072a021c6358d73050a0a5c0e88c5e81d345a46b14087910a0a1414b81d1092612040438c8501d20e546d6836518960114952870d1b8e1ccc65980c71bbe0dcc19d8ac88e6703446e38ddf06760e74565470d9f8e021c4428365189601146928297051a05c40c48d4b1bfa15748a487d503f5165e0688dde86cb021c1b28525832a37f21b2c17b23ba352a074c053008e22946924087910a0a1414b81d1010e1c340748481008e124c1ca8aab008e06cc06888b7138d03a60748285052e074444280870e1a2aac0d983650a4a0ddc56e8c3700a2165c0c48c468b2f0db4240848f22ea1f2c20e45258e1a021c4428285052e074455580e906ca3f1c61d8c43036600b42928add186e014460f87330e6a1c2c959857d810a0262292c49309020c0c19e839515910d9662181b3050a0a5c0e88493091212041c98c3f06ea13a426d8ad881d30a1414b81d1110a021c3868aab036600b42498481155203a41c98c3f0c220dd4069836515ba30dc2928051183e2b24295873318761cd41a287eb188e165c8ba840f0d5a314a1b2c1b306ea2b24295833b187503a63868285052e074444280871552304c22c8aab036600b4249848102320ebc074830305e6148c1bb83951162297427380c915b2306c260849d09ba02143e780990e0e1c2c7e3878118760c5464686e107be1da42be83a106c903a6142829703a22214043870d15522aac0d9802d15ba30dc0a5813f00a2307c3998fc718760bd464680c9183602140744c8d80c64aca63fc185031230cc3468c468e6714940d98153030a06241178c33188e1a2462940e9983e0a1414987330dc203ac07489cb1382103c1254aa99556124c2408047072a31fc56e80d1008e010c66381b3116e06245548da898ff12042498047072a06cc62fc377138d2aa6023804500861a1c14284810526123c1258421155203b456a4aab8926120460b8047008a010c1ca92a518c606246408aab191a22dc3438c5f18e612042478c7f08360fec56a4c8d98be31cc240848f0c3e45a463b868718fe106c307833d07f62ee2555cc5f18c631cc14284810526123c646824b08422aaa386c70d010e0654640855702f645c46334c0f823a046405e81f30fdb05ec633470d810e221438687ed181e065465792b503e630560bd8d46981f065445c8da900a62be60c38d2091730d043a747ed9f8e06546e047e98fd236e41ae8dbc8fd30d1c1a58dd68f970db48ba828509120a3430f86890cf6303c17886c50c1e2be456186cf15f51c36386807f255e06cc4428285052e0744249811b0902123c08e87ff009e14cc1ca81910f964a8c210817b1a6e33046a9837707fe2b523e5c17b1a691c3638680868e9f0ddc75e470d8aae45c21fbc293091e452c9604087910a005400b8285052e07442498489051a1204149848f0f9622e40fb83f7030e06540c8874f010e34a4700870d1b2d1d3e149848f18c63204637870d8a6615748a592c2810f120424988850912123c3e58297051a22e40fb83f7030e06540c892bd072a17e40fd802d002a005c14281d103661fa4962808706ee3bbc6cd40878aba021c8e28d9a810f06cc08c8a5d0bf2148c3e487ed0fde1c34894874f062a021c8ae8c14a58b36a41bb8adb0192189a3f4c7e91b52148c3e4837706822b5e3f6912906211fa62a782f5036615ec2ae8ad71a2a360c29985230f920ddc28b87e9116218bc3714ad78aba0a4c247912b22962b5c29992c38a2e4b06951863c95af1224192848f08ae345c6718d2d06ee10e456b52bd802a005c149848f00a6348495e8d1487ef0a5c14688b903ee12042448493091e1f2c4428015002e0a4c96083f706062b740c48185188e30cc95ec55d0a62452c28b86890c790fde9608c170366304c142829703a2221414688b903f64af42fc802d0926120408c8395186e148c3e483770fda1fbc52e870d22521d3c18a80878946029c0eb809904262b4c04382c9054a) (ReplayFast.packedGroup 6 0x18141e3839b1b0e366c66492a300c2373a075cdb101d6365c03092a31c252c8e24984890902123c68c805d255e44ac8a58ce30f8a34b202dc1910059016601683f708aa1c34048830f00ba016c02c8d3b225633da48fc1911b0d0c3e017808081d734a46cb90fd19bd0246249811b090204746408c471bb63704017834705ea01745918b41035e34840a187ff071e36a448f8921012200ac0278cd5237e44cc37380eb061d2d066408c471bb63704591805d068e00bc249811b090204740c38d2102861ffc1c78da915922484015804f02aa33545a080ed010246541874b23823604741b98b231b511c368e2870c9e67192c31e4c158a5a0a4c247857f0a2e1a24341863c96bb192c35a4b07835e2b22386d16908aa2c1a1fbcb5d08aa1c34623802d07ee0a5c146912903f605ec89c8d4696bb11543868b5d1b812ed60c88d9096bb11543868c4707ee3804640802d16ba36a41a08f01019232ba5aec02d02360474591c7ff15f12c1e6238c1500591c361fb802d010e0a5c142852d0c421c340e58b5d0aee313c08e811b0ffe0a5c146855d0ab615641b28c2b03ee013c0ee8b230d1a2c1a591cc1f18ae30ec61b84890902123c621844d08360fec2168b2296bb2ed401680c907ee2d742ae855b02f636f66338d4f1a763c0464c4bb5823a046c14282970e1a072c3ff80870c4214b45da90f51b492ed60168285052e1c340e580870c42047408d87ff0a5a1a342bb855b0322361c1a08d82954314b414284810aee14145da4889805e00d4639470d87ee0a5c14688891b7a021c3868aa1005a4ac40bd8191255e46041378d349b7b36f408c83d10279375e0c381911a2936f604386210a5a36f42de47338c062c4a386c6210a5a1204247838523820c6c2df87330e192a8601683f7010e14b43108aa10b7636f62828576954330dc62786210a5a0a5c1468481091e36f48ee8c2b03ee07746eb92a321fa314c60f842107fe2a841068b269baf18848ee8c2b03ba2c1e6198285051a0bc430182e9160d36f61428481184e061461986890d690fde043857f0c3a375c79983f69b4b36f41a583411b4936f66cd83571b794816019802f18c53cce29685bb0aae0a14244828d0902179435a867b0d890fde0438dd708aa00b41fb8c4684eb09d435a43f78afe05ec0c381911a8e34846c881450ac614e494d83f7002e145a6ebc455005a375c79992050ac6305290cd189084a1602902c17b22e2351a8f9c61d23d947962ab85e49e67155c043861d050a0a5c0e585390aed375e22a80870c3a0a1414b81cb0a72486462345478a8e0d0490c8dc08a8f48646d44455810e0a5c08d8285023a11546eb85471e661ffc0e5877a9e673f1c8ad8359069a3cca8adcc3b067e30da2a3cdd708aa456c61f83450a8e30ea8adc4551bae0d7c1a685471b71375e01681951bae3bbc0164dd788aa00b414b811b051a04743ff8dd7186e0cfc61d912903f605f489c8c2aa2530a5c146811d023202f48ad824c88ab00b40ca84549e673f1c6cd477b8a6e1dea2a3c52b01a5115622a802d052e12241468c432252313c8f282fd0a8e032460d81fb22aa077c58b86bd1002315a2a3c547225215b43154547a252313c01685ff1e6630dc22a8c43182e47cc2a38c3ea3e703246278297051a306c0fd81df162547960169129189e3ccc60b8c3b1e02306c0648c3b189e30dc60b8493090230fc1c7837307362e9a780c085074a3c028c3c063242144a6043857f182e3ccc61b8455188600b42a38c3f0c3a1224146817d1856158c8a586c50bc9151e30a851f101e44cc3f185710a86151c2a48c571876110c89e4f33805a046c08e8f3288ab00b408d811d08aa375c61b8f338ffe3bbe0c48c269baf0654016477b870a47ca22ac4550059160602e832c88ab065428f8c17007606240be8c27185616043bd8455183e09046294581a296315c2a384590912123c3be913323121f8c2b885ff189e158c8628c2308a2160489e8c3a866f15fc8cb4039831e3442016c0391ade31ac08c83371bae358c2a4802d185e011c0228d5f1a220cfc0bb80d11a62359c402880f236235fc3be8ce92312019421c832c805b0d340c18d31229635fc02e802d023246c46748ebd8f121f126ebc0391ade375c75e8c2e9baf0cdc01c8d6f008a34440bb8dd69d7b060c6ebd14d1a61354e0aa81ca998f017402d8d63238a34c219bc337007235bc0688c2f06ca060c8b88d30991b046c07b4c5f8a6e0e1418f4337807235bc08d811d066e00ac0a18145175334440bb8d30866f359c01c8d6f18d6124c24082fb1abe0e3c1a88373124100e663584930236120408e8337007200ac17d82fd1abe358c5d48d67071e0dcc9534bb58e6a16e25d4c33706ca2d7656e8086955318842bb48a59ad60bf46b182fb1abe1224240848f0d121a0c6bd84191afe11341fc842d12c91cd634386b4807300e46b581431a220514698868d114903a632a86b4807303a419b8365010e14b401c83430aee18846b3403988b21cd46178c6b0286344401c81451a620cdc043852d15521df40b98d5b16ba357c22a86891af52d76240848f0d12484c8da841c9553051469880670aaa046c08c91890b020cb46748425022d22960b98d5a8e6b050c688814502ea34c21b2c11b023a481219bc08718d60d946af8337185e1cd46b583571552)) (q (ReplayFast.packedGroup 6 0x9d42dc47a986da0e1461b803b067a15f4383870b23121e047da832c8e1b016403b8c23085e1164244848f064a113c3868c4f074a2c72386c4590912123c192805900ee113c611842f163a308c21784590912123c192844f0e1a2c423c4c459014e30bc02c800f052e0a141468481091e058c0ed81f5255e05f40bc8c4718663eac29990fd03a2057c60f823f18a610741fe80d30c422c9c108826f16011c3622c8325182e30bc14b82850912123c1a48327188e187c2ab85eb23da074462581b315461c0e338844c89d717fc498445585d223ea02cc02d01a20162016c05b005a0d962b1917083ab0e74493402d8faa016402d8145005a046c08e83651bb6075417e802b008a06240b641d58faa0d946ed8de300b2016c0a284551b4231ec0168db9067e3c040ea436580b2016c14b828d09d601141b287a889d700b402c805b0faa1c0c0a28455052e0a140e5914d092612041c784eb15a61c341b988028e1b36a40c48d1689d713ac386837315920cec1a88dc08e1b366c1cd8db08e07069c38687030f111c36022929a8e07051422a870d0e060d4464081af1a411c0e0a287f5229a1c0a3fac4550e1a1fd4401d2ad18c51fd60d783731a4234a475f80ea8fab016402d8297051a15743d4d2bf22911e2663d81af02d91c363868c72800f0dcc003470389261224240848f18ee06bc68c43f7995e076c6a343878afe47aa02dc02d00b60fdc9558493091212042479169070d115608d811d05f6011c01543879a7605c468c405b87ee00b402d8c6702e2318a02dc28d052e11540fa84930e060a141fb81cb00b60164016808709021e243ea838f0f520dcc5838d0d070e325c2aa839d010a076c90847d5851a0a5c0fa878902360474023802b115a248c0d7839d192d1e2608d811d06761ea40238365005614443c491e7256e228c46c81af10051ea668b8ca31a6e06bc1ce81db153d1e261428293068a0d0c92e8d211bde103c20881af1c0a3354125822f114d1c0e22a87028e1b06bc68b4703850a0a5c1fb81cb010e124c24082fb071e016c016828d03ea1c0c38692b70fea4aaa1fbc05b00b200b40438493052e046c1468481023a050c3ff8045071e0d9401583f708aa07d4381870d256e47b42f8861b0f12351c64c8d37068a0e740318f048f13076c0be8cae8e1b235c46d8373073a328a381cc6718b61bfe1ce81db11b51156062805887ef0bf402c802d18ee366c1b980c505fa34ec14b828d03ea329c0ed88d6878f050c022802a80b7350402c802d02361204247811d00b605f40b881791bb605b46c581430ffe011487e9179005636846678de708420ffc46f81db03ab0314655405b852e0a3406281f480b30a5c146811d02320fdc02d80590f11024605e80d280b30fdc02c8c3f0e1a36e437f802d08aa024402e811b023a061c0b687ff2256452c6d08cfb1bd60d0475e405b87ee016461f8087005a115438680910c3605ec0c38d4122e605b202cc1d50dfe0164016845507ee1c340488087078e1c0c3d4837318ee016c27547a99b360e6c1ce8db1194615fc30d85570bd207cc0bd8d368e0701640ea86ff078e00b41fb836d08aa1c34048808709260a5c08d828509121204247811d0ffe072c3fa87030736061c69444eb89d631da37fc11b023a48143ff8888878f075438683c718ee0d1c01683f70dfe153c6448c0f01a51bfe02e8f30878f00b422a83f70e1a024402c8373078e1ea40ea8d9b068e021c5d8861b0dfd1ea630c802c878f075401680590e1a0a5c08d8285023a1ffc0e5811d02361ffc24984890902123c3818347012e2b2a0eac05906da00b422a83f70e1a0244043829702360a14244828d023a046460b8c3b06e630dc3ff81cb184e1fd40d78c4f0736034c8aa80bd15ca07dc35e914b18ad0166043802d08aa0fdc38680910926046c240811d00b2305c3ea8c270ffe0e3c61b88bf03a9001e19d803b078e3c143d480070e12026245fc5570c3615fc0a18c3b0bd222fc1ce8c1b03e630ac30c8947182a2c8e0bc8c32917f186c30c8bd083ab30ec19d803b023a046462786050736153c78080eb18361ea43d380bd22661fc40eb81d506211f560168059182e1c3461d845507ee02440438297050a1224247814b035e072c0c292af186605142ae912b2296308c22b8c57087222fc60a8adf0736313a3c4c7d501a50166016870d0926046c2448481091e047402c834706a6366c3ff8703830e346202cc02d07ee021c22a870d0122046c08e805918ee01740bd818718ce318c3ff9173111231cc2f8861b1e0613ae1cd8c8880b70e746078c5a80b300b40c3802f005a0fdc22a870d0122124c2448481091e016468c805d0f122c8a02cc02d07ee1154386809100b205ec8ee8d3a80b300bc02e878907ee016401684550e1a0244043819100ba047408d87ff005e016c27591dd0e0645fc1958fb51a6d1c0e244828d07360e74381857f0aae1a0c362861b0bc91c0e249829709120a34240848f023a04640fb92ba8dff3f9c6d844eb80ba47e202dc05d023a046c3ff802f1b0605ec69a805b237d03ae302839b078d016e8998709062215f42758ca1065618d41cd8d9680b300bc01683f7010e115438680910a5a124c08d8481023a069c0d780590e021bfc381913323121eac02d8b230ffe0e3c3fa811d02361ffc94d804f01d6) (ReplayFast.packedGroup 6 0xff4625835f06a60d746fe8dad1be61f048ea8533050a0a4c346824702bd0ff61d1807d190a012c0378dc7068a0cec6fe8dad1f56028c3ef43a380fa32140258143023604743ff85250055040e08d811d07460ff4625806d02061ffc292c2fd1b5a0cec6e343fd8746046c08e834706a6371c6d6807b0ffd0e8e03e8c8500960e8c039806d00f601dc6598c4b1b8e0e746b985250a66057c3f68d051b8e1224240848f21fa08fc3468cdb1c2210746f9844f085e0ff45f447ed8322365238ac03521fa08fc66d8e1123f20182292c52518950e8e03e8c850096050c08d811d00560bf46e3808703aa32ca043c07d0182321203ec08f010e32cc1d1807d18960f1e0bd8d728747352c039805880fb021c659808f00f9040e08d811d078d021e047810318960e8c1ce8dc700de021a1d1c3a31a96029c1d784930902023c1c98297050a0a340e88d7303ea076c3f68b1889e30dcc19d8ba68747040c625808f00da021a081c0a7075e023c03f80d280b7016c249848107460e4c2f88297050a0a3402c81d1001e0154069841300da01bc26b81f5020631ac64e8d671ae6358c2788375073a1f7c5d3833b1abd040e24984810726040c6ef8c7b195635040d981db153a05c445b878f02d9040e95481031966352c6e3808503b60e7438a87ed812e2a7a081c37503662ae41028a9c80b7016c05c8058815b132c097405b87460a5c142807d03a2016a03ec069010d016e02d863507460164001800f015a31ac03e92a51f563832056c00300b2003c3f680ad25723eac08140ad9ae606d405647ed80060164007807d1a6205d4056cd111f5609d203ec003015a040a02dc3a3052e0a14451805b03a2189c007806900ea3eac00188a70fda1fd403e8d728fdb1fb463547f586ea1fd495281b51a211fd62498627050a0a5c0e88481072602b456987f51aed229e142829703a2016c007807d1acd228e08e8119114301cc05e48898ae244944074803851a45523facd670736358a3eacd7702f6353a3d4cd6f069a358a1d1c3a302320f5409e474d8e1a1d2e1cf839d1b951c3e3b882ea8e1b124c2448481091e32ac65b839b194d0e8e2448481088e0e8c346862a874717c414b828d0c3a186c02c80550746034c209806d00de135c0fa84f10e0e0fde1fb8d3b02fa3702383ccaf02fa32621fbc7071bb60e741fb470782fa15546a043f787ee277a2aac3451d6d13c66b78c9d1ace34c46b1839d068a3fa2223c4e90827046409e43a380b2186c034807304ea000a1d0c11b23a109d613a8d31032a351a13ac17b030635ba0b3cb1716f208140b28d30823f1a2c35a410380b2003c0bd8187032a34846a38c811bfa1e3c039807b116632bc45c8dc0815b000c02c800f09260a5c244828d0902123c0c3807d1f5601cc03d80d3192e346430f8d2903f6077c1d28a9e801b064469a4003815a01640018c1b00e601c46158c2f02f230cc341800c81df007400f85571829035e2968557244502b602c8003183601cc6158555185d00366118c2b04b6315a001cc2f00b2000c61d807b185615546178059000630ec03d8079051a029c14b81f51856076c06b81411846305c0428055001e0a14056852d00fa072c006815e81af2c8c615400d84421204247868d21fa08fc6218c1f083a314c1fe80d5006e237400680ee815b30bc02c8003187601ec14b800f050a074403ecfab255d000e03e8c2f0006077c62781d724a1000e13a81671886305c0568c370076000a056cc2f00b2003c14b828518be07443c78c7f184d000e6178c1702ce310c06b8297014e0a340fd827500060c9405684e707ad02b661b861d0c3e312c623915b0e9d000e61b8059185e305c1928167188601f403b8c2301ae0a5c053828d03f609d402a800305ea0214007849309020db41e98395015a040c2be87070dc213c409f83110742309a081c1a70f5102b63be87810dc21c2c09f8099184e069c8e5400389ce021402a800f0006035460f8c8d23a6104c1f88c3718a6149c08f877d0e1e040c05643a1a2e6456c6234275814e034a06bc0a701a6277c0b38c4309ce046409e82e700b201f419282f5182e02146178055052e0a141d183a1074a313c2b18447183e1c3430e827503a2312c3a581b31142035a386cc17185e0a5c14291ed03a2312c0d989be888f139c0078c8d23a6104c1f88c3718a600ec293811f0f021c2c3a6827523da312c0d983770af909d62f8861d042606cc625411f986e0c4c18a915b06da311c30f83d680fb059c6218325182e02140538c2f00b2015414b828d023230ac0fa807d01a609d41d28c4f0e1a17ac223811081af0ebc60980370dce035c08f876913ca1e263e784dc888f122414684470d891c3630f855582fa311a13ac1db0aaa02c438981110f1a3fe20b3c0a701a601643c48c2b00ee308c21784590912123c192844f182e30bc14b82850232059c0eb81df189e09d40e88c4b0366297c0558ade84eb158c8f9416780b21e24615807718461164244848f064a113c3868167085e305c6178297050a074462581b31399059e14b80a7051a07ec02c8077182e30bc007816704ea1ea60d791cb184d09d63bd8c37067a308c21784590912123c192844f1599059e14b80a7051a07ec30e857f00b2059c03b8c23085e305c02a801d001e007c1428481034e072c29c815f0f52)))) (q (q (q (ReplayFast.packedGroup 6 0x9d4016805b00b201cc29c800f02ba069c077815f047e08f402a828509021ea46b18c9d027e330c6358085074a0e740188d771ace02042bf861d0e021c2435a8f07013100b601680391add00b60ca8af8800700340168003185e311c02d8eee805f15fc0068293091e09d42b180ef218a04fc0ca81871b8232bc6808d2105ea017429c805b00b2320400f800f005e02148cb815f02ba08f411f81a719aa18f406a916503ae02c438887130e121b9c3c6857d09ea0ff41b684ed1b5104fe00687a91ac635bc663818f0a923444195805b0f2631ac382830e81df03bc0cb81951ab503be5da8d6e801b14b409f814300b6016400f80ef0ab200342bf861b2401003609f805b005a000c0b3800d1aee06446cb400d805a04fc02d800302ce0164006807b0a5203bc292807309260e941d04529923e358a292d1730c421a043f444939942064464e43a18a9e00b409f805b0006059c1d0802f00b2015479843a198d6064463741678d0603be09f805b00b200b400181671afe06440bd8d991aae03bc2ae852482cf122414683a10aae1b2409f852d00b60164007815f005a000c2ae800d047e43f42ab87d5052e0a340fb855b0902123c346826f083a49746d286bd02cd0e8609f805b00b2003c7d5852d02be007c0a18293091e124c11f83a08a4b0a5c146807303f605aa249c52d027e016c02c800f02be007c016800302860a5c1468293091e0034039816b03f615fc28b864f0c790036249800d1a61124e0bd817f1ab50e8631e85170b3a2aaa02dc04b00b504fe01681c90aba04fc6178c27225600b40c28c33184612241468481091e1a3434184511886315c36284311556188430d8c3f09d2313c26d86bd180504fe01681c90aba1224247813f1a22375c8958ce30d1a1a0c2288d1f1a5a10c45558d1f09121204310816d09d20d7426d8bbe827f062c0c38d5b074204fc109c297051a4594927914a827f0a3424483a122aa35dc8958ce9027e15740a2852d0526123c6bf877f0d12153435e8d6308ae35ec31e82f5087218c42948212874315740a28c150d1a2292109c115130215e428b41c9a55e34c46888175185d035e378918a80b714e40e4815c805b016c035802c80b71c5424987070086016c37280d1074246d4034806f01ae032c10987ed1b16328469a8d871b060cec29246e58086016c041806900de03443a58d8f1b16356c6508d351b0e0d0c29244938e2a14b402d84930e920344041806900da01bc06b80cb0dca4634142828d02320bc4236813c8dcb084c3f68cc51b16328469a8d8718de360c19d86e519dd1fb63f681791a8234dc19d8dbc8e93016c3a4874b8912123c06880cb00b201b4037844f0fda1fd43a58ce502f233a23facd6b02f235123f6cd3b02f2358a3a5c42f1432094c1a18d408e931c1c6778d8f052e1224146848f1a6a032c0628d5b03ea016465081db00de113c6c3842f13c51c5638a805b1b221c1c6b781791a8d1c5602d87070e2a34c40c08d5a8e2b064c0be8d348e0f01b401646ff83ce0e9408ed23b14c9016e14b828d0902123c02d802d001e01a4036806f00d607d46728ce9192633dc0be817103b6340467180ef21fa45e4683811d197a342c21083a519e6165e1ff8b1a89e30e948c3405b80b6124e007804100b1104e07b824a805b0344065802c80b7016c068808302020a5c244828d091e01a4036806f03ea104c077868308ae02bc2498171256e350464c8d3b1aae1d2c2234493891204042478457051a0a5c0fa8d67193a358c6988d771afe1d2c0f3844788722c72209d2ab175235ba02dc0d1052e1224146853922f2057c0ae823d03920164034806d03ea016c08e84130afe13b42d785eb07461b12209c05900d201b420983f700de0a3414b81f50e96111c95b89de888f016402a8c6b1ade358c6988d77010a0d1452e44138e0e32721fbcd671a8205f46ed43a38abe17a208ec481091e4974346841c80b7072411e91790a72050c02d821300b201bc03680690239084e2498481071e0164034806f1ace32746358d5f1ac60e74278411d851a0a5c0fa805900aa1c1c08e84d707ed0476137841280b7124c240838f091e108402c806f00da01a402a801f034e0404244829301de1a0c22b863d074617c402d859d05ce04ec28b846f0a86047422392b704261d248c4825b1bd6374c7878df8888f124c240838f00b201a40378d67193a31ac6af8d630e9613c21d1c48909022a841378446823b123c240841b091204042278d451a7634dc660842f07f628f2081c3d30aed01f603e8ddf0dfe04740818dfc823b06546b94103820636b408e800f00fa377c8c28297050a35cc0e881871f563492081c11d00aa003c0818d73074601b46258195030e06446fe8d251b2a14cc38a815e878f033c1ca43a39ae6352c2cb83a28207165c62583411b8e047400f800f02060f1a2cbc07d0b2d1bfe0688c4a87fb0d04195411d80fa377c043c0cf00b101f6043807d01963212043cc4b010e34940c38d728207046c08e814500f600aa043c07d190a040c6a58d73010e02fc1d1c17b1895021e03e8c85023a012c08d80871ae6050c01582fd1b8e040c6a58297051a32cc0fa86fe810f0ff46e383a30206352c0438cb31ae6149614b828d014e0e740ed81f516190ff60378c4b02060f1e1e38d4a874701f4642804b0746) (ReplayFast.packedGroup 6 0x302e15686ae8a0f141c8e4473b8e761bac11381b897c7297c5f28af50b1e302a52fcbe30b16297a5f1cbe315e52d7615f8b5c9adf099c459477384ce1dca6b5c1cb0afe359e29c85b89a0b0aac6828d1695570b8c352811922322aac89a4d478ce2351a6b1c26705d52aae2d08aaa870712c424a83830841346604781ca8c770aac68b91271a310fae31d83eb043d357e2d68d010d650fb61f6863c90370b4440d8262998f13146634d5d8b0e18fc3574409860a10226abc71d1a2d0a4e15f82929a9f445468b40e9896603a26a5c63f0d6534160768d049a8f11a48e14d458b561ac23b2c763049d08ce11987648ec712d43b14d418b0e49ea69dc19902c607d23b1c5b10eab194c35841c5896a1adc35a859f0b6207122bcc55b0a2d089632a86b0836f08a41128763036d088e154822284f749ac569857883531c6c38f87610eaa06a2111c71b0e421d8439e827b044606da69bc63f0d2134c60ce91171a5b0734694c04b0e213496326919a9a4301140af4d1f83163c223b9c7730ef13466076927c91af157446b47738ee60baa68bc2ab094603b40914d11808603d2400c2cf100134360298f0c9a171c7c3aa82309a0f041c263826124aa04b2682d1270469196632c8516986712a41598c3307f934060e881cd19f7012c7f2464986020bec20c4645a3c61dfa277c64909de1912451c5e1114533de2b185e499e7003c07b4cef993a1aca674c4cb05ae04b2056c2d7015926164c789850b8e2562672c0470721338e65180450485337e1358a0a99b731543568c4c97c716445f14cd5a4aa0972651c24319460572667d11d02b9332629c85ba998f199c35f4cc58d524782661c5050b753306659807703e932f62588c92917f1a9c45f4cb383f60d940fa4caf857a4992222c4b1088932ae25a86b70b3e2aaa653c6cf14a5328e121853d048d2bde57a86cf15ed32160cd8c84994312942c586ae84fb1cbc13e4c9d848a14e45324c99903a1afa64bc04301ed06f656981bc992711a48854c8d89a604d2644c4b1071932162e581ec99032b4c0db4c7f831a402a619c725186531ee16e82f098ef393c71c818d1cb131ce2ed86c2976b175c5da4c6f891a11fc20d4c6b8e421cf40dd4c6787b610fe263843e98c7318c7dc924d1ccd318e6318183031e3e6a3f2c7eb0fc92aae3518f2b1fe213542af8aaa914b48ac17846b98d460aec45281cd090208fc35c4c639c7605dc726432386463c9c02681ca98b7142428785e498af005c01480f698a70aec32f85b30d65313e2d68624989706440ca817b20251f6e15987da988f0fa4336864f153930fe19f8e8a986720543574c2f9cd61ab47344c2b984e30d40c98c48984f30c46ae81971ae1308e7108e25031a389a60fc6ad1cf1306e3ac871a982f49448b286c2982b07ec0fa85632471247e170891e8fdb16a43f64c13a2ca3f740b4807708a51b2626a82e30d91303e15e8b2297d316b42494bb58b3643fa48fc5e30bc2247a5d4c5af039d084e7f885d704252aae88980fe8f9b023c09246c98f9a2aac3644b41a00243ec81f4b238b561ada58dc19d05c2177c13a88df0ace448258cc47924c12c4615d81570cb60912583d1090259078e13d81e304bd2be608d8219221d2b7e9438ad38e7a1c82566c63101ad2b2e898859495930f6c27a47cd82de1f34039816689fb13ec27e4aab8c6a1f3403b813495470a44141829711b52a865238107136d2a7e148828304892a7610d863c81af035c0304a65848a091c027815c9307260c4c2851694bf163456c4a5d8436193c22549818ce245da491c65b0d21247e15d910f2232086c28b41eda2fa0b4c0f649138bbe18aa46fc1f711ae07ea46dd1191dfa0a7246cc04b1f55235e0399170917f086c14e48b9820e04aa0e9c1d30495229615d88a4916f055c0e748b3a2120baa456c04d0645229e010811287473cac1d18ff0914b073411bc23705391b2626a82e30d91228e2f185169003041c263812c8fff122c1c641d38522074a3fac7410edd1fb615d8157033a07323f4c5d90bba145a3eac2cf24791f1619d8f0482070d8408147a986ae458a3c9c2af253903be2a280ee8e9b0ebc3a6478f87664a521f0c2f907c11dfe157857889270af424943fd85660ff23a5c55b21dd1d261ab91de80c300f40304715856249a2388c53302bd1c2617e88008e0f01943e24705874a17e42a781df0af61752380c0530f1d1b9602991a08b6f0b74606921f0d8915e625392a08a8f129c7e992a08a5312b41e784e88a4b177c7f8443f887e04b227ac363093e11da249c6570d65111e15d923304890ff6254812487430a2c13f830f8b5e0742149c5b70d6d09d617085df0d85093e33791fe84270b8c26a8ff10d8a176c8ff416785c648c209fc2c50402066c175827d049e07a2024c04923ea4372081c51f1de2477a077c51b1fd902662ae81028103003c8ae4055870a16e201cc2e9122500c61d28db8805f030402c402d8a3e0c42006c07d000700340018275005a016c02c807b001a000c016853900b60164007815d034e03bc0af823f047a09d4039807700aa0a5c244828d091e00e40ca8dc119aa32046808caf00620204017821303f6380422b8e0903be111a040c0851b8214e41428481074a0e747008ddb0afe187435a85b906da0e1404c85470e1246fa01cc00d0006)) (q (ReplayFast.packedGroup 6 0x106257ace6d067a39ba452ce53067a39421e3cff9143e22947fc8afb078e2bd475b820d13a52d8e0b68e990316423257ac0d1027622947fc9033205a2bd41e1905f0c1e438257acaf516c62f940a683bf02d90f1e4528ff913a638fc1068ff9027629442308c6b14860f1c5164e3f9ff2053481689fc985f38fc19e8e4095f73fe452a40338aea14cc341867b0d0200cc6178afb07e204ec87d910f1fee061487c4fdb9fee05cc8174be788b61b345e04be38d5a3a1c7ed818b21012bee61780330a6214b42ba85330d0619ec340910b148222947fc83c715f604ec5f14afb878e229488a86cd15f616445d68be708be19c45ee43c7891612c41e38c8895f72b4457d845f0ce22bb25e0cbcd0ce22f02892c357069641dc0c58fd09c971ab4725510b806614c42ba85330d0619ec3408a41083e010c041801b008640b407a448b891611f420c4c2f806614c429685750a661a0c33d8c2e98032da43208c00a01713349244ffd8956473c20c4fef9fde3ff2617d00b114a30bc09d80d1221640b44fd510b949e28ac4e88a1d029a0ef40b650fb9482293c2308a1ca01740cc617cc2f201641040c38fcca01706440c58fba985f392473b8a5f830a30ba019c5310a5a14cc341867b21f6297c80580331d6640ce06880cb072136c60768db0a017297c87d85310a5a14cc33d86810b1a43bc81289c5139e117c23089cd2016272a5d5c4b10831297e29685750a661a0c5d5813b0dae229452f4baba1f614c429685330d0619ec5d54fefa13605cc8194ed7a0fe05cc80d4bab80663acc068813b01961b5c5d5861902da06148484baba0c63b5c8268373069e2eaa019c0331fb23ff436b8357006a3fba019c18b006641fc84d83570dae3fba759ceb31d06392473b86d7007e05cc72d8fef067a47147484fef87f23fba87dc67b0d0243ec8855115a21e3fdc0c590dc9fef1ab47fb510f8d5a4262817c6ad205d442e29685330d061a047fa9097030a41aa87dc60f21f31ab483750f59fea062c84b4cf3803633ca452c2b7114943be05181cea1bb3a9c3568eaa8f4b1e9426e502d856a3c14178502587a212b48e684e8a01712c49164ff985721aca20ac54d08293fb6255846722153fa63ed91e302593f9e2d582248ecb0894795859f0ec93f9615c8b229fa70b843614fcb829a05b27dac55b06613eb62cf90fe9f4f02ac4084da18556048a039c0732561308e6118da09e133c241ac834d2089366e0ac815b001e13ec8b8455580c6155245cc2bf1b350fb616788b8843b08741f64297852e00342c3828503a104fe3a3813e8df7128437d476b85a21daa05ac0710169151e15785469e8328042308a069e6306240b890249e4b37e46fe4f199d7a375c78ace7f06a23a926e7c245082e090a6e5cdcb1e2a3c940ee8f189b97373c6e590089e4f2594497845b1255259622f846112c93c767318175200d2a5625f84c109762a52787c40f048d22b62b4851687170e2c4564f0da2d61132784d04b0682415a2a0c65b0a810146028831c8a83055c2a04f079d7a3afe73f8ebf1d4938267048ea502fa395a733ce671cbe0cfc7304f05851209fc12240df81be03da781c171030e3952777c1431ddd08de63182371ae230c4615c1831a65309e6158c2684330f9c10c4eff87ce045a77ec21b1f59374e1ac90aa985730ac0c881951b25312e6258dd29d7b3af485b834121a53bbe0a381cc9dcf3af473f8ebf867e3a3275ec34d06b2428275bd03d1cca062c7db4e758a721702713cffb0721388602683929c2706c40d78ee69c23398c0bf90069c1b14bc29982449c1305ec0ca90289c0b281c22d8a0880a3014c0284e01855e082c2a34dfd9f6e40240ba8e649897312c6fe817d0326393a6fecc4b1cb205e473a4df99bf2395c0b88e449bf3061c0bd8fa49be70abc15989d29bdf0c7c00a8516906f02840154219843220da6f5c5030a2217026f3c53921f1221627d88849bbf1ecc2004ddb8e3a1dfa6ebd0c721be0d3474c4c778a6e0c6a456c537115908e6393812c846f08e411b41979bae065c6ed8177031e31da0cbcdd7032e060463b4ddb9c7a060c7ce4dd79bae376c0b9818b18ed376e80981751ce9375e7e58fa702fe391a0e9c1d31bae05dc0c78e569baf39140c18fa483a73fcc75281752051014615d804d00a2074a6e9cdd32002402c0cb8e4c9ba7374c73381811cb9374e0c1817f207d373e0ef81db2059372e0f3906c9b8f3b540da8fb6914f0b1412f443b897610ea00cc019114d370668b91e3100104ae169812a8cb3193432c4cab85c632aa112c4b3044931ae04b858f18d61dfa13dc0970b1e09ea0d4c0ed0352345a6dec1651eed36e60ff8db88c73046431c81349b73066c0f54db1829a08347964d418e0249c42e1839083c312046a0800c8257441c3ac87610256078412e4b39829a2ce26d6c14d1ed136a67c392711ed1347e29c81608c7318e414e4773858a1dca611cc23032e347a6d0ceff1e3a063c6114d9b8b66366632986b29b2f08ac1148f40995704643529119195518e60708639043d365610b8d07859e341a111c4b3083106de11181b7024d36462e28cc785a2331a6c7c63f1a092bce0a68af29b17480c93886b29b0f006c07d4d83842e34126bfc2b901d135de3368d769af719b41f4844c9aef19cc94f4d7383b2097231bc5650c6d) (ReplayFast.packedGroup 6 0x10bc231404386ee00ec56b87c88067012407985310a5a14cc341867b0d02010c0618033024e053c1ab8eb314be392a0a7d11521ea4372019c0c3008614b4299867b0ab21a0401992391fb63fd40b9902a8067010c07985310a5a14cc341867b0ab200cc0a78fd924723b5a0a7c6ad0c1e4142019c04301e6012433d833d00661ab4307905d0ab23faa019c049067a14b429986830cf600cc86d91c51fdd00ce024833d008603cc36c86cb0dae030c0a8852d0a660fe40198fe3030a4162019c0330a6215d433d8681246a19c42248b9d15f62e4a061c67b0d0614cc296853101e6010c3408b6100922f5c1ab80c3067a15640a78feb2111053e35683972115030e60f8eb2808711940a8804901e600cc298852d0a661a0c33d8681008610ac1068207158a2c2422381cf033a34c4051827f170a0efc06180cd0c1e4242061c36f02a6030c8e281f4808711940a880f3006614b429986830cf6010c106814e808711940a880330a5a14cc341867b0086053e562844704c1010e299853100921a0433d86830a5a00cc079815108ca08ac378814f008609861348b3c829f14c4299867b1c7609840a746f183160d5c7d840438d0619ec2998f05153e09242328151009200cc2988043010601a4037806d03ea2c240b29005067a400a115cfb71d6e41ac837860d0456417c59e8447019a2b140da8ed488cb012407985310d061a04108826b08574a3c81b903d067a0e5c81c436f96c641e41ab8e7082a7054c1b7907b068239ca1b7d12515e9054e842907706ae39ba01fc03f02a5053e02480f30a6214b428c86830cf61a040a7906b209a410419e817320b24714806414f829e05342c781b508ca0dbc30690670856411a232d28f0316397c735842b862a1bc4277436f86de0334767436f862a1e0c3fe84ef019a3b62130ce5f07f239aa0a8c04901e600cc298852d0aea14cc341867b0d02124c11288b90ec61ac4257815104220dbc21586dd08ca09b4130446596960c142c7904c885710ac36e8b58885709b40a68fcd0b1e1b745ea436f86de1b74573436f86de1b7456c436f86de09b436e8aae86df0c141df83d720f105460a88aa7157a2b0455c8461060a42ec83d822b1fa905461068151166a2df40a68c6a82a305442c78b31170205341e183d702d905460a8830516622e040a684611fe9054685c8fd908c22ce2024c0f3006614b4299815106de2ddc249822511721d8c5978b6f156e2db4076814d012e163c79a80491d950dbe340867b0d0614cc296853101e605441b786dd04da287c11288b90d6212bc5db8acf04c30534130436f8dba0dbc5a387fb16850dbe2498a1e84c33f3c7e183f91f91089e5e784931691054607980330a661a0c33d81510db22cbc33286d70d962dcc5bc867116e209a410b81391a0e29da0a8c24901ce1b643658b790ce22dc40a886d702722dca0a8ca77059e041c2638fe8824f2f8c7ec818b1d0503ce2ba803301e609ac50640f3844e19ec341852d0a621a04299857500662b6c6a78bd716c205443328b7501e62ee45f386cf178e2f045b082c507b61284153824901ce0fe484d8127204a2eb2093c69b0b220dbc1bb8ad1024e2c4438d82150eb21da42158260844f19ec34185311c7e2e42079c6810a620544079867b0d0614cc12483f10a5a15d40198adb1a9e2d8407382210a32089c8408fcf08ca0cf41ab908b247e39e2232c03f054e0c4c3c387db0dea1c740a982c50ee2082c17542278aea38fc50e41518aea00cc0a88b3b04d6089c2ba81511c7e2d12113c57502a230045a241518d0219ec34185330aea14b4298803315b6353c28c8665055a2b0c5ba826d16c205445dc864121023f3c1fd86cf179a2f0433882c5042e08d43a887590ef2097c2178175211648d45f2415184da2d841f8822721023f3c0a886db08ca0c4a113c6ad04da19947e686db0d9e089c5e38bc11a0e04e45434ac38d0219ec34185330aea14b4298803315b6353c5798e5116b62e6c644826916c23f341a78357029a424473b8ac3019a073a644c6830a6614b429886810cf615d40198adb0d5a353a5cdcb9b04561ab47ec4b5b84d2122c5b08b5b21022e0c1ab84b1191239e406683949ca319ec341853104da2e441368e3f8d0219ec341852d0a6615d4298803315b6353c5b085590d5a41fc19e835721123fac73b4c018a621a0c33d8b91a1021a0433d86830a5a14cc2ba853100662b6c6a78b61067a0d5c71f4af38d0219ec34185330aea14b4298803315b6353c2ac8af318022e44320826916c20cf41ab908b1fd62f92600c6810cf61a0c2ba852d0a6200cc2998adb1a9e2bcc1368b61067a0d5c71f86ad211239dc36792350ce2300271fc67b0d0615648458feb1cf12bce5798b9104da2f5e8408b9b8d5a41fa5b0d10f212d2d6e84d909921020d3c1ab8377212639e40668ede95e71904134908095b7124c11288b90ec61ac42578adb17362e0c59d8ac316ea2e44182814d08c23f5256dcadb168a2ee45688bad04da03b40a680971e5e01247614adb84d60b1456d8b611c7e2bcc2308b5a96c33f3c7e183f915d238045eb4adba0f63f245b0814d15d20c1456d4b6196b60c145a64af395e62d8271fc14d15e611845744d4f8aea29525f2ce6d07f239e21e3cd4f05d500ce298852d0aea14cc341867b0d0200cc1e34afb8956))) (q (q (ReplayFast.packedGroup 6 0x3bd2063c55300d61aa435285eb0bca158c37f87e1018e34e428f85710c2a34ca063c299051e05f40c18c31018e07d237fc06b23121c1c37f817d030630c43498cec8dff339c3498c2d032a34ca349c045236d013e027913a89e313c403586a50d7a17ec5e645f5808a486a278c07b00d61a9435e8d710c062f32248cef1062101ee064807a861f0c3c2e585d117990c3e5d985c9176101ee0678533078a0a3c14c81fb00d601ec6368c8b18ba077c1d28b0c80f714cc1e2828f053207ec03d806b0d5212443538287090e11fc246814309e207447d58017001e145c9588543061e35e465b8db30e9e383a278c533078a01ac3108aa922e6150c18784659af205ec6a8430f861e34cc64f808503ce13c2187cf0102f6326a03dc0d100f61884618853300d60a6414786a30d4a0f148b98c51185a07dc0ee8b1716261b2c58a407b844e01ec6264227a21a0a6414386fe80f730e4291807b18aa30e429986a90d4e11fc351848d0286089c62c85590d02145c20c8c4519b60fe44b7422798aa30e4299806b0c620c3c610804f0e2208843528cdb044e0f1435e8c50861f315403083ff0f061ff466d864280f730e403582410d0e3084622867b18b210b4896406b80f601ac2328533061e13b43e4868114be247c58f83c512321a4c6288b3b189a17d43438c5496771aa435186210b7117d635e85f48d2701ac18784ed123e119403d87c9163e246429983c50d02297c35486a3068236cc35e86931b6a2d142dc8daf0beb17d459d4b458be2188459d8dae8d2701ac18784ed123e01ec3e4868b0d252cee35186a50d5a15cc6084b1f963e0d1c1a08da2963f310419d8c38923301ac18784ed123e01ec3e484650a661a3434381430d4e1aa428b8287051e1a8c55482f10d2630c461a8cdb05d2246248fc06b061e13b403d84650a661f243408a5f0d521a9c35186a5028630f46cf83531b760f146e686bd123e157428b86871552268c6e886ad1b91247e035830f09da01ec61e891f02f63592349c3411ac206446c243c58aae0f12187c46500d601ec3498ffb0f921a04243848d1612139c23784570d1a2c7c8ec830e963f1194035807b0d263fec3e482870d1a1a1c14a82471a520c3a584c49108fe0e3c02d838c8d272c24232804f0a660574051806b00f61a4c584846521fa0c3e1879173123e2c7c59d8c3102f230d259dc34102f6358258fcc3d02fe3622349cb0908ca43f412086f10f821564349430f892211fc1878701071e18841ca4b0988ca01ac03d847f091a1d4468692090f911d46143847f052a123432e841d0d1a091a187c299050e0c3a232c75100d601ec2328c491b8a0d1c579c6371bb91d4603d806b23221d441a6833f15e630e23a8c07b00d6464461e8dbb06b218dc6cf46ff819a0742035d20d00f60344035806d0dfe2c243a88b1f1a7e33e46e2868104b6375258fd20d00f6034437f875100d601b4034801f0d521a9c0a18b1f0a66145c2b98b3a8dff0344906807b0e021bc4276828f053201a403681f500d60a1c35292450bd62cec6dd8ca91a7e35946e6839f0dfd2cee147829903ea1a942f58b3b023a339c6768cfd192a34241ce86ff8c0a076c590411d890e0a3c14c81f50d4a17ac09a848d023a35c464f8d331af2156422b86fe823b1a942f5811d1a86326c6a8839d0c0a077c590411d890e1a942f5828f026a04746568cb90c0a07741cd8b20823b1a942f58487091a076c5a18e031bca15641ce845702392d0e0ed83a513bd2cee1a28442963f36ac19d8ddc96132c2458f8dbf0676376258fc34f067a36ea584cd9f1b460d0c6d3407b80f62b6c584415985320a1c0ac815f0a72074203dc07b15b22c7c6d58b3995b2050c29f858915a12c7e03d819503062c7c8e28d38963f050c29f85891a6516562bd85f30b292c260a1807b187214fc57dc589185a2b645848c4895e7310431bc3210e0101ee17e86a909220a6c243847f02862bcc1ac807b0b1218dc57d807900de3094616825b18b12bee5798359028601ec2c4835115f62c466168b0982fa30c257dc14305fa162414c8491052a1234022815d236e46d4072802b0136023406384439ad205f46a1407b95e60d541ac8b1f00f201ec0378c25185a311412d844318b12bce56c8ad715cf312456dc06f24192b660a185330af12b5e8e28ad19a9205ec6b844438d4e1a942b28442915b287c50985911389162635486a705fa22b2002c589000a1e12567cffb08223c3a561c6170bfa35e255cc04f23f52ade19f806080ab1aa435185f10c2e182c620805518992abe28f835923dd0c860298299050e0c8254fc6a905320a3c35285610a5607d42f743218642317c0e8445585e211522bcc6a90d4e0bf42bc4a87962e171c589467986ee0c42221c4430cf1297e62c8dd5068236da48fcc2d1a7e0d0469c47c98f9231146df83411b4d1f263e48c390696367a3e4c33d06ae30f23c3c3f108dd1d463a8834506a2367a3a8cdbb067e368a033cd4300ce36ea378c6a90d4e050c17d853f0a2d11966e28dab06823122231c51f0a3a36d2224c1b11d8d111e29d8fec88571e7c392877e86df09bc8a2412b85920a8410b82eb02561dba130c4cb05aa45f42e8872f193108ae1e985af0c51054e0558c8482a31a9448f414f857a12bc932412785ba1b12079c23f19f5030e03591b48093) (ReplayFast.packedGroup 6 0x15cc9314375800e0ca4035852306e20dd4628805d006a47e4188437586520dc42c384f1000e0014584862700d60a64143910d174e0e741ba8cb889e3001c0028329161201ac0248e0f06e235e4243c6111759118e3048bac86eb02fc0e84007800a2c2419483750736001c03583cb009237fc2fe8bb080931aa43518d66800f0014584832906ea0e6c03586a90d4e1a8c0a185f108c614e42e08007124e498a003c3290736016c0028b090d521a8c29c85c1034e001c035848706e631b40c9819502fa31c460c8c69009e45e402285670092323c0af8c9109230884566448787360014584806b174d001e0038c8288c7001458483290c460dd61cd806b0d521a9c0a1853308c614cc1cd86a90d4615742b985b907960a6414781f706e90f2e1b885f717a10dd66a68d750c0a07745904329800a2c2403586a90d4e1a8c35281431b460ca46d5853306ea36bc2dc861b1b660e6c49385170ab2121c6db4375865236ac0028da30d521a941ba85f10bee47946d94375800a368c2a58db30736152c6d9854f000a0f2c6d18b0900d62e9c24883750fee31d43c8832b00ba13c22a5c3cb0b0e0ca46d585330d520a6435382870286155c28b801702ba074431a8d391ac205ec278c0bf187112461948dab0a6601ac0a18d610922150c2ab855d1b6634e42bd91f089231aa43538463924e145a1e5c3291b5614cc0028da300d6050c652839d08c61e341e58d6088c71aa4353917f0fba34e46d98927232d0f2e1ce86a90d4e1a8c35287ab0fe60f2c3828db30aae145c216c95f0d9a2582194c0051b4601ac2a48329194a0fec3c887e71ac201ac0c981950c2e361461c917908c615c2194c42d0a9200146d1806b1ac2064c0ca817d0c2e361461c8d3900d245e48a584631b6e15c43f0918906521c1c21287d719e9121e35e8bb2885b00146d1839b073a36cc65286351a7205f46b043fb80c60e748dc40018d4e1a8c33186870cf608846ec8ded07f60002189c0050c59040e28f85271c0d01ee01d867880930dc41b98cdd00b63182002c00508b201ec06881031b563124024824118de1ea466c404980f6040c6d580d1189200140358e0707f21d243be8783231245848d680491c16340c8b58ad0820703440818c39032a3582081c07b000a116406886a70d46309c081853d0482060611f8c6f0cc5040e03d800501a211642a48c270a3e01ac353847f091a10640c08539009e040c62a8c3118420fe40be8061125630b489983370fc63dc462841038d461a940ca8d7d07f2040c5dd86cb177906060028459091a11fc20c80d100d6060462a81951af906060c0830d989a06546ba41818d460fe43568bba800310b400086ec800b0344002807b184d031e3de84dc800b0014063868b03021a1470b4181818e00140c0807b1c1615246db868b08fe1a8c352848d09ce0c34670842107fe291452186cd147d0c360688c590d16118c035804f047a14e402b86071b6e15c43f191330a9647ba0c0c685018f001403d8df11bf61524063867f1bee369c6f8851f00d60604669806122661f8c2b886151ad906066f8806b0d46013c29c8df50c0e1ab45e540c79be213c46d3806b08fe12340229179083237dc0638cd3236a08f46c340c78be2147c18940058302031c2f8855300f601ac23f848d09221a2c0028dab1b6a118c2b886310fc61f848ce91890e0e33d43498c390b020c341f884210c86013c29c86ad1b5d001634585f10aa601ec03584870d261c4428f800507e22ae43fe8c5512321f848c48786923317c403585708f0f154c3c347fd87e2147c2f8855307fe15c43f0918918421e1e2c0830d884a464a002c7110a3e01ec2f884870d261a2c2a982f500d611fc2468005009e10841868c5518420c4e7788060861b47bc48c92190ef9001603584fb0a7243140028c5503063552002c51f0c6215c43f19133233a2abc189830d0c860014626471180f617c424386930d16154c035847f091a381c62485270c621c443be878323121ff42c084250f0e2464210804f0a7237fc356864292330f54237478787e20ffc55c8cd88e23149c035806123de33641f88ab8890f1994192806b090e1a8c352848d08ae1c44681843909ce2f0c5e286cd177d1c46243806b0cca123419284570aa6147c2b887e30fc244cc8c487070e22139c3c38aae8e230344612460fa38e1c1a248c0c70be201ec6f88181092213c662281951ad906060c0807b1b2635c461381790bea35220c0c60f018e17c42a9807b00d6147c38885f10aa601ec03581810ae21f848c4870709e2309a388c5710fc2462461387070d2633c2278c69309e1183e03d8dab1b0a064c6b044f18bea339a248c0451b4e147c2a9806b08fe12348bc84191bee15c43f187e12266462455b870719a647ec67f40c789e201ec0638df11c0635c403d8dab092237fc35486a50c1e33dc6a4460f80f6183c03586a302f2364c3458bcb0d5a381a248c06b0d521a8c02d85390b723324641836d034e00ec38883110f0212443858d490afa18d465847118a4e381c3458d9304ae340c3498c26892335c4035877d23121c1c0bd8d030d263122063c4f10aa601ac35486a3018e36cc28f87111c1e016c29c85b9191635e41b6803b0c2a1242388c51f0aa601ac30385710fc246243838d090d2631440ca8d788dff32d46d780630a3e)) (q (ReplayFast.packedGroup 6 0x141d78b0900d6050c299800b1b92148c1b883110f021fac01c81a7008600b46e640438bee481a01cc0011b3e00140058dc906e2001c01a806b0a460c443be853305e61aa4353814323023eac00b85170aba033469f8dd102fe08fc6c44007800a0ebc584800100d60a641438143000e14cc56c8d9f187a44340058dc903a20dc40168dcd174e02fc01d402d8d521a9c2ab89210a2d002e0008ad91b3e14cc00283af161201ac35486a70d4a050c02d830d18f237341b989210a2e15644588dd4800f00040058c3d000237146b280f3000201ac0028d9f1b8a001c6e48d65005a31e41d78b090072373431380bf079600ee1cf8ca8807300040028dc5000e0ebc31a862d062500b628f80430e9e03cc6e686351951001e0008d9f0a3e00141d78b0900d6016c024800718f235942f881a700760dcc407878122661c2c3f1857d195203cc31a8dcd0a8a15c2005cadb189247145884005800200e40028587005a002c03080d11891018656c82271879002e0168039000a000403586a90d4e11fc351848d028601ec6cf8dc505e6148c299809921fa002c66684211ba201841ff877d019a040c28b40cd8a86155c2ac855d1b9a375469f857b0c6205043714099800236240c88d6480f700b456c8ad6805b00b401c8099019a034403d8c50819b00040688c3c8133000406b91c500970654615402d807200b402580d10131002e35386a30a7a0904005409998624714615404b80023592016c039005a2b6c01c802d032a05f48e28c2c805b0004002806b0a36367c0218c79032a033461e4005800201ac0258d9f1b9214e46b280991b8a03bc61e804502be08840168dcd0bfe064c6c49179047a37440028ccc805b03bc61e8de7034e016c63c803b013237146b2806b0c3a01241b6802d0f021c2c2be8ca90c6a03ce0be8d3e81df02646e280d7832a359204cc539167618846b2806b05320a3c04c83c51a7e37340fb81dd0e65012e0a18ad9009637fc29c85891ae235240bd8ae680f7471454f404ba38a012c699818301a230c2025c17d032a03446164039800236ec01c91c51a8500e60008dbb15b237740be8d6880171a2c0c040078d521a8c73a40058a3e018406b913309e63bea000c06b000a0ca400380011bba152428f80391bd2012c6f0800b00f631f42e180b5047a334455b91330fc635a4305857080f700145848329000e00046ee80391bd2012c0058de10a9201ac03d8edd047a02d66c681931ad101ee28f807b22661f8c1bb8de908fe1a8c2468cd108420ffc56a8bd90b1a15c2025c06b00b614e46b48195032605f46208d8d1a860114402804f02b237b42488cd08017069c1948005000e00046ee851f00d637840798de50af617cc0058c7d06ee2b2c03d400b800e00146f080011bba03cc6f285f30af60ca401c8de90a3e152417a806b0286012c6b48627032a05f46208d43100a37b431880ef0fc61f848998785231201840058825065a1c1c3ee8cd1084a33f405a8cac81e7001c0028de1065200046ee851f0a9201ac6b4819502fa182c6208d43100a158c6f690c50c1e33f201ccd69032a064c62091791b1900060038329000a01ac299803904823344000868718dd00e6002800700d62c242998039061a37946b4805b18fa3c0465688d7000e00146f48b090a6600e41868de51ad20ca40358299051e11fc2468d4303ee07740bc8d8d21fa334421083ff161d00e6299800706520014192806b0d520a64353828f08fe12340a18de103aa37942a7857b0072145c2ac855d1bda350c03380f318fa35a40fb81dd02f605e46208d8d017e45e487e8cad1bd2334421083a50b2d03ce0a0852305ea01ec3be91890dc6475c3188dd90d0e37a201cc007000a37840ea8de51ad217e400b8fab05320a1c0e8828f01e618a46c682f10071075600380051bc214cc03586a905321a9c143828f0286155c28b80171f5635a40e880f308aa3632079c0070652001423f86a3091a43f40798cd1084237a41ff81038d5a25ba003c329000a2c2403586a90d4e050c00381030a66155c28b80171f560c3414c828703a207541b8892083ab35d40ea86351a9a05ec05f8c4c83ab075465a430d8d521a8c30d85b882070ca4081837106e60c346ff805b19050c36003832902060dcc35486a70d461a94278830d00b614e463683fb18ba465c2aa839d08590c36003832902060dcc278854906e20c342f8806b06ea0e7437f430d800a2c240248dff09e20c4a081c005161201ac0818049061a37fc2438d70861b001458481030092001c0358299050e1a9418984f1011e07441868045199d0c36231830c86271aa414c828f0d4a17942f5856303e9040e003832900d617c4081831300b6320c1e684f118b90dd62a4806b196a0dd464f8563032a307440290c51976325438c870689e318d41fd84f11a66065405f8c2c89e3060c0be80bf18610fee636817d18d10f3628f8549238e0fea081c0050c5a0ca42f880630076001c03585390b0235c40818cb10c6a3522081c329000a2c24035847f0d461a94246817b02f231246c99179009e040c703842119b20c441ff878117b62f643d586cd0799018e031839d0f890dd66588c9f02fa326a003c329000a2c2403586a90d46050c00384f10be20dd4707805b0a72170464583730a96380c2c0c5490a3e22222a5c6a71242) (q (ReplayFast.packedGroup 6 0x7c00b82fb0602188424986b102be11e4617844d0d0645c457a8173114903ae32a8180819b019c02d809905fa05040c9898f019a25d408b80eb1d19045e4ba82fd05f6045c30f8959064e03ca08bc97505fa00a400f82fb1fe2226c08b81071c660cf47184193813205044c582fb00ce016c0d38193067a0d2474086210c3e3a0c74286ad0d7a3a1c33d8e88834f02640a0898b00ce016c07786210c3e4374754867b0d7a3ab20c9c2fd05f639ec1aa8e8f0c42187c7488e930d5a1af474a867b1d2d050643e814102b31b34441414182820b74066815908be219a0acc06700b603bc310861f21ba19ec361414185fa1b3436d891d019a243422f8e8d02070c9c48140d7856e451202dc05b01ad03be17e82fb1d7d03ae193895880d701ac36886cd132901ae4cd86d71345019e03382fb05fa1404284814080cf019c075809905f60bf43e4850f0a120bfc180833d01de01ac0ac8655096a047424a84d10206179423089851d25056617e806701d60cf41aa8e8f0cf602640ac819310ea1b4436b89a3019a25f20c9c50f0a12140417e85130602260c4ba898b089a1b2c268898e82b3117c437406b8326016a033c0eb0132143c284850105fa144c035842502b20cf422f811d1306019c0c089430b72262c2c58e9082b30bf4746806b02b20c9c0d3806712a9069e06b819381320f5a0c0c2fb0602088a0acc2fd00d63a34193809912b23aac07583ff1c5e0fc417e806b1d1a0c9c06b809902b2256c36b895e82b300a400b80fd195e12d41eb406b85f60bf4284850100d6050677385771d49040e4b589670da225ca035c0eb0132143c28082fd05f60c0419e806b023a019c20c84b30b72040c748406b8a020bf4075833d1d2a026428782fb06020504033841908f212cc03585b91d221ab44ca898b0da2268a0a0c0eb07f2218208ec96512ea11744b34103928225e42c5897c81d70bec28085091cfe0bf473d83490aee3a02066c4d100d5026617d82fd0f92033402d80eb067a0d2c61b809881e739ec1aa8e8e81df0bf417d8da5187503ae066805b05f60bf43e480eb18760262075c0cd00b60bec17e87c91b4a0262066c2fb05fa1f2406680d701330bfc180809881af0bf417d80d71cfe3a3419d8e9881af0bf417d80d7068e0d4c85040d785fa0bec8558341218d033617e82fb1b4a310a05fc4ad252d026627284e10929016e02d82fd05f6026205ac359187d026603f8e7b068639f203fc34f067a3a2a02dc35700b501ee15a836e80d70bf4180870280cf12c4324406189c6017635284cf2225016e17e82fb06ba0d2c84f4057899e14a202ac3ff0629012e27d85050b7901267848e6680730f041dd8ba680170624003818d2075001e847818520c1001689a84af027900060008007007200140058dd900021bc403580491bba2b642ac855d1b7637b403386ec809300e400280b500160004686823f0a7e013c23f848d083a3fea01cc6370001002e0008d0d050e0a5456780050002343411f804b1bd2012437880390ace37b428e86310d520bec353853f232e37942a1822100d617ec00585708097012400086f100721aa417d86a70a7e465c686823f0a860884029806b18be3fec1f8804b1c1e385428d86ad0c0e15c48cf84ee80970004276836d00a6317c02486f10072159c2a18701034e01ac02580570c0e146c2ca87e50ae1012e035800109da012435285fb0d7a0f4c5e6404980021bc401c855d000a2bca01cc00500021c0419080390d1a377201cc00500021c04190844280171f8c8ce8647000f0fc47fd400580021bc4686870100a60a641438295000a001c2b68049001646f420884ed048e020c034806d00de491418986850ad5002e000800b0092001c2b680391a19002e0248005000214fc23f848d22f2002a024cffb0001001e0028adb00021bc4686870100a613b47fd8007009237146c485590aba375412a8d3e80930ebc14c82870092030c041806900da491408e8ce719e205e46764049850e0a5432e8246800f00047fd84ed000a2b6c686853f0e02014c14c8287051e013c041806900da49140fa83130ea235246b88dc519622d0c7014005800200140038049167200043788dc50aba35940bd8d3e8093001c00280d70286000429f85890ada0184003c001000a14fc0a18afb1879001600383af0d52000417d86a70a7e00148cb86f10ace1574352862b009206547018e0b0c0a012a024c3af0c561a946b88d791b022b0c0254007875e1aa400082fb0d4e14fc00291970de2159c2ae8c4918a23164561839b0c561a94024400580021bc429f805b000a30c402a86051892155c628400580b6001c30b860508ca000400286f0800f016c00086f11a1a01740038d7080bb155c3008d7880b70004378806b00b601746b88d330aae35e41cd917f1eda1e3202ec06b00021bc402d807b00ba00162ab800480bb017400086f10a8601ac0bd8d5107360cac3c687ab235203aa03dc299051e30c46168c490aae07dc628839b03ba2c32030c0071a19016e2b680011a1a001c588404b8736012635e8bfa806b00d43804043873a0e6c65c40398cba1a6201ac0a309d900b602787c28017013c20e400780fe0a6414d828f184e065411b400180024714003800115b2012c568400582f63522000c001000a371406b8006800b001c0008d9f006a) (ReplayFast.packedGroup 6 0x35fc346902d05e20b6c2328102804b005c01280a5000e01842808937045e3b4c77486bd1dd61a0c76d815d030a05b205fc50f0a02047405f85bc823b047403082fd05f6432c87690af21ca0cfc05f84eb20c5047608e80610b0e188c0d3823f052904762c380610c52161c08e8ff90d0e064a0d3c8af1242163c49840cd836a06bc83140bf80c218aa021c34506be39ea01dc03b008637941d28cac8077018417e8dcd007636ea018c06105fa1d3438680311bc502ce0b68f031e39018606680b300c20a1443783cf017e069c2568587001a017443e88830d9e2112146c18702e2062472c406180c20336142851a80c3018447f80cd12060ec447d40cd850a21bc05983d503260bf417d846b08da0332030c061051a220c367887c8a27064c27180c1003e01648898287053200040e5428d850a21bc0c984df09c602cc00f8017004a1a8c9299113014a0162030c0b3050a21bc26783d503260184146800d0d8a161c340862c87ef3e747d7817b1c790a3e8008177207d0a16059800702b20fdc25f82850daa211424e82b91afe315c279810304de0a3a279c4590325040e26e87d10e3a218468b883c819b0334081909e819b033447d4285850a0fc21fbc0b3000e220a1cad08f20f20cfc8414371897a2582142c0b307a602cc00381a702b3056443e40b386e213cc62d8193002e0bfc17d802507ee0a141ca80a507a202ca142c4af0a260a1489a43718326316c279850f0a0216ec180802906e2133c43743018a1e140418085bc872b1a9426784e30a1e14042dd82ff05f6444c1ca807d023b04744ca88c90b1e253228dc13b10dd144e257805c89e7316c0e98c5b0326143c28485e9033a0b8427980c103ea133c00f914b0d8913ce26786a5003e0164271911284f70abc13d44f185720bc2277c58f0f251226014893687ef21bc0148c5a860312d42dd41d390de00a60e982e303fa001c0e982e309aa143c2848029003e044c09a8ff1017617a20e9c80905ba0fec16e81d305e20ae4003887d0dae21d20e9c2dd005207f400b80f503a6049c23c83011056219c4308dc110790c0617d830107ee106a0e9c0170a02057c284801f22e200a407a82fb0d0a19fc341841f003e005c0418f2703a511fe3d28d168207040c4864443859e0f360838c6686e31a94889828d050a1b1433e86b48207040c47d429585fa0bec14a9291067e0cae1a68e7c852b0bf417d909f016a4322003c00706560a541e6803f08860dc4152847e879b0a541958488852b0a54014801705f60c042598655079911fe793849d125e249c495892109760ecc26e87d10e3a049468b822f17d22392221c03f0db624d2210c327074d0a5600386db10f9002e1708294800f2114003800b0a12007c16e80d1109a00fc1fb80c908fe4524625861f0d021b0a1fbc029002e0bec180826f0d161a1407a83f6811317141d3400b800e135c0058089007e0cac237432985c607f2044c3d30a1e140400b88fb1242034463d82b705720ad40678161115e170470f89348017135c0c9868508de3cac1944007908a0b740fe80070886135c005826f08de005c280815f0a12007c8b880831e4e37e482f400b908a0b740fe80070886135c280801f002e31ec15b82b502c211bc0418f2716c5001e422842d108a00a416e8d7f0886140400b851305f60c0407a821f02be001c0058c7b056e0224343868107ef108423c812681130bec277841e80170bec344868d083d001e0b68509003e04dc16e91710d4a005c012862b0c5a0fdc2ef80bd000e0bbc14e80890106034a003c00b000d13be287850105f60c0420d914108f2170436284e58cf618b2248c6f90fa61372244c4d708dd121e883880088ff177c13a914b03f1119625e84c11129118e39384dc88ab12c4210444390b20edc426442d856a101616e83f887e30fc449d83b712410fee15a83f984de0bc21f8c3bd0766249a1ebd17d06c602ac1d98810879b198407a842087970afc2d686b286ef0afc9234375829a082c7d7437187a6069e25a81a686df345c3db8404865b09ac175432b83fa0b8c194c2fd0052007c18084d10ce2043422b4321840207b60cd80ab03d90c561da9266862712cc188c5ad24f50c360a6829b83fe05947cd42958bbe07ea147c23705120bc2120c2dd03f908fe00f8017010508f625a8cae846f195c15e8246845f248404b88ae844f199422942238b221e4a0eac72509e9069e17f82fb2509021e244808709d1064e01f884c830312bc91741418cc61a6208ec11d128e1644462411d8b16163445a40fd831205c481440f3899a113a077d0591f6606d476840eb85b2463a01fc017003e020c01f40cd91fe0c144834067835e3bb201fc2fd007e14240668067003e45c4075834102f6407a075c2fb02f64062066c067007e0bf417d90490682415204cc8830da221d2033c03f06ae0d2c17d82fd00b6007c822817b23ba405202dcebd06960d841ab90a2807f033435580670be2016c2808029002e0bec07580991cfe03bc310861f09263a9c7328ea902be03f4291857b1c8a38bc0d885930fde1bd401f8185045e39cc3448eaa8133033417e82fb00ce016c280801701e6188404c849302be1a246178af5023a0cf40c28e5e823b061473040f385fa0bec0798117867a0d24740409981320334075811d00ce016c284850105fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5140a381490286072414e460f817607d2177cfa502fa3fca095c2ef0c1e04aa32cc3f70c9339740ba90008c1f05140a1860f07ee05e40c88e388c8f005400e80828007051c0a482b71dde000c14e464381da20e231bc4070972267a311c91512221b2c48d412b828604ac13482b71f5e183e0a6882c8c13199c68345fd828a051c0a4814303920a740ac8193197d16f6285801d22b912e63698990880f1b3c36c8996810f04ec203813b010e217443c8841095611b425c84cf09d20f54270c6d910e112e60ec884089470f542744431895611b42744407810e20e443c88410c821652043c50b0a06005400e8027010e11b423580fb242644f420388491072139c0768083081310242188f5306a63d32218c341068e3d3a204ce2b1c520cec7164407810e11b442e40879072005401380f50bfa182442e8409095e007404384a301da142c09d8d1710821c6c38f82c9220e205c3da840709d2060425c84cd10fe04b40978863227a215421784311ea60e7c35f4407895e1a8c288802309c216f41e8863f06d6213c4248495060a0f642034409894603b4257850b003a04ec68b88410e361c7c16491070f6a10242748f5d097213340978855227a0e747aa44098b7a0f4431f884f08122122304c4af0caa10742de91ce8bfb04e441345f7895e14a41e785ab24c117a613285c1057217a22f9c3630f2916f625785110a061ac492d83d507a216f22e1c655192517062dc812b10710b96375870e825717042f988410256446435286a303b321fc3678878825717cc42082c50556085c2e18027002a16e407a8145003a0b9443f82e305c2043441388330bee217407488790d3617ec4318107100204ac39486eb03b23de22fdc4d11a8d17de0a280ed1b823ce4794886304b619c47a542e58be6210410b85c305ca20cc16f86cf10f203a442e8d050c7e496409e42e58d7617cc0eb82e50be6210436a813910d517ce2e18027002a16e407a814505e20b6416e883310fe17cc43c8d7f10ba03b40b28f388be71b3409d886a8bd320e413388408b8709a42dc88388b8316e441c8145028609a469a8d1502e2356a2dcc015004e05240a182450486197407b45b7899e4a0a2cbc66f0cd60bf4112458584ce365223ec59908fa455423c8485226a0a0c2c2447d84fe0a2c89a847d0b0916561338d828b270ed41d5458989ae162484e8a2a8b130eec1e08a22866f07ec19b81f48b03016c78c807f022e39ea2bec69b09421d9a2b8c1a31f5915ae24f830506fd155607f86c4887f199421f454b8cee19d4147403b833a07d488b803b0395151626886c08a87133c25786c501fe45521b7cfa722f9071e25180ed06dd070e0e181c7053914f65218a070d9e2912291c4cf0bd5147e12b8253201d09567c482551eed120635a847909021b1488c824e8a3b0af432b8cee8a371c046f383908a2f0afc5ae88b9226a168414740ff8abe44d42bf80fe8a2701d48af450f8afe1584147450981d20894140827f08961b0c2ed82fc8a030f6c25d843c89e713347214239898208e426e4007800e40d2275c0070ec9138e0038dee8913001c32c4465800e35da0e2c00703890fc600388a282a3001c0a843c3800e236a1d2c0071545084e0038212849f001c1274337800e0cda1b8c00724c50c3e00387e88603001c2db42ff800e4a6217ec00725250bee003929e8137001c04d4295800e465a07fc00701fd0a3e00385168057001c015428589a219c4360423f808e0c720d3c001034e344c63681b51ae908be000818902fa343a0e9c18902e235220ddc001185206c462641a7800206ec0d38d26837706c40d78c86834f06cc632419382e2061c6164159800234cc68981751861047608e81591656171c59641598ba2172c603411d97ee2c742e48bf2821f0c3c5438b0c817f0f8c2338418813305340dd4061800e027441b405d9c0a282a01dc0070a720cda01cc013021d00c631086b2805f0db41de83b300722ec200fc7b50f35005e05d82df2285001e00b886f017e001c04c86d51105005e05f80610a1e140417f82fb0326138c27384df00ba007c88986a3002e00bc06086290a260e3c2e0402f80c200ea00bc017120604744b0401f8326139c00f802f0062216208ec6cf12bd0176030805c817f018405f811d0326138c26f805d9006017208ec1d3017f026444186d310e9026600b8844807f0b7c9104029899e1b0200bc0170051009616e84f0802f009409d886f000e140400b803f02be2fa40ac403f804a0adc01f82f10516018400b801f010608ac2848099229204ec43781cb019e0fc4059403f909a0184012813b10de001c01f868d189e056204cc02500c2142416c819d11bd009609d886f004a00a400380bf07a612741d784f309ba1f4438e88310efe214a014c13b10de00a409d809910dd040e8b68103030a06240b8901282070a3c0b98c7e80d70b74361402582060094498813b10de1b442444025804a040c09d886f0052047425a806a823b009408181a7023a00fc287850105fe0bec1c685bb05721cd208ec11d0529069e012810301960bfc17d838f06020e4208ec13b10de0edc1e1895a8207009409d886f1fca001c0ac40bf897e0dc2012c13b10de0fc403085090a0202fc01286290aed009609d886f017e143c28085bd0b82009401f8459093a005c15c815d0d0e) (ReplayFast.packedGroup 6 0x4e4414450f8db21b4c287894b12a212bc267814f11ce099c10b8511127e07f413f80e90d6a363c49e451189c61614104866520ea2352287c6d311020b24267850f12660efc4ae82f505ee132424488e105c249fc0fe85c512f60e9c8ab88008a1f143c2888515029e20ea28ac83505c207f475a8267042e21943328d068a230b2442b848981561222287c3bf076a2492109c2e10425142e31f81c68a1312bc27444eb8f3a0dfa244c2f505ee13248ac812e88cb1be41d3412d85f20bdc23b87310259104e17c82f505df041c21e87bf0e62200207ec0fd05dd0b96165869d03360a8c17243f988d61c621fbc19d1a01002e0ce800b04ea0304337866b028607421f8c2f705f21d9a1b8c59f004d033670980cc830b05cc0c29006861f16bc89743018b5a18a217fc6830d890bf61378d7f01f10bee05d81f88007000c39942ed80061c42147c0030a11096e001855484ab000c2a5424f8006143a07fc00301fd08ee00185168427000c2a1406180060182003c003000d074e00184ea8393000c2bc41c5800612220d3c00308c9056600181c48293000c1f841478006084a0a2c003049d050e00183708257000c18740bf80060c02059c00305fd026e00182fc810f000c17d40318006026a015c0030f8d009e001828e803b000c015401582ee3e12001c003002a096c00e808705ce144409e83f90745000e420801d0d46051c00182ed01960fdc33b85e8804717440f640158c8e0074209812b108200742098087105a082c011801510d5008e00e81490a3a0fdc1368838802b050c0a28c63003a104c416801500461a24346802709b602cc1e98621006202941128493047609540d34027828a050c6fe401d817e051c06580bf02560adc00e85c1004e072428540278256005401385b901ea0adc77781470d121a347d182ed083e09542fe401d82b202fc0a3801d01960fdc09582b705e20b6c013810d028a050c08181d304d219ec816883882b302fc0a2864702b2142e17680028a0705e40c28e38817f210443c86db017e21aa0a3c14702864854095425b85ce096c043862289c70a84271425b8a22142c281851504b61cec487474984da380239dc98d0da6260a324c09715be1dfa2dec4cd08d614a21fbc14502860fdc2de86488e6b4714786473385720712393d25122ca1b02391c62b0afe18b238cc4cd09451c1e06a92170e0d1c462598655044a16942cc86b50d1e0a042b9919b051d1c3e252836308ed14be297852d0d611c36009800f022500b68bc802c8e171b543668a0e8b2f34341c845098b2e195428440cd819a3b4a280c45b0a01070e00081c280ab00f402a41178696045a03fc35700fd02d61a880b482a7080c0a94677857a19da28fc4ab0a3d170e25985c289e7119c27943a585160e92382c5331a4108ee11d80f883530abc0d4470385521cea0dbc2af036d04fe3bb813e8dff13143b5405198ee014237ac2a10ee5078e16681e28de30afc55543a585320e922a5c4d10a961b122aac4d105720b742aa8c0c88270afc20946e381462ea22dcc2b704de16e231bc2e10539188e31b86228cef05240a192728b7b05140a1858187ee05c40c38e4e8007000c09544e588b6319a271c2c91ade2002270c6650b0912e631f8594882716b4777440784ce151a12dc25b12361b44488427784ee151a0ecc61d03f1021e0a7808681ef0a942538122817f07642358087017e16e413f81d910f21b3c0fe887e817f02fc0ec88790d9e21fc00e8027065204342de8452817f09940ec80870ce219fc203899f058a12e40ec84cd002a009c29480bf0cee03dc209440784ca133400a80270d9e101c29482c5017e253c07b8e010826232a05fc5110a16140c28a84ab09c602fa209c149028646ea0ecc87909c207642678087002a009c0a1841304fe0aec36284e508da03dc37144e5803a142c89e83d5099e140c00a80270286015c2748deb0956207c07b84e504921a0c2c0441387aa021c267850b0a06005400e80270292050c2dc841309d212ac40f80f704961a2489e85818106160442444138b7200540138149028611b434584128ddb092c34582428dc71a1433e82488d870f6c0e346939a32049233cc26b116519de4638e01129119d610082ea8cc712d46a246438402151a28fc4cd08ce13a20f3c1e703be401a1fcc145028e0b7c307425b8dba1b544cb42558c8621720d3cf2d1d7206d479f412b834e09bc095827f0b81074e0e9825b04aa3dfa12dc25b0a3e40020e9d0430a3e3e220d3c1d302560b6416e81a711ea232c471814502860c32143cf111e36096c77b41a78256069c16c8832834f04ac161883910f220b46bf81a710b908be2e880ab0261074e09582dd10fe1b34043886a83771c8c91341a7842e0aa434e819b03271d8438d8d1682570fe409586a30d4a021c0c988c711961b344604193825605140a181d30b0e069c0658159032606ec0bd8d0e83a704ac1fc8087050e074c341822f0d461a940a18675133e261c47986d10d7a053433189908ceb04ac1fc8087050e074c341822f0d4a21fc288850b0a0614540a186cd0d961af44778983029a198e693861b1a550a1e095828705e10fe6095828707f108be0a281431b0234bc0b88d5883a705140a181c91ae2344c0bb8d32839305140a1822f03a6348a095c64703920ad409588388393)) (q (ReplayFast.packedGroup 6 0xeec4ae8d7f1272254c25a8403195e23a2063c41308560fc4002849d018e137433287cf00d61e842e285fd0a7d104e21583f11216223c209890b000a117c47c442b87e2001424e82f305ee3cac33281371216245c17a80c70e2212cc11281d30de2161c47e88ab08560de217ac5b90009031e002849d05f20bd4063843a87e30fc4002441584820ca444742798922001413c83f18976130425e873b111e090444c427990e612441f8849f082a09e434d8491084a090433b828f0a22241220ac4910d7621cc1f8849f0d361b7c41087f1000a14fc4328415111e227c6bf87830e32225c201888c882b001427b84131002110426d872d0a3a1be420a86468a7f00144808957112625742098d7f0e9d127e002849d05f20bdc23b8731093e09040fe888f12020b84399449f800a127417b82f908ee1cc4432880110510fc61948f2b0a4a051c33786c900660ce429f83f1026e242a1f8c005093a0fc43d18ff10b8a3cac332849f09b6191c42b453f85e60bd46ce8dc30a7e34f40bb8d1a867344f419c807502cd110600284bb05f20bd422044eb8df20eb2248c2c5000a1b54440849109d6001436d86d50dba1884439851183fa0b8413f8329000a1e0c59185430806136c23085108a870014474888d119e239c1d9848889d7001436e86db0aaa1702248c0050db6127427585430b8225b44bd845b0976104c44f8ff112ba171449983b70921150e27580050dba1b5417c82f50a8625dc4b489990976116c20188f1195e124c25a8945082622747958ff10cca15fc21d81450f7622e438e877f1185150e27580050daa1ddc2a1859f0f0600142f484bb0e3e100c45488b9028e1e1a38fc005097622ec45c81470826225a2f4c963080623b22a1c7830f02167c38f88ed0f06001425d85430bd23cac3c3c413111917a6002849d05e60be417a86650cd619bc21d809b0f7617a43584543800a12ec17c82f5096a239c3bf84130e36150c44647838d4632bc24982bd0cae11ec23c85a50b3212040a282890c7a1b042ed809a8e3f167c4b1871f11d61c6c657877f096a24f23c0c0050f02258c201846112591e0615280050f02117c22d89288f03001425d849d08061c7c38d87cf024a1dfc26e808f127a0ebc59187630b5609fc1418b19176a0514362471f800a0be417a91070f7210ec3328f2b04ea225c46e917d12a5100e0028d1701da1c7c3da84028eef001417c897112fe116c3c188cd0eee254425a85ab195e1e04358478385f20f2c5f487818c7e071c47b4777800a127417982f7012e1dfc390871f0f3a1ed41bf84030b0e03b424988f689d7001436e86d50db6127417982f70eee26844cc84b3044a3f9c1bb858712a2233404b84eb0efd1dde00286dd0eee0a3c4394777800a1b6c43d44eb89d61c822a1c5431e551886002877703fa0ca413f82e10aaa03a44b4889711ba2c8c4a98621127915562aa89928eef25c44d0899905db089423482ed0b4a16643b9c6730cda009a3b5c201080d0016002886c8097012c8f6476587a62c623a8c5d708f902ce26980b3026911060838801173e11023a6c74d10bd1d3e4ab845b12a51d3622d88648e770b8c0fe89568e6745f446847199132116c44b47119216116c482440385e60be424b84028cef25ec12089168aab19c4268800513120bd417b9283050a3cac4ae88e10aaa171444f84bd01560eb48ab812e8c8f0bd417b84bd074d188e2ed82848c430ecc28e45fd85ea0bdc1dd83a68bd318fc6ef449185ea0bdc24883a68b831b6c36a89a08b730eec480454b808e49722a1c7b90cca10ea00fc2f305f20bdc00f4005800a04ec421449f85f20bd42a5401f893e0dec00f84028a3b0b4c244450b87a213a2262c367004d0016002884b10a212b41e8850b08b248bc44086d310e60fe428e8fe70989142e002885107a212b417c82f5027220a42858881245e11ac43282ef898e0bba28bcb9f0879142e002885105f21b4c43986cf10f616ac7f3814f0ff6217c285883a8a1f18a4325812a894701342f6412d8662457c27d800f063d00162878873025a133c251800507aa13a423d82850ce2176c228844d00f24572251c12d0946145c1ea85430b3f14744254543800a0bd4863884b0762215a28ec85f08ba219228bc3310eae1472251c12d099e001425584a28a231444448412d800a0db409685170af2143c2a183d51331150e2a18517025a00141b68579895613a42418655044a3ff48e0841c8a8704e41d7869d0a2e04b428782f905ee0f5444e84cb01d2089415f85871186129c04b87948a2f1314440412d827204b2262c6cf10f504b62878873110204b444b84cb0d3a0be417b84a70ed21c6c3bf88bb24a61b3c4b6412d9102127c17c869d05ee20a426587690e36143c3678516800b131444082e705e60bdc2678543025a494c09c882f094e025c3bf87210f3a0dfc2c380050ff609fc33e86c48aab0b1c164888a825b11ac43d869b094a219422c82f905ea04b44148f2b0cca215c261854b87e23e62096c2c9098e041c09645438a1e21ca28ec5db0051131628e86cf0a8611ac34e82f905ee129c3bf871b02721da426288988a87143c43d887324a604e4443451d8d3a132c367851d08da217a28ec50f05f20bdc24f87690e36145e439887b24a614563bf882e8a23234c24489248a1f14441b6850e8a23) (ReplayFast.packedGroup 6 0x20ba28ec9c901c22692188c2b9079616b45f4831105163402188c3cb0c960c4423c847b11722fa415c82f11abe1474345819f089a1f142b0802684f31e8c13c4831877a11fa13cc4bf0d9a1aec51c82790ced20662d488b683cf20640f38f1703ba3c4a417c9f322fa26a2416c58b0b1e274a415c2b90cae124c5f483fb04de0a2464e47c58622313c23d84790f8a1c42414c9e101da275a413ca2108c22912412c4d721f505be0b7844c90431dfc4e4481f947627ac8be89bc9033419481381db1e451e8e09b81ba8e1f290413d89ca8a3b0afc28e46118d361c3a227d105089d0eae1d983aa8c17184430545fd8a0a17f2373c7a31739149e15f86e687ef2fa41fb40558a4e015209fc2a3027d204616382cb059229a20ddc8110376284c1db8a22902306ec0f5c3bd076628520f4c1eb073e07a2407c3b307822e2a405c80b17060ecc5c5480b87760f045bd480394060ecc50247ff898213743e7910722fa28ea248cb8f0d9a2e32185c245140906ee0dd880886130c2c18484908ffb12f42608a788fef126424b8a2489b308044e841bb8376136439f47f38daa1fbe36d8a588fd7081417544d983760ca436a89eb03761b541948a2f03760ca436a847514760b1c4ea87930402161c2a384930de511d636e86d50fd611d425e84d917f617041e58be917de18fc0e38b568fd7170452b8a4517d21fa64ff847f14411f9e3bf89be8fcb2ddc3668b7884ab067c12a41bb83760ca43cfc70b142106ee5018a0513b20ca4508869d0da228340dd82ed140d06ee25e879f0376270a3cfcbe913da11fc50041bb812e06ea39fc6d50db60ca452c41bb859a066c15781bb13da124c2c3878f0f3e1cfc94441bb855e085c0dd465b988e196c0134457a19a439c19f90b0821f17ac8299065208e418419f810e889f469c127429d85b209bc14e90c5238a115c342844e82ef05dc0b647e39e7a3d7c0be8f3a875712f41d545e78afe155c30d85e682ef3cc4803817720c11f8622c82388fbb11e48e6416f82de113a3ebd16502d2475434847d39482360c4fd40fd81fa3edc804817720d11476336851c8f931f1422847199a5a07420bcc7191c2206440bc47c7a0be411c1ab8e628a3b19cc33f851d0d651f1689b844c8e6f067415b924b225d069627d81a4891f123c14e45ffa34a182c87285ff21d9182e2fc860b21cd046e08d8736828320640a047bf9c3a05f470c47bd93d61b344f447bb94421b3450f417982f23952288c2d9056e468c0758511223e447466282948a230b640ce8cb32346006c288448d8da226e21f5c1d10a72072a14ec48d07d60a723dcc9b90dae26ea23fc49d08c211fa3cdc36309321ebc3cd83788f6f448c60547b5967e1b3459e47b186c20d5473e47ab8b2a29123d4c6230ea2009a3d1c7a30dba1b5436d8c108f471e8c36686d117411e8e5d186d717491e6e047911a8a8318ac31485730285014602885408f2b11ec3ff47918cb615d434c4787833e009a028c31b0a7601423c2ce99204605ec82f407987c6113403c91c28f0312f41b183b307511dde23483e309a219c42fd87558a8a4444226474f9726345c59f474d96de345c597473b8b5a0892399c04710151c7e5a480ed177918de352819d0c6d1c66738901102f640ea388c47b1f3d1c1e2da85a3004d090e125867f04850cae94880b50656427a379c26713fd1bbe1f4863c8dcf16b488b46e1950a1b3454146c98bbe260233bc9bd0d9a26ea323c64715321b5c54d46478d9a1b4454b4621a27e1b343688a5481f7006c00780fa8bfb05142ed806a8bd3155c0fc45c1857e03a2063c0c703e916e620a8a7c8b6709ec55f43f7857e16b41fb83ca88fb177c23e928308f209d4337866b0b26026c3aa459f917205122c9c1451fa5159645c8ff10a7e3caa2aac8b904762d740a4866f1fa5150e3698a4c8a7f19ac0a4451d8b66168401345158a2a1b7436a8c068a2b2e543688b988a23447c10f44a185560492027c19d056e44bc0e58539009e343420f44918922128227cc6cf15e10016002870689ef001437944b3800a1b82250c00509f1127e0028784892300143774489800a1b9a08ac005022911068be8a32887718ac2b988de885712843208c0a882b09145c444138dae1b6c5ca44038d9a29321f8c6cd0db62e6219ccb970daa302217cc6d118110bde2c3864885eb19bc01442f38e521cac375875d1ae5091626482448587021c31642458b9602ac8be91570b2506fe3bf80ed042e05341348d0a82970ae424986570b0e09140a581be84f30ecc070c36322fa02ac2e88810818f038403b8112817f157c8f68492803f159419c4005803e220405f80050d9a21ea05fc01f017e1c944408005093a0be417b869d097e11da05fc0bf1afe217c00f8881000a1b444398005093a0bdc17c84bf0d3a1da43cb8d17017e0bcc7f280c709b621441bc8587092620ea063cfe5000a127417b82f9097e1a743b487b105e6100431f83cb0a2a214205fc4911085007e2488279003e09040fe841505860b8417a88d10912240200fc00504f21b5c248841305ba031c33b8d7f12c60fc42f48caf092609bc32b8a5d08f212d405f8539127e22e412483c1117a039c04b801e87e3124413c80050dae104c06383f10ced031e2488279000a1b5c20980c710f60fc66bf874c818f104c00280c70782))) (q (q (ReplayFast.packedGroup 6 0x11b420c41578db2055c09c89b882af28ac0ab89d10b222744349928b0c92279a349ca4910021ca438e87a282af28ac25282a702ae279c38885bf858a441c3b7858584d61faa0abc4cf05c2067494592810bc21b1452481450cca20042c2872913f61c7415d81570d2500ee8bd867f141e149c52a8a2d007616fc4e9882d041e28e4094824513d24a2c5258111020e3e1a01dca0f0a4e45ec52a8211145a295439f8129099e0b8494592810d8a28e452581110cd60ed408384e31f0227f406480cf057600ea39fc9e9048a28e2388d17d146d1bee40089f686170c2c4ec46c18ce200a233fc139137519d609c89aa8c5f04e44d74527897a284452b84f78db2296225ec4bd0d961b4c50744bd941a1b3c52a44998aea009a1bbcb7f0dba2f72183c75106ee0f2c45c859f08f20c1a247c167019218b2240d10908eb0a8c163867488a71e4c5f9441ba2a22a02209c413172d0fce15b8c7a87c3460431643d78f262e221e0ca6b0d8629ea1d3c72f103a331a1bcc2e3018e059a183c64b0d82176c013429d828e16a42ba862d019e206206cc2bb0d4a195c24988b90b421202005c2b7001502661068098806322fc095402f805e00c406c8a030daa4a2c517427985960b24545425f8e3a1f4440184dc81b303640188a2b04821b4451741d9876e2f4a06cc02f0d9200c4517869d0d9a28b41fb82b91afe01ec4e3914513e2362c132814d05a2085c4f88a2501f2013e07680d8806300c40ec804f005e4a2c1e083b3101e1b545fd404f805e1b240ec80310766200c36a8a3a8063013c01881d90652089e11386dd0da22842113ca570daa283210fc7931475076609b804e82c7058c56386db15f9058e36a86cd158900c6027802f026e1b240188a3b142212f40b14031805e013c01881370daa12fc0ec870a80630b7c05d8c8d0216042409b86c90062275450884750e7d00c636a870b138600c4293404f805e013c10f89ab0daa1b744de86c91371087e027802f04820b6433b89bd0d560ae434e84bf0da20bc44dc826504de0bf41fb82ed135209e44d98d8b05a203b410b814d01b306a4796404f805e4a2c260802f01b2013c3108a570dba0f0450882d91afe0fec0e1c7e91489013e260804f1422058e36d8a59005e0fdc4ea82ed06f212643bf871d0fa20f5a027c02f06f2130424c804f13aa025c3bf87210e3a1e743e884dd02c635fc413416393aa29642c8878f1475013e16c819d0a3a035c15b8a5904ca09bc15989ff059e085c37d8a4508d2002404780c1024a03ac659871b02c6471403b8759044e097a004c26f056e0b6414b8009225e1cdc02781c30026193410f40d9805e1a7436a82d70da203643108a0d057235fc16c8a4105e20fec13289fb042e07843e982ab1a2e18fc38d86b5220e1d8423c80ad0332029c0fa829d0ac607ea06cc6d5098200bc20d80d90e16270c40181d985da12643bf871d0fa23d0426e40d9805e1b3403d80d9076628e44e482b91afe45141328821224e0c1a06cc02f00f6126426086cd091e137422c827901b20ae46c586450572451467480ad0202029c1d385a50b321dcc2298711238a1ad40ec868902ed0e9e93d8ff90cfe1c42183c2af13e628c410b80ed24f1036626086cd005e0b6403d82790932123c26e869d084a21dc51c80970efe0d8c3c9871b0e421da42c391070f421e7467480ad0f5e1eec02f80d9014e02a41f9833d060e0e9c27b85c507c218940fd862f0ae615d41d2427993a635fc13c448f8fa21c7403d877f13a627046bf87468837106c1fb870a8837067436684c109320b6406b82b70a3a28e403d83b313fa123c3d284dd08b21ef438d87971a2e12846d0879b1486023c0738303009e1cdc20d867f23621c423dec2d7220e205c67480ad0202029c8d180eb0b8a471411386be8f4b0b640ce87cf0fa2441c38e80ad0942029c0478cb3001e1cda3d1c77f13a11db61f48f328e8f345c4e546e1816e02e400e46b98dc21b5436d8a9a8a3b0ae48a282d9033a0f2c2d68d010b5a1ae21ebc82709b90ea63b6874683770b340b28db8805f06ec120802f13ba00bc1d489eb0da2279a1d4c02f13d612fc0dd83a9105635fc01789db13ae20c44f043a9805e1ef20f5c77f077a1e92017c49d037609040f5802f145d07ae0dd8241037607ac09b802f137a35fc41387ff06f30ef45104311a20e207a0f5c1eb005e06ec1208a2e83d706ec12081eb0c4106f63bf809703790b5615885910d361dfc04b871b0e4230cc3b0873d245107ae0dd824103d604dc33b41eb837609040178a5903d62754128c59105621dfc04b87210e7a4a220f5c69b05a6130409481bb048200bc15b82d5188e09bc1fd828905160acc51d881f03d60d8c1d980ab01c21ca439691070b8a1c7440686f90f9e15040c983a909ba288406880c904a20d2c71242d584820adc34d89ff042e0ab40f5c2d3098204a451d881f06c60ecc05587290e5a441c3cc86eb0df21f3c0cc83a909ba288419e837924861eba0c9c2b31fd20ff4073808f048e35740e840e189820f5a017c02f0da228ac01782d50d3a06ec0708d7f10560c444e38a2513e2066c1548217032503863668a2d005f1b440dd81eb026e00bc25f8a3701c226e213cc9c1139620c44e241eb837609e425f8137062220ac0f582d50d3a14740cd877f055e1c6c8838761042e) (ReplayFast.packedGroup 6 0x26dc16982b705ba090463d8a471542044460b826510020bcc6de405b93ca00fc01d804f026e26dc02d8be913f1016e1898a3f1a2e016c38d404f807e0224027815180f627e20a5c30906f5013e514804f139e29442c884a5012e1dfc390879d146a0d8c13b837c809f00fc09b8089007e00ec15c91450442273c4db847d1b16294c167814d042e1a746bf8a3f04ca0bf40274089807e02244e789e5033600fc51482d302a227e415a826f07f631ec1448a53012e1dfc157869d09961c6c3909107102e1d8439e8ce9015a052c12c8a510d7e16440ef81bc82a30aa40cd81ff029a025c640877e807f00ec5058151007e0fdc58d8ca714a100fe0a88a0b145200ec4e783230a4a294c01f89f9076a0c2a01fc52514a60c2c10b82670a4a294c34e82a3058a1dfc2a3871b0352205c3b08a3f03320bb401f8d91148d0c8e4e78a0b145226dc1918a530d9e29441ca89f9076b124c3308587147e025c3bf8721146a1e741b1856b14350e5650589cf136e0c8c5298a290076085c133869d136e0b143bf85470e3606a48838a3f19d20bb4550432382a228a401d86c9148e1914400430b8d9e29420a8ca0b145200ec4f2815114a20c2c18a89cf194e0c8c14e89f8864728d41b18329148e28d426181470b5215d479586651fe21714247862d02020ebc50d8779064e11943af43158b221922185ca0b054e26dc4f28a3522fa441c3b78a0b058e337c3f542e586de09de1d88a1a82a3282c514803b04ee0b1c10081510f06101c4fc41b7894e025c0db854684ef273c5f4873b079627e40f0c4b9147d0546529815113f20bdc24941518402099c10b82e480b7441c8be8a34807700ec02d8a4f145205446bf8a3f04ee279416c813707f626dc4fc8d1703c20b3c6e08a350e36291c264823b220e4a2c4e7812f014e144213bc137149e0c2c4db423b894e163c04b877f241e0c520a8c05b1416293c01d823b027a03fc15f80e91e563fc405f8565147e19bc4fc91ed1a96165205fcff11e5604646298151017d08ee02d8a29149e273c2c784a7083103fe3698a5280b704ec02d40f79b8226e202dc03b00b603dc5158a0d13a203fc0a789fb058a099c3d185470e36080488389e702724a2c4dc8801149105e610084e281ff03dc4e88a0d1456295c0a789fb05961d2207bc17901ee270c501827b13b103de0bc80f7138e27740a789f10da628bc13384750ee21c7468b8a2501d2089402586c681ef05e40a780ff137e270410482c70542459c13382eb0ee21c7407b8d1701ce1c3c0748655044a11b420f86c70ef6060207fc17904f6163c4ef80ff0fcd084e4f089d71b82278a0bcc1791406270c2c784a70efe025c390879d062a28120bcc179029e27c409c89af0da628bc94582e11d6a13845134179829e04e43698179041e26944e089d525160b844e684e11d6905e63698139029e05e44d289c113aa4a2c0f3c4e3139905e609c814f0b1e0a8c0bc81bd235609da0bcc2a3029e12bc164817905d609940f3928125160b842f08eb5028a194c297869908da03e432282a305920bac37d8d9718d5079e2c786d3094e1dfc04b87210f3a0c5451d41799bb61dc207fc721094e025c1b183b523f9016e01d80ff00b628344f382c7040a053c92d865513f6290413682a1078d047e09c89bc80b700ec0a7925b0caa016c31f8a25140616544f8410fa2fa288a07fc03b057e12bc35a863f01fe28340a780e913f609b43e940ff80760afc109805b14061b4c517407fa15a437c1ab8e9a80b700ec21984af057e03a489a86b50a6a0c6c07f84af0476016c257823b057e44d435a85e9077e01fc062810f0bce15740f386f0821f12bc15f86b5047617a403f80e9029e03e489a810f09d2047c0bc844f0ad2079c41487e282f303e42c583950c2a0ba47af8117940e03b44f6410f899a148c91b810f0c06115a03fc07f023e1a1c195856902f1016e27380d1019217ac2f4805b0aba156c34986f10b92372c827833d20b5016e02d8569022e180c30a90f31d620d5c85f41178de217246e5907306aa413a07fc139095e08ec15f80e9029e44d435a8535033a0c8c08b85e9077e1da406280cb039645e42fa870503f203fc2b08697072a11ac088858b0c2a0ba487590c91f2e10e4504458b8b16414c19f90608ed301fc235868706561c462b0833503f202e48af407f8f8e180c388855d0aae156c3c2807f21611c463e386150c06016c2b090e68bd328043698a20822f0afc25786b50c7e139c06880c90e221d1c02d855d0bd1016e0248f0700b6185408b8e8e8e8f158439fd1c503f11c465008a170b2a27ba378c9d90da627aa2e4c5cb0b9228ea349c20704222762300c00f0179162e82386010c26413c2ab904a886700ec15f84af0d6a18fc3788213029e03a40ab84330a4e09144d585951365149e5028595146110ce4d4824513e5055e4ec89d70b2a2782044c137136d00ee0ab8a5114521294527858b00761b2c5298089139e106604b877f0e421e7418a8a348113090452382dd149e0adc09b83fb05e226dc4fc8265098e200410b8a350e5a1cc46838363076a184437c866508660224035430b848a28d20abc13b0077149c8bd803b02ae19d40ab8a0d14060c2c159858b094a1a6c9458a0514120d8c1da84c910021ca43cc880d0ece495c65083d907b60c0c31f8a070956)) (q (ReplayFast.packedGroup 6 0x311c1d8811f141102a61348217025e18ec504851f140d02562db92530152025451640a981521b3c05484a50d360f5405681390b6e494c51d89bd06c60b2426481290576052c0958c470c9e086c526810710023fa439480e70ece091c1ec83db153a14f43428155895610720a5c9bd147615045108c470762047c526412984d626f4252869b07aa494c4ff8271042e18ec29e846d0a3e29340888d07020e20047c58729084e1d9a054c3d5015a04e42db925314b226ec13580a9025217140958c47149605061d38800825326ec51c8541143e311c1d88a4b023f04140888107064e3e4a054c9fd04e204bc525846b0a3e290c07c814101da45d47a48f47143e0d3c7a1403f800a00ec011803f1406288c054862e815b15d42d4862c8153494c51682a713ba024e2df917c80b70b1c2c2403f800a00ec011803f0cea016c50889d9099628141b185d106de0ec4500405b8cea494c50782b307aa276402d8a0502aa161c2d4859d0286051405682891d6900fe002803b0046494c054809324a6043c13582cb007d043e36789e8807f494c367803e81530f54054811f24a6016c0aa85a90b3a050c0878147028a0a9c0a589a71362193c6238a9d040a0b1c13589b507b20bac26186fd0c2102a61ea80a904d627ac1028179054e0b240948192815305e402d81550b5216740a180a9028a277c0148eb50992186c1448d2502ae193c6238a9d13c60f6440087310c21055e1388d3702ad055602d86290c5a175c2ba8145004e3ad4144827f051634940e6871902aa193c54e80df08f6091c346922e8153133c393805b02f20a9c09485870b5216740a1814500523ad40548289188e02b40888a33020e08146de419385d60c443b741798592494c4f482a5040a28e433c917c829716742d4805b028e05140a189a923563ad410b82890c7634944d9410f94b2051c4dd40a9854e02a437982c9054e1a6c0949253015227fc10b863b0a7a147c40f8a4d020e0bcc27140a98b3a16a42c386a5099e016c0a291b302860a2469280ad015227ca056c4a50d360d8c264917d0e5220343b386af07b218fc31e40a994621904293403f854a0814175803f0edd024e367867e8047001401d80230b6e02a45018a2f012602a450185b7027209e41ea80ad02a22892056c14f13e2271c1518d170e3a1dc41058d62815304e41ea85b70152270c4d580ad141e12942c8877f012e1c843928c330f3a043c50240ad8b6e284409c89ab09961a741ea84af07f21dfc504872502a228145648a06815316dc05489d5015a1b3c4e941058e220cc2056c0a907aa12bc0a783f9138227340568151139502b62db89d502722694265869d07b6345c39284f5139102a608281790d9e0b2c34e813910ee26ec253877f012e132c38d87210e4a441c40b879d19d202b4080805f032611ec23c84ab148628e427a836301520f6c1ef83dd149611ac22886650d7e173c2e6839f0295064e05381391376132c253869d07aa16dc1fc8a4b14720d8c23b83db086e10d4214853d0d7e11b42e2839f218e0cd40fc4179820a0b2c09c84af029e0fe40bc8749135105e60a782cb0d3a0f5426584a70efe1c943a489f313ee0d8c0a8847707b627d20a8c46d0af104be10b8608820b04e41ea85b7137a129c3bf80970e421c943ce8815020a29642c887151476043e31f836309920dfc308830307ea14f42368ffc820b16dc3bf871b220e04e44de82c907aa12bc51d84c9025e029c082874913fd041615e86b5226a197c328812b013618ac2ae81f881271b3c516405b8bb60bd2011c0050076008c02d8093140602563678a2e812700ec002802300b6025402d8251012502564ec86cf13d5024e4e186cf13a9016e09c869b00b6280c4e389dd135e043c397813f0156288a02dc05b137e1f9c4d385910e36025c8838c33100218fc4f186c108d607f433886230bae0a2434786ef0931016e02d84cf062a269404989cd0d8211ac33883f90b8a272423d8363099245f4055844d0e5a0c942754093854e0b1c10286791001016e4e1805b1355008e0028139000a00ec0118a0f13a627a451689bb05920226100826b0a8d008e08280231406271c4ee89af145e080404a4023829e008c4d589a5137a269c4d48811033608040494023829e008c4ec89bf13ae0b243a44023829e02244ff89ed1382080401189f28113022410282a105a609b4175876f0ee2441c38e917d104104160a784af051e0fe40828a03138e27744d789f102f2289a082c105135626944d389a9058a1daa082c21302a204145038dc1141105464f989ef13ee0d8c05583b10fa904160828201139637044e6410585a6101c0f340958046288a049c69d036d02264e1805b8efe1c6c883804fa2fa281201fd10722fa28e2002c03b145200fc02780050a3a29442528151026e26dc0058a53056e451413282d7146a13241598199042e18ec51f84690f7a002438d87cc800b00fc09b89e5136e0b4c514805b14a2129401f804f056e21a404489f904de10b41fd8a5305120a2c15984cb146a0d8c8be85d101560984394872d06de1c7440686f9076204940918193075a02540498105000902264f2869b055a085c0448a53136e132c51a83630ba20b920ccc9b70996085c156869b148e2a8440086671fd21ca4683871d101a1bac11684a118160664921408993ca) (ReplayFast.packedGroup 6 0x101460342f782a61b5c5fa42f3847a289a049c0790126049c17b8241005e0c240178fe5074e209c3dd86cd05e50e9e24e87bb06fe0e5651d86cd14710dfe260917d076e118a184c4b107c609bc32e84691d920c24380902c85ef00bc120823d0c4108d60ff81ec812701e4093804b012600bc11e824104de0ad41fd8289072a26f411a845906fe1e4432e8a6485eb18a431582e58ae6021a11ac6cd097e12745318a89151a174417a4093805e08f4120864680f3049c04982e5141201e411a82bd0cae2fa435982f7139901e6049807905ca28241d386db17bd0e9e3c186d517c10b9603c802e82df3f740b7407980f208f4154ca09046b1b6c525407980f2024c09382e50db6303c3f98c0f046a0aa2172cc0f05a60b942488309015645f40b1872d0e8a0e7a11ac2bb248a028c40c8234873f066c0ff926c8553311c3388623050a17142eb80270aea248c13282a913a50b966238623050a021c2eb80270aea0f4c31640798126049c0258c0f00f229f436d8a9280f3303c35c8c4703fa19c4311828506fa01e42e285d708b20b9432d80270aea1a441328395073e1b6c53182a9855206ea1cfc7fd14f229dc52d82f5876e0bd40dd4395851609fc922437f935a11844d9437d988e19c431182850bae196c01385750d1d0a962f785570c59024e093804b06fa2924017823d06fe283436d82a501262fe21bfc41b0db62a5a1bec6dd06fa104c53e823d082a0dda1bec02f0dae1b7411e8a0e85cb126c24b8a8e80f3134433885fb08d20b9403c9146866f116c19b437b859e0cde08382388623175c32d412793ae012c18b82b504de269c09389e7105627a43668c7b13d5049e36b86d113d227ac6578d7f048211e44f0831113c6049c1ed82cf020e10fa18bc04b101102261e98316809704dc025808913b1012e09b804b011227b2173cb690d9a2d9a14ec1030ff2312a0e0c9ff0d9a27f205fc6811a4a11ba025c1c1011204dc02580bf141e0a7419b404b826e270c0258a0f0dae28340a38ff10aea171416681651b721d0c38e877f14060f4c173437581a233921b7c7a314550d8e50783378dae2832192c45b08be2dba0e0c089093a0c943308137195e124c25a8587005e280c11381c1141228445038be907b61a744e18097140a0ecc2f94325826e1e7a191c817198d0b5e3688a40812b116c522408981120b5c4eb408985ae0c8c19286dd0db627f44f889fb058e025404489c0864b0c8c16b83250dba083c4fd432586460b5c36e86db06162d9a191c2d70daa27fa18bc0a30b5e389c37142d785ae1b544f583170dba279a18bc7830db627a2078c21901e2038c3e1431193c2116c4f142d785ae0c4405f831100971e0c15e86570d663fc4655804a862b12dc1f7431186220c4e36e86db14a90c4614e86db06160b1c4e9820504d6151c516430b87a6051c2ba82e78b4e18b216bc7f305ce1b5416b822686130aec2d783d3248a08ac316819f0ae617ba17ec6d50db62daa17ac3a909b90bce2308a4285cb197465e42d78f062fa411e849313d6275417b8a2e85ab0f4c05185af0b2e1b8a0cac7bf02f6065476642cb87a63502159c21702ca20040838cd481330264569812485531d143ba847485430e448b78317098909b6136827984f21ec403f4279869e0d6c1ae8e8084ef3a6c6eb83491d1509b678a8e9884b33a9c878818320550956008860084a3036c8cc40bf97d202fa11ac28b04a908c62af80268437003c07a41e1857e1a8c17184d51e56167c2d0819f0c7203040e840ff81fe0a4c00240ff81fe078415e8b23000906f6154819b0379084e1368374841f12d42d586b10c962c8c13f87630ea20514639802683c303fc0f08fe5000907864fc8a0b01fe001425a85ab1fce0784358409b8b32169404d87730ed9082625a85ab07a61d8c28786b0835b01840d640ff81fe293a0dac2cf04a103fe0da813701fe282a0dac9cf036a04f415c89f91afe28fc07c8d8b1b61079e16c84f0836b08f4002412188e210f207fca4f139e03fc0028159000a12d465782a50242001410789e513f226dc163826705d61dc438e8d1703a628fa0d6c39107260c641b4801c8243001425a8caf0da606d40d682a516ca0b24107821704ce0bac3b8871d0242345c07385c317fd06d600284b5195e06b4369820f1806138c5b241ad84124a2c10482c9000a12d410782a5195e079c0fe821b04fe0bac07487711aae084a090c7530e3a048c0908231046a11cc0da81ad0e05094605585cb07da49bc8d74209800a12d41528caf000a08240ac821a8413083c164800505d61dbc104815985c21d8c1288159050209640a48571004d0966325844a84a314142f185928437099c0f34209a20e20041044213964a054c5f542099652054c5f841e795fe054c5a941df8522086c19b41d5a44e03b468541cd8e8206ea0dec5d10dfd06de240917c83531de460d922683330b842aa847924fe1b142f0859e8327025c56041799472292c4dd822f13d1055e04b89c88297052c26c8a0c8297082410189c2823f177c13a866f11bd02a626183630762108204ac7510b3e3caa01fd22707b60752011c66714950016011813b000900ee0cd82d48047001401d8023007e02545019253141e16dc50883d5027226ac05680a913da047c2e2812b188e04a60a08a08823f28144d585411402)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca438e831707fa05940ab8f77076607fc4e3421f85a60aca0f5c49d0976025626e845f13de37cc04a41e5934a26bc4d88223137502763e787d1220e1c74400809c83b31a2c346844b0585047e08f82ba838728bc3668a2c8247187c341806a812b025450941018c5218b42eb8498812b287c4e288ad13b61a6c04b8217059a066c0ff8ffe803f04d409186d50202007c04a8fe70e7608942c38a2f043e275204ac1230daa040400f84bb012a0ebc0e14095812a12740ec84b50b560824358863f03ca29143618b57024e012c1bf8a7483cb2ef43618b4883b302540d484bb03ca07ac1de81d883d72ebc1d98bb283cb127426e87d10e3a440c38f81e5169e071c55a41e588fe0a5c57541238202048c7f38a030e76270c11285870f2628120e3c49d03d5048e0808123096a16ac358829307a608243b1815b0c7e127419281e507b6071c597812700962ccc1bf83c083cb2cd455e8b6f170e0edc7e54123893a040400f84bb064a048c1fb83cb0c7e200c26e87cf0fa21e8438e87b30e9e1d341c6825f170e17440f2425f87b6345c2008305166107965c380a916f9048e19284bb04be048a0d4c3f7057d05e617e87b48203007c189403f82f200fc1db8308807f0f4c1658fca803f211c00f803f0f0611f4183820f060204048d589a5135e269c162864282030a3c107830708fa3cac0a386650b4a15d4247810103ca27744f081a9137d079637a877904021d6c6ab89ca807f0c2c00f86db07f2008c24e83a9055612ec516836913d23cac7f886650b8a28e41d98267042e00fc26e81db88be287a01fc2c70f9e1f643d087590dfa0eac45381db05d5007e0f286ab0d7617c425d84250f0611f4183820f051e1b7c50180f9140a208c41f89ab140e0c044e1801f028e03b401f85190aea1a7c3508cd71996152424f41e583ca0c2e185836883cb0fe401183a90556127450189d9141e1a6c5028217059a079450043f98a4a0da21d4c04b0751007e00f8f2a8243117c09043f58f9e1f44883871d22fa0e3208fc1a3023d07961d984bb08be1e2419387a10ec202a40f28780875329ac36d8a72866f0ea41e6833713c1048625d83b7064e048411c43ef9f063dcc0b881871efa3dac71b43df93d228e419089d287bb19bc63943d9826a27ec6e08a40879b27741d989de8603008c02589a8857f0afc5f485ad06020f2c45c862d0a0e34042b98786878f0b441668b0a854b0f4c2d782a504550efe2d786e30596028c7e241df851e077a1dac02f144d06b625881ac82a33f9c0a843b1848a45ea1bac04106e90e7e166839e84f3116413c42cb85aa0b2a1d6c589000908de04f823687531fdc00243a78cda1db21d1c4fb0bf9008e110802280f3088403c425b95622acc55686d104b62ad2066c0cd02d9019e0338dc703661122033cff500ce41aa1ccc189030e3a6a1c6c1271a2e2c0213ac3d30bbe09d433582f48577177c48980d90a5a164a091c123157a345c55341238efe048c5be80ed16610a5e38e877f0daa2f6a0efcff1074615fc11240d98bbe18a2046c2e101b1007635282e115f20aec051801d052e18da00ec2bb033a028c046823703a20fac0ef801c86f30f34521436993761b6c4d54363949a1b545044317945a1dfc4e942bd936a117c4d64247874a43fa121c9b308b626d209ac221004604d403d8808834311a434a40b78dba280c4e184ef140902764d7877f134902360d080b706d2027404641df8172077a0a4d1010bc904d61108023026a01ec0a4852507ee0c4a0a4c221004604d403d82df044e03641224135826a1984110802306c605220bcc7e50db61b545e74149826e04d43308244826b088401182df017604dc18b802f0292149418982bd0cae1ad424984790b4a04d40ef8178829304dc05d802f05be091411382bd0926059c7f88f2b14ba052412385390e1a460c12143178442008c18b823d06c704dc2928312862f08f409b824486271c2c3f78a108613124436d86d517f90be62588bab09160e341f2808685af0d1c86941698d0e0922059c0bb05be32340858109016601840b441f583f207d42ab83a4855f383453240a181a2032c050925e82f31c348c1815d0495028605080d102f100c622d845f142d005e16f8119033a1fb415d8031002d055e0ab8a2284e7011438b4263834607ea091c2af093a048a123c29106f1031e14880c6846f067415d8d5282f3011c1c7416983423472011c079024e012c18b82f90045039e52186cd1489008e0b4882b06120b4c13782b507f60a24011845f0f75008e08384bb0046197412380e71fd210940bc8a588047200488387cf093a12ec26e872b0dee1ca408380230d9a29141ed857d0a020e6451d4023884a2964521802318cd05a63108d7f02d2116c16b809482d31884137830907f60a2411b80e7093a2004394871d024609cc395875d020e35fc679842502220b4c11c816902ca3ddc13186190cce295a184c677137a20ac24642f9885a0c5a17bc0ab146d09161898362812726ac4dc86d9137501e603c8093048a20ac216827b8806292a122c127009601e4049824504f50bce52486d7149509161228309048a10b417b4245936a0bcc524824514650bce1498a2684f7049c04982f3149209ec4e642f78dae0be2179c04b024e01e404989b505e60c2436b82f715dd0c2615a8c050d9a) (ReplayFast.packedGroup 6 0xc40938a7116aa03845a68293013d00c600f802303fa09fc07482850b8a0ca494580250dba00540188293096a1ad431f89b90b2a02745934031805e008a012c015044e00940118009251601e44f64025804a005411340258442008c00f928b065207f413f80e9093a045c6d0871b220e26ac02789d88047007c00a80090a2a008c01286dd16be01e4249823d011a161c1bb845315d900960118009002a145400f8b3700f2124c11e808d0b0e0ddc1eb8abe8047002400a822100461b7452440238012005428a801f172a008c0ac829316062e2455f85cb0406012c0f68a7c804700540048b950a2a007c1bb8023160606645c4823b157d008e2d981e10b71007e1228015804a0054104802f0045005600a8009003e00bc09a82d502c600fc0bc4025802a002403c80250daa27fc01286d5004600bc00a831305da198c31f87aa804b2764004807913da00541e3800900f2008c01782d506260bb4591829f14221a7424e8217022e368438d87610336270a011c009002a0d8a00fc3f1067100560048015251611f41544015801201e400f8307041e005450482c5076a27344f1864304ce27da00fc00900f2007c0178329050a0b542e280230db60f7c1b44023935628144e1823513b1007e00482a8802b188c0fe828904fe0e9c04d8d990f510046156803080130054008802505b20fec00f86d113fe007c0088025026e0b6400a8009004635fc31040238da2008c15c82f104ca01144de40238dae008c323401f8012007c012c0150012089a00ac01500220b841fd80b7004a002402e8159033227c44e0823b13e502de0128009026a27ea012c0110012127400a8137003e02dc6bf8159033200946e08a31144a08ec4e540b7802a04dc004801f0dae1ee424e82cf020e28e41dd81db0471008e6e08a42803f04dc4dc82cf020e200451b872b0dee048450e40158022002400a824502b2066405b4015893a004400484bb002a05640cc8a2b075a27441b78a370f261c742c387d1044a137422d8a40802300440118009003e02a64fd86d113fd007e00f8011015202fc3688d7f148a04dc6e089bc817f007c0548d7f0012007c520813701ed02b617386d70da22daa054c0090c420046008801f001202a46bf849d024e0b3401189fb060227d4083845b04720eec4f940a98022008c004805d93f61b5c4fe4011803e002402e8011015235fc4d38dc113c102a64f386d713d1004602e801f05ba00240548d7f182e008c07c8011137226cc103816501da3cda054c05d001202a436b8011137502a600889b880bb04dc00f403183fe05340cd869b059a085c13492750d5a08ca00fc0310dba1b44508801500621b7400480a9084a135c4ec80ad0b82017400f89aa815b270c0a58a05036a26aa054c0150062008c004842503c2012e795866f1fe21b7401184d7016e077c8f684b500ba03e408b86b10cfa19ec7b186071ec100c600a80090152089c01885c11012012c16281d313ce052c4e88407145500c601883d9137100c624e84bb00963cac7f8866f1482116c68b80310e3a18fc3e884dd23da1ac425a858881530024506409f86422ac204ecbed06422ba2018c45b0d85007e24e84bb003e08f401883bb07ea1372018cb871b822cca00fc80b06f500560048244802309a410f400b856e0f4c92280a30b5e0e840cf8b190c5a0bc417f82a4801304d400f84bb001204dc6bf849d0016147418383cb035218fc1d7803109ba1f3c883880106021b0c4d9400b803e00247f2849d1afe04dc005801103ce0994012804513ea02fc22d8014808b37040978a44804b10944d7824313620ecc00ac4bb013a1372008c01f001204dc0058fe51afe0044093830113fe27d416681070cce1392008c011055626944d781e51366085c13481d4801710940888fe51afe0ae41d1847d004a05ac1328d8b04be0b3c083833702ca087c7bb81ff1381002600f800b008a04dc16a849d0386070433b82ab020e370440080e70e521c74092808f002a04dc33b82cf01ae0e5400483b30fc1011600584bb008a0f4c0e180950f76117c0e34045801602541ca81c1008a05341658090812b275436689d281230e540b683b70f7501160e081c30766011436689d3029a1e4c0b6858707c1011652c822313a9005633b81c1002309a4097821f13d5002e00f84bb084a127400a800b07e604dc16a8011075e048c02286250b8a02443e784dd08be0af450989db01c22852048d1070f4220044d789b1015226b2022c5a90b3a18740a2806a8023007c09b800b015a02540af8011001e027c0228090812b0b5400f83a3084a002c0b583f304ca04dc04a845f03d60af204ac2650976025440091070f9e13741e6821f017f27cc1d989f0812b26bc4d889a7076605dc0b2868d2045005624e801f05ba12ec00a813704ea047c1d7809d09ba117c50989c5142a22b43c94015893a007c25d8015075e0f4c09b809d0129005600f83a3026e055c165842502220e8c0b5849d09ae061426d825f10021cac3ae8107074604040b582dd084a00541f78c7b053a0a0405f4101810e040200ac26502d60b3c08383ef03b21a3410a8f7504ba05c400a425f934a269c0f2829a830b05ac25d816d03ca200488387cf09ba117c0c281eb93de087c4ed41e5860205344d24157884a04440b5809d03ca07ac1e68801020e)) (q (ReplayFast.packedGroup 6 0x7d41f28d2507121a0417c403b823e010c208840b0705005e09c846f002d00d60cc9212802f1c348db870d229e011408f9183027206fc05f914f008a04dc00185250aea005c90980ed0811005e16f80bb018e005c1418cc0802f06fc05f80170e1a328c0df80bf01760b7c660829905061c340638019002e453c760803507a604340df80bf07a6011408c8133019e079412584ed02ba3eac02484fb218a0654074820b0075079632e8314806b011406980350dda092c344811e806b00d446c81938086011204bc40b0f2901160228097140102b63e48696812f04ec05640458326011404b81e513b600144d68293138a054c50a4193832601160f58a21015a011423681e6808b28740f280ad007e276c50f80050d36022409c89c5142a01144d642038ce21d5422841ed88d6079a0f2c0ad03da16dc0f28159000907b60f58a20835316bc0d441eb8da6287401f86cf143d054623d91ce807f1aac0e683d5007e0544314403f807e000a076c0e101da04820a8c5ab000900fe0f684af03d60544274803f000907b60f6861b0d0e1fea0f6c1ed0cc600120f6c1eb0c96194c3459253029e1c8c14a829c83d70f5400141e7800a12b41e8922e83cb28740c9c6d9143d05be7fd8dce808b45f43978044821b0dac2c18262812b0c7c223831c808301040f2912b00ee15a42b38563023e0434269844d08f613a43158094821b0434071844d099a02b2020c1e500821cd426991b1236d039e2ff81930c261834838404180ee0d948e281e5100a482c8628f6b02de44ac23d80e3021a010409b82708083020c0208047046e04dc09c838f01ce000c4428627017d05be0f2832909a201dc08680e3251605ba0f2c3350222079c0f2809683cf44ac03b842306ca18ac05f41e5a2563b0408f402b8bda14ec015840d06ce0c7a0f1d24b0095078636c80be82bf345c409842a81d3057c07441df9f761ab47df409f854e0ac404f41cd800602da080ca5d0201071e72985131c45070e3a38fea823f047c0e381c3039a3a320edc0790785076683c9083068239c20eac5b106e1074e0e9907920f60d6c83e41d383a642341a8909483a70d541a7908e83a3133423585088307060c81081751fc1060e0c781831f4107360e383451d49071e08f81c306b60d0c74741c386be0d7416b411f84ee375c1b0834b2191025604b8094816b283c4f68641140d00e601c91b68087047c19580b50085047e195811f06a60cec747411f9d020d1c851409b858a026c169811e83830cc43ab8561005106fe00185f1026e0ec20dcc0b70d960322073c0030be21b9a04bc1390006025c36c813701cd06d627d8cc28293454c0a441a9879e18b20cfc123015604d20ccc5310a6e18b20c9c60b0bfe181430b90f6830b028c1c88ffb21dd05e627f810082c7028c2d783d3072103fe2a283308007000c07f4005800600120afc0030325055e0018aa08297000c66f4135800626da097c003139d049e0018aa4824b000c533412380062792090c003147d047e0018a7e81ef000c50540e980062e02073c00316e5038600189f881af000c52340c98006294a05fc003149d02de0018a50815b000c50d40a980062982050c00315c1027e0018ac0813b000c1e4409b80062c1204cc0031469025e0018bc8812b000c5e34091833a35ac88b408d895a142a03fc12b074a07ea03cc6a70d52009a035c165020e3dda027c04f00bb0b8475a404f8a7e4a02025c27f1e150116055813e807f16ac33187dd09462c6201dc00315ed00c61368279006201fc1a990b680630d7c6e9402f849a1cfa012c2ad0d36085c13e83ec8047021c01385750c4d007e051830e803b028c0ce82b703a2168c0e583eb003a0b740a286c50e6e343423c8485001e0e3c0648cb2802b08a40574009818a02ba001c0250046007c00a8009006200bc0258137026a02b435582b91afe000c14984b51b161adc17886b500760b6402281270d0e0a747b592770ad21f5c611803f04b602ac0ff804914d9012e00a8031004a007c13780a8807f2d5c3688b548063007c0128015006235fc011802f057212d435a863f04d200fa022c6730d2e304c2ad8f252416028201fc2171a0a29043688a448077209436888268063009400f8620804b007c00a8023005e3f9409a81c1026a008c01782cb00460054017813505aa3f941e9801f012a05340484023803e00240118a4d0da22922011c01f002a00240118fe5026e35fc54a882b147a289c4fb88311431008e004827b003f00540048241003e008c01282b9026e056411e800305261adc337858700d617140188b5f155a049c537815316a100c64f189cd03fe066c155814d0372073439c40258012005412082f30047005400f82dd048200241d183d3026e09d41fd810105aa19ac6a0806b182e17140118aad024e29bc11a8b508047278c18689cc803f00541208009003e0bcc6bf8137093a289c51e89b5149204d44fb8d170e36441c01189cd033211044f140238556025c2c78098803f005416e824100120fec51389f70556007c6bf8307147a06fc4e6401f802a090416e83fb001227dc5198a4b026e26d400f89e31636088c4e6401f859e1a6c10b82ab146600ec8be80e1139a1ca439585c507e61bac3ae806b04ca19940f14015802a089c01286dd0046007c00a800925160a1419480790b8a) (ReplayFast.packedGroup 6 0x1444d589a5136a269c4d882a30402066c03b89a7058e1c9c0b2805b203a1fd40f4401d899e00141e884310276014408882930112028c0c285a30b6a05140148eb504fe0a2c0e58ffb017a47b41c3856303260314049801d02ce0a1c10389d90db227a200ec01d05ee279a00ec01f003a27a200fc01d0db2276200ec0ab040e01ac5194003828e032400e812f0202048c0cd813500a2035c00180b702b60b741fd801f01c1056e0ad80f6803f02640cf801e82b7048c100813500a2035c04c811102ae067c77b927700d50406002827500c100760648005052602dc00e827f05160b7407b924503c100760028101017e0a4c05b801d076104060b186e307ba0f4c0808d0c828f032409c800505c606fc05f814707ba0f4c0bc40c982b626f409c80c882b700140ad89d5019212b41e880a30346295c2d7822b03520e4c2ab8367077e17ba0d1c0911422056c4ea8005052613da0a5c2a30295056e0488a1104160a8c164832d000a03240488a11009e296436c8a570b7a2934243876e814b07fc0d1409182760322041c6d3140901fe36989d8809f000c0598083012200143b180b30526056c01f81b9038208440dd804f04d601fc0528165168107064fd821313a106ee002876301660a4c0ad821100121b4c4ea814d13fd06e650689c313da08340d141b39492150c50441a3829a0022025c04b224105567f68eff02a9067674480cf1d2d05fe85a90d101d23a8a08ace95019e3a8207fc3db05dd03460688e63021a414a068c0eb02323982004c0d11f5e068c71d80091f6e05fc7cd810d033903460d18e3b00123edc0638fb90d0600240d98f690dd23f040d18e3b1f6e031c7dc80451f6214c40688fb30ab604640b683c515ba1a243a58fbd1f763efc07f803f0a9a15ec29086ad0c621af44ce811481a3068c0688e3a836706cc7dc81a31c7600247db810d226e3eca0d9c1a31c7600240638fb6834700247db81a31f6603ac0d941b1899a11120d1c1b300123edc01283971f710346004810d1f6d0026068800918c600247dc80d11c76018c0ced1c51f6503460048fb901a205b408f80ef1f6249047d94009833a3ecc0d18e3b037206c40b680cf1f6202ec23380088373068c71d80d10d1a068c71d819d1f6605b40678fb1237a3efc3e08f2d1f5e092411680e0836703440b641b18346034471d41a38d0e068c0d8816d033a3ecc0748fb1000a0e1400181df016d068e0d181b1833a04247d941a5801e484a0d1c4e702d906762e98f690d1a1a047d782571f81065634382ae82d7132408983db020e01dc28b83ec82cf28dc5249237020e01dc77c415d833244720a7c2b707f60a2c9228004819b1a6434b80cd0c55052e0838b0700b503363198230812b011c04a406781de038c8594049819a019c075804882870a2c13f81e2827b415c81081711fc101161ab8044826f0d64022413386aa0112093c3b9008904961a98044823f0d44022411986ba0112089c45d008904361a5804482170d240224109868e0112077c345008903ae1a1804481d30d0402240e3867e011206dc33d0089033e19d8044818f0d8402240c386be0112012c35b0089007e16780248017007c00540bd80a2070205dc531231902ce0a7800281530ab43db40a5937e275c10989d88143006c10d409f80263442028c1ed00a1026e1a7804480a34a2c04d805100c20b54002409b80a20904138806100a21344338862302d60a140fe85d705120a742ba802707d21bbc343820280a313441208c4703da029413280b30c464a0c3bb832906fa073414281fd0d1a17142eb827f0516009c028809f01ee026c0504051a48a050c02840a181760bac3b791070e82028405481bb02490286091917d0376028205dc20b040a049a059c1ed00c102960fe827f05120a140f68c470ce2029434880610c460c42052c5571c1a009c2eb806180c202fa021c04300890086010801b0179024609d8002806300c40224083827609c2000c00109da3fec1c0844480ff15bc0224063869a0112030c061037e04f2030c003016e018c00ec2dd037e10b412080e1000a01840ab8111182e00740978d9b041a36b2030c5f1037e04d4070824102ae0444030812f041a16340a68da880c309a412080d70006018410f812280ef0c9c022406181d60074060806080c7000c0dc4061833a0b6415b912f0122069446f404981de012476281b11dc901260d781b31fc5010e0ec928d1cda0d1c83b40418e02373a00bc2df017604e40df80bf026e005c2698c8d0216042400283d3077e018405980d304e6070c061804706ea01142d380bf19820a0c14880d30086311c67186ed00fe04ac02081f88087052c05f8271008611a40768f471d763d147a180631de5010e6bd81d30ae601fa00bc139037e02fc00b803b87a60012009c0130036020a00bc0bb027204dc00b8167000602dc07b86cf0191006608f8044802f012419a870d002e04cc09c81bf017e02ec16f8119018e450c0fd829903460064021804500ee45c48db84fb0ae6034c01d831e808701140e2840f0ae646dc08f40198346011403b811301c6036c3868019014a07142b991b70085029622a80a501a63f5c31540c7809201dc1b240498e1a0b7c09c81bf017e02ec0638019002e04cc08c82fb0c1e17642ee8299033a01148a781c5236e034c052803b0aea))) (q (q (ReplayFast.packedGroup 6 0x3a62d787008153016c2ab857f100e009c03080a9011a143206dc0c100b6161c002803b013b2c64020404580b63a647328ea71d523a342bd854f073602743d387f101d2175472b81d7114100ce03f803b1ec900c600b800500b6036c093805b019601147da805b006600c403781368273004c64b405b80b6001209bcfc70c55019e0338137023e033c86c4137a14e03bc8604133a08e412c07790448217042c7af412f81de3e42071d05301c6411a033d0e900ce433a096d0d121d6038c85a4115a03a038c80b410b9ea6038c7a7409b810200740964081a2ea0c6c11f831d09f6020400c4033813600ca06dc03b071e12140204045808a045402280db1cfe033c74640db808a042409290a08137026c012810a8137036c075809b2145036e06d90ac824f028405240db81b64322085c033021604cc84f4123826e061c0b88e5a8243028401d8040806700cc85590a101de42da019c033218e038c86f4033819e047c86940038066000a046c08d0005025604a80028237402c00140f381e6000a086c1b10005040e0aa8002820316f400140f982a2000a07bd22f000503b62db800280af015c00140e189e6000a06cc5f7000502a60c08002814b14a400140a1899a000a049c467000502462368002810711ac001407f8956000a030c4cf0005016e1e88002808313a4001403b895a000a00bc04f00b6000c09d8003000a0f4400b80c90076000c2f880290da6074450281051412049c03b90c90c2a414a017c4df000500a625e801e802f000c2f88029002d007628f8002802f000c00b8061000a0f442f8802f0082007403f906d01d6416a020c0030276010400f401d800604ec00e407fa1c601fc866402f8ab600ba03fc10d01b63a7c85880c50a621f2c0fc401d8006005c030800507a217c40469281099a03247da86190da606cc86680771409005e0018061000a0f4400b813b2502032400e8603000617c425e86d308d611b40598a09140a045c7da80f900ee3d6200ec01d20ca01062e38082803b049c0414017800617c40028061002e0f440018557000a12b4236801d008217948a991db0b06388203dc13b0005018602d803a8083000c2568557029100ee00180c9027604e401d8083000a17c436989ab02a612f414989c28077000c09d807e804704e400140119f22430c21c90a2801b3e3c7c980e31f2d002e273800380060182004c00d0012002c32c400d8b020644281400b82e6062c726400381ee00ec00586290c56000c00285af05ca311c008400b8006003401d92510046186c00285a70b5e069c0058c4704de0ad41fd81a1051205bc08d8de70205008e002803b0c5a15cc2ba800b188e053c13782b507f6009c14482af032a010433d80932201002e00682cb0016048c07080a5025d00460e6800d02460384008812e801b00ec00680d901ee01ec0488003039a001407082cb0c5a0b5410b82d104d2008c0978101095219b41f48009015218fc3568641043a3f34090868d035a02843e1400d81ee000c0e6803b01ee01ec2c38147001a1a2431587230bba0512006c147007603dc16c8587001a03b40a5843b0c560a4414185750ae61a0c69281da829703b4234803b01ee01ec2bf861b0d1e1dcc0cc841f013e00c2076c0f700f603b40e687db0b0e1c9440a80e1085604820a3c03b01ee0b6403d81cd0b0e4514141843b0afe177430d81450d321a442348709034e31dc0c980c5182905160e2812102be038209fc03b0c5504de724817b1f5102a6156869b046606ac054413581a2399408490548257398c82f80c701a23ed483040238aea15cc172812b048e008a07bc0f700b6073436780c88263032c150411b8c56093c0c94115823203ac04d8e7a819b1c8c066410181c20534097405d82020172019c4ad0cd100a62ab8577243a00cc0144107820e411a074c5f90af607742a885d4808b01148558e7d021a427a022c115008a03a486341159d16036c74c405d80ba42ba083ce6301d2414a02ed0cb01d23a72014c02900ba13f2080c101019e04247414101a14a049474840d781ae3a9a07fc68d02d1035e08490d4813302648678ea101d242ca05fd0e5024a3aba05ec11f026e3a7205bc0ad1d4e3a0c0998eae815b02b485c80c7217902b609b804521e102ae160811a8133026485381091d0d02660928114812711e423d80ac80d7423c83c80e32105014609d800380c20144097809901ae01ac0918003045e04d416d83fb037a0382035c2d907f6038410b80d70006199c028812f00d602dc15880990986005c09a811102ae024c2e281310dfe206c0538d3a812700141e980e1025e026406b862b00ee04148c0814d1edd01ae0028fe500c1016e35d801e80a301840058004809f007c028804f0979014609d80be803f03240a38003003b00141e8801d00ba199400285b702b2133c2568051245e10c422c805b0276007c50489ab0886281a00fc6d9003d016e4dc8a490886290200fc9bb058a0de4525401d803a001425683d1245e116426784310276014408880bd003e1c9c049805b13c601ac08380771ef5016e8be872d0e8a02ac1cf805a81270b3c51989c913be2814263814a80d701ac055805b012628240b58a06812745f439780ab040206dc09f825319d501ae4f189e100ee03fa02dc9cd02d6272a00fc005017a0074267813b07a2) (ReplayFast.packedGroup 6 0x3fec01a862b009a011c0698635032d010600f86d3009d00ee2ab91e8807302448ed80bb001e3fec00b857300ad00ce08f80cf1f2900c6097800c805b00b4017c023010600e2010c021021500b61998192805300a4035402ba3ee18aa013c05b004e041a003c05b000e04cc067811f20ad00a601480cf023e421a014d07d01de41da013c027019e049473040279cbe04248224009819e415a000c05d005200247fd800102123f8c0c390588003016c000805d00123fec0b68029030e418a004c02701220022014c00100b63a4474e80eb01ae00bc02d807d000201740138c4d1d223a7407580d70052008c0698e6900563fec8ed8255024607cc31480168057016c0008e911d3a03ac04880d6805301343d691db012e0e22013c05b0002009c7488e9d01de3aba013c0270186042486b4027a1ca018c865401d80a200a2000c0010606007405b800b003a000405e80be803b3ed404180028003000401391c5003a40c40bd9070803b00b40028001005601f47da9169001e476c0868381003900b68e280050002009c85e901b005a3ed42ad81010aed00b629981751fb100ae6ff8daf0a620722000c001004f3a0c00180258106009a000c025018e15b40158001066a0962000c0c7018600ac870807d014200040c78ff48057030c005802701263fec0c7816c804f02448af833109f60692012c0c30ada02b400590ae80430084077811f1e9900867ab80cf1ea100660bf819d024a0424854400780b6038c830400380b600c400180470012001c2768081063e1ccc03f80cb0c5a0104030815d0031001e018805b0006032c0468b190a6e002400b80cd00b60234001801701962c6406c8031008e0184064925d0a6e120c03d802d2436001a00dc1291355001e004805b0006001c91b80210d9e282400d8a048043000c00392370012016c5258a39003701dc07e8177004a04f200cc003000e48dc004805b01ce073c02489d08013000c004855700621f7c00c805b007603dc8a980bb223e04c200cc03b00b6186c02080cb1631002600b805b0062000c3ef803b01ee008c00480bb00f600fc17a809f1dfa199400c80c900361b3c50282611355006e4dd826114710066018800300b61f7c023921b018a07e401f807b007603dc064810f13b10026018800301761f7c02d800909061f0c00c80170c9a0b943144019801200c400187df0032186c06587648033155c01880030fbe002403084850076016c8a98f66801300c4001808d0fbd001e00180a10062001c02d801d000600c402380192426094427d800880330f8c06f40099fd603ca003c08d0129000e018805b0006034c026801b000e484c8ed84fb00320cc4050808c800f001c004801700b600c400180d31f4618a42e28225006603dc01180c90d9e05044dd401b81361eb400c4009802e00c402d800301a63e8c112807b141e001c01980f7011e18a41fe871b019217141914007808a01ec5048045000e3ed400d805b0006034c018804d0f5a028c7d18225006603dc10580088037016c09a812a801313e4577400780b600c400180d3006603dc0228fa3004601ec00c809b23ee041405180e70c4e04744e88b2b17e62a441908b94800700c402d80030136048428940038062016c00c853100060304011807b000e0014004921304aa005c06c80ed0192006c0898a430d9e281a00dca090d9e292a004c005009600242d780168013008c01580210062001400d831900fe00241f28efd01ea193420e400980b600c4002807b0032012c02980590a62009c2ae8009006214c417285bb016609c202cc04b000a166c00b405380620c648e5404b80b60014060807f013900ae03d80230182016c00c800700620014052801b02220c6429880b90dc20864015841701ba466c029805900e2012c372407184e2002202cc01b0046030402d8019000e00c400280a502220c6437080b90056037402c8417233601cc03880d9002d01ce02d807b0182006401885310046001c00283190dc2029400d8111043202e401580dd082e466c0298143224101c602d800500320b940da405980b6030400c80310046001c00283190dc2029400d8111017200ac06e841723360a84043801680a715740f781f100f20a8438381d5015500ae1f3805b00320394144829123ba07da00dc023000e044402d80190ab200c4002831901820294015841700a603c400d80170d0618a41158d1f00af45c400440538062016c0018007000a0c64370801901820294068807b002e18a42d78053023203a2029c05301d638d42178a0904162732029c0a71c661a0c0398e6f04a6071a015c05b000a006433d80f90f85001e018805b003214c4060802300a6038408d855900e201e402c91b1014201fc1f18495011601c401580070205014e02d8019014200c40469174808b016c00e4003800a016c03a801901b6399474c80c1004601ec01880a51d521814746805b1d323aa41cd8003002e399470d805701b216bc02281af1c8a014c8e5404595762b8c3678ae480070db402d80030089029602d80a90c362c6405240a98aae00ec018853100b602a407b839306ce179203ac0db1cca01d48e291691c11036e06d801700ea14ac8b4813e81b7016c00c80db0212417c0bd88d7204503a60c3800501d205b206dc05b0062431c82a80db01ae005c0c380051fbe)) (q (ReplayFast.packedGroup 4 0x3e00280070016000434690c90d0a04b4856868b00ce064c0418091005a004c0068439192e00841ff8a3c800f000400580050d1a064c00380ef01c606240be816d0bea0452003c0010d1a00140058193000e047c829818902fa05b42fa901c800f064c099818902fa3f442fa9014800b001c04880010d1a002c00b8005004a3fec315862d0716034c31a8c63051a003c72080ef1c8d003e0848182800f002c000868d0122005c0028ffb02da0e64731818f20c100162a5862c8003002c04180071f6a001401a8091002e00fc04480010062004c8868c9701fe003c4e9821313f9003e00086cf003d00060028091002e0224003803f003e020c7da86810d0e00d403d8a09140a283c03b80010026443464b80ff016a045c7ad40018d76010c04c8019004e1ab435e8191000200ec7494007810600d40038193066a312a003c035003601bc014800f05d2001a007c00f006a006c037800500d200a4036807b010602445048a0500ee032c00a80890a35005604180af031a05cc810400f806a006c037802900d2003c002807b0106024400e804101661d8c14980fb13da058400a8020803700d4041915f0052007c03d80170046001c31582e90b8a006a019c091027100c601c8042801b003401980311f1900e61748026806b005c01c800b0122) (q (ReplayFast.packedGroup 2 0x43468193005e00340198021000e1a2c0338091001e0044067803d07fe035406280cb1e423b8c02f808506e601543be885b0965004600780010d1a0014005819300660084017800d01aa001c34280832146430c008855300ca01ec06280cb1e3e3b841ce8085006e0cbc3c5878d09121c4c48482050161) (ReplayFast.packedGroup 1 0x1800100161a3404180170056001400580010d1a001c006813300124182006c0050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30835 : (runProg 6 (evenMask 217) (s30835,get4 s30835 0) p30835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h20 h27 h64 h72 h76 h80 h88 h100 h103 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u91 := (R u27 Z1360 27)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3852,(R Z7567 u88 88),(R u1 Z3 1)⟩,⟨Z1203,(R (R (R Z5002 u12 12) u76 76) u100 100),Z1203,Z1203⟩,⟨Z2157,Z5849,Z2157,Z2157⟩,⟨(R u64 Z2848 64),Z6658,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4119 u12 12) u76 76),Z7694,(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1485 93),Z5264,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6078,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3086 124),Z6842,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z512,(R Z4523 u103 103),Z512,Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5535,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6270,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,Z7085,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z998 20),Z4692,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1951,Z5720,Z1951,Z1951⟩,⟨(R u113 Z2714 113),(R Z6488 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3635,(R Z7335 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3887,Z7599,(R u65 Z28 65)⟩,⟨Z1307,(R (R (R Z5020 u12 12) u76 76) u100 100),Z1307,Z1307⟩,⟨Z2187,Z5964,Z2187,Z2187⟩,⟨Z2878,Z6734,Z2878,Z2878⟩⟩,⟨⟨(R u72 Z286 72),Z4313,Z7734,(R u72 Z286 72)⟩,⟨(R u29 Z1501 29),Z5424,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z6126,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6860,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4556 u100 100),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1762 u100 100),(R Z5562 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2527 49),Z6378,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3455,Z7139,Z3455,Z3455⟩⟩,⟨⟨(R u93 Z1082 93),Z4731,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1990,Z5748,Z1990,Z1990⟩,⟨Z2769,Z6538,Z2769,Z2769⟩,⟨Z3680,Z7492,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4078 u12 12) u76 76),(R Z7638 u88 88),(R u65 Z62 65)⟩,⟨Z1353,(R (R Z5038 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2215,Z6000,Z2215,Z2215⟩,⟨Z2965,Z6797,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4350,Z7756,(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1552 u78 78),Z5459,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2386 45),Z6182,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3258 u128 128),(R Z6947 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4600,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,(R Z5608 u100 100),Z1822,Z1822⟩,⟨Z2574,Z6418,Z2574,Z2574⟩,⟨Z3536,(R Z7235 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1121,(R (R Z4953 u12 12) u76 76),Z1121,Z1121⟩,⟨Z2044,(R Z5775 u100 100),Z2044,Z2044⟩,⟨Z2785,Z6578,Z2785,Z2785⟩,⟨Z3726,(R Z7510 u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4096 u12 12) u76 76),(R Z7661 u88 88),(R u1 Z100 1)⟩,⟨(R u27 Z1383 27),Z5217,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2253,Z6036,Z2253,Z2253⟩,⟨Z2991,(R Z6820 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),Z4415,Z7798,(R u65 Z446 65)⟩,⟨(R u93 Z1594 93),(R Z5483 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2470 80),Z6228,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3317,Z6995,Z3317,Z3317⟩⟩,⟨⟨Z934,(R Z4648 u103 103),Z934,Z934⟩,⟨Z1838,Z5643,Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R Z6456 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,Z7272,Z3589,Z3589⟩⟩,⟨⟨Z1160,(R (R Z4972 u12 12) u76 76),Z1160,Z1160⟩,⟨Z2107,Z5806,Z2107,Z2107⟩,⟨Z2828,Z6612,Z2828,Z2828⟩,⟨Z3793,Z7533,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R Z7571 u88 88),(R u1 Z9 1)⟩,⟨Z1210,(R (R Z5006 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2162,Z5862,Z2162,Z2162⟩,⟨Z2852,Z6666,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z226 65),Z4196,Z7700,(R u65 Z226 65)⟩,⟨(R u93 Z1489 93),(R Z5275 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6086,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3093 124),Z6846,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z551,Z4529,Z551,Z551⟩,⟨Z1729,Z5540,Z1729,Z1729⟩,⟨(R u113 Z2513 113),Z6280,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,Z7089,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z1002 20),Z4703,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1968,(R Z5726 u103 103),Z1968,Z1968⟩,⟨Z2742,Z6500,Z2742,Z2742⟩,⟨Z3642,(R Z7341 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4055 u12 12) u76 76),Z7612,(R u65 Z32 65)⟩,⟨Z1321,(R (R Z5024 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2193,Z5976,Z2193,Z2193⟩,⟨(R (R Z2890 u88 88) u128 128),Z6754,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z315,Z4319,Z7739,Z315⟩,⟨(R u29 Z1505 29),Z5434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6136,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6865,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,(R Z4563 u100 100),Z724,Z724⟩,⟨Z1786,Z5572,Z1786,Z1786⟩,⟨(R u49 Z2531 49),Z6386,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,Z7177,Z3462,Z3462⟩⟩,⟨⟨Z1096,(R (R Z4924 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1999,(R Z5754 u100 100),Z1999,Z1999⟩,⟨Z2773,Z6546,Z2773,Z2773⟩,⟨Z3690,Z7496,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4082 u12 12) u76 76) u100 100),(R Z7645 u88 88),(R u65 Z66 65)⟩,⟨Z1357,(R (R Z5043 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨(R Z2972 u60 60),Z6801,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4364,Z7770,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1556 29),(R Z5464 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z6198,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3263,Z6953,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4614,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,(R Z5616 u100 100),Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6428,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3545,Z7241,Z3545,Z3545⟩⟩,⟨⟨Z1140,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1140,Z1140⟩,⟨(R Z2054 u8 8),(R Z5781 u100 100),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2796,Z6584,Z2796,Z2796⟩,⟨Z3738,Z7515,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4101 u12 12) u76 76),(R Z7667 u88 88),(R u65 Z115 65)⟩,⟨(R u27 (R u20 Z1415 20) 27),Z5234,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨(R u124 Z2271 124),Z6052,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3020 u60 60),(R Z6824 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4439 u103 103),Z7805,(R u14 Z465 14)⟩,⟨(R u64 Z1624 64),Z5490,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2482 u128 128),(R Z6246 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3321,Z7012,Z3321,Z3321⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z4659,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u109 Z1906 109),Z5649,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R Z6464 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3595,(R Z7308 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z1169,(R (R Z4977 u12 12) u76 76),Z1169,Z1169⟩,⟨(R u109 Z2121 109),(R Z5817 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),Z6620,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3810,Z7539,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,Z7580,(R u65 Z20 65)⟩,⟨(R u20 Z1219 20),(R (R Z5011 u12 12) u76 76),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2177,Z5871,Z2177,Z2177⟩,⟨Z2856,Z6678,Z2856,Z2856⟩⟩,⟨⟨(R u14 Z255 14),(R Z4215 u100 100),Z7707,(R u14 Z255 14)⟩,⟨(R u93 Z1493 93),Z5299,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6096,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6851,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4538,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨Z1735,(R Z5545 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R Z6354 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3384,(R Z7095 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z1006 20),Z4714,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1973,Z5734,Z1973,Z1973⟩,⟨Z2754,Z6510,Z2754,Z2754⟩,⟨Z3649,Z7356,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4064 u12 12) u76 76),Z7618,(R u1 Z37 1)⟩,⟨Z1328,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1328,Z1328⟩,⟨Z2199,(R Z5984 u88 88),Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z6769,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z323 u8 8),Z4333,Z7744,(R Z323 u8 8)⟩,⟨(R u29 Z1509 29),Z5439,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6148,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3205 u128 128),Z6870,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4576 u100 100),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5599,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2551 113),(R Z6402 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,Z7206,Z3467,Z3467⟩⟩,⟨⟨Z1108,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1108,Z1108⟩,⟨Z2031,(R (R Z5764 u100 100) u103 103),Z2031,Z2031⟩,⟨Z2777,Z6554,Z2777,Z2777⟩,⟨Z3707,(R Z7502 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4087 u12 12) u76 76),(R Z7649 u88 88),(R u65 Z70 65)⟩,⟨(R u27 Z1363 27),(R (R Z5049 u12 12) u76 76),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2238,Z6016,Z2238,Z2238⟩,⟨Z2979,Z6808,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4379,Z7774,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 (R u27 Z1566 27) 29),(R Z5469 u100 100),(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u109 Z2420 109),Z6204,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3272 64),(R Z6973 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u20 Z897 20),Z4619,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1830,(R Z5626 u103 103),Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6436,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3563,Z7251,Z3563,Z3563⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z4962 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u72 Z2071 72),(R Z5792 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2807,Z6592,Z2807,Z2807⟩,⟨Z3759,Z7522,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4106 u12 12) u76 76),(R Z7673 u88 88),(R u65 Z125 65)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),Z5243,(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨(R u45 Z2298 45),Z6060,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3031 124),Z6831,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z495,Z4455,Z7818,Z495⟩,⟨(R (R Z1654 u88 88) u128 128),Z5498,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2494 49),Z6252,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3326,Z7039,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z990 20),Z4671,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1936,(R Z5711 u100 100),Z1936,Z1936⟩,⟨(R Z2649 u60 60),(R Z6472 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3615,Z7312,Z3615,Z3615⟩⟩,⟨⟨Z1191,(R (R Z4982 u12 12) u76 76),Z1191,Z1191⟩,⟨Z2136,(R Z5823 u103 103),Z2136,Z2136⟩,⟨Z2840,Z6632,Z2840,Z2840⟩,⟨Z3818,Z7544,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,Z7590,(R u65 Z24 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5015 u12 12) u76 76) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,Z5956,Z2183,Z2183⟩,⟨(R u64 Z2860 64),Z6718,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z270 u8 8),Z4231,Z7715,(R Z270 u8 8)⟩,⟨(R u93 Z1497 93),Z5309,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6118,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6856,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4548,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1756,(R Z5551 u103 103),Z1756,Z1756⟩,⟨Z2522,Z6366,Z2522,Z2522⟩,⟨Z3417,(R Z7111 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z1042,Z4719,Z1042,Z1042⟩,⟨Z1978,Z5742,Z1978,Z1978⟩,⟨Z2762,Z6526,Z2762,Z2762⟩,⟨Z3672,Z7390,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4070 u12 12) u76 76),(R Z7634 u88 88),(R u1 Z41 1)⟩,⟨Z1344,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1344,Z1344⟩,⟨Z2209,Z5992,Z2209,Z2209⟩,⟨(R u113 Z2934 113),Z6793,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4340 u103 103),Z7749,(R u72 Z332 72)⟩,⟨(R u93 Z1530 93),Z5455,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,Z6156,Z2382,Z2382⟩,⟨Z3209,(R Z6905 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4591 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1817 u103 103),Z5603,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3527,Z7216,Z3527,Z3527⟩⟩,⟨⟨Z1117,(R (R Z4933 u12 12) u76 76),Z1117,Z1117⟩,⟨Z2036,(R Z5770 u100 100),Z2036,Z2036⟩,⟨Z2781,Z6570,Z2781,Z2781⟩,⟨Z3716,(R Z7506 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z7655 u88 88),(R u1 Z90 1)⟩,⟨(R u27 Z1376 27),(R (R Z5056 u12 12) u76 76),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2242,Z6024,Z2242,Z2242⟩,⟨(R u124 Z2986 124),Z6812,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4390 u103 103),Z7784,(R u1 Z421 1)⟩,⟨(R u93 Z1581 93),Z5476,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2441 64),Z6212,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3279 64),(R Z6979 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4632 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1834,Z5633,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6444,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3572,Z7261,Z3572,Z3572⟩⟩,⟨⟨Z1149,(R (R Z4968 u12 12) u76 76),Z1149,Z1149⟩,⟨Z2083,Z5800,Z2083,Z2083⟩,⟨Z2817,Z6604,Z2817,Z2817⟩,⟨Z3764,Z7526,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4114 u12 12) u76 76),Z7689,(R u65 Z129 65)⟩,⟨(R u29 Z1476 29),(R Z5260 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),Z6068,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3051 u91 91),Z6836,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4515 u100 100),Z7835,(R (R Z508 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5504,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6260,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,Z7059,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z994 20),Z4680,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1945,(R Z5716 u100 100),Z1945,Z1945⟩,⟨Z2681,(R Z6480 u88 88),Z2681,Z2681⟩,⟨Z3619,Z7321,Z3619,Z3619⟩⟩,⟨⟨(R Z1197 u88 88),(R (R Z4986 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,(R Z5833 u103 103),Z2150,Z2150⟩,⟨Z2844,Z6646,Z2844,Z2844⟩,⟨Z3830,Z7550,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R Z7568 u88 88),(R u1 Z5 1)⟩,⟨Z1205,(R (R Z5003 u12 12) u76 76),Z1205,Z1205⟩,⟨Z2158,Z5856,Z2158,Z2158⟩,⟨(R u64 Z2849 64),Z6660,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4120 u12 12) u76 76),Z7697,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1486 93),Z5266,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6080,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3087 124),Z6843,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4524 u103 103),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1712,Z5536,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6272,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3353,Z7086,Z3353,Z3353⟩⟩,⟨⟨(R u20 Z999 20),Z4694,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1957,Z5721,Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z6494,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3637,(R Z7336 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3888,Z7605,(R u65 Z29 65)⟩,⟨Z1309,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1309,Z1309⟩,⟨Z2188,Z5966,Z2188,Z2188⟩,⟨(R Z2887 u128 128),Z6735,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u72 Z289 72),Z4314,Z7735,(R u72 Z289 72)⟩,⟨(R u29 Z1502 29),Z5425,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6130,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6861,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4558 u100 100) u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1763,Z5566,Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z6380,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3456,Z7148,Z3456,Z3456⟩⟩,⟨⟨(R u93 Z1083 93),Z4732,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1995,Z5749,Z1995,Z1995⟩,⟨Z2770,Z6540,Z2770,Z2770⟩,⟨Z3682,Z7493,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4079 u12 12) u76 76),(R Z7641 u88 88),(R u65 Z63 65)⟩,⟨Z1354,(R (R Z5040 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2223,Z6002,Z2223,Z2223⟩,⟨(R Z2967 u60 60),Z6798,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u72 Z383 72),Z4355,Z7757,(R u72 Z383 72)⟩,⟨Z1553,Z5460,Z1553,Z1553⟩,⟨(R u45 Z2393 45),(R Z6186 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3259 u128 128),Z6948,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4604,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,(R Z5612 u100 100),Z1823,Z1823⟩,⟨Z2575,Z6420,Z2575,Z2575⟩,⟨Z3538,Z7238,Z3538,Z3538⟩⟩,⟨⟨Z1128,(R (R Z4955 u12 12) u76 76),Z1128,Z1128⟩,⟨Z2047,(R Z5777 u100 100),Z2047,Z2047⟩,⟨Z2786,Z6579,Z2786,Z2786⟩,⟨Z3729,Z7512,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4098 u12 12) u76 76),(R Z7662 u88 88),(R u1 Z101 1)⟩,⟨(R u27 Z1386 27),Z5220,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6046,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2997,(R Z6821 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),Z4418,Z7799,(R u65 Z447 65)⟩,⟨(R u93 Z1595 93),(R Z5486 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2474 80),Z6238,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3318,Z7003,Z3318,Z3318⟩⟩,⟨⟨Z936,Z4651,Z936,Z936⟩,⟨(R u45 Z1873 45),Z5645,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),(R Z6458 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3591,Z7273,Z3591,Z3591⟩⟩,⟨⟨Z1161,(R (R Z4973 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u109 Z2110 109),Z5807,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,Z6614,Z2831,Z2831⟩,⟨Z3794,Z7534,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R Z7572 u88 88),(R u1 Z10 1)⟩,⟨(R u20 Z1212 20),(R (R Z5007 u12 12) u76 76),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2164,Z5864,Z2164,Z2164⟩,⟨Z2853,Z6668,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z233 65),Z4199,Z7702,(R u65 Z233 65)⟩,⟨(R u93 Z1490 93),Z5284,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6088,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3094 124),Z6848,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z556,Z4531,Z556,Z556⟩,⟨Z1730,Z5541,Z1730,Z1730⟩,⟨(R u113 Z2514 113),Z6282,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,Z7091,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z1003 20),Z4704,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1969,(R Z5728 u103 103),Z1969,Z1969⟩,⟨Z2748,Z6502,Z2748,Z2748⟩,⟨Z3644,Z7346,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4056 u12 12) u76 76),Z7613,(R u65 Z34 65)⟩,⟨Z1322,(R (R Z5025 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2196,Z5978,Z2196,Z2196⟩,⟨(R (R Z2891 u88 88) u128 128),Z6755,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z320,Z4327,Z7741,Z320⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5436,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2356 109),Z6138,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,Z6866,Z3158,Z3158⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4564 u100 100),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1788,Z5573,Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z6388,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,Z7202,Z3463,Z3463⟩⟩,⟨⟨Z1099,(R (R Z4926 u12 12) u76 76),Z1099,Z1099⟩,⟨Z2001,(R Z5756 u100 100),Z2001,Z2001⟩,⟨Z2774,Z6548,Z2774,Z2774⟩,⟨Z3691,Z7498,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4083 u12 12) u76 76) u100 100),(R Z7646 u88 88),(R u65 Z67 65)⟩,⟨Z1358,(R (R Z5045 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨(R u124 Z2973 124),Z6803,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4366,Z7771,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1557 29),(R (R Z5465 u100 100) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),Z6199,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3266 64),Z6954,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z883,Z4615,Z883,Z883⟩,⟨Z1827,Z5620,Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6430,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3546,Z7246,Z3546,Z3546⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z4959 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2055 u8 8),(R Z5784 u100 100),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2797,Z6586,Z2797,Z2797⟩,⟨Z3741,Z7516,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4102 u12 12) u76 76),(R Z7668 u88 88),(R u65 Z116 65)⟩,⟨(R u27 (R u20 Z1418 20) 27),Z5236,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R u124 Z2274 124),(R Z6054 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3026 124),(R Z6826 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u14 Z466 14),Z4443,Z7806,(R u14 Z466 14)⟩,⟨(R Z1627 u16 16),Z5493,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2490 49),(R Z6247 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,Z7014,Z3323,Z3323⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4660,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1920 u103 103),Z5652,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2626,(R Z6466 u88 88),Z2626,Z2626⟩,⟨Z3596,Z7309,Z3596,Z3596⟩⟩,⟨⟨Z1170,(R (R Z4978 u12 12) u76 76),Z1170,Z1170⟩,⟨(R u109 Z2122 109),(R Z5818 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2837 u103 103),Z6622,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3813,Z7540,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z7582,(R u65 Z21 65)⟩,⟨(R Z1225 u8 8),(R (R (R Z5012 u12 12) u76 76) u100 100),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2178,Z5875,Z2178,Z2178⟩,⟨(R u64 Z2857 64),Z6690,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4223 u103 103),Z7709,(R u14 Z256 14)⟩,⟨(R u93 Z1494 93),Z5301,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6106,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6852,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4540,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1736,(R Z5547 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2518 113),(R Z6356 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,Z7099,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z1007 20),Z4715,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1974,Z5737,Z1974,Z1974⟩,⟨Z2756,Z6512,Z2756,Z2756⟩,⟨Z3651,Z7362,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4066 u12 12) u76 76),Z7624,(R u1 Z38 1)⟩,⟨Z1329,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1329,Z1329⟩,⟨Z2203,Z5986,Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z6770,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z325 u8 8),Z4334,Z7745,(R Z325 u8 8)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5441,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2361 109),Z6150,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u128 128),Z6875,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4583 u100 100),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5600 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2552 113),(R Z6404 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z7207,Z3488,Z3488⟩⟩,⟨⟨Z1111,(R (R Z4930 u12 12) u76 76),Z1111,Z1111⟩,⟨Z2032,(R (R Z5767 u100 100) u103 103),Z2032,Z2032⟩,⟨Z2778,Z6556,Z2778,Z2778⟩,⟨Z3708,(R Z7503 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4088 u12 12) u76 76),(R Z7652 u88 88),(R u65 Z71 65)⟩,⟨(R u27 Z1368 27),(R (R Z5050 u12 12) u76 76),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2239,Z6018,Z2239,Z2239⟩,⟨(R u124 Z2983 124),Z6809,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4383 u100 100),Z7776,(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1567 29),(R Z5473 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z6208,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3273 64),(R Z6974 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z908,(R Z4623 u103 103),Z908,Z908⟩,⟨Z1831,(R Z5627 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z6438,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3564,Z7257,Z3564,Z3564⟩⟩,⟨⟨Z1146,(R (R Z4964 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u72 Z2072 72),(R Z5795 u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2809,Z6594,Z2809,Z2809⟩,⟨Z3761,Z7523,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4107 u12 12) u76 76),(R Z7674 u88 88),(R u65 Z126 65)⟩,⟨(R u29 Z1469 29),Z5245,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),Z6062,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3033 124),Z6832,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z505,Z4462,Z7819,Z505⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5499,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6254,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3327,Z7042,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z991 20),Z4672,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1937,(R Z5712 u100 100),Z1937,Z1937⟩,⟨(R u124 Z2659 124),(R Z6474 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3616,Z7313,Z3616,Z3616⟩⟩,⟨⟨Z1193,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1193,Z1193⟩,⟨Z2138,(R Z5824 u103 103),Z2138,Z2138⟩,⟨Z2841,Z6634,Z2841,Z2841⟩,⟨Z3821,Z7546,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,Z7592,(R u65 Z25 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5016 u12 12) u76 76) u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,Z5958,Z2184,Z2184⟩,⟨Z2867,Z6724,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z276 72),Z4236,Z7724,(R u72 Z276 72)⟩,⟨(R u93 Z1498 93),Z5312,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),Z6120,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6857,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4550,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1759 u100 100),(R Z5559 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2523 49),Z6367,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,(R Z7116 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u29 Z1044 29),Z4720,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1983,Z5743,Z1983,Z1983⟩,⟨Z2763,Z6534,Z2763,Z2763⟩,⟨Z3674,(R Z7489 u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4071 u12 12) u76 76),(R Z7635 u88 88),(R u1 Z42 1)⟩,⟨Z1345,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1345,Z1345⟩,⟨Z2210,Z5994,Z2210,Z2210⟩,⟨(R u113 Z2939 113),(R Z6794 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4343,Z7751,(R u72 Z334 72)⟩,⟨(R u93 Z1531 93),(R Z5456 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z6164,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,Z6906,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4592 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1819,Z5604,Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z6414,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3528,Z7219,Z3528,Z3528⟩⟩,⟨⟨Z1118,(R (R Z4935 u12 12) u76 76),Z1118,Z1118⟩,⟨Z2038,(R Z5772 u100 100),Z2038,Z2038⟩,⟨Z2782,Z6572,Z2782,Z2782⟩,⟨Z3718,(R Z7507 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4093 u12 12) u76 76),(R Z7656 u88 88),(R u1 Z91 1)⟩,⟨(R u27 Z1380 27),Z5211,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2243,Z6030,Z2243,Z2243⟩,⟨(R u124 Z2987 124),Z6813,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4392 u103 103),Z7788,(R u65 Z434 65)⟩,⟨(R u93 Z1582 93),Z5477,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 Z2452 64),Z6214,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3280 64),Z6984,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4636 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1835,Z5634,Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R Z6450 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3574,Z7262,Z3574,Z3574⟩⟩,⟨⟨Z1154,(R (R (R Z4969 u12 12) u76 76) u100 100),Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z5801,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2818,Z6606,Z2818,Z2818⟩,⟨Z3765,Z7528,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4115 u12 12) u76 76),Z7690,(R u65 Z130 65)⟩,⟨(R u29 Z1477 29),Z5261,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z6070,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3080 124),Z6839,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4516 u100 100),Z7844,(R Z509 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5505,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6262,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z7082,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z995 20),Z4687,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1946,(R Z5717 u103 103),Z1946,Z1946⟩,⟨(R u49 Z2682 49),(R Z6482 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,Z7323,Z3620,Z3620⟩⟩,⟨⟨(R Z1198 u88 88),(R (R Z4987 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,(R Z5834 u103 103),Z2151,Z2151⟩,⟨(R u64 Z2845 64),Z6648,(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z3843,Z7555,Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3856,(R Z7569 u88 88),(R u1 Z6 1)⟩,⟨(R u20 Z1206 20),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2159,Z5858,Z2159,Z2159⟩,⟨Z2850,Z6662,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z195 1),Z4194,Z7698,(R u1 Z195 1)⟩,⟨(R u93 Z1487 93),Z5267,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6082,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3088 124),Z6844,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u27 Z529 27),Z4527,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1723,Z5537,Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6274,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,Z7087,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z1000 20),Z4696,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1962,Z5723,Z1962,Z1962⟩,⟨Z2731,Z6496,Z2731,Z2731⟩,⟨Z3639,(R Z7337 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3958,Z7606,(R u65 Z30 65)⟩,⟨Z1310,(R (R Z5022 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨(R (R Z2888 u88 88) u128 128),Z6737,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z298 u78 78),Z4316,Z7736,(R Z298 u78 78)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5426,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2337 45),Z6132,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6863,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4559 u100 100) u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1765,Z5567,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z6382,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,Z7154,Z3458,Z3458⟩⟩,⟨⟨Z1091,(R (R Z4922 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1996,Z5752,Z1996,Z1996⟩,⟨Z2771,Z6542,Z2771,Z2771⟩,⟨Z3684,Z7494,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4080 u12 12) u76 76),(R Z7643 u88 88),(R u65 Z64 65)⟩,⟨Z1355,(R (R Z5041 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2224,Z6004,Z2224,Z2224⟩,⟨(R Z2969 u60 60),Z6799,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4356,Z7761,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5462,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u45 Z2394 45),Z6190,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3260 u128 128),Z6950,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4607,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,(R Z5613 u100 100),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6422,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3540,Z7239,Z3540,Z3540⟩⟩,⟨⟨Z1131,(R (R (R Z4956 u12 12) u76 76) u100 100),Z1131,Z1131⟩,⟨(R Z2052 u8 8),(R Z5778 u100 100),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2787,Z6580,Z2787,Z2787⟩,⟨Z3733,Z7513,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4099 u12 12) u76 76),(R Z7663 u88 88),(R u1 Z103 1)⟩,⟨Z1413,(R Z5227 u103 103),Z1413,Z1413⟩,⟨(R (R Z2268 u12 12) u60 60),Z6048,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2999,(R Z6822 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z455,(R Z4432 u100 100),Z7803,Z455⟩,⟨(R Z1604 u91 91),(R Z5487 u103 103),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u80 Z2476 80),Z6242,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3319,Z7004,Z3319,Z3319⟩⟩,⟨⟨(R u27 (R u20 Z941 20) 27),Z4652,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1894,Z5646,Z1894,Z1894⟩,⟨(R u113 Z2615 113),(R Z6460 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3593,Z7285,Z3593,Z3593⟩⟩,⟨⟨Z1164,(R (R Z4974 u12 12) u76 76),Z1164,Z1164⟩,⟨(R u109 Z2115 109),Z5809,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2834 u103 103),Z6616,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3795,Z7535,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7573 u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z1214 20),(R (R Z5008 u12 12) u76 76),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2170,Z5865,Z2170,Z2170⟩,⟨(R u64 Z2854 64),Z6674,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z244,Z4203,Z7705,Z244⟩,⟨(R u93 Z1491 93),(R Z5290 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z6090,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3098 124),Z6849,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4532,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1733,(R (R Z5543 u100 100) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3378,Z7092,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z1004 20),Z4706,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1971,(R Z5730 u103 103),Z1971,Z1971⟩,⟨Z2749,Z6504,Z2749,Z2749⟩,⟨Z3645,Z7353,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4062 u12 12) u76 76),Z7614,Z35⟩,⟨Z1323,(R (R Z5027 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2197,Z5980,Z2197,Z2197⟩,⟨(R (R Z2892 u88 88) u128 128),Z6756,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4330 u100 100),Z7742,(R Z321 u8 8)⟩,⟨(R u29 Z1507 29),Z5437,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z6140,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3169 64),Z6867,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4567 u100 100),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1789,Z5576,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6394,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3464,(R Z7203 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z1101,(R (R (R Z4927 u12 12) u76 76) u100 100),Z1101,Z1101⟩,⟨Z2003,(R Z5757 u100 100),Z2003,Z2003⟩,⟨Z2775,Z6550,Z2775,Z2775⟩,⟨Z3696,Z7499,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4084 u12 12) u76 76) u100 100),(R Z7647 u88 88),(R u65 Z68 65)⟩,⟨Z1359,(R (R Z5046 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2236,Z6012,Z2236,Z2236⟩,⟨(R u124 Z2975 124),(R Z6806 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4367,Z7772,(R u72 Z392 72)⟩,⟨(R u29 (R u27 Z1564 27) 29),(R Z5467 u100 100),(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u109 Z2409 109),Z6200,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3267 64),Z6965,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4616,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1828,Z5621,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6432,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3547,Z7248,Z3547,Z3547⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z4960 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2056 u8 8),(R Z5785 u100 100),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2801,Z6588,Z2801,Z2801⟩,⟨Z3756,Z7517,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4103 u12 12) u76 76),(R Z7669 u88 88),(R u65 Z117 65)⟩,⟨(R u20 Z1424 20),(R Z5237 u100 100),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2280 124),(R Z6056 u88 88),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3028 124),Z6829,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u14 Z478 14),Z4447,Z7808,(R u14 Z478 14)⟩,⟨(R u80 Z1638 80),Z5495,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2491 49),(R Z6248 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3324,Z7017,Z3324,Z3324⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4667,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1924,(R Z5708 u100 100),Z1924,Z1924⟩,⟨Z2628,(R Z6468 u88 88),Z2628,Z2628⟩,⟨Z3613,Z7310,Z3613,Z3613⟩⟩,⟨⟨Z1172,(R (R Z4980 u12 12) u76 76),Z1172,Z1172⟩,⟨(R u109 Z2128 109),(R Z5819 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2838 u103 103),Z6624,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3816,Z7542,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,Z7588,(R u65 Z22 65)⟩,⟨Z1254,(R (R (R (R Z5013 u12 12) u76 76) u100 100) u103 103),Z1254,Z1254⟩,⟨Z2179,Z5919,Z2179,Z2179⟩,⟨(R u64 Z2858 64),Z6692,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4224 u103 103),Z7712,(R u14 Z265 14)⟩,⟨(R u93 Z1495 93),Z5302,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z6108,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3102 124),Z6853,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4546,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨Z1737,(R Z5549 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z6358,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3390,Z7100,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z1008 20),Z4716,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1975,Z5739,Z1975,Z1975⟩,⟨Z2757,Z6514,Z2757,Z2757⟩,⟨Z3661,Z7364,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4067 u12 12) u76 76),Z7625,(R u1 Z39 1)⟩,⟨Z1330,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1330,Z1330⟩,⟨Z2204,Z5988,Z2204,Z2204⟩,⟨(R u113 Z2927 113),Z6771,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4336,Z7746,(R u72 Z328 72)⟩,⟨(R u93 Z1527 93),Z5442,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z6152,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3207 u128 128),Z6876,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z776,(R Z4584 u100 100),Z776,Z776⟩,⟨(R (R Z1814 u100 100) u103 103),Z5601,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),Z6406,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,Z7210,Z3491,Z3491⟩⟩,⟨⟨Z1114,(R (R Z4931 u12 12) u76 76),Z1114,Z1114⟩,⟨Z2033,(R Z5768 u100 100),Z2033,Z2033⟩,⟨Z2779,Z6560,Z2779,Z2779⟩,⟨Z3710,(R Z7504 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4090 u12 12) u76 76) u103 103),(R Z7653 u88 88),Z88⟩,⟨(R u27 Z1369 27),(R (R Z5052 u12 12) u76 76),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2240,Z6020,Z2240,Z2240⟩,⟨(R u124 Z2984 124),Z6810,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4387,Z7777,(R u1 Z408 1)⟩,⟨(R u29 Z1568 29),Z5474,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2424 109),Z6210,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3274 64),(R Z6975 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z926,(R Z4624 u103 103),Z926,Z926⟩,⟨Z1832,(R Z5628 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2591 49),Z6440,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3566,Z7258,Z3566,Z3566⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z4965 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2076 72),Z5797,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2810,Z6596,Z2810,Z2810⟩,⟨Z3762,Z7524,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4108 u12 12) u76 76),(R Z7680 u88 88),(R u65 Z127 65)⟩,⟨(R u29 Z1470 29),Z5246,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2302 45),Z6064,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3037,Z6833,Z3037,Z3037⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4466,Z7825,(R (R Z506 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),Z6256,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3328,Z7054,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z992 20),Z4676,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1940,(R Z5713 u100 100),Z1940,Z1940⟩,⟨(R u124 Z2665 124),(R Z6476 u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3617,Z7314,Z3617,Z3617⟩⟩,⟨⟨(R Z1195 u88 88),(R (R Z4984 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2144,(R Z5826 u103 103),Z2144,Z2144⟩,⟨(R u64 Z2842 64),Z6636,(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3823,Z7547,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,Z7597,(R u65 Z26 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z5017 u12 12) u76 76) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2185,Z5960,Z2185,Z2185⟩,⟨Z2869,Z6725,Z2869,Z2869⟩⟩,⟨⟨(R u72 Z277 72),Z4239,Z7725,(R u72 Z277 72)⟩,⟨(R u93 Z1499 93),Z5422,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6122 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6858,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4552,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1760 u100 100),(R Z5560 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2524 49),Z6368,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7122,Z3452,Z3452⟩⟩,⟨⟨(R u93 Z1070 93),Z4729,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1984,Z5745,Z1984,Z1984⟩,⟨Z2764,Z6535,Z2764,Z2764⟩,⟨Z3675,Z7490,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4072 u12 12) u76 76),(R Z7636 u88 88),(R u1 Z44 1)⟩,⟨Z1347,(R (R Z5036 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2211,Z5996,Z2211,Z2211⟩,⟨Z2942,Z6795,Z2942,Z2942⟩⟩,⟨⟨(R Z352 u103 103),Z4347,Z7754,(R Z352 u103 103)⟩,⟨(R u93 Z1533 93),Z5457,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),Z6170,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3216 64),Z6918,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4595,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1820,Z5606,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z6415,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3531,(R Z7230 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z1119,(R (R Z4936 u12 12) u76 76),Z1119,Z1119⟩,⟨Z2041,(R Z5773 u100 100),Z2041,Z2041⟩,⟨Z2783,Z6574,Z2783,Z2783⟩,⟨Z3719,(R Z7508 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4094 u12 12) u76 76),(R Z7657 u88 88),(R u1 Z92 1)⟩,⟨(R u27 Z1381 27),Z5213,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨Z2244,Z6032,Z2244,Z2244⟩,⟨(R u124 Z2988 124),(R Z6818 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4395,Z7789,(R u65 Z440 65)⟩,⟨(R u93 Z1583 93),Z5480,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2457 u16 16),Z6216,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3284 64),Z6987,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4643 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1836,Z5637,Z1836,Z1836⟩,⟨(R u113 Z2605 113),(R Z6452 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,Z7265,Z3575,Z3575⟩⟩,⟨⟨Z1155,(R (R Z4970 u12 12) u76 76),Z1155,Z1155⟩,⟨(R u45 Z2089 45),Z5803,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2820,Z6608,Z2820,Z2820⟩,⟨Z3767,Z7531,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4116 u12 12) u76 76),Z7691,Z139⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5262,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2315 109),Z6072,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3081 124),Z6840,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4519,Z7846,(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5508,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6264,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z7083 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z996 20),Z4688,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1948,Z5718,Z1948,Z1948⟩,⟨(R u49 Z2687 49),(R Z6484 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3632,Z7325,Z3632,Z3632⟩⟩,⟨⟨(R Z1199 u88 88),(R (R Z4989 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,(R Z5837 u103 103),Z2152,Z2152⟩,⟨Z2846,Z6654,Z2846,Z2846⟩,⟨Z3847,Z7558,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R Z7570 u88 88),(R u1 Z8 1)⟩,⟨(R u20 Z1208 20),(R (R Z5005 u12 12) u76 76),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2161,Z5859,Z2161,Z2161⟩,⟨(R u64 Z2851 64),Z6664,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u1 Z201 1),Z4195,Z7699,(R u1 Z201 1)⟩,⟨(R u93 Z1488 93),(R Z5273 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6084,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3092 124),Z6845,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u27 Z531 27),Z4528,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1725,Z5538,Z1725,Z1725⟩,⟨(R u113 Z2512 113),Z6278,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,Z7088,Z3372,Z3372⟩⟩,⟨⟨(R u20 Z1001 20),Z4702,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1963,(R Z5725 u103 103),Z1963,Z1963⟩,⟨Z2734,Z6498,Z2734,Z2734⟩,⟨Z3641,(R Z7338 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4054 u12 12) u76 76),Z7608,(R u65 Z31 65)⟩,⟨Z1316,(R (R Z5023 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2192,Z5974,Z2192,Z2192⟩,⟨(R Z2889 u88 88),Z6742,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z300,Z4318,Z7738,Z300⟩,⟨(R u29 Z1504 29),Z5432,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6134,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6864,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4560 u100 100) u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1770,Z5568,Z1770,Z1770⟩,⟨(R u49 Z2530 49),Z6384,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,Z7165,Z3460,Z3460⟩⟩,⟨⟨Z1095,(R (R Z4923 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1998,(R (R Z5753 u100 100) u103 103),Z1998,Z1998⟩,⟨Z2772,Z6544,Z2772,Z2772⟩,⟨Z3689,Z7495,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4081 u12 12) u76 76) u100 100),(R Z7644 u88 88),(R u65 Z65 65)⟩,⟨Z1356,(R (R Z5042 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2225,Z6006,Z2225,Z2225⟩,⟨(R Z2970 u60 60),Z6800,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z386 72),Z4362,Z7769,(R u72 Z386 72)⟩,⟨(R u29 Z1555 29),Z5463,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6194,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3261 u128 128),Z6952,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4608,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,(R Z5615 u100 100),Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6426,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3542,Z7240,Z3542,Z3542⟩⟩,⟨⟨Z1139,(R (R Z4957 u12 12) u76 76),Z1139,Z1139⟩,⟨(R Z2053 u8 8),(R Z5779 u100 100),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2795,Z6582,Z2795,Z2795⟩,⟨Z3735,Z7514,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4100 u12 12) u76 76),(R Z7664 u88 88),(R u1 Z104 1)⟩,⟨(R u27 Z1414 27),Z5230,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2269,Z6050,Z2269,Z2269⟩,⟨(R u27 Z3018 27),(R Z6823 u88 88),(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨Z459,Z4435,Z7804,Z459⟩,⟨Z1606,Z5489,Z1606,Z1606⟩,⟨(R u80 Z2479 80),Z6244,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3320,Z7011,Z3320,Z3320⟩⟩,⟨⟨Z981,Z4656,Z981,Z981⟩,⟨(R u109 Z1905 109),Z5648,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R Z6462 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3594,Z7307,Z3594,Z3594⟩⟩,⟨⟨Z1167,(R (R Z4975 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z5813,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,Z6618,Z2835,Z2835⟩,⟨Z3799,Z7537,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7576 u88 88),(R u65 Z19 65)⟩,⟨Z1216,(R (R Z5010 u12 12) u76 76),Z1216,Z1216⟩,⟨Z2176,Z5868,Z2176,Z2176⟩,⟨(R u64 Z2855 64),Z6676,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z247,Z4211,Z7706,Z247⟩,⟨(R u93 Z1492 93),Z5296,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z6092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6850,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4534,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1734,(R Z5544 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2516 113),Z6352,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3382,Z7093,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z1005 20),Z4708,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1972,(R Z5731 u103 103),Z1972,Z1972⟩,⟨Z2750,Z6506,Z2750,Z2750⟩,⟨Z3647,Z7354,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4063 u12 12) u76 76),Z7615,(R u1 Z36 1)⟩,⟨Z1327,(R (R Z5028 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2198,(R Z5982 u88 88),Z2198,Z2198⟩,⟨Z2893,Z6757,Z2893,Z2893⟩⟩,⟨⟨(R Z322 u8 8),(R Z4332 u100 100),Z7743,(R Z322 u8 8)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5438,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2358 109),Z6146,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,Z6869,Z3183,Z3183⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4568 u100 100),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1791,(R Z5598 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2550 113),Z6396,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,Z7204,Z3465,Z3465⟩⟩,⟨⟨Z1107,(R (R Z4928 u12 12) u76 76),Z1107,Z1107⟩,⟨Z2030,(R Z5760 u100 100),Z2030,Z2030⟩,⟨Z2776,Z6552,Z2776,Z2776⟩,⟨Z3706,(R Z7501 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4086 u12 12) u76 76),(R Z7648 u88 88),(R u65 Z69 65)⟩,⟨(R u27 Z1362 27),(R (R Z5047 u12 12) u76 76),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2237,Z6014,Z2237,Z2237⟩,⟨(R u124 Z2976 124),Z6807,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4371,Z7773,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 (R u27 Z1565 27) 29),(R Z5468 u100 100),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u109 Z2411 109),Z6202,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3268 64),(R Z6972 u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u20 Z895 20),Z4618,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1829,Z5624,Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6434,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3551,Z7249,Z3551,Z3551⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z4961 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2070,(R Z5788 u100 100),Z2070,Z2070⟩,⟨Z2804,Z6590,Z2804,Z2804⟩,⟨Z3758,Z7519,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4104 u12 12) u76 76),(R Z7670 u88 88),(R u65 Z118 65)⟩,⟨(R u124 Z1452 124),Z5241,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6058,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 Z3030 124),Z6830,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4450,Z7810,(R Z483 u12 12)⟩,⟨(R u80 Z1644 80),Z5497,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2492 49),Z6250,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,Z7029,Z3325,Z3325⟩⟩,⟨⟨(R Z988 u91 91),Z4668,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1930,(R Z5710 u100 100),Z1930,Z1930⟩,⟨(R u20 Z2647 20),(R Z6470 u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3614,Z7311,Z3614,Z3614⟩⟩,⟨⟨Z1186,(R (R (R Z4981 u12 12) u76 76) u100 100),Z1186,Z1186⟩,⟨Z2133,(R Z5822 u103 103),Z2133,Z2133⟩,⟨(R Z2839 u103 103),Z6630,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3817,Z7543,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z7589,(R u65 Z23 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R (R Z5014 u12 12) u76 76) u100 100),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2182,Z5954,Z2182,Z2182⟩,⟨Z2859,Z6704,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z267 14),Z4227,Z7713,(R u14 Z267 14)⟩,⟨(R u93 Z1496 93),Z5308,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6114,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6854,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z564 u91 91),Z4547,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1755,(R Z5550 u100 100),Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3413,(R Z7110 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u20 Z1009 20),Z4718,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1976,Z5741,Z1976,Z1976⟩,⟨Z2760,Z6518,Z2760,Z2760⟩,⟨Z3671,Z7371,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4069 u12 12) u76 76),(R Z7633 u88 88),(R u1 Z40 1)⟩,⟨Z1335,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1335,Z1335⟩,⟨Z2205,Z5990,Z2205,Z2205⟩,⟨(R u113 Z2933 113),Z6772,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4338 u103 103),Z7748,(R u72 Z329 72)⟩,⟨(R u93 Z1528 93),(R Z5454 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2381 u78 78),Z6154,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3208 u128 128),Z6887,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4588 u100 100),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1815 u100 100),Z5602,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,(R Z7215 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1116,(R (R Z4932 u12 12) u76 76),Z1116,Z1116⟩,⟨Z2035,(R Z5769 u100 100),Z2035,Z2035⟩,⟨Z2780,Z6564,Z2780,Z2780⟩,⟨Z3715,(R Z7505 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z7654 u88 88),(R u1 Z89 1)⟩,⟨(R u27 Z1370 27),(R (R Z5053 u12 12) u76 76),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨(R u124 Z2985 124),Z6811,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4388,Z7782,(R u1 Z415 1)⟩,⟨(R u29 Z1569 29),Z5475,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,Z6211,Z2435,Z2435⟩,⟨(R u64 Z3278 64),(R Z6977 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z927,(R Z4627 u103 103),Z927,Z927⟩,⟨Z1833,(R Z5631 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z6442,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3569,Z7259,Z3569,Z3569⟩⟩,⟨⟨Z1148,(R (R Z4966 u12 12) u76 76),Z1148,Z1148⟩,⟨(R (R Z2077 u100 100) u103 103),Z5798,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2815,Z6602,Z2815,Z2815⟩,⟨Z3763,Z7525,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4113 u12 12) u76 76),Z7688,(R u65 Z128 65)⟩,⟨(R u29 Z1474 29),(R Z5258 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6066,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3042,Z6834,Z3042,Z3042⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4467,Z7833,(R (R Z507 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5502,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2500 49),Z6258,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3333,(R Z7056 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z993 20),Z4679,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1943,(R Z5715 u100 100),Z1943,Z1943⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z6478 u88 88),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3618,(R Z7320 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R Z1196 u88 88),(R (R Z4985 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2145,(R Z5827 u103 103),Z2145,Z2145⟩,⟨Z2843,Z6644,Z2843,Z2843⟩,⟨Z3824,Z7549,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,Z7598,(R u65 Z27 65)⟩,⟨(R Z1304 u91 91),(R (R (R Z5019 u12 12) u76 76) u100 100),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2186,Z5962,Z2186,Z2186⟩,⟨Z2872,Z6726,Z2872,Z2872⟩⟩,⟨⟨(R u72 Z285 72),Z4247,Z7733,(R u72 Z285 72)⟩,⟨Z1500,(R Z5423 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2334 45),(R Z6124 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6859,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u14 Z689 14),(R Z4553 u100 100),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z1761 u100 100),(R Z5561 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2525 49),Z6374,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,Z7131,Z3454,Z3454⟩⟩,⟨⟨(R u93 Z1077 93),Z4730,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,Z5746,Z1987,Z1987⟩,⟨Z2768,Z6536,Z2768,Z2768⟩,⟨Z3679,Z7491,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4077 u12 12) u76 76),(R Z7637 u88 88),(R u1 Z45 1)⟩,⟨Z1348,(R (R Z5037 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2212,Z5998,Z2212,Z2212⟩,⟨Z2946,Z6796,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z380 72),Z4348,Z7755,(R u72 Z380 72)⟩,⟨(R u93 Z1535 93),Z5458,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z6180,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3237,Z6946,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4599,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,Z5607,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6416,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3534,(R Z7233 u88 88),Z3534,Z3534⟩⟩,⟨⟨Z1120,(R (R Z4952 u12 12) u76 76),Z1120,Z1120⟩,⟨Z2042,(R Z5774 u100 100),Z2042,Z2042⟩,⟨Z2784,Z6576,Z2784,Z2784⟩,⟨Z3724,(R Z7509 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4095 u12 12) u76 76),(R Z7660 u88 88),(R u1 Z99 1)⟩,⟨(R u27 Z1382 27),Z5216,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨Z2247,Z6034,Z2247,Z2247⟩,⟨Z2990,(R Z6819 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z4396,Z7797,(R u65 Z441 65)⟩,⟨(R u93 Z1593 93),(R Z5482 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2468 80),Z6218,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z6989,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4644 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1837,Z5639,Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R Z6454 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3577,Z7266,Z3577,Z3577⟩⟩,⟨⟨Z1158,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1158,Z1158⟩,⟨(R u45 Z2090 45),Z5805,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2822,Z6610,Z2822,Z2822⟩,⟨Z3773,Z7532,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4118 u12 12) u76 76),Z7692,Z141⟩,⟨(R u93 Z1484 93),Z5263,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6074,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3082 124),Z6841,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4520,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5516,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6268,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,Z7084,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z997 20),Z4691,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1949,Z5719,Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R Z6486 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3633,(R Z7332 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z1202 20),(R (R Z4990 u12 12) u76 76),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2156,Z5846,Z2156,Z2156⟩,⟨Z2847,Z6656,Z2847,Z2847⟩,⟨Z3848,Z7559,Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30835 ok30835)
