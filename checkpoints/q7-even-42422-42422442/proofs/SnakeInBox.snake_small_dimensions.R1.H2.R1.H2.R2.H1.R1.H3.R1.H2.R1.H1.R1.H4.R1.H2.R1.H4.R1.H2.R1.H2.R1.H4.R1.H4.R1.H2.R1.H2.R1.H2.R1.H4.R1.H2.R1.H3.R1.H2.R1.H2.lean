import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s39627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135255501242552) (lf 9076626836764408348708) (lf 57349)) (node (lf 118209782210711) (lf 900827138327379996) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973740197) (lf 8264961085922410414108) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 1153029265873731592) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 13355835527) (lf 3260709) (lf 1071965574777389126) (lf 13355835527)) (node (lf 122608365592727) (lf 1008913530592428078) (lf 122608365592727) (lf 122608365592727)) (node (lf 499755) (lf 8265060171711282511912) (lf 499755) (lf 499755)) (node (lf 14564270233) (lf 135249460641806) (lf 14564270233) (lf 14564270233))) (node (node (lf 95118293049483) (lf 3359067) (lf 95118293049483) (lf 95118293049483)) (node (lf 57728185999399) (lf 8264852992934283558928) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504384708614) (lf 891797947497889800) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876131) (lf 6125057705276382412822) (lf 1876131) (lf 1876131))) (node (node (lf 7674638247921714299016) (lf 783705503086960656) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 130304007577741) (lf 6715389545532692463640) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663115) (lf 936856485035114564) (lf 1663115) (lf 1663115)) (node (lf 1071986469458493610) (lf 135252279214136) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 1138823) (lf 3219847) (lf 972867687250853924) (lf 1138823)) (node (lf 48929945329673) (lf 810737553727979550) (lf 48929945329673) (lf 48929945329673)) (node (lf 65424767508503) (lf 6715389548831227346974) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 6051198665889813790732) (lf 1761367) (lf 1761367))) (node (node (lf 79791760605869319544422404) (lf 3457327) (lf 891813889074315320) (lf 79791760605869319544422404)) (node (lf 29140078370853) (lf 963877534855512118) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 8264961094718503436332) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1107963581578510350) (lf 1728715) (lf 1728715))) (node (node (lf 7527046286980976582788) (lf 3309923) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716168335497) (lf 6641611572038928285712) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 10403037198) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 140749300744214) (lf 7315693605) (lf 7315693605))) (node (node (lf 29138736029701) (lf 1008895936393117712) (lf 29138736029701) (lf 29138736029701)) (node (lf 1360147563759845390) (lf 7379517368183718068248) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 114912724033677) (lf 78074452492296) (lf 114912724033677) (lf 114912724033677)) (node (lf 909359) (lf 135253218738246) (lf 909359) (lf 909359)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 7305739406784581795878) (lf 2483134469)) (node (lf 119309428007049) (lf 819747502097350696) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015642742935) (lf 7896026205547059920926) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 6125057699778824273932) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 6198790635083801870468) (lf 3375425) (lf 1153035867104346182) (lf 6198790635083801870468)) (node (lf 6641602578041397330052) (lf 1008923970718318627) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105015575691422) (lf 7527172397661583638574) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321375) (lf 738671710534139924) (lf 15101321375) (lf 15101321375))) (node (node (lf 9731956871) (lf 3277173) (lf 9731956871) (lf 9731956871)) (node (lf 8560118009301034123400) (lf 7896107262643771342864) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 1441819) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 17181212708) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339626117) (lf 878300893584719896) (lf 99516339626117) (lf 99516339626117)) (node (lf 8781505959233624260750) (lf 7526983236581629083676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 108860778528776) (lf 16040730767) (lf 16040730767)) (node (lf 135256239390898) (lf 17181769832) (lf 135256239390898) (lf 135256239390898)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 9076770953051996094502) (lf 1006706695)) (node (lf 10478164980977407000588) (lf 963877534184423468) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3825639449) (lf 7527055300772736909352) (lf 3825639449) (lf 3825639449)) (node (lf 1549291054346977352) (lf 1107962482066882572) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 24740152582155) (lf 3260743) (lf 24740152582155) (lf 24740152582155)) (node (lf 100616656707719) (lf 6198808649475800924176) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953832472922519257092) (lf 7896107283534492270646) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 141302345441489) (lf 1153040261795479572) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 44531361882121) (lf 3506559) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538124849165) (lf 6420178589958019465240) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668971721) (lf 2097307) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 13960085584) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517546404981246148614) (lf 756694358065217564) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 7895981168451274506268) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 972874285662797832) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577781975) (lf 747687705881919524) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 155655) (lf 2097340) (lf 8560172045895129923620) (lf 155655)) (node (lf 7896026205551489900690) (lf 963859940924637212) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 103916265447573) (lf 7896125283639350624284) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728659) (lf 1153030365385375752) (lf 1728659) (lf 1728659))) (node (node (lf 7305658333200028598407) (lf 3211559) (lf 1108004267401068632) (lf 7305658333200028598407)) (node (lf 999903581552459918) (lf 900818892459933748) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1414163271698956314) (lf 7379481350381815316524) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 15101272217) (lf 6789140487533087719438) (lf 15101272217) (lf 15101272217))) (node (node (lf 112709673787525) (lf 3539291) (lf 112709673787525) (lf 112709673787525)) (node (lf 57727112224777) (lf 6715371526736136437776) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 85221278908424) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 7305649325995941199894) (lf 1892515) (lf 1892515))) (node (node (lf 1204243) (lf 819744752043212816) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 8264916047727113371672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 1044943975603830854) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 118760409858116) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1204363) (lf 3293443) (lf 9076843009546522525732) (lf 1204363)) (node (lf 10330573011789929414664) (lf 900827138461597726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 65424633159703) (lf 6641611579735509680158) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 91268860657676) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 92918464454791) (lf 3359031) (lf 8781623057767711047736) (lf 92918464454791)) (node (lf 88255274414894044227608610) (lf 918844288233209928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074925) (lf 7896125292435443646508) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 90169885884436) (lf 6510321741) (lf 6510321741))) (node (node (lf 17043571204103) (lf 3309929) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318121808009) (lf 7895990169053459496976) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 1071941932995690510) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 91270471270436) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321931657363) (lf 702645109250031640) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403519221927) (lf 7527172385566955733016) (lf 131403519221927) (lf 131403519221927)) (node (lf 936861435992506508) (lf 6789068426640514777096) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449976937) (lf 129756331606096) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 9076626837863919976486) (lf 4630814725)) (node (lf 7969822186296669536392) (lf 900827139132686376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925142) (lf 8265042151815214858270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 7969732107153134878732) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7379454317793767399558) (lf 3506497) (lf 8560262142076933308496) (lf 7379454317793767399558)) (node (lf 8412526040113556504708) (lf 5756068777307456864272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2621500) (lf 8265060175009817395246) (lf 2621500) (lf 2621500)) (node (lf 1843297) (lf 7969741118750436147220) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911371) (lf 3277175) (lf 96217938911371) (lf 96217938911371)) (node (lf 3020251147) (lf 8265105194513416765456) (lf 3020251147) (lf 3020251147)) (node (lf 119311039013063) (lf 13154607172) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798631) (lf 108862791794726) (lf 7986798631) (lf 7986798631))) (node (node (lf 6641530511650192507012) (lf 900803493190197272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318390276241) (lf 6420223628153316507676) (lf 97318390276241) (lf 97318390276241)) (node (lf 14966907023) (lf 130851011411976) (lf 14966907023) (lf 14966907023)) (node (lf 1675403390463279156) (lf 15972860014) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 882806693846089784) (lf 1543626759)) (node (lf 103914386137229) (lf 1008913530458210348) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107974313) (lf 7379508369780556333096) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272279) (lf 82472901722126) (lf 15101272279) (lf 15101272279))) (node (node (lf 24740957921293) (lf 3457353) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875364007) (lf 6715317483540607893520) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758963909) (lf 8265105215404137693238) (lf 13758963909) (lf 13758963909)) (node (lf 140752589668560) (lf 91269531746326) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1225023080250834952) (lf 734170311808974864) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11068532865973856059428) (lf 7526983234382605828120) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443769540) (lf 1044925283906158628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 15973351534) (lf 15638257865) (lf 15638257865))) (node (node (lf 118207768879251) (lf 774704902311346204) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638579237) (lf 7379481341585722294300) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223433) (lf 140749300629512) (lf 6510223433) (lf 6510223433)) (node (lf 17249001705) (lf 972874287541846052) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 286739) (lf 25636552814) (lf 7969885242734605287460) (lf 286739)) (node (lf 1253401) (lf 1008895937198424092) (lf 1253401) (lf 1253401)) (node (lf 846777897163571364) (lf 6420223629252828135454) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564352149) (lf 8560262102494514708488) (lf 14564352149) (lf 14564352149))) (node (node (lf 40133315338247) (lf 3326247) (lf 140753461706862) (lf 40133315338247)) (node (lf 319523) (lf 1008905279020490804) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 6715425585324827770924) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 8560027918612425900046) (lf 761931) (lf 761931))) (node (node (lf 95118293049477) (lf 3440993) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920940896786378424328) (lf 8264898028930557345808) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 127008023044231) (lf 10403020812) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 738672810045767702) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161191059) (lf 918823943845543952) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 7527055291976643887128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827885064449117683724) (lf 1044953871208480856) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 13154287684) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1597587) (lf 3449251) (lf 891809494383247398) (lf 1597587)) (node (lf 84122774184073) (lf 963857187447791646) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 7895990176750040891422) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 114358605185036) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 84122371432581) (lf 3178809) (lf 1153052358839484472) (lf 84122371432581)) (node (lf 99517413531813) (lf 1008916274136809539) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058205) (lf 7379508373079091216430) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 135249863294996) (lf 6510338135) (lf 6510338135))) (node (node (lf 9961448974183116652550) (lf 3375473) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716705222793) (lf 7527082309176361648144) (lf 101716705222793) (lf 101716705222793)) (node (lf 57730333745221) (lf 10403102742) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 108862657576996) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537312403) (lf 756694357796782104) (lf 10537312403) (lf 10537312403)) (node (lf 96218744414351) (lf 8265060162915189489688) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415751) (lf 1153002877594271752) (lf 14027415751) (lf 14027415751)) (node (lf 202317522370664) (lf 127557845188696) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 13221568645) (lf 3457297) (lf 1153029267886997542) (lf 13221568645)) (node (lf 237595) (lf 1008913530189774888) (lf 237595) (lf 237595)) (node (lf 1515577) (lf 6641602578033813061672) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1153011673955860492) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 2885787659) (lf 3195205) (lf 1108004263508738136) (lf 2885787659)) (node (lf 88858040197222780681601030) (lf 6420151563962208682000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 7896026217641687826484) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 972874286468104212) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671480967) (lf 3187075) (lf 10671480967) (lf 10671480967)) (node (lf 11611234443) (lf 6420169582758764707864) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 15570526312) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 129753513033766) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650343447) (lf 963853888912908312) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318457409680) (lf 7527028272577902870556) (lf 97318457409680) (lf 97318457409680)) (node (lf 999913480043151502) (lf 792723703497785352) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7986896983) (lf 2097268) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4764917767) (lf 3408159) (lf 1062950678941237304) (lf 4764917767)) (node (lf 846763051944411276) (lf 900827139535339566) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416639145) (lf 7379517376979811090472) (lf 12416639145) (lf 12416639145)) (node (lf 15101272279) (lf 11812323342) (lf 15101272279) (lf 15101272279))) (node (node (lf 42333143932933) (lf 3359063) (lf 42333143932933) (lf 42333143932933)) (node (lf 8486285992611741450374) (lf 8264843985735028801552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369609413) (lf 8265105227498765598796) (lf 15369609413) (lf 15369609413)) (node (lf 827427) (lf 108861718052886) (lf 827427) (lf 827427))) (node (node (lf 114908697059465) (lf 702640711203520528) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318390292645) (lf 6641584554839210524696) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 1044926383417786406) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638012073) (lf 107764488110136) (lf 15638012073) (lf 15638012073))) (node (node (lf 100615582834823) (lf 878297595318222876) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339638464533) (lf 6715425576528734748700) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 7969822176946659196936) (lf 14027432137) (lf 14027432137)) (node (lf 16577798329) (lf 140749300858916) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1138821) (lf 2105569) (lf 9076689887159191650340) (lf 1138821)) (node (lf 31337759301641) (lf 774708756708950046) (lf 31337759301641) (lf 31337759301641)) (node (lf 846777897163456660) (lf 7527028273677414498334) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 118761350267028) (lf 1107960283043627016) (lf 118761350267028) (lf 118761350267028))) (node (node (lf 40134926016521) (lf 3391789) (lf 8560172056890246201400) (lf 40134926016521)) (node (lf 1368227) (lf 918834384642531382) (lf 1368227) (lf 1368227)) (node (lf 1466539) (lf 8264952087519248678956) (lf 1466539) (lf 1466539)) (node (lf 12765570287955020955674) (lf 792724803412082702) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 7526974222789667537028) (lf 3539297) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128104447402149) (lf 7379472327789397770256) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 936833944040112140) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 7305658333195195957270) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 963859940119330832) (lf 1220629) (lf 1220629)) (node (lf 61026049777679) (lf 7379508360984463310872) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 1108013062084804712) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 118760544075846) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 96768164266022) (lf 1409359877)) (node (lf 119307280507017) (lf 774711505823563816) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107859607) (lf 7896017198347805163550) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 130851279847436) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 92919001391241) (lf 3473723) (lf 8560226106682844512324) (lf 92919001391241)) (node (lf 125906229469349) (lf 1008918473160097827) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548445) (lf 7379517380278345973806) (lf 1548445) (lf 1548445)) (node (lf 6376054815) (lf 7231862348601457147924) (lf 6376054815) (lf 6376054815))) (node (node (lf 96216999387275) (lf 3506545) (lf 96216999387275) (lf 96216999387275)) (node (lf 6789194545579406164104) (lf 7527091316375616405520) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933703852041) (lf 140747891458070) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 129753378816036) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537345173) (lf 783709901133471768) (lf 10537345173) (lf 10537345173)) (node (lf 8781505959783715651750) (lf 6420178592157042720796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 91268592222216) (lf 16040730823) (lf 16040730823)) (node (lf 7986913395) (lf 17181638744) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 1153035864956862502) (lf 11074183301)) (node (lf 1269907) (lf 810742495423397932) (lf 1269907) (lf 1269907)) (node (lf 3825655849) (lf 7895981175048344272936) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348809) (lf 140749300662284) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 88859811120685952352403462) (lf 7526956208386795044880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 7896125296833490157620) (lf 1663171) (lf 1663171)) (node (lf 1585320401323098192) (lf 7969822183543728963604) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 8633859947400709554314) (lf 7526974227183351070744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 1269876) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 17181229094) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836371475) (lf 1008913529116033048) (lf 47830836371475) (lf 47830836371475)) (node (lf 3691421747) (lf 6641602571436743295004) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 6789149491433807593480) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986667575) (lf 7231871364596804927524) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 140749837828152) (lf 11208302727)) (node (lf 1288081172555055126) (lf 963877534318641198) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 12416622745) (lf 7527172394363048755240) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 114358739402766) (lf 14564384921) (lf 14564384921))) (node (node (lf 81000834017446539126980612) (lf 3211609) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31338833174565) (lf 6715326490739862650896) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504451858498) (lf 738675560167014408) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 106994141370981130044981282) (lf 130851950936086) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114910844559501) (lf 878288798419763216) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915728511141) (lf 7895963151853741735960) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679563) (lf 972878684984377400) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 127555697705016) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532435) (lf 819740898585133084) (lf 118208171532435) (lf 118208171532435)) (node (lf 64324987297813) (lf 8264952078723155656732) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 7305793433487435923464) (lf 14027399313) (lf 14027399313)) (node (lf 17248755897) (lf 8560118002699601379364) (lf 17248755897) (lf 17248755897)))))) (node (node (node (node (node (lf 90117) (lf 17248919741) (lf 1153022670682914852) (lf 90117)) (node (lf 118209782145159) (lf 918823944650850332) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973740181) (lf 7527172387765978988572) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229187940496) (lf 7674737322161552801800) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 11208417415) (lf 3309861) (lf 1107994371796418630) (lf 11208417415)) (node (lf 855771350710796430) (lf 819754099167117364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499739) (lf 8265105207707556298792) (lf 499739) (lf 499739)) (node (lf 1777817) (lf 17181032462) (lf 1777817) (lf 1777817))) (node (node (lf 112710479093899) (lf 3391835) (lf 112710479093899) (lf 112710479093899)) (node (lf 57727112241161) (lf 6346436645261274316816) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430052551) (lf 972862740790706184) (lf 14430052551) (lf 14430052551)) (node (lf 1925351) (lf 792723704437309462) (lf 1925351) (lf 1925351))) (node (node (lf 936845489248256140) (lf 783715955024183312) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 130304812884133) (lf 7379472332187444281368) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 972885282054144068) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 17181376568) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1204359) (lf 3227907) (lf 9076770951952484466724) (lf 1204359)) (node (lf 48932092846101) (lf 810734798842003486) (lf 48932092846101) (lf 48932092846101)) (node (lf 30239992635415) (lf 7527046288075924013086) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 6051207673089068548108) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 79791760605869320014209030) (lf 3506479) (lf 9076689898154307928120) (lf 79791760605869320014209030)) (node (lf 29140078338053) (lf 1008906383028650038) (lf 29140078338053) (lf 29140078338053)) (node (lf 499765) (lf 7527172396562072010796) (lf 499765) (lf 499765)) (node (lf 1728667) (lf 82473304375316) (lf 1728667) (lf 1728667))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 128105521160359) (lf 6715398548333900709904) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 738675560569667598) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 9076626829067826954262) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004465157) (lf 1008885487811190800) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318524510375) (lf 7527091320773662916632) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 81372987424776) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 17181491270) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 7969822193439333613606) (lf 4630618117)) (node (lf 828746454143238280) (lf 878301994170105896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968320663) (lf 8264961087021922041886) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 6789140486433576091660) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 8560262136579375169606) (lf 7379382255801213173892)) (node (lf 8412526040113757855906) (lf 1008923975214694486) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 21475328056) (lf 7896107279136445759534) (lf 21475328056) (lf 21475328056)) (node (lf 1827031) (lf 792724803814735892) (lf 1827031) (lf 1827031))) (node (node (lf 96217938927759) (lf 3309941) (lf 96217938927759) (lf 96217938927759)) (node (lf 8560118009301034107016) (lf 8265042144118633463824) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502125765) (lf 1441947) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 11812519974) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537312389) (lf 819744752580083736) (lf 10537312389) (lf 10537312389)) (node (lf 97318524526761) (lf 7895918118056491204636) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040681671) (lf 114358336749576) (lf 16040681671) (lf 16040681671)) (node (lf 204517015437412) (lf 130857722298476) (lf 204517015437412) (lf 204517015437412)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 1153040263003439142) (lf 1543577607)) (node (lf 10478164998020038606868) (lf 1008900880973791267) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339638497305) (lf 7895990182247599030312) (lf 31339638497305) (lf 31339638497305)) (node (lf 1549287205854838808) (lf 140746884546572) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 24740957888523) (lf 3293511) (lf 24740957888523) (lf 24740957888523)) (node (lf 127005875314855) (lf 6346382602065745772560) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 8265042165009354391606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564909264) (lf 1107966880113393684) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1224988445433233416) (lf 3539327) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 59927477723173) (lf 6641539518842936737816) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311039013001) (lf 747687708499165220) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 14496956504) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279781031942) (lf 756690503801831452) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16308953267) (lf 8264916049926136627228) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 1044931879700856840) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 828759099465728036) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 286727) (lf 17181802684) (lf 8781532974780047196196) (lf 286727)) (node (lf 7896026202252887867526) (lf 963856087936163868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 8265060165114212745244) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 7969930263337716285448) (lf 16309215443) (lf 16309215443))) (node (node (lf 1122313) (lf 3227943) (lf 140751985311832) (lf 1122313)) (node (lf 8191210140077751713934) (lf 918833285130903604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 7527055302971760164908) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 7231862345302922264590) (lf 14564270233) (lf 14564270233))) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (node (lf 57728185999369) (lf 7379454313390888255504) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 1107970729612066824) (lf 15503909063) (lf 15503909063)) (node (lf 1925315) (lf 7969732112650693017622) (lf 1925315) (lf 1925315))) (node (node (lf 1543675923) (lf 819734301515366416) (lf 1543675923) (lf 1543675923)) (node (lf 8707655931444491223180) (lf 6641611576436974796824) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1071965573368102982) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 127556503011396) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1062939679798427684) (lf 1335435)) (node (lf 10330573028832560988180) (lf 918823944785068062) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11437233557518980268054) (lf 6715398556030482104350) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 48934106488855) (lf 11812306956) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 92919001325703) (lf 3408183) (lf 972878682367131704) (lf 92919001325703)) (node (lf 88255274378863047984037892) (lf 963880277192015939) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074909) (lf 8265060173910305767468) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 11812372500) (lf 6510321693) (lf 6510321693))) (node (node (lf 25840603766799) (lf 3342697) (lf 25840603766799) (lf 25840603766799)) (node (lf 128104984289445) (lf 8264925050528321617936) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933703852101) (lf 10403086356) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 11812503588) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015240155279) (lf 7896107267041817853976) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027697804) (lf 7969660047360073564168) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449976913) (lf 130855843250256) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 1153022670817132582) (lf 9463472261)) (node (lf 972878684850667656) (lf 918826693899681832) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076626847213796245654) (lf 7896125284738862252062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 8560027917512914272268) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 7379454317793767399556) (lf 3522881) (lf 1153040265822011472) (lf 7379454317793767399556)) (node (lf 1368103) (lf 5829855753602429288464) (lf 1368103) (lf 1368103)) (node (lf 2621496) (lf 8265105211006091182126) (lf 2621496) (lf 2621496)) (node (lf 53332690018385) (lf 747678909788897300) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10671480971) (lf 3309943) (lf 10671480971) (lf 10671480971)) (node (lf 7181017131) (lf 5829873772398985314328) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 13288824902) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 114360350015526) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 900827138058944536) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 6641584557038233780252) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16040648847) (lf 9127755784) (lf 16040648847) (lf 16040648847)) (node (lf 1675403390463279156) (lf 135255903092846) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 891813893100847160) (lf 2617368583)) (node (lf 86321998758028) (lf 810743601377476654) (lf 86321998758028) (lf 86321998758028)) (node (lf 101717107974297) (lf 7527082322370501181480) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384969) (lf 6051207674188580175886) (lf 14564384969) (lf 14564384969))) (node (node (lf 42333143965709) (lf 3391821) (lf 42333143965709) (lf 42333143965709)) (node (lf 127005338427527) (lf 7379400270195359711248) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713432342661) (lf 7896125307828606435400) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589619408) (lf 11812388886) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 79724190736521) (lf 684626312694005776) (lf 79724190736521) (lf 79724190736521)) (node (lf 11068532857727317475340) (lf 7895918115857467949080) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7969930299079227113608) (lf 1071946881670430756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257833) (lf 1441908) (lf 15638257833) (lf 15638257833))) (node (node (lf 87421443301511) (lf 878296495806578716) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638579221) (lf 7527055294175667142684) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750363153) (lf 7231952413996934955016) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249001689) (lf 1044931881579905060) (lf 17249001689) (lf 17249001689))))) (node (node (node (node (lf 548883) (lf 25636552798) (lf 8560181053094384680996) (lf 548883)) (node (lf 13745439023113) (lf 1008892084880957468) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777897163571348) (lf 6641584558137745408030) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14161584277) (lf 972852294088065032) (lf 14161584277) (lf 14161584277))) (node (node (lf 13745036271621) (lf 3375401) (lf 17181311092) (lf 13745036271621)) (node (lf 352291) (lf 1008913530995081268) (lf 352291) (lf 352291)) (node (lf 1564851) (lf 7379508371979579588652) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 8707601871202370748430) (lf 761883) (lf 761883))) (node (node (lf 112710479093893) (lf 3473761) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318121824421) (lf 6420241635954756255760) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 738675560435449868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 9076536757075279380502) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 918813493921603600) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 7895990173451506008088) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1071975468972752984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 135253084520516) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 972874287676063782) (lf 7158066364012550996100)) (node (lf 101715094462613) (lf 1008895937332641822) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 8264925058224903012382) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 118756651761676) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 92919001325701) (lf 3211577) (lf 1107986671322693688) (lf 92919001325701)) (node (lf 95119098552453) (lf 1008916280780783688) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548469) (lf 7527082325669036064814) (lf 1548469) (lf 1548469)) (node (lf 794719) (lf 6125057704176870785044) (lf 794719) (lf 794719))) (node (node (lf 9961448981879765196806) (lf 3408241) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 128105521225897) (lf 7896017190651223769104) (lf 128105521225897) (lf 128105521225897)) (node (lf 48933166948361) (lf 738675561106538518) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 114360215797796) (lf 15369543845) (lf 15369543845))) (node (node (lf 12147925139) (lf 774708756306296856) (lf 12147925139) (lf 12147925139)) (node (lf 131404458746023) (lf 8265105198911463276568) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040730827) (lf 792716006916276232) (lf 16040730827) (lf 16040730827)) (node (lf 202317522370640) (lf 130856380121176) (lf 202317522370640) (lf 202317522370640)))) (node (node (node (lf 10000375941) (lf 3490065) (lf 891803993469665318) (lf 10000375941)) (node (lf 253979) (lf 783720904101576748) (lf 253979) (lf 253979)) (node (lf 3825655861) (lf 6715389554328785485864) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 6789149493632830849036) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 5033287691) (lf 3227973) (lf 140751984820312) (lf 5033287691)) (node (lf 88859811120685952419553314) (lf 6641512492847125954576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680003) (lf 8264961099116549947444) (lf 680003) (lf 680003)) (node (lf 1585320401457348696) (lf 1107982275289464852) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 15772000427) (lf 6641530511643681980440) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 15838961772) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 130853024677926) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836387863) (lf 963877532842246168) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318457376912) (lf 7895963154052764991516) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071971074081079438) (lf 7969732104954111623176) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986896951) (lf 17181884534) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 1071957878195994680) (lf 4765048839)) (node (lf 1302559) (lf 918829992434565166) (lf 1302559) (lf 1302559)) (node (lf 12416639129) (lf 7527091329569755938856) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509721) (lf 101164599672846) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 42334217674757) (lf 3424599) (lf 42334217674757) (lf 42334217674757)) (node (lf 8486322021408760414342) (lf 6346391609265000529936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758931077) (lf 698139315229851656) (lf 13758931077) (lf 13758931077)) (node (lf 942183) (lf 114359276273686) (lf 942183) (lf 942183))) (node (node (lf 114910844559503) (lf 878287698908119056) (lf 114910844559503) (lf 114910844559503)) (node (lf 130304007577771) (lf 6715371531134182948888) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 140748629696550) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1049465172316979368) (lf 108863999754296) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118207768879239) (lf 810737553593761820) (lf 118207768879239) (lf 118207768879239)) (node (lf 64325255864357) (lf 7379508363183486566428) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 8560117987306438590472) (lf 15101206733) (lf 15101206733)) (node (lf 16577667257) (lf 7231952429390097743908) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 8560262117887677497380) (lf 1204357)) (node (lf 48929945346057) (lf 878296495940796446) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 8264898036627138740254) (lf 1499191) (lf 1499191)) (node (lf 14497235092) (lf 140746616111112) (lf 14497235092) (lf 14497235092))) (node (node (lf 79790579942186610048679940) (lf 3440941) (lf 882806689819557944) (lf 79790579942186610048679940)) (node (lf 1400995) (lf 918841538581725238) (lf 1400995) (lf 1400995)) (node (lf 1466523) (lf 7379517379178834346028) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 6789149494732342476814) (lf 1827027) (lf 1827027))) (node (node (lf 7527046280383705464964) (lf 3162467) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716705222823) (lf 7527046280379342618640) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259987013) (lf 1044920335097200652) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 828759098526203926) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944596496403) (lf 963849490866397200) (lf 15944596496403) (lf 15944596496403)) (node (lf 1360112928808026126) (lf 7527082313574408159256) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 130305886871749) (lf 1108016360619688046) (lf 130305886871749) (lf 130305886871749)) (node (lf 909419) (lf 127556637229126) (lf 909419) (lf 909419)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 1107982276497424422) (lf 2483101701)) (node (lf 101715094446217) (lf 783718705078321192) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 8264952079822667284510) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 9396191244) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 110511187435657) (lf 3506491) (lf 1153040265016705092) (lf 110511187435657)) (node (lf 99517413499013) (lf 1008918477656555596) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 7527091332868290822190) (lf 12819292335) (lf 12819292335)) (node (lf 778271) (lf 7305649324896429572116) (lf 778271) (lf 778271))) (node (node (lf 9731956875) (lf 3539313) (lf 9731956875) (lf 9731956875)) (node (lf 8560118009301034123428) (lf 7896026197850478526480) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874249) (lf 11006148635) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 130852890460196) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190661) (lf 783715955561054232) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781442908838841073806) (lf 6641539521041959993372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 11812274184) (lf 14027382927) (lf 14027382927)) (node (lf 7852679219) (lf 129757942218856) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221666949) (lf 3326229) (lf 8707836071577133973542) (lf 13221666949)) (node (lf 1269899) (lf 819749701120606252) (lf 1269899) (lf 1269899)) (node (lf 3825655833) (lf 8264916056523206393896) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348761) (lf 7674674273965792755724) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 13624270987) (lf 3162439) (lf 13624270987) (lf 13624270987)) (node (lf 100617059377319) (lf 7895891089861657165840) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 8265060178308352278580) (lf 1728707) (lf 1728707)) (node (lf 123710025179345) (lf 8707691946493453205524) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9346855575561) (lf 3408255) (lf 9346855575561) (lf 9346855575561)) (node (lf 1417261) (lf 7895909108658213191704) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 16509747227) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 12349472824) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830836371463) (lf 734173611149213724) (lf 47830836371463) (lf 47830836371463)) (node (lf 12282405043) (lf 6715389547731715719196) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 7969741112153366380552) (lf 1712209) (lf 1712209)) (node (lf 13798700558169410289718) (lf 7305658340891777351716) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 972885283463430212) (lf 13355786375)) (node (lf 1288081172555055118) (lf 1008901980485435427) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12416524441) (lf 7896107275837910876200) (lf 12416524441) (lf 12416524441)) (node (lf 1843417) (lf 127552879132686) (lf 1843417) (lf 1843417))) (node (node (lf 86321394720907) (lf 3277145) (lf 86321394720907) (lf 86321394720907)) (node (lf 22542605918217) (lf 7379409277394614468624) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027664485213765386246) (lf 747682759421771784) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892581) (lf 10067279894) (lf 1892581) (lf 1892581))) (node (node (lf 114910844559497) (lf 756694357259911184) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318390243469) (lf 8264898033328603856920) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 1044936279022436408) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 129754720993336) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782145171) (lf 878301993364799516) (lf 118209782145171) (lf 118209782145171)) (node (lf 93089501971846011145191444) (lf 7379517370382741323804) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206673) (lf 7674728314962298044424) (lf 15101206673) (lf 15101206673)) (node (lf 15638143161) (lf 8707691955289546227748) (lf 15638143161) (lf 15638143161)))))) (node (node (node (node (node (lf 155653) (lf 2097388) (lf 7305793448880598712356) (lf 155653)) (node (lf 6715326495144419672198) (lf 918820090991370268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 7896107269240841109532) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761491) (lf 7969885227341442498568) (lf 1761491) (lf 1761491))) (node (node (lf 13355901063) (lf 3326245) (lf 140751448440912) (lf 13355901063)) (node (lf 999886538786652302) (lf 819754092724666420) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 417835) (lf 6641611587432091074604) (lf 417835) (lf 417835)) (node (lf 15101272265) (lf 6125057700878335901710) (lf 15101272265) (lf 15101272265))) (node (node (lf 86321394720901) (lf 3473755) (lf 86321394720901) (lf 86321394720901)) (node (lf 31338833158153) (lf 6420223621556246741008) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 1044920334828765192) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 6789140491931134230550) (lf 1990887) (lf 1990887))) (node (node (lf 936845489248256136) (lf 878297594512916496) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 130303739076749) (lf 7527046284777389129752) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 1044942876092203076) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 108864805060676) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 1335431) (lf 3260675) (lf 1153040262869221412) (lf 1335431)) (node (lf 48932092846089) (lf 819744752982736926) (lf 48932092846089) (lf 48932092846089)) (node (lf 65424633258023) (lf 7895981169550786134046) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232775721031) (lf 1153003977374351372) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 79791760605869320014209028) (lf 3391797) (lf 1153030368606601272) (lf 79791760605869320014209028)) (node (lf 55528894341157) (lf 1008906378532118582) (lf 55528894341157) (lf 55528894341157)) (node (lf 499757) (lf 7896107278036934131756) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 6051207677487115059220) (lf 1663131) (lf 1663131))) (node (node (lf 17043571204107) (lf 3211625) (lf 17043571204107) (lf 17043571204107)) (node (lf 128104447402121) (lf 7379481334988652527632) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745223) (lf 828747553117241358) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 1153035863883120662) (lf 7852564517) (lf 7852564517))) (node (node (lf 10182728842672787832836) (lf 1008913528579162128) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015240155303) (lf 7896026202248525037592) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 6124985639985762959368) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 118761215164496) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 8781478932684030279718) (lf 2483200005)) (node (lf 972861642219094152) (lf 900812295390167080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010591510958326464662) (lf 7527172388865490616350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 7231862344203410636812) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 7379454313395251101828) (lf 3440961) (lf 1153040265150922822) (lf 7379454313395251101828)) (node (lf 8412490009117514285188) (lf 1008923970718318659) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 21475328056) (lf 8265042160611307880494) (lf 21475328056) (lf 21475328056)) (node (lf 14967038111) (lf 6789149498030877360148) (lf 14967038111) (lf 14967038111))) (node (node (lf 10671497359) (lf 3342709) (lf 10671497359) (lf 10671497359)) (node (lf 1400875) (lf 7896125277042280857616) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 12348489755) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 101166210285606) (lf 7449927719) (lf 7449927719))) (node (node (lf 12147990677) (lf 819738699561877528) (lf 12147990677) (lf 12147990677)) (node (lf 97318524526737) (lf 8264852999531353325596) (lf 97318524526737) (lf 97318524526737)) (node (lf 13624729743) (lf 118756383326216) (lf 13624729743) (lf 13624729743)) (node (lf 1675403390463279156) (lf 135255768875116) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 1153052357631524902) (lf 2617319431)) (node (lf 10478164998020038606860) (lf 1008900885470511148) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3825541145) (lf 8264925063722461151272) (lf 3825541145) (lf 3825541145)) (node (lf 12691792317210438467608) (lf 81373390077966) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 42333143932939) (lf 3342663) (lf 42333143932939) (lf 42333143932939)) (node (lf 127004935774343) (lf 6420169578360718196752) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953940559313576148996) (lf 7896125297933001785398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709958062288) (lf 140747421417492) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1225023080250851340) (lf 112161125400643) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 59926403915789) (lf 6715326495137909162008) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 828752501791981604) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047028777) (lf 15570698344) (lf 7047028777) (lf 7047028777))) (node (node (lf 87421443301523) (lf 878294296783290396) (lf 87421443301523) (lf 87421443301523)) (node (lf 8929043885775664726162) (lf 6641611578635998052380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 96766151000072) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577650871) (lf 882802294994272292) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 548871) (lf 1933500) (lf 882795694703280164) (lf 548871)) (node (lf 7896026205551489900678) (lf 963877533110681628) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996881045) (lf 8265105201110486532124) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 8560226073697495678984) (lf 14430134419) (lf 14430134419))) (node (node (lf 13745036271623) (lf 3260711) (lf 130853695815790) (lf 13745036271623)) (node (lf 1335331) (lf 963869282075697204) (lf 1335331) (lf 1335331)) (node (lf 1548467) (lf 7895990184446622285868) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 7305649321597894688782) (lf 778333) (lf 778333))) (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940896786378440740) (lf 7527028265980833103888) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14430036103) (lf 140747891343368) (lf 14430036103) (lf 14430036103)) (node (lf 1925283) (lf 8560027923010472411158) (lf 1925283) (lf 1925283))) (node (node (lf 10134659219) (lf 878301992559493136) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486540) (lf 6715398552731947221016) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 1044949473161969744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 129755526299716) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1597579) (lf 3326211) (lf 1107975676206415908) (lf 1597579)) (node (lf 10330573028832560988168) (lf 918821190502998046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11437512781245968695334) (lf 7379481342685233922078) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 65426915254295) (lf 101164465455116) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 110511187370119) (lf 3424567) (lf 9076770962947600744504) (lf 110511187370119)) (node (lf 88255274414891845003001860) (lf 963880284506996808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 101165002326036) (lf 6241755165) (lf 6241755165))) (node (node (lf 25840603750411) (lf 3359083) (lf 25840603750411) (lf 25840603750411)) (node (lf 128105521160357) (lf 6715425569931664982032) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 828747553519894548) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 101166076067876) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268876947) (lf 734173610880778264) (lf 10268876947) (lf 10268876947)) (node (lf 131404458762415) (lf 8265042148516679974936) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062962225558880396) (lf 666607519426314248) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449944145) (lf 135253889826896) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 10000343173) (lf 3375377) (lf 7305793449980110340134) (lf 10000343173)) (node (lf 972878684850651272) (lf 1008898686447255592) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651826838) (lf 8265060166213724373022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 738667312487628812) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1138699) (lf 3547567) (lf 1062963869054238800) (lf 1138699)) (node (lf 30239724216359) (lf 6198790635077291409424) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 7379517383576880857140) (lf 565315) (lf 565315)) (node (lf 53332555800657) (lf 9076545763175022510100) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11745222795) (lf 3342711) (lf 11745222795) (lf 11745222795)) (node (lf 7181033515) (lf 6198808653873847435288) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 13959913552) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 118758396592166) (lf 16040927463) (lf 16040927463))) (node (node (lf 17044108140563) (lf 918817891968114712) (lf 17044108140563) (lf 17044108140563)) (node (lf 97318457409704) (lf 6715371533333206204444) (lf 97318457409704) (lf 97318457409704)) (node (lf 16040845455) (lf 135249057988616) (lf 16040845455) (lf 16040845455)) (node (lf 204517015322676) (lf 17181818990) (lf 204517015322676) (lf 204517015322676)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 972878686393663544) (lf 4764852231)) (node (lf 103364630364308) (lf 819750800632234030) (lf 103364630364308) (lf 103364630364308)) (node (lf 12416639157) (lf 7896017203845363302440) (lf 12416639157) (lf 12416639157)) (node (lf 1777879) (lf 90169483231246) (lf 1777879) (lf 1777879))) (node (node (lf 42334217707533) (lf 3457357) (lf 42334217707533) (lf 42334217707533)) (node (lf 6715398561535624495238) (lf 7526974222785304559632) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369576645) (lf 8265060189303468556360) (lf 15369576645) (lf 15369576645)) (node (lf 843877) (lf 101165136543766) (lf 843877) (lf 843877))) (node (node (lf 97316511015053) (lf 878285499884830736) (lf 97316511015053) (lf 97316511015053)) (node (lf 11068532865973856059404) (lf 8264852997332330070040) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560226109437932765320) (lf 140748495478820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 16510222454) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615985504407) (lf 783715955829489692) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140480991253) (lf 7895990175650529263644) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 7305739390291907379208) (lf 5436416017) (lf 5436416017)) (node (lf 17249001657) (lf 96768030048292) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 77978150488493595035746308) (lf 25636487262) (lf 8781541981979301953572) (lf 77978150488493595035746308)) (node (lf 31337759301653) (lf 1008913529384468508) (lf 31337759301653) (lf 31337759301653)) (node (lf 828761849185206420) (lf 6715371534432717832222) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564237461) (lf 9076770936559321677832) (lf 14564237461) (lf 14564237461))) (node (node (lf 22541666230281) (lf 3457321) (lf 7305793459875714990136) (lf 22541666230281)) (node (lf 417827) (lf 900819985864507427) (lf 417827) (lf 417827)) (node (lf 1564843) (lf 7527082324569524437036) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 8781388847497343172622) (lf 778315) (lf 778315))) (node (node (lf 112711552966797) (lf 3490145) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716168335525) (lf 6641602564839673528336) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 828747552983023628) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 792724803948953622) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 918841536031588368) (lf 14161207443) (lf 14161207443)) (node (lf 25841409253391) (lf 8264925054926368129048) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 140751985139800) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 17181474884) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1044931881714122790) (lf 1089541)) (node (lf 119307280507029) (lf 1008893184392585246) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091751) (lf 6715425577628246376478) (lf 105015777091751) (lf 105015777091751)) (node (lf 103366625961301253300994070) (lf 127552744914956) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 110511187370117) (lf 3359035) (lf 7674737355146901635140) (lf 110511187370117)) (node (lf 125905692598437) (lf 963882481382768716) (lf 125905692598437) (lf 125905692598437)) (node (lf 12684992669) (lf 7896017207143898185774) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 792723704303091732) (lf 6510338079) (lf 6510338079))) (node (node (lf 9961448981879698046982) (lf 3457393) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 128104984289417) (lf 8264952072126085890064) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 1044920335768289302) (lf 57729259970569) (lf 57729259970569)) (node (lf 1062977070777794724) (lf 118758262374436) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 86321931657349) (lf 774702703288090648) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384938639) (lf 6198817663272125448220) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415695) (lf 1153003977105915912) (lf 14027415695) (lf 14027415695)) (node (lf 202317522337872) (lf 14496464984) (lf 202317522337872) (lf 202317522337872)))) (node (node (node (lf 11074117765) (lf 3178773) (lf 9076689888258703278118) (lf 11074117765)) (node (lf 1286299) (lf 810742494416699427) (lf 1286299) (lf 1286299)) (node (lf 31339772813353) (lf 7379472340983537303592) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 7969741114352389636108) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9597722763) (lf 3260741) (lf 1108016358136643694) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 6715299469142098378768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 7896107282434980642868) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 140749300727828) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11745353871) (lf 3416479) (lf 11745353871) (lf 11745353871)) (node (lf 11745452171) (lf 6715317487938654404632) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013061) (lf 15972810779) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 11141021734) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447000599) (lf 1008895936929988632) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318323159184) (lf 8264898035527627112476) (lf 97318323159184) (lf 97318323159184)) (node (lf 1071978771065159822) (lf 1153011673687425032) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986798679) (lf 792724804888477732) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 101166881865784) (lf 9597689991)) (node (lf 1288046537603203086) (lf 963865988708352046) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 101716973658265) (lf 7896026211044618059816) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564384969) (lf 107761669537806) (lf 14564384969) (lf 14564384969))) (node (node (lf 42334217805837) (lf 3490135) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 6420178585559972954128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 698140414741495816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 118757322850326) (lf 843843) (lf 843843))) (node (node (lf 97316510998665) (lf 734173610343907344) (lf 97316510998665) (lf 97316510998665)) (node (lf 130303739125925) (lf 7379454317788934766616) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181279307) (lf 17181311131) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 114361557975096) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782161559) (lf 810733699330375708) (lf 118209782161559) (lf 118209782161559)) (node (lf 64325255864341) (lf 7527082315773431414812) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432081) (lf 8781478916191355863048) (lf 14027432081) (lf 14027432081)) (node (lf 17248887001) (lf 7305739405685070168100) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 8707836070477622345764) (lf 1335429)) (node (lf 48932092846103) (lf 783715955963707422) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772698647) (lf 6420241643651337650206) (lf 31339772698647) (lf 31339772698647)) (node (lf 14094467220) (lf 78074720927756) (lf 14094467220) (lf 14094467220))) (node (node (lf 79791760533807327459983364) (lf 3457325) (lf 9076680890955053170744) (lf 79791760533807327459983364)) (node (lf 1466531) (lf 963870386754863158) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 7527091331768779194412) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 7674674275065304383502) (lf 1827019) (lf 1827019))) (node (node (lf 7527046286980976582794) (lf 3195235) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318121824393) (lf 7895981161854204739600) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 1071941932861472780) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 972874286602321942) (lf 7852630117) (lf 7852630117))) (node (node (lf 29139004465171) (lf 963877532305375248) (lf 29139004465171) (lf 29139004465171)) (node (lf 1360147563759878182) (lf 7896017195049270280216) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 112713566560397) (lf 17181139060) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960495) (lf 130855172161606) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 140749300875302) (lf 4630585349)) (node (lf 119307280490633) (lf 810740302842593320) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802102669463) (lf 7379517371482252951582) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 135249326424076) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 110512261177481) (lf 3522875) (lf 7969930297422576746566) (lf 110512261177481)) (node (lf 125906229502117) (lf 1008918473160097859) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 7896026214343152943150) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 7969732111551181389844) (lf 15101321431) (lf 15101321431))) (node (node (lf 87420906365063) (lf 3178869) (lf 87420906365063) (lf 87420906365063)) (node (lf 8560081976655523119240) (lf 8264961079325340647440) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57730333745161) (lf 11007123492) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 11006804004) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268876933) (lf 878297595049787416) (lf 10268876933) (lf 10268876933)) (node (lf 8781505959783715651726) (lf 6715326497336932417564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 101164197019656) (lf 16040845521) (lf 16040845521)) (node (lf 16577880275) (lf 130857453863016) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221798021) (lf 3162391) (lf 8781623047872106397734) (lf 13221798021)) (node (lf 1286173) (lf 918828892922937388) (lf 1286173) (lf 1286173)) (node (lf 31339772715033) (lf 6715398561528040243240) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106505241) (lf 828739305035202572) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218610196615) (lf 8264825971336519286800) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 8265105214304626065460) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 828743703081713684) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 44531361898509) (lf 3441023) (lf 44531361898509) (lf 44531361898509)) (node (lf 24741897609229) (lf 8264843990133075312664) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 16510050422) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 13154779204) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447049751) (lf 711654507528044572) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 7379472334386467536924) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1153012773199069192) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880279) (lf 7969741127546529169444) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 140750643134532) (lf 10134610055)) (node (lf 105014031999119) (lf 1008901984982138926) (lf 105014031999119) (lf 105014031999119)) (node (lf 833265998702641304) (lf 8265042157312772997160) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101272217) (lf 129751902421006) (lf 15101272217) (lf 15101272217))) (node (node (lf 95117487743115) (lf 3293529) (lf 95117487743115) (lf 95117487743115)) (node (lf 57727112241189) (lf 7526983229984559317008) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736542807803314182) (lf 828747552714588168) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925349) (lf 135249997512726) (lf 1925349) (lf 1925349))) (node (node (lf 792713258540826760) (lf 774708755769425936) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 130304007577765) (lf 6420241640352802766872) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 1071957876786708536) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 130854232637496) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488007) (lf 900809546141335580) (lf 100615985488007) (lf 100615985488007)) (node (lf 93091568025198314593337380) (lf 7527091322972686172188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 7969876220142187741192) (lf 123709085556937) (lf 123709085556937)) (node (lf 140753999036632) (lf 8781478931584518651940) (lf 140753999036632) (lf 140753999036632)))))) (node (node (node (node (node (lf 548869) (lf 17181802684) (lf 7969876235535350530084) (lf 548869)) (node (lf 7895918115861830975622) (lf 918841536836894748) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 8265042150715703230492) (lf 103916265447589) (lf 103916265447589)) (node (lf 1990867) (lf 8560181037701221892104) (lf 1990867) (lf 1990867))) (node (node (lf 13356032135) (lf 3162407) (lf 1071975470382039128) (lf 13356032135)) (node (lf 999903581552459926) (lf 878301994975412276) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 417819) (lf 6715398563727063498796) (lf 417819) (lf 417819)) (node (lf 123709622395033) (lf 792723703900438542) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 95117487743109) (lf 3490139) (lf 95117487743109) (lf 95117487743109)) (node (lf 57728185999397) (lf 6641584550441164013584) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 1071941932593037320) (lf 13490512007) (lf 13490512007)) (node (lf 1892547) (lf 7231862349700968775702) (lf 1892547) (lf 1892547))) (node (node (lf 936845489248239752) (lf 878300893047848976) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 6936768500368374268044) (lf 7895981166252251250712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 972886381565771846) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 114362363281476) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1597575) (lf 3285391) (lf 8781695104366632828964) (lf 1597575)) (node (lf 10330428896601853558792) (lf 900809546275553310) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424633258007) (lf 8264916051025648255006) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232775720983) (lf 90169349013516) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 84122371432583) (lf 3424565) (lf 8707836081472738623544) (lf 84122371432583)) (node (lf 88253503491431971867082756) (lf 1008913531129298998) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499741) (lf 8265042159511796252716) (lf 499741) (lf 499741)) (node (lf 122059885199514) (lf 792716007721582612) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 25839664226315) (lf 3260777) (lf 25839664226315) (lf 25839664226315)) (node (lf 101716705222821) (lf 7527055287578597376016) (lf 101716705222821) (lf 101716705222821)) (node (lf 48933166964745) (lf 1044920335231418382) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 1153040261929697302) (lf 6778560549) (lf 6778560549))) (node (node (lf 10182836929063844724740) (lf 734172511369134104) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97318524477583) (lf 8264961083723387158552) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027697860) (lf 792714907404632072) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131407344877742) (lf 127557308317776) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 828753598686363686) (lf 4630683653)) (node (lf 972878684850667668) (lf 900812289283219496) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925158) (lf 7896107270340352737310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 7305649320498383061004) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7379454317793297612932) (lf 3473729) (lf 1153052359779008582) (lf 7379454317793297612932)) (node (lf 8412526037914533249156) (lf 1008923977362178134) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 21475328056) (lf 7896125293534955274286) (lf 21475328056) (lf 21475328056)) (node (lf 1826975) (lf 7305658332095684329492) (lf 1826975) (lf 1826975))) (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 3154485291) (lf 8265060158517142978576) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 12349300792) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 107763280150566) (lf 7986798663) (lf 7986798663))) (node (node (lf 12147925125) (lf 878301993096364056) (lf 12147925125) (lf 12147925125)) (node (lf 97318524493969) (lf 6346436651858344083484) (lf 97318524493969) (lf 97318524493969)) (node (lf 16040845511) (lf 127552476479496) (lf 16040845511) (lf 16040845511)) (node (lf 204517015437364) (lf 17181802604) (lf 204517015437364) (lf 204517015437364)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 1107976775718043686) (lf 4764803079)) (node (lf 85837127663780156267462668) (lf 1008900880973979692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11511025036863824265240) (lf 6715425583125804515368) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549291054346862616) (lf 6051198666989325418510) (lf 1549291054346862616) (lf 1549291054346862616))) (node (node (lf 24740152582149) (lf 3424585) (lf 24740152582149) (lf 24740152582149)) (node (lf 100617059360903) (lf 6641530507245635469328) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512599404548) (lf 8265060179407863906358) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140752589668568) (lf 90170020102166) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1225023080250851336) (lf 684626310546522128) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11068316684945203691532) (lf 7379409281792660979736) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906121) (lf 972867689868099620) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282128667113555558440) (lf 15839133804) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615582834835) (lf 774708756574732316) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 6715398554930970476572) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 1107982274484158472) (lf 5436448785) (lf 5436448785)) (node (lf 1112522164304265398) (lf 891809494249029668) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 155659) (lf 210014640652382) (lf 9076680879959936892964) (lf 155659)) (node (lf 7896026205551422750854) (lf 1008892084880695324) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6936804533563976614036) (lf 6346436652957855711262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564352197) (lf 1153035862943596552) (lf 14564352197) (lf 14564352197))) (node (node (lf 22541129293831) (lf 3309863) (lf 1108016362028974190) (lf 22541129293831)) (node (lf 303139) (lf 1008905283517022260) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 8264925065921484406828) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 7969732108252646506510) (lf 761939) (lf 761939))) (node (node (lf 112711552868493) (lf 3408225) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940896786378440712) (lf 7895963147455695224848) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15503777927) (lf 9395462156) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 8781388851895389683734) (lf 1990819) (lf 1990819))) (node (node (lf 12013707411) (lf 900827137522073616) (lf 12013707411) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 7379481339386699038744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 140751448268880) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 130855037943876) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1335443) (lf 3350935) (lf 828759099599945766) (lf 1335443)) (node (lf 10330573028832560971784) (lf 963859941058854942) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11437512781245968695318) (lf 7527055295275178770462) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 65426781003799) (lf 108861046964236) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 110512261111943) (lf 3506487) (lf 1071957874169462840) (lf 110512261111943)) (node (lf 88255274414894044026257412) (lf 1008916278633300040) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058221) (lf 6715425586424339398702) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 118757188632596) (lf 1826911) (lf 1826911))) (node (node (lf 9961376916589078724614) (lf 3285391) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 128104447385737) (lf 7379508356586416799760) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 10066550806) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 107763145932836) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339626131) (lf 711652308504789016) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403519221903) (lf 7896125281440327368728) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027648652) (lf 9076464691784659927048) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315726417) (lf 17181573200) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 11074084997) (lf 3408145) (lf 7969876236634862157862) (lf 11074084997)) (node (lf 1269787) (lf 1008898681950724136) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8265105202209998159902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 9076536751577721241612) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1006739467) (lf 3178821) (lf 140751447949392) (lf 1006739467)) (node (lf 56628540203047) (lf 6346364587667236257808) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 7527091336166825705524) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 828759098391986196) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745468587) (lf 6346382606463792283672) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 14496784472) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 127554489745446) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238247673875) (lf 963853888912646168) (lf 30238247673875) (lf 30238247673875)) (node (lf 797232803100295312) (lf 7379454319987958022172) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071978771065159878) (lf 17180983304) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023543) (lf 16509747316) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 1044936280431722552) (lf 2617434119)) (node (lf 103364630364300) (lf 900815593925050414) (lf 103364630364300) (lf 103364630364300)) (node (lf 101717107875993) (lf 8264952085320225423400) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564384921) (lf 91268994875406) (lf 14564384921) (lf 14564384921))) (node (node (lf 24740957888517) (lf 3539277) (lf 24740957888517) (lf 24740957888517)) (node (lf 8486322024707362447522) (lf 7895909104260166680592) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490495621) (lf 8265105225299742343240) (lf 13490495621) (lf 13490495621)) (node (lf 942181) (lf 107762206408726) (lf 942181) (lf 942181))) (node (node (lf 97316511015049) (lf 734172510832263184) (lf 97316511015049) (lf 97316511015049)) (node (lf 11068532865973856010252) (lf 6346436649659320827928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262138234951729288) (lf 828753601303609382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 2097328) (lf 15638241449) (lf 15638241449))) (node (node (lf 118208171548823) (lf 783712101566103580) (lf 118208171548823) (lf 118208171548823)) (node (lf 64324987412517) (lf 8264925057125391384604) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223377) (lf 7674674271766769500168) (lf 6510223377) (lf 6510223377)) (node (lf 16577798361) (lf 1107982276363206692) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 1106053) (lf 210014640652382) (lf 891802893958037540) (lf 1106053)) (node (lf 48929945346069) (lf 756694358199435294) (lf 48929945346069) (lf 48929945346069)) (node (lf 846776247694688404) (lf 7379454321087469649950) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14497235140) (lf 1153040260990173192) (lf 14497235140) (lf 14497235140))) (node (node (lf 40133852274697) (lf 3375405) (lf 7969876246530466807864) (lf 40133852274697)) (node (lf 1351843) (lf 918834390481076278) (lf 1351843) (lf 1351843)) (node (lf 1564827) (lf 7896017206044386557996) (lf 1564827) (lf 1564827)) (node (lf 778267) (lf 738668411999256590) (lf 778267) (lf 778267))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 92919941079177) (lf 6715389541134645952528) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 882790748511567884) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 6789149499130388987926) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 963849490866135056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026049810471) (lf 6715425574329711493144) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 1071984265065775208) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 114362497499206) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 872488965) (lf 3547567) (lf 1071953479478394918) (lf 872488965)) (node (lf 101715094462601) (lf 1008913529518686238) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 7527082316872943042590) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 129751768203276) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 110512261111941) (lf 3391803) (lf 8560181070686570725444) (lf 110512261111941)) (node (lf 99517145063557) (lf 963882476215304259) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548461) (lf 8264952088618760306734) (lf 1548461) (lf 1548461)) (node (lf 778327) (lf 6789140490831622602772) (lf 778327) (lf 778327))) (node (node (lf 87420906365067) (lf 3482023) (lf 87420906365067) (lf 87420906365067)) (node (lf 128105521160329) (lf 7379517363785671557136) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333810761) (lf 1071941933532561430) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 127554355527716) (lf 1892455) (lf 1892455))) (node (node (lf 99516339658901) (lf 878296495538143256) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010555477762724118670) (lf 6346391615862070296604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 90169080578056) (lf 14966988999) (lf 14966988999)) (node (lf 202317388120144) (lf 135254426697816) (lf 202317388120144) (lf 202317388120144)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 1153030367398641702) (lf 13221601413)) (node (lf 1302683) (lf 810742501865848876) (lf 1302683) (lf 1302683)) (node (lf 31339772813337) (lf 7527046293573482151976) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 1153012773467504652) (lf 1777753) (lf 1777753))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 88859811120682653817520134) (lf 7379382255796850196496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 8265042163909842763828) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 7305739396888977145876) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 6420178585566483398790) (lf 3359103) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 15772016811) (lf 7379400274593406222360) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 15973179502) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 135251071254566) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650327059) (lf 1008889885857701912) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466419) (lf 6420241642551826022428) (lf 1466419) (lf 1466419)) (node (lf 1071978771065127054) (lf 792724803009429512) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7986798647) (lf 6789149506826970382372) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 1107986675215024184) (lf 10134560903)) (node (lf 10551960965571011592206) (lf 963865983540813870) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12416622761) (lf 8264961092519480180776) (lf 12416622761) (lf 12416622761)) (node (lf 119311441666201) (lf 108861181181966) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 81000833945388945089052676) (lf 3539287) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1384489) (lf 6641539514444890226704) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 10402988040) (lf 1630279) (lf 1630279)) (node (lf 942147) (lf 127553416003606) (lf 942147) (lf 942147))) (node (node (lf 114908697043081) (lf 711647910458277904) (lf 114908697043081) (lf 114908697043081)) (node (lf 130303739125901) (lf 7527028270378879615000) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167996939) (lf 882806692436803640) (lf 5167996939) (lf 5167996939)) (node (lf 13355938164705535279146) (lf 118759604551736) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 100615985488019) (lf 819744752848519196) (lf 100615985488019) (lf 100615985488019)) (node (lf 64325524299813) (lf 7896017197248293535772) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101206729) (lf 828737106011947016) (lf 15101206729) (lf 15101206729)) (node (lf 17248886969) (lf 7969822192339821985828) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 8781623046772594769956) (lf 1597573)) (node (lf 31337759285257) (lf 878297595452440606) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508519) (lf 6641602572536254922782) (lf 65424767508519) (lf 65424767508519)) (node (lf 14497120404) (lf 6051171644292049518604) (lf 14497120404) (lf 14497120404))) (node (node (lf 79791760605864921497911300) (lf 3359023) (lf 8560181064089500958776) (lf 79791760605864921497911300)) (node (lf 1351717) (lf 963870381587324982) (lf 1351717) (lf 1351717)) (node (lf 855787295240175770) (lf 7896026213243641315372) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826971) (lf 828740404546830350) (lf 1826971) (lf 1826971))) (node (node (lf 7527046286980775231620) (lf 3260771) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 128104984289447) (lf 8264916043329066860560) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933703852103) (lf 140747891376140) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 1107982275423682582) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004497941) (lf 1008885487810928656) (lf 29139004497941) (lf 29139004497941)) (node (lf 1360147563759878158) (lf 8264952076524132401176) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 130306155323589) (lf 76974940848136) (lf 130306155323589) (lf 130306155323589)) (node (lf 909415) (lf 13288505414) (lf 909415) (lf 909415)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 7231952430489609371686) (lf 1409392645)) (node (lf 119309428007061) (lf 878300894658461736) (lf 119309428007061) (lf 119309428007061)) (node (lf 100617327796375) (lf 7527091324072197799966) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 17181016076) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 110512261243017) (lf 3350935) (lf 8560226107782356140102) (lf 110512261243017)) (node (lf 125905692565637) (lf 1008918479804039244) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 8560027921910960783380) (lf 1843423) (lf 1843423))) (node (node (lf 96216999387271) (lf 3195253) (lf 96216999387271) (lf 96216999387271)) (node (lf 8560118005452542083208) (lf 7527172381168909221904) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135164195684672269221896) (lf 11141341222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 135250937036836) (lf 7047274535) (lf 7047274535))) (node (node (lf 12147957909) (lf 810737553325326360) (lf 12147957909) (lf 12147957909)) (node (lf 8781505959783715618958) (lf 7379409283991684235292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988943) (lf 107761266884616) (lf 14966988943) (lf 14966988943)) (node (lf 16309182643) (lf 135255500439656) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1105927) (lf 3211543) (lf 972868786762481702) (lf 1105927)) (node (lf 10478020865789331144716) (lf 963864889196724268) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825639465) (lf 7379481348182792060968) (lf 3825639465) (lf 3825639465)) (node (lf 53332287234073) (lf 1153040261258608652) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 127005338443943) (lf 5829873768000938803216) (lf 127005338443943) (lf 127005338443943)) (node (lf 55530505150469) (lf 7527172402059630149686) (lf 55530505150469) (lf 55530505150469)) (node (lf 141302345490641) (lf 9076626827968315326484) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 44531361898505) (lf 3473791) (lf 44531361898505) (lf 44531361898505)) (node (lf 59926403964965) (lf 6346391613663047041048) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 2097179) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 13288996934) (lf 15503777959) (lf 15503777959))) (node (node (lf 84022336846697872777953286) (lf 878288799225069596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16308936883) (lf 7527046286976412385308) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 828759097586679816) (lf 5436448841) (lf 5436448841)) (node (lf 16577880247) (lf 8560036937906308562980) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 972886382975057990) (lf 11208351879)) (node (lf 122606218043535) (lf 1008901980485607470) (lf 122606218043535) (lf 122606218043535)) (node (lf 499763) (lf 7896125290236420390952) (lf 499763) (lf 499763)) (node (lf 1777865) (lf 130851414065166) (lf 1777865) (lf 1777865))) (node (node (lf 112709673787531) (lf 3342681) (lf 112709673787531) (lf 112709673787531)) (node (lf 31338833174537) (lf 7895918111459421437968) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 882790748243132424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 17181098006) (lf 1876163) (lf 1876163))) (node (node (lf 936828446616682632) (lf 878296495001272336) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915728511117) (lf 6641602569237720039448) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925323) (lf 891820488761327684) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 12348981304) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171532423) (lf 900805692213452828) (lf 118208171532423) (lf 118208171532423)) (node (lf 93091568025198314593337364) (lf 7896026204447548293148) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724066449) (lf 8560172030501967134728) (lf 114912724066449) (lf 114912724066449)) (node (lf 140753998905528) (lf 828752499174735908) (lf 140753998905528) (lf 140753998905528)))))))
set_option maxRecDepth 524288 in
private def p39627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4836148818b042a107416b81e1111a21864978860866f0cdc2b380c8a41717ec8c94419856e071c20ac419091a1052904c2530d66204c8788278a40f1b0c281864aa28b021c8a252058372186a901c6bf0dd13abe02580c10042046a106c20d1d5a08847bb420d843e08947574209841a008c1045201852e015416051ff8d6a46028fec5790ba13a8e7518eaf1eee085477a4ea3a3fa3ab410e8ea2a3fb088c10b8eeca3f706340e4489d926e22728fcc73d0ecd47de39982c8a3eb184c35351f38ef21e9a8f8c0d5022d0a26248848b0d820a228f7c14b00650bd625e84bf05e947b625d8444a3d7063410351e98df61bf43d350ffa1fe0e7a8f3c0ed1815477645f892a9133477444c51e5903a248a155c28f00820d9415551e381aa055a8f0c6c30d4d477e06a811aa3bb25544ad511f84ae447c35351db8362437a8ecc75d05e90a1e3638286917b258c24488cd1179475e21791d592ba22b64a788aca29b12fc8a6426f84aa09ba8e9c6c10dc9474606a8118a39f181c3e051cd927e23728e5c7c3124a24fe4a9893ea3930a6c1a88032a35b019c8d651c7883e0b5a8e2c839103b207446d84fca3871d2c27ec4cf09f947061d687a6a37f133c03984fea37b1c9415787cb8f9646ee4408941925e25028dcc3db093d46de14c87590e2146d68838838a367027c43ec87d2363254c41d51afa20e248a8d6c4cf09fa027c8d5c8db12a220e28d4c7110f7a1a9a8d3c28f22820aba8d2c4a7098d138e26684e2a347254446d51a19e563d9417e8f42a33f1a942d4519d851e0aaa8cdc0770185466604385d0a32f133438c852d09c521fe421887ea32b15e42d451938d7e1b928c8c3f10e36011415651838e3214c43b3412188ce221c4a888b0823b047400c8120a21b12f488651818d221b4a8bec4e90b5145be12981d104f1454e36a86918992165648a89171191164612b828681ef16443488594819720c44394005801e00142c380f68193032c00b80c8904301dc064481f802a208440f459981b2166408d513f8daa3bce40a8e77a1da2432432c94f10c939a60068001227d024639683190ee5023e14c843906460bca005c06300ca019c03081590122023c7348e771de23d7c7a483a71de61cdc00583d2a2a31c6c155400b80be463c7cd800b00020c4c8be8f309de7017c8c78f9b0532002c00082f105ea0c4c2218f311f421c6c39d916e9cd30584031806122a23bcc2dd8e68a2a30584033806122a2460473c91531f5546068a880610b7616e473f515182c2023c048815900ca018402f800b000245447b08e791e960e9c14c875f231e0bc47d383130e723ccc8bec71b22df1d9c492882110fa0aac1ad83d0a2a3023c046809100ca018402f915122de46048be918f0b7639ea8bec2990ebe0e9c73d854b063e460c8c5516f811e024403280612302135c02f875f0b7634848b7917d0a25460e8c182f2a2df15048b78e74a31f0a643a9831f05e145c6006800122e146361f1849ea317135c2a587510a2546261ed8446a30f45dc45948fb92a2248a413c82711f6198a8c2c18d0415460e0fa8b74a30316ec737515182c2019c0309150a2ff135414b805d0065215e8bd8766801300240008856905720ac4a1517d8b6216dc32286a69a5334a4353517ba2ee24928bcc73300ba13d242bc1a710ae198a8bbc95310f945d62298b70910b063c24f482f905e221242dc82f10b5037612d80dca2e70e941d1849ea2df003400087190e7245ba8b8c71922df1d9c89c84e4a27f198c89f84e4a2db24bc47d515b8af217cc2d4486fa2b621ba8b5c799077945a63988796a2cf1d74179516585320bd28b1c193040945860c68204a2bf0d3c1e183bca2bb12d4136515b92b224328acc1c3036200ca8abc1ad037a00ca8aac2b3070d454e2e085cb1f2d45467b08e710b763d7a8a7c5f11ec14536363825702aa0a228a5c2990ebe0bd2421c9471085452634586d8a27b069c46a8859925e216242bd13d10ad451e4a988d0a28b1d7c17948f192b223c28a1c853121d23d64aa889891e7245c47a4831906223ca457c8f5122e22ba89bc255226d450646b890b110544fe468913d92a623e289dc767227323444a98924a26f12e41375135812a3742498c9310f65255e1a783b89263255c4ac8930926b071c279861e906720cc49a5133889e44c624c83c0a25f044c137512d85360a7424f512b869e0e32894c4b7224f1e54406512585fa3cfa891c83310a20592434c8c310a725544344835906a214a890c2b1095e0e1a88fc195050d44761ff88c3114b2554452511b89b2136c353511987b6445e1a784af093d445625881b721bd444e1ec842ea22311bc125510f837e0932886c25703da0a1a885c33307a5442643d910792a2221a882d0e90995440e0958e70a203258c465c4c5106f20dc465491b903a246c37c50ff902a257c450c9371141227e4ac889ea1fb063401950fb84ae0a2287cc6050c3543de12984c904f643d646090f392b221ba878c96110ef245c43b50ef909a43b64ac8956a1d71324874c95712b22302873c255022a439625a826ea1c7129c12884c901d22324132886d906a21b2870c165109f21a44aa884e84db09540dc826ca1bf095413650dd84a21aac2538262a1b7094c35a82788db302fc12646d78db21a3436b50d988b6132a86bc57f0b9d) (ReplayFast.packedGroup 6 0x1cc911491580e64a0a485c28f22a1098e128826284eb094c13a427b84a609ea154c28f05510abe14782ae854f0a3c15342ad851e0ab2132c25104c9099e128826684bf094412f426184a20982270c4cd09c1139e26684e69213114c889427984a609e213bc25304ed0b6614882d885a30a4416844ff899e13fa16ac29105a90b4e14882d28a03133c28048cd8a624b5a43cc8cd10f122ee48b88ba917f245c48a482d917e20b2425c8bf1095210645f88409053242c41448fd921623f2471c90b11c523b649b88ec91d324dc4744895926e2252428c93710a1239e4a788e6914f253c45348b992aa22e2412c955104923ae4aa88ea8eef25643bb490192b22402454c9591151241e49789489037254440d4777925a1dda37cc9210df1241648f86f88d33242434c4903920a1a62480c9010d3122ee48386989173240c34c44899176122245bc8b90911209645b8488802b209400a48239046005240dc81b002920a64148014905b20b400a526180da498219bc241066d49160399244889b135c226525f8a4e497a17ac29905e947de14b91f685571c8415551c380e6470a8c8c307232102463a98090a1cb0954872419784b2065a1acc29b06b10bc614c82f085df0a64177426b84aa09aa138c25504e10b2614b82c8858f0a5c16342c3852e0b0a162c29705890bb614c82ec8a27135c28943e5853a0f92160c29705810a1612b82848517095c145428384ae0a0a27ac4d509e9110e04184428c931d6c324408f8106023a8c7c07f231d452e043914aa2f313548bc52ed8e7e4b32975c06d00e63a12974c5a109e94b9e24c8495088d13e639e84cf245a13e2410c31d02de2082972c1e500654b8e19892e182ea030296fc13700654b3629892cca5bb0c848a242d78e7e0a448b382d6872301e414c831d074e0bc21c5c38b091e0e4296dc33102de0302272c53109c94b660b79238a5af011c27252d5839200a408b5225828e060a47dc73b22ce4892443c73d110e23ec8fc52638e5e498a88cc4bb22314b4e0c9820aa4db243c3684891917e224246dc30124d9221e14884cf110e236c16b84ff0836188410549478862127a424c947109204ba968c5790b554b3e028855d2435479639e91e4a59b011c8c1913909c904861808120a35f0c048e39167a35e1d9a221c2990886459a965c81f11b94b263508654a58f1b0c32752c5872604c2961c6c7258315e42e742f385320bcc178843122e510ee14c843a89cb133438c84e4a57f0c6c8a251dd80ca1d9c8ee92b0a57b21a426152ad899e4ab295dc38107a94ae626684e4a56f0a4416b526d85221cfc9365243852249841cc9242a38b1cf48e252b582b6027a8ecc0830532110c8ec52b38e7a13f28a2c29922894ac601c822101414abe0a68032a55b18ac27f514588724512955c0d90d4d4aa638b91f888771d7421d52a7a27247e28eed1dd10814a968d880a0a547062c10b81e0a52b08ec94a5215810a4852308c6110d4d17262e486a68c93135c04286490a254836037920ca5430cd43b9529f801e04c292dc2ff00ca496a89fc6b3227d4a762bc86a68baf48ec2e9c5d30d3a175a94dc7230f914a661398206908b25444225297847a4a5602680c6a527033409848b592b222d424452918316085c02381a6a51f0884331528da4e64982945d285013949de315927690c722fc43152898f724962943c72901494a1642088bf11ca13ee26784faa4ef133c17f874b24ee4a0e20e924491a313344685281847a0134061527f8ee2030a91fc073247e491293ec299228949ee33c8246a4b71d248e387b90fb6496c44849538fca112a4a5c231018d23e602680c091a3011c33188f911fa254c48588d11296139437787daa4d701cc935523fa47e224247fc18b03c2198c43188bf11fd49e63f28650a4ef48cc27f527589fa49ce098921711bd49c6350869d0c95494e468895300e6494a937c047031613940f088cf10bb254442e46f18de21bb4936c41d05ad498e26a805724c5496647192590fb510262048403093d49ae91e9233238d49060339241014149a62bc85d4a38f0a448e34287850e478a933c18b03c148563a884d70a9e48528c7c3a7231d499638387090065488e267842924464914919d23311c5498e2d284f4a4c31d0c27e525f80ce48f292ec5450ee5496e45f894c923b254c48e86f8a4b3242c4a5525785320bca46bc03d0ca61f0c415c82b11ad49568d8809ca4a723748e15251a48202728e3c749238d02963bc87968147028c00080a4887710ec179524f899a00f4272524d84664612925c357093d49262bf8780a36346c44685247807a194a922c2910e960b5a047c753011d490e471923305a94906420923f917e23948e1523d899e1d1c31484fea4770ea48c7523984820cc406452378f721f6a907c9290ecd048620e83f50242483a91ad14711b948ce485888e903b207446752318702169408d522f8e2a1d9a916c7672457468c491437f86fe09a48f84653899a1c8c27246518ca21a6c32952298cde489e302864ea44b10a490752238e8e18c427f5221a3f2019c90fc929243b028441fc90b107d486e11c8077018d11363ad807b0a25112e2258493089946461479190a41f0a4490752199116485e4a38848a42b190428952138036005c102521185220bfc16a91b50141483e39f806f05ad)) (q (ReplayFast.packedGroup 6 0x3cc497780692386237c470921710c23a1c97b812f0266003c06782cd03c64d3431887f31c9d4bde22691c311c2241c80581d103a63cf47a087ed246e3cfa977cbab0c6218ac9ae8f3f0fe63cd2807d2eb1dcd3a567958f13089a4bac19882f71dce3cc4794935b1e5924ae495935f182f2dd463d81d3182d3a1e79b93571e5924ae5ba8c7b03aa31c2425c84b1255175e25e828a889b113479985d7267a4cbc39593391d0d175e98c8e9100f64c6c74a444d965e113403c9221201e01e419280c7009603242eb8182a01f113403c92f91e65208e41181309117014439584f4889b222c2268f2b1e664cec9a3500b8e7e1d2c809488b9e664bdc226cb2f25d63ccc03d844d24224c6c289873725e201a497780c7019201440258159262e4c7c067900b0732403c0988429242e222a807d0290a5a403a805d0270a5a402a977cf3325d62cbc97792ff00f648449778f33267e0cc459780510186060c93187f910094bfe03d921125fe0cec063805126294bfe03d931125fe031a988c07b24224cfc03d921126364bc430a931326a6085475452ff80a24d02978cf0d0f5a3c3a977cf3325de01ec9089310965f4d2c120823d25fe4bc459792eb268a3cc420a8ee71d523cf49b083f51e594d8666a86310fde3cfa9a2c04b268a4d8403c80c526c70c74795534584824d129a5d2eb25e24bfc9a58b2f26c305d4795534b9e66464c9a593490bde33ba9aecf2d1e5210749ae535f897a0a0a9aecf2d1e6e3ca4180873f00d64adc44788e323863cc29adc41d247d3a563d68e94a6b33fcc75b8ff9259a3fda9aac3dd032d4bfe03d931b24224bfa921c3251e0b01e40624b2f9e664bac597924304824d549938f05047a4bec30e535786023ca2782c07b089a4844910844b26ae39ac7448e911e0a3a129abc44b12aa3cb479b8f051e514d569a093479e62145c797534180f6484499fcf2f0a5a3cda411d2171045490e921933d165e4bec30b481d80864c0439e881ca64b0c7403c926ea63b1cf40368043103a4c02921d31d04763ccc9938f13165e490c97585d326963cb405c80a7030649bc9a08f28a63b2cbc9928f1380f64c6c97f4f05883a0c0463880b9166d25567868f051e0e3c4c780871900d6255297fd2ff1e65490e921807b24224c74803852d20352cbe73692f1267e1cac99e9347047a090479993270ba624840c18b2ea68f4cfc39592f11e664c9c99e92eb0ba624840c1934aa67f4bc4975933f268e08f412085d31dce3ccc9938211165e02e4053818324de4d4e79b8ea91e5a3cf40908f28965f10545978f2d1d520fd479e534d9c4618ac7245347a67e4d1c11d934ca6a31b04142534d9e664c9c97892eb269602e405381830ba64d349378f28a69b3cc426791c311ba01ac1488ea91c4e3b9c0c5803f019e207a9a3cf33264e4cfc978934700f24d3405c934fa4ee060a9a6d2eb26972d049a4cf311e6a18ac7735347a67e4bc497593459e523cb49a0d341268a0c0479b5345a47e3cc29a1c72f25a14d0620e8ee6a67f1a0c03d844d2636144c37d805109ea15e42ea869b267e20040c1847b01894cfe4008331252a186a99ec07b24214bc634192f0a66b1d342e952f1a5e201ec9778f32a5e31a0c99a92f11e654cee39593399242174a99acf33266a4bda99bc57d01b94cd6799844d266a09049885133897644ca99ac68310014cce3638284a663107420f8f12a65b20a444753298b0e138a975d2eb26594bd63948772a5d701dc975921125ea01340289328a65f3a3428b8e8aa65b01dc97a932b8036488a994c23926494c9e736815d1c4d4c9697d8618a5d74bd400d8077244601dc992823704724bac796488b91160b62992c07725ea006c0599222a64701ac097921711164adc922873f20254c86424888aa63f392c2968e44a63b14dc2959008a6371d5c28953199d22148474653179fbe14b47ec53159fd614b47f2531386623cb297ad2f500ee3cb411b80c706623caa988cf370a6e3cd2987c2d5243204ca985d23324894c062c39196a5eb01dc97a80c7243608c497592110ba64bec3a687730e561862975cf351e663cdc98085d31e624bac983d26f1e554bae39e853725d63ca427e930586024c1297ad2f5066a3caa981c58709c14a0e94191c2a5eb4bd403b8f33260e08e4061930326163caa986c72f09e94c2e03b831d02ea39b49118f311e52389c0368189031a133c14891c3019e3aa446e9309807e207a983d2f505ee3ccc9818f351cda3cdc798806d0e7a13f4982d1a3124624b479e530380ee4c06289875725ff4bcc79b52fd831a488a97acf3325ea3caa97dc69b0d42174297cd22125ef3cdc2908f30a5eb01dc19a8f370a423cc4289875725e71eb479d52f1a4224bbe79a851f1e614ba607d8032a5c71b0487d52db897a43ea89dc58700861c6489d9196a5af04c490c82d4a5431a6c30d528391ca224416a52778ba649be1d4925b8eb20bc2921d2432022145c80352438a56147c8025223840e082c25e86c721f548863af8512a4231d4428951bd825a207a8d7c21724dd23fe10b88fe85e70c6c17948d78a66235a8a8c0652421444e294922092b30a3c8de49558e7e46ba4a8c7432485253e039927692931354974493780964b8a497c07525b524b629292a892431d34950491f883e496a378c06f0de10dfe0b6837e922f) (q (ReplayFast.packedGroup 6 0x1d6e422881b025e062494c45c78e7e1c648c192cd05ae249420d9147249a23ea093c00f0a8e154411d81271e69001600785511e6a3ccc00785150a8e01ac2a880b70b8e00143ad81751e6e1cfc78989251246451c88392b70f7a1c4c711841d1c851ef6783841d1fe51d6e002807b00d603040268f370e7e1ef43ad400580f600140ba92fd1e6e1cfc7898925228e3cbc96688fb8e263882424c71911f50016035807b0182006c025804d040e082c139841b201248dc0028e4b02ba2b322e3c00f00d6151c28a85c71e6e1cfc7898923220e3cb446d8ee68eb71cfc42488db1e0e4b3475245c78462049e79b873f1e5e4b3475440b7801e1dc405b81271fd5063e0c7844e824f02dc19d800f024e0bdc28a875b1faa3f9c48b85c68eb70bdc28a85471e523f9438c88fb0b8f3fbc3f68ff0824f02dc007833b05ee14540938fd50e7e3f9c8e191a312461d9c38b8fec824f02bc17b85150aa2151c0938e6b1d0a3a3c745873f0e324b34733924d083645c416b412785ee3ca47f48fe50e7e01ac38c92cd05ae106c781924d1d6902de79b80b706620bdc0078515024e3a14744806f083a0b5c38b8e96824f02dc0078f290b8e25541988ff30e32359439f806905ee14543b382d711f6248c20d9001220e468c16a91c307323fd47fe875b024d255639f806905ee145446d87bda20e3f822e3c33105ee14542a3855d0b8e3fd47fb91c32346248c4968ffe8b8f1cfc20e8d66816f02dc73645c3a4a61c4a0cdd1a3238502de17b800f0a2a3ccc05b8f0d1e021cfc0cd8f092386468c49185c31d663c1a2e1c55d1e1624b4788419b9e1a3c0403583311a660bdc28a854712aa3c1c3ad923708364bc4093c5c30b8e1a9c3de87e6816f0cc400780af017e02f405b82f70a2a066c09389671c8e35a48098fdf1ff201b48e18951201648fc47290270836107c448820b041240a416a81950eaa3932723c2f71c8e3f6c7ec806d1e1f1cf427e87192459391e17b8f332016391c7fa8ff323861c6491f88dd0836451c1058029031a1ebc75b8ffb008e0e048064e4780d60bdc723820b08363c3c95b4e4780d60bdc12c81951e1e4adc16a91c70836391c104500d89c6160c08d4e4787320bdc72391c323463f864918f138ece1c5c38c900c9c8f0e4c80c90150eaa391a787c88f220e238c49191c3200a3ace38c876692cf049c0cd8331001e02bc05f82f70a2a15744b38d6920263f7c7fc901b00da49ac8e18951201648fc81488e5204e106c3aa88910416082416a81951c9b0e4c723c6c70eff1a9c3bf87a692cf157417b851512ce3f6c7f08fdc92cf157405780bf017a02dc17b85151e66402c4b39011247e106c1058029246239324b3c0af017e0bdc28a8d670836259c1054d6780d60b5c95b8717111e238c8e1901692cf02f405b82f70a2a00a49188f312386468c491922f125a40aa093c19b0662003c05780bf017a02dc17b85150aa2151c0938fd725fa21267fc873f26b1049e17b8f33024e3cdc794806b0e7e21248038719246e106c1058767005206344928e471d7a451c0239196909301ac1118849246e106c105818d1e1d21264248eb908364612093c2f71e663cdc794829100d61cfc4b39007099a1c6491b841b041608240148189031a06543638ebd008e391c27188cf220e206c6b3812705a9359e6b3929d15b139363d7901c9c8f160c2c2811b070240724b3c73f00d63cbc91b92cd0836082c0c68ea890930b5c38b900c83370cc400780af017e0bdc28a8f330336393497688491c82259c7ed931d1fb1259e1488b2f12ce13348024e419c8e390472291c30e32468c49191f892cf033c035900b165e4014021900e9093145417b80bf1c9a02bc05e855d25d6259c11188491c8e3904710818d1e2648fa424c15d019e4bbc7ed8eb300da1cf427e91eb11be09cc42452ef965e3cc2976cff51fae2cbc72152eba0223f745978e489c9b404c7ef8b2f1c95259e4b38e471c82470c8d18923125a39324b3c15d12d6259c977806b165e4bac0c6820b08364bb416b52ef9fb63f86036873d09fa468c491892d1fc14bae067806b20162cbc75d803f25d6106c1058189105224a43b392ed8e2e405a975c03f201601ac067815d256e222440f8189040e09cc9914b2f80d6033c0ae91c3247e237c20d9217041209cc097419b801e02bc05f85510a8e2cba002c00525d63f5c7fc92ed1d6d00162668fdd1d7a392480d829100d600fc0ae80cf0e26233c469881b1086066c00252eb84463acc7108ebf22771cfc89d52378e320b5a804d0091fb23914035873f256e05740679320a01f1c4c467910710364adc0c48f138836082a787cea91e5a088c79a4b2fa44606340ca8618801f003c03c8b2f1e1e0324063804b1e2520767fc8e43103a3fca789d221269d3c3e9b1800e9d2b241c91b4e878366065a495c7170ecd1c4e0219300889b10a491b400f9cda3cac79492eb165e1134007933d066a3cc40368f33019205d40ac874b2386237446f88e5228e485c44887131256174c999874d12421bf4743841b05b20e4c3d34e879d0e311c0e88ce09d0f07540e98c3c92572eac318862b1e7e1fbc79a47139c46033c09883991e1e2484389872b1e0e010c994400f9cda4bac226800f1e062cbc74a91a11255003e79492eb165e11347898e9501920564807892b02ea) (ReplayFast.packedGroup 6 0x20e442e910710760a44780841d03161bd416891bd03bd48b61f882a6a41f21f4156432d80b20cb24b3c72712cd3a26399805d1d114786041843924ad103602c840d058212d48fd51c78072087c88951b5807a02821e7c3a7079d466e01b80612569465e32085432441461e2db86a68c7b16c431dc63d0c761a9a6b3cd67055945c641f920ea27715044a4510b86360f52815c60f0b6a16fc35350298e56155c4a4502780ba3a2a4a4c0571291240e2c988ed12053a2e18c8e8a8b931cac7ec45c58b8a1722196c32d0e5a407620582c6a02b0fcc80a501b8e4e138a80ac7250559404e39393288f03155c3b9457b8af61e02808c7510ee5403e1ed8448879f05cc1e7500da30e119a6b3cd67034d402e0c68590a0131d1416a5001833620e27fec44b083a31c27fdc08705e53fe63a2806502be0e6404f8ff3a36a0b527f6c17907a93f96067839902613f860418e8a9fbf3f6c17986fb058e0b14200837122e6127c21a82ec9fb70de420382c09fb3151427a4f3d8ebe0bc279cc371093d3cbe1d5910a9e2700dc0ad8f1180c24984786d1ab01393c2e03c80c69e1308e48cd4f07808e0fc41564f038ace013c197921a9e0301bc20e92b69d2f012428d8e97055938867108924801f003c0624ee787b612ec2244ebf837e43e275cc1e9032d3ad603b8237018d3abe197804f00f23a2a752c72d05893a5e8bb892523f13a4e30291e09d2318149634e8d833621ea745c7530e5a3a2692b82f1058e44641624e858e660b1a735c7330589399e99285d29c9f0dec1624e4d842e392e424862b104f209c4704e478316033c01f8e469c9301dc11b80c09c8f133c96588489c8b013c1604e438e7e39068c8871b10ad20b641688e50a01388e03c831d018138868bb82ac9c3f01ec2a980c49acf21644404d3b80a2157c0624b2f8e361d9a566c8e312521cfc759496780924ae24aac73f06060b52455c825115610ba49bc06506064ac2493c04709c1245e38c92a70e2523ee0c692df23d50ed61da925a91b712f422441df831608540ef484980e24ab21bbc7b90ca61f6c48388d481af127c1bb877d01ad207644e88b690371b4c3f9c8b9121d1d6e1ed840e8ccf1f6c48389268c470f8c8e741a586ae1c420c4c69b0d421752096c69f0d4a1742093d23524c1003e34580c0800b003c27b8005024e04b403c92771e5504b61928f36824f3ccc00281270f5a01e49838f3a824f4d8c00240d781ae0d62007cf2b001e00149b181271e66001403c926f25e5049e79885531e6d00160028f2a816f16148cb40059e52001405b812d001e159c79a8f33001e14548e188e122da06240d288dd228e154c2b38623024e05d471380432605188e99385c700ee4d242f78660824f003c0c481a50e96154c2b38126889b0e047574127824e113477393491e5a087456d41a58a2a159c79a91c311c245b446e9147042206941188ee70b8718ac33141a59d52011c3298f3c8313157c797412780ee049a099c3e708f904b600780050aa63cc2002c0b7001e3ccc00281a5025a3a147488e8f1d1a15747458515026605d42e18e1e8267494c3898e1f0f5e4aec749412d834a001405b800f1e66199c2b48f290a2a3cc4311812d02b24c9c79b87af25763ce2096c5152016133c8e188dd11ca237c90b812d1e6e14548e188df242e01ac805818902ea1fcc3ad81328fe705d428a91c304822394448806b0fe63b9c0e8875b05b11fce56d87f31dce18c479f4189a38623748a38f2f0e260622096c241112201ac14880770b8e4c9c40d812d025e033c0c4c7f91ca104b68a3806b052209cc103820923d6062420d82d9025a207c40e8e45008e388240ec713007e3ae2311c81d1e6e470c472889120163cb4035862311b63c1a40ed1c311be485c47284cf00d60a4403b82390b8e4c9c40e881b06022cbc72046238e320c043b389251246451c311871300ee08e42e38e408ccf157479a41a59cda3ca400280b72016199c0d2481b80ee171c72580cf025e09cc10391eb03123afc01f882c8eb70e4c1e946679e66003c28a86670eb6113632b800f0a2a3cc49a48ee723863d04470890708991ef642990dc889b1fb479f844d1e791d6e03b85c7264e3cc426791c311ba237c90b806b0522389c067812f04e6081c8f5818926123aa2365c48f04dd199e0078237047601ac32b85151e623aa49a48ee72386238443092a308523cfc3f68f40834b3cdc00281a48c4701ac88391a311b6470c78441a5801e14547988f2d260a470a002cf29000a39b2069c433041500160078551016e001479a807b1e66188c0698937264e3cdc0358e27019e1c4c0218587119e234c4228843026203e41c9835b0799049e99580c081a7003c11b823b1e6e01ac1488211099a1454799812701be3b9c69d8ea9008e23340c588cf11aa206c42c916d01a60692093c5151e663b9c71381271d51188e00785471e5d171e02592e0800b001479b4127808e033c2c387bc800b049c00241a5a5220694333866309561aac13286cb0c462404433412786023cb2002c00f0a8e01ec2a885151e66001409389370b8e406c803913b1c91171e03d89370b8e3cbc3ad8f368f7b13340c5881b0f791d6e39f9183124a451c3898e231092393c3f68e508b8f01ec49b806b05223cbc26685c71c96057406780430b0e1d6c3dec8cf09c1)))) (q (q (ReplayFast.packedGroup 6 0x81421e84391a7a509ca28544d809e4e2aa13c69f0d4640442e387fb0c95404634f86a30aa6159c3254005800a013402886a30c39171e3949010800b072c17b86a509225134a278d43125e514c06385c70182515400285a9284e1e5c1e2941305ee499417894511a79509e12c825b284d001634f86a30abe1574a0f85470c9a0a64a288004a8ab096412d870b0e1a00caa29c07b1a8624bca26812ca8a334fc17e8d50a89f0bdc9c58d42a89b51340bd8d42a89b500417b80c90ac6501a9c5c37d2715359e39283f91acd512e396832b0ee55126884919c89fb147427e544780a6045aa22c6a50d3e463c91d85d882ef05dc02580c4a887096412d8299010e00caa20d26f0ba946ce8d9919ca87f1a9434f825b04ae055c1d785cea87b1a9412a825b023a045c02b85a6a87719fc2b85431874e01fc9379430a8730bec04f543780f60144a0f85470e0213d2a1ac3990e8a4b5aa19c6bb04f550c6352869f1e7a173aa17d0f5098d50b629a853d1b053cf60438f3ca857230c2615429913a231aa0bc025004e1d34a0b541d8ef21d6424b849b0e5250748db87df0891253e293894ea84b086c31592ea9aff35fca12851b0a62361a6bfcd7f1b0a14946c15425a84a3622a13c6ff0e0200caa00c72f00a21564a0053f5a7ea3522a12c5191b2145068a084e2a847135c2e7541b83ea506aa10c5530ee5507e12c825b09aa01440194d1784b2096c689917f1a2d34de0478d3689c3451c270541d8532505aa0dc7e5089150660a38b0aa82f1ca424d86a30ef21c443f887c09a2f00dc01e8d1690ff21fc07c4d818922126c9788d8100b2104aa0ac46d0825504e3fb88089a2700ec01b8d12a823188427f540f8fd22022a05c72f281549d60369274a81b016c8fd540b8b3e029227fc06709fd50263bc91b6a80f1a8c30b54058e5e5002a01c73b0ecd50062cf84f4a7fb019c18293fca7ff0bfc9fec22501414fee1f9841f1505499612c825b24c9235e39188d6a7f312443fa8808a7e74fcc15553f780c6084c04d53f59a96146c6a853f3910620fc94853f189c646c404f52678c42106c031821324cd4fbe3a982f08c7f18fc2244d8184b2096c16282970dfe00ca68ccd190b12161468b4d199a32162c6c053ed8e7a46b29f5c4b31011209e314882724794fa63af8e89810e3a229f3c0f504c94f963978616a7c710ac456c4c7115a23129f0c29b05320eda9efc0db0d4d4f76355931ca7b744dc0299398a7b307e40ff8032a7af1acc12886ab11714f561aa83bca7a702540b453d1897a1b141008590a79f12f40f68282a79b1b140f78284a7971b140f78590a79312f40fe8282a78f1aac9da53c58d564ed48a186d2a7871aac9da91430da94f0643786d6a77f1a8434e864ea77b09ec1b7c86f0da50dae1b7848106d54eee87690f3272209ec3cc81230bb14b2636192c90bb14ee630286c30a0619ac903864d276f1f3c0e59208a76b12b40748264a17342e4706851d217d4ece40c93aca763050428685d2a75f037c0918182a75b12e440446e58d7a19c437253ab88f60f1c9d253a9836e10529d3c4a527014e9616e8338877f1b0c28685d887770efc24a83baa7470b6c22553a183e6092a9cfc14707994e764ae8812a737043489b53998972437a9cbc75d05dd065e3068196a72b01fc17653938f424e4635d8814a71f160406e538d81be0d9a9c5c73105894e261a391bca70f10e40419160a2d7048c8b548a391460e7a44dc4a907b2115415083fb11360dba9c2c7310585228e43b88a287fb0a841b4848507f94e0e398880ca7030d1c1b6537f8972202a9bec8190dcd229e2bc85a69137229c44d537b897209b29bcc0df226d4dde28785d2a6eb1e0c40653698b024da29b9c2e723d94dc641486f8a643051c1db48f391e618da499c9310f661a549908932a6d7041c9b5536f88be13129b6c7a110294dae07e8032a6d304ec06e536787920ac419c536587b6104a9b1c7cf0396112a457c2e1088910be457842ea6c312dc9aec81910114d6e21791d510254ca640c9328a6b306fc30d53578eb20bba9a9c609032d40d617d9034a69f44dc1c0880aa69b0ac4208534b8c0a19329a4c10b226d4d1e2858710a68b0b3421653418bf61baa339c6bd0ce61b9a99fc19908294cf63399192a67706fc209467d8cfa482a997c07f00654cae3d08930a6531afc37353278d7e17ec3745323821e0e32498c93110294c864758592917b1f641ec88bca60b12fc982531f902643c413d531d833e098a98cc49907114c5e3028616a62b071486f531391e6205a45dc8bb12c122f645e8816a6231f64409530987b222d2983c67b0dcd4c160a192e2a607050c1de48f391e62582980c61725ff016c98652f980b20b0297bc1cb0f9e1122979c2db076d4bc639682c2a5df214443a52ed8976251c1e052eb80ca149c3a580a1235613fa970c23123d54b7e39692cb809e0b12963d2b50aa607d406352b58aa64cf292ec72b24b94ab680a83f320194a9e10f8f0710fa028a951c049202a450432950fd80fa43f294cc74b05a949de38d803b107620e48bb910712160ab44aa84a9068e49da948c0a10016028a93bc73f00ca255495b83d9116f0e7c45088b6a4d71cb43b944e580724ac48d884e4a4b705648d643b580fe0ed291bc73f0ecd48be39f9182a37b22d444b836c83bf) (q (ReplayFast.packedGroup 6 0x501221ec7790eae1e9a21dc59f22f10dde1bb8d42879f015446843779aa60f3c1bb843b000a10f467c443b86ee0bdc248938b00b2504c680437785ee1a9434f843b1afe33fc1bb8cf309390dde17b8cff153a0ddc3e787f1089e4e2c1be80171b01127654e82f719fe362c002854f1afe12746c986a508761a7c3518d290a2a0ddc67d8d131ad633f4182821b1a6e35f267fc75324de0ea40138083283a0bba67ec0611a3a366c0ad8f0d247933ee39487531afe145421d86a50d3e1a8c9c5837d002e0b0c91d925708da34a46c98d8b1b3635f40308cf5844a209a54ec69f0f320bdc6bf843b0d4a2a74679c54b0ba92a7617b843b1539127612a825b070212740bc856b00ae169408f4a9d8d4a1a7c3cc85d8893b09541c088ff023a015c2d1856a889f35ac6cd83050fe235f21bbc00506ee1fdc686437785ee0ddc6bf80050876153c351844f19ea020c221920724765114352869f23161752227c2f706ee1d4c21d86a50d3e113c93e82ef07521762227c1cb0922125c24d940f08910dde002854f05ee1a8c6828377089e33e468a8618889f33d46798d03042e33ec34f849709361a8c3f8864f089e342c214862d048a2e921bbc0051a0a33d467d854f1a060bdc24e869f092e126c3518d1b19f21fc4327844f1a161d24214862d06ee2a74a0b8d070f4232f40a983c086ef00143f88d0b006a016c67f8cfd06ed341600282f71a0a342467c8d1b80b24e2a684c54f0fe208cc68d8d23280d0dde1bb8d089a47096412a805b08da072268dc69f0d46095c8b08209010a192a682c00505ee12446828d15282633e268ac05d271534160028cff19fa001467980471a121c8c32988d5128234043f88d0b0f721f0a680c00505ee124424d8cf908260df49784cfd800a153c68182f70a2a14642e38d00879f354c1e782f70a9e4e2c02e80590c3d0f3e1e79456887750c403f8d04879f00146b28cfd0876005c03f8d23079e05640ad88ff1a350f3e17b854f079e00146b28d151a6633f46c8843b010e362431585271ad200ec10d8063251510ee17b854f079e00146b28d151a6633f46b4803b1b22086c031869f0d4610ec6cc864f1a4e34ac41c809d0a2a149c9108d889a5718b410d806305ee468c422885d24be362479e927d07260e9c20d8d23253e0782693c0051aca33f412a81591a56348c0ad815f1a363634692c3810b46047268ac2590d3e1a8c12b8083088610e48a2864b041d34160b98d2a99fb0c2469e43cf800a0f3c67e926528a133f667e941f1a090f3e0028d350a9e0bdc9c5837d00b2015400b803500ba49bc6b783cf19ee001469a82f71a4a349c0308d151b2235ec68d8d850a660894067815b013a3c4441c8d89108a4b1479e4d1580c250b41858d2d1a2a35dc6bc8221119a056c92a4d6f9a6a0bdc00b926f1add153e17b8491093635c42a7873127160df402c8d6388260b0a69ad4271a0a33ec1808cfc9a4f35f41858d969a4b349c1858d248a9f35c469a800505ee1a9434f8cf92862358c67e941f0a9e34126b1cd3505ee00146b88cf928621a9434f8d630a9e51426b1cd3505ee00146b88cf928621a9434f92650a9f35fc2a785d099f3358c67c8cfb05f233f26b8cd35000a35c4a2087fb2331510617b944ea3330bdc352869f1aca50c4a20869f0d4a46646b248ff84aa096c47f4d718ff651541c082f71ae2005c9c58d35000a514c6b2545585ee35c400b938b1a6a001434f94550ff63594043807f23f9515617b8d71002e4e2c69a800504aa096c08f94530ff63592a29c07f02fd35c669a800505ee35c49c5837d00aa51361e6814702fd35c63fd82f7000a35949378d351adf1a7c35294310ba935966b8944d1a0934d6a2a85f91aca515ca2a817905ee34d4398837d1ade1fec6c04d6f85ee0b0c1f3825b04b245fc68b8d491aa20c0c18585351a7e351c21d8d5d1ab21ee4329882b90564a6a69ad45728a6515c17b8d349acb515c17b8017271635ba69ac7fb1ac9348e69383091a4534ce69a83091a65515e0028cf6a8ab001467b82f728aa513e1be83d4a84f509ca27545585ee35bea2987fb0ac235966bf8d639aca0c1417f8d629acb35bc17d8d64a8a734f41848d50a8a335ec1848d64a4cb0c2c9324d71a8a235c417d8d68a8a30c0c1848d62a89f35ec1818d6ea89b33ec17e8cf8a84f0c2c17f8d70a83f0c1c1858cf8a4cb34141828d68a02307d41234d7f8ea64bd2695c25b04ae0e9c0ab4aa18462030247fc381022d23463988385058900166a18d7f000a01dc17b825904ae23fc14c84430ea64c94a0f8d5d24ae4bd46ab8d490e82106c28a85670aa640446a78d4b040e4b84314821111a234aa002cd7f000a0bdc55088ff91fe34fa550c49709361a8c14c80790ea6507c92b84490fde185a47fc0051a8e0bdc17c88fe953b096412d8a9d154200ca6bfc00505ee351c6a8830711ff34f4a268d42800b0bdc34f86a3000a08441208237284e513c14c843b283e193ca2888ff244235fc6988d4b1a9e3574038882691ff0a6411b82410476096412d8515016a4994019925709ae106c6988d4b1a5601c46a7862b11fd51463a9847324ad513e21e944ea84f01d403c807b284e513e17b8d4328a2513469e54278d3e1a94a134005800a350aa13d4170bb110f62489412800b0bdca26800504b2095c6988077040e) (ReplayFast.packedGroup 6 0x54a4a4a94d320e71164166902f0f424d5c8395531989a36045e2552f89662032a96c0df04bd54ae95e825eaa53300425394d4aa4f179c3d087b2872f0e5c40855258d864882a91c1bf0829516607484b311ea06fca2c552183ca47baa8fc78306d933fe67f82aca6ef1e9401992af26ed54762f38cf0aa3750a49d3551986ee34445ea80eb1901545ea648d80aa2b03a47155513856e103aa88c2b70829543e42984a71b0223d42598cab01d25162a86c4b3191e03a412f819928b3203420a878328b1542e261932f094e2f8aa84c4a71b0150c63029430aa0f0d5424f55058a06174aa81d27d0ca15406a2294ffa1e209e2a7ec6bb29f7511497b8278a9cf06fc1ee94e6a9f30a74a3554f788b22a8a8b5d39122d650caa7ac1ef258953ce6a19118a9e3095c25e81ed08921f8ca77c353093d0af625782bd082153b635d9496a4ab49541ce4835906a059a972c1eb25c953ae03a80c4a9d32f140958beea247448c43a54e783ca4d4a8f7c15123dd535e454889f059a1164a6b54e5849a091ca71c077018910b6337860524090e5e242839708594abe0a992aea9c309641ee9116a977053ca5d54df857606ec20a54dd825651e2a6dc2cd1e89536644e886aa9af4d14242839aa9ab30046c08ce6a9a72fbc6c08cc8a9a32fbc1668bd4a99f1ee441554cd81060bc2a65c1af038200caa64c8690991531e0f692c4a98b43d426454c3a1ea09eaa60c7711d490b7633a9452815f0b74057833ea97f2ecc0ee8b6ca97b12642478410a977052401954b98e021bfc24c848f06aa104c2088059035600caa5bc5710b3e15baa5ac591223e082aa59cba719d2074c62154b187be1f02415c82b270d52be2088413295b016416254ab94ca29a438854a99942116c5c454a7895e07141388385082951ae1ee8032a87b13a4a358616906b20d446446a58d4a50f42d554a59f4e3ccc17e8f4aa94739bc73682fd1cf5069689681a5093d52865ae916f1789527e02a8ea4a3bf09bc86f805323bd527643484caa93738ac7b0815d1ce152661ef849ea92f04ac13d542389b2508aa4acc811b022f52a49d42f22dd524625784011e71523e13785a31ec1523603c82eca9170f447b7548989d2169aa43c3d51edd521627486810c3d520e3e48941120952060e28270a8ff181c30b547d8cfe5182a3dd109256d51e635c827aa8ef17c48be54759182130aa39c4bd093d51c606f94589c9f0154727531589624c52a37c1dd28db1ae413c546b8d42169aa34c4af038a519e08a8270a8cb06fc30f54638cfe0714a30c4e90c3d517e23284caa8bb1c443f182e9088d516e1ed934ca8b30a7c1b547e38fbe1f8c38848db87b6236aa2bc6c30ba9515607693d2a8a7140c32841df80de077a7efc3151fbd35be0228d6e9a6715946994d2b8e9634aaa1ac06b28694f7e12a93dea7ff01949ff53fd8a4e4ff29f9c04127e5139629884e49ff71d7c7fd528d80da4a3274bc7271d2d245e29089169fc30c647f04f0f8a363c3a94fc579253d34dea218d36a8071c5ca014d278e4a349a27ec06709f94fde01c93f6a63f1aec98f534f896e4d3a98ec4ab26394a4601b9290a45f0c04917534d895e4d3249bc53d126d48b6022922c8f031cac3c050138082404aa28c0472571034e0c980d2a463015c9184121842a0482a27c4ad27cd511635d8812a6871afc9a1525f8d7e497a403c4b3100d35ae03d8d6a9a4b05e4692501b8092406a6bfc31f1afd4a660399298a4bb1d4492e52478a66491a9c3c0470ca508ce1199386a5c301dc9704fdb864e3f6a8cbc085232d0dfe029837ea25f095489752c58d8e4b126bbc7311aed510e26b94429cd7017473552df865e4b7a445c55f111548860439220a3ef01748fb5441a1e643b4a18c6bb102609e43e781cb0c9d50b635485e30da94f9e35693e6a84f1ab4263886927cd507e8bc9263070d507613793db0235505e86f826f01aa4562a0ac1c304e1504e1ed81c52829501e259933aa80b0b6c8f653118d6e4c429a1c5790be61752997c4a509854c664929402a5e71aec87990ed04f210844094d818d5a3602962c4bf02aa0a2a953c6b30da54a7e9a185a8a5071ac435586d2a4cb08049af525f8be61b8a92ad0ed102a204434b8425116948ce22c84caa43b1ae40e98278a33305140bf4fd98cb61b5a786c12304f53c1e363814521f5366e3698d999cee204a6cbc4bb25e5364e0f684bd0889364624c848d05620e226c6c3b9077a03549974d8b895e11dc1589319269936262f381649afb35f42ea4d858f2a202a6c0c0eb04c935f68f180810b9d35ee03c831d018935e60278329271535de02a83850591166e2cd86a69ae300ec38d91129adf0fe40d3495580ca25526b5c54d02ed35a68a389669acb01440634d63a56a1b0c2a9888b0c0a4a7269bc72b0a8a3f6404392111a6b15e47494d338ea60c943b94d2d80ee0634118820a9a5721249198f009a5334440ad8d209a4f0fe41564d239aa6350c1be87310922126c68d8d629a3b13a42b94d138be247f2685c41d05ad34262dc83c09a0f35246a785191a95292612c825b149229140194cfd80e633f24a8c07312a1341618c83ce9a07155ca024d0199f2087c67fd21d110533f63a5928299f71c9c9534cf98e4e3c1a679c87b10ba078254ec72f227523463aa91f2893b1c64271444f8a82))) (q (ReplayFast.packedGroup 6 0x1322acfc3d11c5554361548c8f095a214c47a950cab3b43b4a225255913e4952a88c1bb2a21564603e8204a0e712b42088413053e06648394397a1da22a41cb88b4ab1f19b487c5531aa6654c2839d07304bd55a6362828aaa73478c00b91f0aa4f161480d55198f420e7aa74c09518c94d3e2f68168a5531b1c886486d90da25828e8d0ed2a6541cea6c8366a06b309c0748bc48cc321ac44e836a8553198423b84af0552529c40648fd90a205a220cd34f1edd0aa620c958f2252302c2f388fd0f1e1e4c3c181590cc211dc50a8a1105620bdc1ad83e7269a0f7c1ed87111a46501c7bf8f2d1eea231c39282a90c0620cc8bb85150a0a1edc49292a91ee51066ac78793225219840ac903508ee12bc1a782b107860e1c9a6841909260f7c8e881192b22457a81ac66108ee129c8948661056210540cc84c91182230c876885329a6098c6f1c68d26d9250e1a783c3071124ce2f387a1126523f6330847529d119860ac956908a2198447e958f0f061e541c083d32a32446423c89430332100c88b84bf0996230446190f310a654a4a9c84a704c636043468bb122de31324a1c1590cc255a447e958f07a61e0c3ca83812a324464228847912862d7460084cb1182453487995411789250eab481590cc223f4ac783d30f061e541c095192232129c4a188c1118643b442995291b024fac3fc861b262218146784943aad2114426548fd895e5662330d31511fa55a422883e72b1e1e546a191191ed619842658bd51186129c839466188a23dbc26587ed0fee1fe44618f6d1eca3d8c42987b90e2e1d94a9487c50fb219844a148fda62a3dbc81a87952ad211b42288f6b0f060f9c3f687f70ff2132c7b68f651ec6230c46387b90e2e214c41987c52a52378c4a187d90eca198647e8660a06b3d9cab483e702b211b440391291ed61fb43fb871d1eda3d943dc87c5127a468c3d787a91ec23da430185b926ae14547af91c31e853fae0f593329bc73194a938c809ba337447f590351bc537466e8830306123f52ab4d56909365674257880d1efe0d6c1f3837d07023cb471682af8e4a0104157888112821f32accd599226d5676a7e84af07b61044acdc37d101956661c0880cab2f0bf47a2559385d60f02ab4d56929e6126cac955958f4a495c1db5593a9fa3d6a9b9c1f126e555a625795691eb6350cac983db101a12bc24f8375082155a67ad9593097a126cab4846518ca553c60d5569aad22e52ac9c49b29f956461db802d2811563e257880c9ba3374417e8dd6ab1b1d643d3558b870a1042ac4c7cf03965402ac3c7a117dd561634e810101b9560e30587dd296156062bc956ca9ff1aeca7f9390aaff3d6420f8f82aafb19e4328557b8a36380aabcc59100fa43eaabbc0c12ae601341385575a1da4c42ab9c04b018155c68f78282aadf15e42ec556d8a0655ae36185ceaad3553c5b655678d724c440ee94feaacb559418282ff1e5155966dc82f91b6d059e2f681668ebb07b43ae8d92aac70f7c20855218d8e1644a9090fa8ebb11243ae82f100fe0a0aab0c4af05760704207555f8432385aaaec1cb2ab719e412555598ec65532aabc07704155556041926ea1e30d3c1db895702461e648789432aaa701e492b55518a2a1d9aaa7c7a129da43c68789390915f07f4457554d8f061edaaa5c6571001552625f911694a327642328a50aa8f04441c355458fca0804224554383961642aa0c6bb22dd54fe04192c8aa7b4bec326553ba72e452c17680830ca154e65e286bb294154de9e88bb2aa5b0664a9654fda9fa119422d8c76a9fb2e9c22c8b7aa8a7025404c8baca80f132c26484a71a472d7422d8c008937445424d48a38f42228a67fc6971025126e23c8d23093646dc10883e70992230c46388f511d6514c428883318162f8c3c585e701da1edc0b2816901ee0dac38d8061007614d41848cfe8937348ca0391b702b2132446090f321da126c2bc953718020f6c25d94c729fa2f12a9bd0ed21e64c4460694f50d862f1435d92f3288a09e49dd8d471eb6072c214863b07aa5166125831d1e89126e25981bf26ca348c8db84c9118606fc46090ed096651642098ca1093654d698895318af23a4c6565407aa620f6ca035531a36e1324460889f2a622fbc5f18c010f420d1c92a55318992230c47a8853118243b4879950d037e53b43d0936d10221a3435b87cf21c632b461381ef0cf2105440092df0491543e3e79444a9e3116462d5453837e543a8dbc4a7094a2f8a839c853292936468f790fa9a4711e4a6f912909660564839834f1a460ac49a683c309260f7c6c883870f261e3c08c91d1005a4f548db83b69a4741cc89484790966514c1ed911908224dd4691545382b253c42538c0117aa302c22c92330bce230487990ed2622514aa78c1590992230446190f321da214ca94949526221164a788d810bce514e606867929ea2f147ba86bb288a09e430187cf0396514aa78d31119e219e4a7a8c4d0d76511413c87cf039610a4328927d1e8941ce23c907329d30ac4a915073a25211e4259815907a641cc1ed82bd08220a5ca9884a7142a2fbc60594f10f42179ca748f691ec21704738553188f212cc1ed84112252132446088c321e6214ca6994ed2a5e1e0c1ba8d23093e12f4a9855338d6e4db2839d533094e2fbc600907317a954ce26488c310a6) (q (ReplayFast.packedGroup 6 0x2012451c0e9095a081465b86bb0992230446190f310a609e412f81cb0332067c5ca868308f6091a40ed1e7068e05641e8881d11462f1240ec1591a820d1c10280e91c5654e4738812b187656fc461881d265d479ea6c8c8f04ae081464c8be3095621ac26491e7118243b4a98486b8992230446190ed10a64db43468264903b21ac07484ad04a2207412f54d9840a53645fc8cb7095a132487195ff91821a34af0d0ed26d9536625494d917de561c1a384c9118243b444f92552a660e7c6008c0d2bbf048c93254d98952095c07494d914fa2a0426488c1118643b442986c729a6097c2bc8199033e563c3538b951996182434193110c3e32fc27984bd03da55c2a6cc0e909520d1ca6493b50d1a56fc4ad936c903b0fc41f5881d06cd21ae254886aa7cf4e04a6c93e6ab7f12b4128885311ea209412f95bb87da0d9aad5d0f528dd567616d9132a3f7014c8fd532d80e64cb494c55978ee20d02acac6830c2d542ea858d96aac71f3c91455139876114c621550b89325012a83c45319414b567168ead00a64b5244ec3e1280921ae433886b116a2274a2954a985960e72a29c48507d20d9a8ebc7d923ae4c4221fc43f076d511e1f0849ea67f1cb416343a387464b9a8f8d0f32865450687990ed29f612648b550738fca07d44a98f3d2af940d6ae786a122f924260fa86c324511cd62788734915b22b44844e9d809a0722742c85304c5396e02e8e848f9b116422f8cd2875b006c01180c0840b4c5410242a9ab2e3de2102c20508da41cc10284bb07b612cc1548159075a1f3416d844727d6104414b82b92a5e3a7468891e70f1a396a74ec4bb2496396e3f187eb1a47136c26a86168f9b0aa4102849b87b657d21d6c3ad022e096c72d43ad80aa014c2074205a0e645341029137096641cc15483e702b220241d6849b0fee1fe43f6847707aa38ac7b58f651ec63db481a87170f721cec35d950b0f8a230449e90f321da468ca1982792722048c094862d0f320eec280927d1ebd126e1548205226e126c259907302b238b4af08f5b206a542c46090f321da50cc9c8812302b61e646de8329063a52f4208849307810eb6259880d0f060aa4102913709361144a5491b71a46501c8a080e911860dac429829f267e097a102d31504090b7eace88c0840b0564154811d2bda1f3406f849b096641cc23b880d2b2a544c3c8878d0b46169408b91f1004200a4015825b040a3a741d694990e220b7c3d183c0875b1e0c24983ad08220a7c195914106d652a47ba8f7d0f5a3de28a0c8f52bbd3a7623b82f702b23dac7ad8f611eba39c4775872302be01a46dd80c30a2a1dc47b28d0b1e860b7c18b95630e211f3624d82a902b21f3425983e7275a20341e783d52bc23cac7b587f70ff21fb43928f651ec63db43dc87c5127a25148d1882f2b7e36ec01d95aa8f9b0564154811d093656ec25983e7101a20241ea95e1079e168c2d28dbb0fee1fe4795857328a645023e3c79912611bbe3e686ef0f8d396ea8394469bdf396c6f7815b1d3957f62528368abf71b1c88d55f98bb2140c30155f78ef61762afac4b32a1a2032af9c41300b21042a23d447082557c60108017023557be15c8796abdb00b400f8116abd74bcc43355e98d7609e2af3c04b1af557962d686a10c39578ea7d88c0abc353f41ea8f5aabbf230ca0355dd898e576e87a95408c6f1a3c31b55d986aa040c99b55d78e5a1052a9ec6c32a7957560ea81d1189d574e3cc95d182460eeaae7c4e90c3157368808814ab970d549c755c985360a641dc55afa55e56ba40bc7d9102d1e8e3d187a50e21571e302866b2b8b13a430b55c38f324e42ae0c1fd03ee00caadec155258a56e6a748083076d56be1dd93d505ce00ca213c6bb288a109c13c559580a6015420a551389320d5408b80532a2553a6aca83bca0e741cc23694e8a28300ec2c1880d1ed616942d187251eba3d8429791410559371e6e38db905fa36daa74d07308ee126c25982a920e60f9c0ac83cb1ed653a489b8e2b23ce202440687ed0fee1e447b68f650f721c5c3e2893f124a56bcade8dbaab5f0324a46851528064b2c8d054e9855241cc0ac83cb09363dac1f393eb0ff21fb43fb8f631eda3d943dc87170f8a24f449f91a3124a56fc6dd95b929d214f4ad78095280556fe06495730a2a017c03d923d1ebd53a6a748b94a3cf479c5f180eb195556f6adc80e916ba02545ea55bbaae6012c0108116ab732e2404a8c5aaa37546cad655b7867a56d63b187b6a3cf03a48f355b3ab4a174aad8c60d0d4d56be1a38ba7094a56b43d0925511813646363911b1b2156b625284c8a0e74c548394275a1e6227c13a839b03960b2c222487390e6219411555ab86120ab29a3c5d50ba615fc9a35545897a551255fcabb157e00caa7dc6bb21e643b4a7d55a98f9e1952ad3c4bd088d5696042820a915f12f4457547387b651ca244c48929d9568e208849f053e0d141b448a38256228aad0c1c52b1d228e45194ec891321dc244550d88221cc4a5752ef90e6219411351bda5de058a839c2a902b212cc8398be317de0d1c24d91b70992230c47a83d11eb6348c1ed8411053e4dd41b4507389660944a8695a1095a03a41a3907307ae20343c191bcab430564154950d07a2126c25384c91eb62304aa794a921da309ca9993d119595436253950d1186) (ReplayFast.packedGroup 6 0x57c6cf566580f6013c0624e1d9cf238740b08da086df1ad41b78278acc701bc68556618bd61774586565f85f23caab2ec6051d2616c4326546b89620954896946b093d596e086826eacb31ad436a886f04f5595ea17827aacab1d1490653bd8bca31e278ec6b52779176635085d89da33c746f082131da1594e45f86d6aca341b46ef82211d9d14fe32f80970bd614fa41ac835099550c63588632a2d743b4879834f078a12ec8b545c1a1da43cca184187879202e40be85c1030d0d0623980b90ed60d02b27c145279959360a293ceac9715e408785f50b5559262ea86a70c0e1e8ab23d44f2c8b21a4ad64899a70222649b6466181ea1e2c330944eac8712f478353e781ea1e2c9f3489b8f16226ab20ce6b270a48042d7563f8d06455c126563d8f423be2990c2db264158ee1ec960cac7307c4173844aac6f480497c8270a97f06e4138434185c60d02a59d4bf2965340601e8d00ac5b11c416d92e71b2d45960419164abab00ec8a85591ac5a5642a5fd5d5297d1f363e68c7708a631baaa3c2b32a8d58d60889633836a09c2b18ce2b1b76056c738562f809e0302b16c0290046055a8d4d11b23514d163c1932aa3ab1f6440b91d5268958ae1288253178922760f3889cac53440498855438d8e550aa6dc1dd23ad519e25a9466a8631b0c3369430a82b12d40889414903b582440e445588aa536aa43c6c5244d207640e8159290d589e25d9140abcb4e1490091f725f25792977c6bb03a24bbc13c562585423caab11d2011e59207617b881cac43128c1ff40e1869203841b6561f918256b2b0ec6c3288157e61f095f8ac371264adf561984024b123a4c7450e92204267fccb708a632fa1cbd0ed19fe0e5ab0bc7dd0c16192a7f5d1ef1fd600ca2f0c5e102d158361a384a9104957e62389404ab1315fc3cb55878d8657e4a2b481da75a2072a89c4bb05b61aeca029589088d535647a882507de0da26c2c4b71b095276230949d2639235e46b8f5ca92b12dc24f52d588e2111a456c4531159228e015802502ad21ae3df860d07c92076a4a886b103a583410288a317f2129c26482051186214c6c0912919b5228ea8984a31146114ca6484b7224e5352451c4a3098e230487990ed25aa128c26388c310a6230487690f3096e0f0c1a78d811eb611ecac394332722048c3cc83bb062a250c1c3879501be228aac3c4b72b0d544e25b9611146e28cc1028c3b2c1e0f0c1a78d97097611c46a18f5b093e11841f083e316da4abc3d1876f2a2558560cc83faac270f8c223561187860b6c25d90f0ac1f0f0c16d84bb12ad4f8e1ec93e2a4ff49fc19c53e388a64f8ab06d14d10d5378e87990ed22d5203e3cc880e9a3b19fc68e486b9bc608144358bf917de2f14a7690f31182582e25184c890d7378c102886b187632dca769607a1e6580646094d3894e1322435c81d1bc612ac43594c90956534a435c4ab10d65314a76486b895612dc43580eb2b0f449c62648178d6e205aa4acbd5094e207426488c310a644a4a4a5517894e545aa9cd3d119b9378e40e82052c02378c5f78cb7197e129c2299607098d378eb008257103a0814a9c8de317f2561c25184c9118e20cc40e84b71a6a302c2f39529a6ea1eca6f1c6c504ae081425384c91182230c87688531b02378c0f7960d094e1324461885311820944894952907b2114cb0592289bc7378cb06cd3519b5378e8948bb11bc64c72b05c7cf072d582625b8808ac032074b008bef094e1324b03c8c310a6534e89494d2ac0320749e89539840a54e45fc8cdd094e43aca9955398946132446088c321da214ca9c8d81225254cc6785563894e03ac4355539aa663032a89c2b301660d0aa83c6b719b90cee14b8299067552861658952a8b307548eb540787c211228f3c66d244d3c16a998bb2903b3c145f18c5b103a453461386bb040a326425591e71942541cab384c7195a230436190f321da550413c944517124ed60e59562a3e347c446051e785b65802782c81d040a3c145ea8bf90952479c26488c121e643b496acbc50d765114a19939104f21f3c09187990396567460084532ace52842148c0d08f619e4a2c8f5a9e0b20741028159095a03a496a8c6f23ce306c26488c1118643cc42993b5292a097c3468199033e09ec13c812303962dec87693910f321a0c1ea94850c3e09141dd84f31e094b5696a91e701d212b426488c310a6097c0cc93b50d1a230487690f3040a501c23d95392a26581c7ad5539aa7209e2b01c1992b1d4cb6267932ca5ab479c40e82db01d212b4238960325aa582407484ad0992230446190ed10a64ed412f868d03320fd4b038f6aac1312b407482db08e2580c96a84cb1eb6230446190ed10a64ed412f868d0332581aa9cc1cb2a71581e40986830f9e093419a8800ac070814b0152d5a5aa1184b0352d582b2081496a819f2c0f58045b655bfa1e643b4a199391024656faaedc11d1c7d4546293874b22a1501e10296071876334c5cf95db280d581e07484ad0992230446190f310a6097c0cc819f16da2e9ca37958f176558162cd8616ac0730ecb00c6bb21ee132409188c121e643b413c94452722072c3e78799226556fe3cc83c0aa731a0c1235531823a38aa8f3d14d1039228e6c0825f033e2ec240ed1e7103a309caa78c8e903b479c40e8c651866228c5f754d98f22))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc70d8335212515ee3f487ef2d7e383c01a82b70a660bdc2bd83f3116636d419a8f208af71fa47078dd5066a3fc215bc2f70a2a1d3c85d90d3056e380470b90c5007a5ab43248f27083a53dc956944b20490ade19a908a806b383cb5f87f10fde1fa401a88b1056e418c18f908a856f343428a851f0a7215ec69c8d1f0c920ada68fc32f063237722bdce09064a415a15bc2b7064a35cc6b142b78a7214546ee8dd5244234dc1f982b700b643e42bd4d0da0b20c7c84248b1806a1fa44588fae9167087423348b18fd21fbc7dc87e91162147c7d148b1806a383c3f787e91a72347c4588d8f1b2a35b429c832f1a1922c63f487ef006a34e468f8e0f11624094195908a91631fa43f780351a72347c70788b10a723ccc19590849163358c3f487ef006a34e468f8e0f1baa0cac6f44467883a119c45888b3220e1bc269cd0d3219e367429c8d631c35347eb5f87e90fde00d428a86491a3e107470782f707e61c94a0784911ac622cc233821d2abd22ce45988b1127e441cb5d4d1f9e4a3c9c69c85391ac636d22bdcdb1049217a45cf4035806a3b8428a86491c1e0bdcb5f874f0fde1fa42bd8d9d1a72365410e8d1f1a6e35cc6ba8d0d066a350a6bac41d006e4ab46ba944b1ad9347e351805b0c3515ee28a8ee10b6e1d3c2bd80170a26190c2d886a68af734dc2bd4035a052383c3f480351cae0c7c72c4035a0521fbc3f48e5f2d7e145477086491c4a087468f8e631c1e0bdc165841d0af600d402e92ad1ca115ee2db86492d661fc43a787ef09ea340c2cb91f52b1e462c01285b90af53b868148e0f0fd23b8419a8e591dc2383c19787e9218201047a050c19dc2383c3f496bf05ee4304b5c8fd0a183383c19787e91e813b8677087e90fde3ee42938fa29dc31fa46e74e0f8a2a5acc3a787729c13382470790c50a46432a707c5270a724302704ce171c1e147c7044db19dc2385c1118db09dc3089410f8ee09dcb0fc41f98ee4a9ef14cc8454e019c02385c28e90ba9c0314642938e00a35353dc52647e79482114c51e457b8c36563c34d8607235215ec24c8495088a1f9aa4fc32b293d50e601d94388b87086c2e1549f86f6527a8dfc74b237d5afe3f487f11f055af620d9552ad771f243798f00ad730fccb549014a37746ec15656b78e86246ab5acf2d1e8a0bec6de56b38fd21ca440256b1a9924372b57d25f19bd39de35a86d51cee51128d3c6a10c2d36663598d9889cf469c2734b3f8bd217bc59f56ad8a3a086486286491e4d5aa68dd86eead4f185c34d86e6a1f319a487c567787b25162b20d1f10995552e2288800a8370f6c235933a8d271ecc41989128b831a3435596772d4e44a457184a50b82114434987830992230446388c921da20cc45f88130f6e1b5c3e787632a951a4e2e084510d5659dc8948ae3094a1a34a97880d15ce1234245845f08a611845708ae91592506c34945c18d5659dc2e0964115de19b430286170b3e20342488d34ac831aacb3b912915c612942e096a7098a232445f85f115d6196436b54538b2a1b5a866c2571a691a4e57790eb28a51706355967722522b8c25296a70d1a1a4c3c1932b15ca132446088c921e643b445f88130dae453456f82790b8218b45774693a2522b8c252868d2a5e229c968880d0d4a2b9cb2091f701be12342458d351e662bbca2989630d2620dc1af84c507e64332a29d36d2622204c5728ae90f9e0b6c96a4693894a1a4c4ad896311ea209441b9453098959065738ae315c259041508f32ad4f5a9cb5485db0d5659dc2f48aeb09d25aae33f87690ad15aa635596a70a0a5aa2b53c6ab0bb659dcb5396a98bd22baab53c96f12e613a445387910f1a1c44303867f0c2d5a963c6857aad471e4440656a18956098ab4fc07f27dd37b66f685d2ad3b20dc2655599896e5662b4dc1bf290935c61848d70a7fb00ec9fe489d88de2272af3c1752bcd544623a9510a82712c4a094d27808a349a9eec4ab27b9572e0a695caa4ef0c0c93b488780e6221a6c6d5c91b194eee35d93ba87fb12a41fe4e4780da391a47dc07d11f546be26691ae935b28bc32d89aca57b129c95e4ef38d663bcc36956998c825a22b4bc4ad04c95a56429967290db21b486e569389161122b48c68b0cf2144aa91c4792a454af695e82649d7306ac75c568f97fa559c5e0568d8d561aa45e8568b8d8619322ecc69b0bb15a260428512a13f008400b81169c6b38d42c48fba9bdb515c28944438886192a6f5cdeb0a3637b284cd0990a3a427ab43c4a722a55a16350861aad0745341e54d999b321b52b40c49309161042b3fc6b322a559f636b8595099559ee014801b023538c62c58e30ace30a5cb38566185325982b3cc2252559520625894809d0f182474356778d561aa457656759b763d941818f42a8e7095ca395427895a509a1c2c385275159ce2538264ace30a6c1c4566189ae1d7c91095830e21247e7b58f5b1b76247c7a14f0f80ce3c3a75cc60d1d714ef6b3093bd16150ade15b805b0829366e3598d9aacdf12c4a7c841308220a5ca65566d83960dbab35c29705320cfa864c2972191042608480329d0f0f7474352cb8e624b2a75cc3dd1d710aa61548f2cacd312bc20950c985320ce285ec853289d382e85e90c90a52382a68ccd191aa5599e79683651ef5387670e96671c62056c6e1566782ba) (ReplayFast.packedGroup 6 0x12446a193f91016153c05283c327ea29227f1c7070e161e9c8a689a51fc616f42ed8d230cae1e6426b84d50dae24348768f9b28ca17c4a3d87f52456446c89493f52bda4dfc50080e91a2151ee6b0911aa8cb3f8c2de922b24a53f8e2de85db0f3217ec4d285f51fc644fa9f3c4ad27cd4dfe26b84d92776286a08ac4d909aa04542d4530b89ae136436381550ba1494e4ca8799140e44fa4cac5e3132945062299139894650bca3750bda85e487284cc47127453e9e7c584d709aa3e1c7cb851b1f4d3f8e9158a069bf71aac25388b28e8f13543a38f94931f17bc2f4898e967f178c59f4df38a5237ea51bc031003e135426d8a3691db23b44894aa78cb62a9c90e4deb8b2a131a563d0bd121d1b46368914327b92a9e43786d0940f1aac3548a0695271a0ca324a81acb64d249854a518eca1eda51bd3eb0392187250ac2a11fc527666f590991be526964d28a51142a2764549952f2692294450a870b0dfe136426a8a810f2d27665288a150972269469188090d0619b43fc87eb13b22b1c2308f2309962a9c46090f3243a590c51b4a81821a17d42d44a69821a52024d2c9a514d2294450a922b0d5e56b446086c70d8643cc8768a37158e09e413d944527224db490e93110396048c3e787991502276455384bb08e656741ea9140934b269489c846124a6276289cca51142a12d412a84d70996230487990ed24561abc36386c310264db440a8a37158e2a043cc964104f24c441a781230c622a9c9768f7294a34a6c12e9423037e0974a1183e7134a12cca3d870b0dfe276440693eb1a461fac32b866d158e3c8c55383db26fe29449a6879714d256b446090f32272487451b537f894e4dfc26388c1118a43cc8768865243a54cc1158a371502072c0a1935e9e4700c4013841b08b61f640ea820b1e4551ee12e929b28464fac3fc8d22a84700c400f84d509b656540e4540f87b64a929bfc19925354d760868270a6171e5c9bf51398bea44e2952c4b3082537ae6f585290a6a425294dc4d509b61872929c6831a45493e3f7833ea457095488d486990d2098a3a3c4d71f461d1c28d8fc0a3cb11dc15884149567145c55985e3155126562f78994a39b048c13b51bb9b9e0bec7ac51b59f6a3ddc1f98f34a367072c3e78650a2135594b5a50f993f64c4450650cf8bca1b527dcc1cb21b53e9635988129f3f17cc8c9432f865e0b1a7cdd39112f13e4626c84db04ae1b043534f4d8b7a1a9a273c04909cd352e1e381472c59341e2d183810235223625f90fa8dbf1afca1146dd89ae135444686dd1a0e352c28b86da8dbb3d3426c84db0dbe3e4436e86a69f23135c3a38fa48dbf136426d86df0d4d3d3644684d71f4646cc28c86db1f71223687c84d709aa3e547c28d490a3e44f47c447478a2a1c1c37f84d7111a1d1c7d1877305ee00d43fa87f71f3e3e847cc8f730f7214cc6e0832f1e620fcc8674747911a145438386ff0a3a14643a38fb91b9e00d43fd8fd31fa21dcc7c182f7065e0c947a08f592afe0124922910920291d1e44685190a3a145438386ff006a1fd43fb8dc51f6a3edc7bb87470ee60bdc19783251e6a3d340248073083e51ec80a488d8a2a1c1c37f84d709aa3e547c2877305ee00d43fa87f71f223e4c7c48f710f721d1c2938dbf064a3d1c039841f111a4ada7c5c4d709aa3e6c7c285211f153e6e28b852d1f3546ce26b84d51f2a145c7d1488d911a462e4838d38a30b14d4abd518385260a5441246db8db6353489e8faea1f3460c87c84d50dbe352488d518389aa3e1a89ec6dd223544e626b84d90d8e05142e849a5934a08145494f8d8b123e3236dc6e11ac21b6c88d50f989aa3e524a3c435128d434e37d87030f2d433e392804923764a6a865c079252943160ad809aa18301840af853b013d41f6031907ca177019c01d91b2a0fb00ec10c830501413ec6067815b251936769c383f522791c7e38f8d9c9f4b41f47d88fa50a423e62845d08b1de218b47d0508b8c5618a477e50858d06187a83ed0631f4e14947cb50638a6e147c7cd50598a2e494ca9350578abe1cac49050518f7248f48e687c8954301dc55046538ca644e48c150258a9a05ecb32501d80da4aca6cec0431b39002611186290012209a734c6291cd2209a7f2c21d1c953c9e20d86211a593c9649191a309fb1cf427e4ee180ce00e410f80a09cc7494c9c34e5f80b2407272cc17b0191395e46791a309f9394644882d88c7f49f431f92209c4b018c10c8d949a3f1ee468f4e1b807a02da70bd2850141383e8f2892c839f073c40f4e0980fa4612700d001256137a6032815b1fc9377698591be9bab4a949274db58e2a444a6d8c03702c2027a6cec58b09c5365629a91b49b1f48ac6b64d758fc2192a6b9c079009e0c5c0624d6d8e32146c8fc4d398c521d1c3ed4d2b8e9a1dca68fc3f5105534366e3830906063ca221fc499087d252e3d0913e91671ad48a948b189664d72273c72709cd21f617c8d2a856f01dc026894a806b1fa470782b7006a0c947ac40358fd21fbc01a82b71c1e21f4458831f20c614cc6ee48b19c1e1fa401a82b70fde21f4a7b8dce90fb414418f907c8af721f480a42b78fd200d47ca87e90fde5afc7078035056e145428c857b0c923e8a2bdc7e90fde5afc7078035056e14cc458857b065e373a458c7e90fde5afc7078035056e)) (q (ReplayFast.packedGroup 6 0x436aa11c8ed0b19505e36092e3003e1642439c87304f150262978a1aa7f310e4a46438380760bec0329449256d0dd61ba8383093d4fd6210841d20754fc678f841f1e294fa640e89a0815b02d40568032a7b34bec90353c18fca07d4abe537f80864ae29bbc03d0a5e01949f8537181aa014c00f52cba1f6122c137511b8e0611b41ed87050df6446a2d7ce6b259616ba9b7c6c10972437c13793db25c6164406a801ea6d7067c230952aa68f1de43ab8710a687018401b90c4a6271adc9898638a6173eb4740815f1b994ba635d92e8a60713ac08985a8a5d343cc8769433102a048c3cc9342a5cb4c1c33d92a0a1fb1d641d4894705dd007e00f90fca55f007cb37529b803e53e2946c01f2c7d49de00f946aa4a7007ca65522b803e59228f7c01f2b813fae00f8feaa393007c97251bb803e56ba3d1c01f0f4546ce00f9346a363007cab85171803e54828b3c01f255d456600f91eea2af007c9bb513d803e52ea0d2c01f0349447e00f94169b1b007c6c6511b803e51723f1c01f0fc543e600f93d8a04b007c8ab4fe3803e45627d4c01f26d523ee00f88fa9f23007c8e44711803e1c42019c01f00653e2e26796b69c431cfc032871b060a00ec7c592b71f22028422b8e21246d3e4638d91709f171cfc38d830522cd3c8e032927713f53bfe2bc917882e305c4a754e9780a201ec2a385131a6a13d2745c15f235934c602c8e8a9a47020c13e844122c1340618993e8955b0ca4812432f809e0cba554caa91b8214646df4aa98a66149c7c24a9b80f20c7494b4a878076018c0504a618b3e4bfa521c453098528fe22d95dc943f01e419292969437404c8d88db094030c7478549fb80ca50e24f8c79b123927ae1f7960d118527961988e5893a70fcc54449c78322447c24590de9383129c35589bda99209924dbc461217926ae2f79152934b142c964498f8932123c207498d819e4a324c3c2a106d5042600f80ff0211261600f810525d125fe00f8731281125ce3c58be292db11ac773470b851e1c9c02493708dbf128c9b746db869e136a00fcd230d06007a013c143279d007e01389a51a461b6c01389a5003e1b7a26bc5ef0d662434489891921da20cc41b88130f6e132c3e784d58ec6552a013c70b004d04562f7967c804f045401384d512e625b412a86b309ae1b5c486891921da20dc9b690d9099656b44c2898d08c225fc88c898689af34044c74115822a135c4cad5ad119222fc53844d789aa27ac4db922b0bde3ea487986c30d8e298490e8a1a822b1acc26a8027155226f44ca890d121e244c48c90ed11d620cc41b88130992128c4d582552456045426b89c10d8644644e987d9138d135e26590d908ca135c51f91191485135e1a7801f09ae0f0cb078a872a5e0ac489091290f06037c54d87b701ee3d7c74b8f2a9357132c00f89ab21b211944fd960f13c9265636b85eb022a340450041158bb604544ca49bd89aa27c4359922b0bde1b5c48690ed0d8e26f450f4aa9804e12dc359880d1a021e0c4c7932a8b2b1aac9538595234929c62f786d69453129c35584d88f7b1ef44874a0d828612fc4efc34f078a0ef23a3c4a30e8d272e87990ed21b646cc409474788c2131a36ec46d29f5136e25f930280631b1437f40279a4619b40139137021a3f8a013c4db006226940138d230cae28344d587470ff21fac3fa8f231f1627ec36b890d21e64874b2189de89b700c44d284d59a46195c26a84db0d561acc369890f10a643740cc861c89b31acc8c040318dba009e018802709b2269469186850ce2272c5568f911452081c0e98d31227a3bfa26cc4d709b243e43598d01139628a453885db0bea2aa4354942d154e243455686c3277529c651489cb003e135c018802709b2173c2e986c3028e081c5568a7103a658f2680c67f1a451b7e2ed86de94f30c146804a1fa6da287a4ded0f309ae13644de93bb243a1b0c53c50f984ae57ea867d21d0cb64f027d4c90d0dad3e9e355894a9f471acc9b64f9b9eae3f2c1cc8e809f0f042c1c34e318d66433a6fcc67f0add2ace8dd8f40946f38e479d83651f8512261298488940f051c2e9499d8f164caa4bcc5210a7637e2446c14324c91c2e32b8d228e0f1aa489f46ff828622322a7c5870b0a38da016cf871c623ea200fc7070e161e9c00f84d709b2153c01646938d261b5a016c6ff134a17bc016801f1a46195c3cc86d7122620cc26c84d50b4e1e0c3d946ff805a1c1c38587a7003e348c32b879909ae136426a86ff028e17442d486bf021a26943418ef3134a1aac33f8a3714021fd47d346ff8f32348c38587070f4e007c98589790dfe26947cd896110ee22fc341865712da1b5c90e898f0cea267237fc4d709b2153e35f854e8b9b02ec0c245bd9ca22392130c19901be0982016c5bd0d7e007c691802d09ae13547d78f951f4619fc559402d8e161c1c2de86bf134a348c361802d1fc6281c3d385cd003e4c2c32b86ff078a060c0c280df254e1fac3fc929b121a243c0cc942325c243b442982611dce43e237fc70b005a3f8c37f84d509b61e5ca9794230c393f8e38586ff09724d24524c797101900b62de86bf134a007c016899524a612e4a0e95991ec116f6383870b0f4e007c26b84d90a9f17441d78d432235007e383870b0f4e348c37f84d7004e007c26a85bd1fc61b842fb85f32236) (q (ReplayFast.packedGroup 6 0x27ac1f98d9f87a23caa4f5cf2d1a8a27ac9974aa99ce60fcc73649fd8552039c005815913f908d612a823493fb0a5c14c8339067e007414e802b0ee20f441c984bb280a111c32487e90fde27f49d6811692932aa4293851f1292370a4fec299052e389c7148e2d1c66367c71782252ba926b64d68a3293670fc48c88223201921d614e829b04aa12e424f44459ed6056400e802b001638ec08b8d59046b12e411a912c866f28840958a6a855311c4073c1590016039c1548a390836597c19b42a994720a6400e8025052e00ac169811b088a0aa4b5a8f5b1fda34ec95d88a6888b0074015811714720a6401282972aca55cc88a845f14ad039e00580e7088a38b4688887502b21c24380870f053a38ac1e584bb034a12cc14b8e27147a0fcc71d444581ce05643848701003a1c3c14e802b022e09542228f5b079612ec25c81a4888b056400e802b022e095443a80e70e121c0414d80250e1e0a7414b89b31e56111473289fd0976069493b8269147a0fc47554e65803a0a6c012802b097a07b493b89b108c228f24feca3b02b227f2222c15905320a7422291ed097a28ec4fec8a32206285a4d9c01d0056045c14c829d079647b44d98aa1273126ce12a89b304d212c451e846113621a0c12649b3897644b243ac0e702b20f54315d6491eb50b4e14c82971c4e38a417c8e2c81cf002c073815907aa38aa073c159003a00ac08b84b902b20074015811704aa1c24380870f053a106c073833705a60f2a073c25501ce1c24380870f053a28ec169c4bb0349039e0ac801d0056002c1c980e7022e09541a3845105360a7420d83cb066e3504252932f118243cc45a82d3093e12f4a768a1685a70a5c795826909623aac1f68a3c81cf0f2c715400b8016039c31580df02b244dc43a82d28017002c07480e701be45344d9913713b526ce25d829905364cbcadf88c090eb11c4afd4637a986132a005c62b147211c40054489825639ca005c00b01ce0564169c3d11eb5002e14b80e71e5a010414c8f450c5628e414e841b072612eca028447001622248bb919d0e4a3dfa005d24505a60b447b9873f001619247bc85531b79039e315829d052e11440738a39091218dc13b8a568c6f114414e829908c226cc6c9951314311226073845105320a742448a19097a364c22384451366072c2308a570c6e22c4532448981ce294c095815904e6228c0ac84888c6f1acc3e787e51f4a297c4ae865b106218dc6cd40e788a2039c43a89fd052e354c07493789b973d9c1b28f2a9aa734f41b28d5293fb039c22888751cca0a6414e844501d2056400e8025005e27f42ed915101863cc46e5912d04ae34841038503287d4546073845110ea0a744fe816101d20a6c8a849fda936540407480df0e1a1c043cb91371e6257b489680971a9a17c44fe550181d20a6c14e915199ee4542a4dc0e902b21c34380801d004a030c3cb8f31225a17c46a64e6581da03a40ae815b1cca4de614d829d22a3127c798c4b3097227cc23095ec9ccb056400e802504aa33dc6a68a030be2030a6e5cd43225921d631580df02b20a6400e8025052e122c25e84bb114621d41e883390676526c2b280c290eb037c13795fa89130f4473840e788a2039c1f4c29d052e09de2598410846b12ec1e840e7a6f203a42288299053a364c4ed89f301ce08d40e5823103ea282435c8277088e1f3ca8089da84ef08d40e584a913b6094c0ac84bb04f2228c4f6887102560d1c41283eb1cc908d625489db08a2056414c829d052e47b445189ed02560d1c73683e90911039e22880e70d06092a073c0e70c564de4afd80e913e608d414b829908a20cfc14e8d9313b6072c0fa8a090d723cc41b28dcb0ec6276c0ad816104ee21d441987b69e6303a44ed82971b6e056c13b8ea9a1e6587a11ac2970532114414e8d9304220564012802b07e60fd47948db71d52056c0b08e6d1e66055c2dd8393280a3cc411a91511e6918ae06f862b226e58fa315c159083618ac0ac965f85ee0f527aec123286518ae7ad833785323d0c14b8f2b0532468417b801d004a0bec6dd8e49066e03140608e1f1a763bac7b1851504763d7c7ae806f0c563aac39391aeac7f597c4f380eb2c7e2972b2fc0ed01d258fc501564985320a5cb2f8f42ac7f0bdc0ac801d004a0a5c14c9565018a037cb248f29060258fc79b564985ee007401282970532559406280df05f20c1c7a7963f9a7615948ca563d89760f02afdca3901d22782af6c9a701d226ca059c0b305660ce2394c357101a1ca4388518985b64622ae0c2051685414638e90509a271b0c2818d12a85f50bc13c55af952645e4a9146d18d6a1aac32f86d0ab2b0f6c2358412aaff1ab407592bcaafb5314a4b435786ae5a92abdc5f525a1529ea53952eaae319642f586d6aabf1aa42f288b2aa97074c32d836eaa7b0514999552b897e050c1415527897e505a9bec6c126f95486a9e85d303961e64a7f54f990324c9aa7bc65b0da51ba635f85f30dd1532e36390fb2af2447a957c02900464abaa5dc65b250551ee06f9120a68f5a8c12b86c7253a181c2bc85d523fa4d1c40654658be213a4a32546b897244baa32c5790baa47f49a385a6a8bb140cb45497f869e277c1e283b7225625fc1c3538f869e04040a6938ea89312e49ba4869894e21a48d2540d8c36503430b5439a1e6) (ReplayFast.packedGroup 6 0x1e0c2f7932a93774d2425e84bf091629f4536898315061acc2f789ab0daa128c48c8a6b106e445486c89ba95071aa48938a72944f1e541c749cb8bde122c244c6b3066f4dd499541579b3e055c25d83d32b320cdc51989a12a9e29f219bc337143a25d44ed85ef1f4d0cde2448337130626fe2f78dfa89131ad424489bf12c222fca1691291321122635a957d094e0cdc89b85ef01be41ca0abc4c10e1a1c248e08d9f02ae122c00e802507860eac4e5897b0d6626244ba8a89144e48ccab3800f118212244cc49cb9396285c5128a2724661acc46088c921da22fc988942d145e344c51549cb803a00944e58a41151217bc0608dfb13ee439c88a8a9715062756251955e93970a7414b89cb08a211643f3c4110fcd272e35a84cb1182232487988bf28de45bc2f78dfb0daa1b5c32b90790d5227544e58ab4a0f3007401280c1151226c255aca0921ce2ad24eaca2722ba27824e5c6b50913140c4e5415794662a8c4d08205151e128c22984c913aa2304879946f15861b0c33c815707860eac5269441144e140c2ec4157934228cc012802b07a6055c53e847b091141ce686812b224540f625384c91182230c879885304ca1a343558a3314fa525c4d04d9f9b3e40f2831ca1713c2293479b8a4aa07b122c4064fbd9f863eac3d78fbca01b1e844f64f798f2a3d3a798c299052e3d4c79d82fd1f79367e79883c91b3e176c2fd817b26922a2450b89e11bf629326cfcf310702367c1e283c90e1a1c248e08f789fe308dc120864e9ef31c2424b87010ba605fc74b802509823de405d85131fdb11cc8394f7982fe06242e9801d004a031c2a886169ecf129c35682629e9f29f44f68a1d14e63cde2f18dfa9e6312f41c087831b3e0f141e4870d0e1247049a48f310bb617ec0bd8f370f424cac3d986b3127628448d4883723493cde5448a3a9e634ccc3848025005e05fc2e98f31041602ec2894f31803a00940f78503018d367e1e4848b02de05b414d8297071e4d2409181451b3e2a244f04d9f9b3e1aac5448a170f2a59642f18a4a95130a6414b8a889b3f0a6414b9361149a2a264fe87f72211166e8ad86bf1f3e183c2cd49eb8cb24a0a4e9c0e901d62972453c29b053a355c24f47ff88d246221f4c2511182230c45a885306ba5a5a19dc8c121e643b471d4035852e0fa4a918034822f0074015811713ee2624a8a8a5a806b0fa423d833b0ee2432417b8297006a06643ff87e91e411ffe1088d9f151208e43ff403587d211ec19d8771052e229c3f496bf006a3fc44e99092914f0fa423d89ad0676432414c8eab0462112c6c989eb13110fa61f48f6b114e00bc00e81c91d560a5c79582f707f25aa46934f219e563dac7b68eab0e4a1ee41fc87cb1a4d0fa623b83e8914f399445382f70532007401282971ede3dac79587ed0fee1c947b6833d1eca1ee406187c30a2a24fc98c4ee58cbe3b562f494529ccb1c3438084b9101a596c3cb4e3ba866574c9c84e33a72228aa53ac299053612fc53a4a578946129452b49d5951e2a8c4ea8a3309465772717c6b3102938a61a387a124a9389e074825e9b8f03a49b54d9fa0f20a6414b8f21207a3fc476a841d008a4ab48494a89852e5afc01a8a891dca3fc2073c0e7150611844e14d939b26367c9f88f1a9b3f10a49fa902e9b2741dc9fa8f1e9a1b1ad4a4b4aa9803a00bc11d81c894eb050c1db4a6f85320094017829d040e569c1054a278e121c0414c801d004a0a5c062877313fb34346e38f4f05f63cda4f5c299052e002c7b78f5b1e863cac3f48f6b27f63db24dfc6bb05320a74a22936d0f9e260c25d92d4935b02e486448a785320074012829724fe0cea426c4710ee22002326c67b265117de4f380ed1405111638687011012201425b8796866f25bcaa789ec85531afc2fb86e284ef2094a1541638c9619343e781cb26b5039e229845b137d002e14e8297055209dc453800b02b2039c00e802b10ea045cacf40e781ce0aa422288a7001627f40458a57229a058a13ac1232445058e14e8a212a26288414e8a6b066e0d1c0b182751099229e22289fd01160aa40058297097a12ecb408a21066e29ac8de94ec888b1114154800b02b2007414b802b13d6289c08d95c702b20a5c00582a9088a289c4fe80e713d60074015811b017e0a64012802f053a15e42f8867f135a09cc2748617040e229c34d91ed089623446be49ad803a00ac08b811b04aa0a5c8da8f9f14de09a489684bd135929be015801d28c2046a513ce2707e638b24f5c9fd055205643808299003a009414e82970186364c4f58f09046207d48da8a7502b200941548299053a27f400e80c31b26289c091844513d63c2411881f514de12ec22387cf263d289e154829d053211144fe8159003a00940618d9313d63c2411881f514de0a5c8da829b053212ec1e0879901ce0edc4fe833505520a7422387cf004a1c242898159003a030c6c9808b0016544c5139063102243bc0b44a6f852e46d40ac8701003a228c5548a6f025629d65138a2f0cb2367c5194a6f8e0200745378a750cb229f46cfc61f1f3e13d24f5c2a905320a744fe8159003a00940618d93088a039c17b8709051a0a5c8f688a3155227ac095812514a6254c2898a751b3e0fcc1518f451dda3dcc0ec932c9b3f0a5c6cf49eb852e0aa4222815905320a748f68a19143a)))) (q (q (ReplayFast.packedGroup 6 0x14542948fcb1df219247ce496f8b0605d42d28dc91f1e0bec9bb482582ae3f346cf848b1182132414e82970996295c22884108fcf1c34384829923823d4a3a4c749146643744ed474984f61a3435a826314211a1e25284a713cd0cf63848025028a482cb2785fb0d0e144c2e940e79ede209424581570e1a1c243a48a75097a1e9c0738f5b12de0cf451d40e7853a0a5c22880e70fcd25a63939376867b0a6414b87f70fda11dc790833d09ae2aa23a4c2991e862094245815712ea1d244b4897d147600d432693491ef259c24bec2990976051c1dd879901ce290420e94fe81cf114414e80e692d3114414e8a1d142e12ec073c035135a4d34073474992ea0a647a1882502ae002c26588c121da25a450e81470e9239c4035930e92d3193426588c310a6230487690f31eb63dbc4ba882502ae0a6414b87ed1e42135c0cc896921ba38ec53e497587261c3438487a712df1e847b44969853227844f689db0976051c4fb83bb0f324e44a7f896303a220dc4d384c7135a11d425189f2914f1ab495e48259ede0a5c14c88250c55228e14c8297104b1fdc8d044d7a69239921afc64d149909b614c8f58846b055c38687011501055e005823512de129c14c835f0992230487990ed09ae09b44ba94332bd251149c98123130641e41dd89892a824bcc21489691e8a11ec1ea8f591032055a136c00b097e260c7d1826c86bf002c11a896f094e132446090ed09ae0d7c4c187a1114e3da425b83d086bf0a6414d95bf06bd135e38687090f321e9c9c8835fa29a25d2136c64d134108d60058875046a260c25d89890c9a268426b897509720d7c136841886bf002cab389990d6a44dc25c8255005650744be84a52b5a230446190f321da15e436190db04f64e44353835f0246176c3cc818884db12ec4c4897513421ad414c90e702ae2644b388f430bc61e0c13642358016193411a4637a20a4e4a26bc64d001621d425f8983046b44dc06f84b913424dd47d1895b11ea1acc9d3932b12fa178c8738990822f114c1ec96208017045c326800b040a2a3c25184c9118e20cc42888c121da43cc461913701be12e414b82351e5618dc87390ef09ae05a231bc205151e29941508035149908d6326863714661c24386815927d2045c43a9137097200ac0ab91c1046a50745328aa328de2b0caf48aaf06bd18de0ac864d27d2045c43a84b91569135e0458299052e3cac7a1967105f61e0cadb8a4c823344947ab400b822e12e443a864d053a0a5c08c800b0832439c0ab85ef2ce21e0c31b8a2b0d521accb3f942d0946135c51087f9082118de08b800b097221d408c90e70bde44dc06f829d052e41cc31b84bb14d611b420846378d6a045c25c800b083221d408c864d02ae59c43c190e70bde0a644518637152e24c435487992ba2596231bc6b5022e12e4005841910ea046432681572ce21e0c14c8f430bde09b649887990776048c31b841f263d002e08c8117097209540ac802b283a002c1368a1914b6559c69a8a5e84db045c00584b900560564a0e8119226e17bcad688c121e609544dd90db119222fc463885121da230c25280df02d21b5c10d835f04da270a1afd44504a60a6414b8427085220947a58f2906be168c7a849bbab5a23048768a25262234d451748a38232045c26088748233045c25c887502b200ac25f811906b650741e885ef0bef523c4064119822e21d425f864d14da26ec5294117822e453408b927f05320a7445189db0bde1ad408c85f71382132487b88c11192048c87988bf21b61b5c0e58657144e28247ec946f134e27dc23991ec944f0a6414d86c31a6a4d2c24b8d091a9923fe14d8297144d17de06f927f0d6a17bc08b829b052e17dc50184b70d5250b41c783872cb2244c48c87830786048c41988370f6627843cc923320f227da08cc8a302b2193400e829b053a00ac47f84a1094a279c4e081191a2238ac71f8157093d2706252912913cd23fe451815913b649fc35a85ef003a1324aaf90f71182231c4648a03024643cc42888bf21b605a436b81cb0436022c32b89a7049611cc4fb946f141234d42488d291a8623fc40648a3a4fe270493f829b052e037c07580e911464c6451548a3894e1ad46fd84c902ba530a08bd27f022e19340ac92bb1146276c355829b052e545c81e90e31456037c98cca19096e289a451c15911460a6c14e86b5025655f46908e711d06128424f815707a14aee4f689bf1439045e08b927f250717bc6a0c6ab1397129cb3f411784ae49fc14d829d13da045c4e5849e822f27b40ac84a1096e12cc26483d10016279c4f988c31a8258ec08b527f8c9a2844253927f14fa545c2648abb118243cc87692bb04ae54cc94152bb94fa05644518a330256537469092839a6a2b0a93fc64d1422129c14c829b2a2e132455d88c1229a43cc51995bf092e12ec69a8aa328de2b0a93bc4a52cfd46f669f8d210732355a8d4c6b32655462625396b094d7287453989d514d545463549103894626aa877c01d004a00bc01585ef0bce2afa55ac4bf156a29f2864c6b310a6243ca164d81895636024e9c50327b117de4e985f6a127129c9b5507985320a6cb1e4ab58e1a1c241c987a7103208143d08a8f0946132446088c721da20cca998ac32a522abe2ed85ed0bce2abcac08aba94db29b4541c5ef129529b625c868d101a) (q (ReplayFast.packedGroup 6 0x388e3fd8fb69bd716e47e54de9a02a3f3a6eac74b00e635a444488dd256e3c9c8df4dc98c823eda6b6c30b1b99102e9928dc91f950e9e7db82f70ec614547c98d6d1f4215a40bd840b1eae4c947e583a71b933e041838f3f1af21ea47e243a7a64a3f2c39e8dc9009a3ac446688cf234621249308efd1d020e9c9fc4dc99c4639241088e4b1df9364603c804f1fbd102e39e82f705fa0c0479f8f81009e35e47248fc51dfa212472588dd042e451c758871f081638f41bd8e449adb15347d68d291eae0bf479f8d791aab1ebc7e24d29a64a342e3d68fca9a130c1c79f4cfb98e631d639e8d6d259a248c75891a3145e212477e4c7386620ca418e8f811e7e3d5c9178d691249286e50d8a791c7a31869b88eb0982f01f4040908a979b088410d8eb126e23bf25bcc7df07c611225b8c69d0d3645f4a9695ce96df181c94e4b4d89722032561c03d1ba92afe1fa821f16e12ad600d801704152abe0c58421042a0782554c04f1e152a8e3a6944a95430e646f49219253129f625d83c527c229f254bd3dd228652ea540d1ef258925fe25d848d07c20f8c7d4897e94fb12ec1a783b705ce12dc53e8fa904b2511a53ec4b709760d3c6a1918d12fd209625391808bef129c46088c321e6214c86d821704c5113e412968d0972203441286a92d1a4dec5bb86b50bee176c9cc81c5038631ac251874708c226dc464942f18fe22fc0e581d10c0a1b5c639865724f2113c30b45f7904a1aa4b4685f7161a4dec5bb8255149629f462b810b290209ac6358747136e230463f90ed1d2616047f195c3276129f641286a92d1a0d6c25c90df04aa07140dc8c6b16ee26dc63f86051d2615fc3cb866d27c929b63cc898293db0c2c8e3406f80de27b24f3c4bb13cd29ae3378ebe936f128c4db4a6584ae552252fc30b1c49296e2969184887f124c21f4a5788ae59da4e0c4bb138123fe25b88fe945f01345504a2790ea4dba512c01b255d287e2b38a1e944312cca0d43218642432a50ec52120390cbe396832e941312a4a6a49f7aaf252d24f9c2571b21138602384e093db0c0468549e7ab9246ea4e1c6c3236522f635b88bc93830f1c99048ad894622b24ddc4a327c526c625f95bc935b1c248ab49a7860a33ea4b7c68326b121fe23c933a904b209425c85f7225225f443f88c112de1d1cad68b0318a207149ae487f904a25f425c880d10fe181433689a18c2e169489b497d8d0625f243fc68d21e609ec091827921da44a4412887f123220dc4b795ad243a316243fd4450f9e4e443cc81cb09725a8c2fb868d272621fc5bc8b0f18c645bc2bc85f5021a31d42e9917d244244ca43fc27303a618b44d8887f0dae17a460b48258d561a344f08825118243cc876827904f626840e5812317a6074ca378b4d179a1a0c2399533272251145e487990f9e12ec899844910020ba424683e30e5126862fb85c10d562784346827b02462662412d129104926662fa8d35025a096c12c850d021200cc279919e930715e42fa94568bef26644c181590d5626842f785f7219e2f4a2fbc4b921ce0f542fb49a19332260c35585ef1322084469a8d4d1a8617c472c8bcf012e33da4ccc98302b21aac3548bd113324ef463c865f0dae246441b8747262a31aa4ccc6a90d562f444c1868d262a31ac23084a3285e26dc0e58c7f13131814335945c93071aac354898313122f4463f842d16ed26264c186ab13322de45e989890bde3164ad688c9117e1b5c32b897c933344a40ac8d3507aa350a4c8c2551a69260e354898316ee1aa43558bd1037209ac25c825500161a34ab38c73283631ac251957d0d062034630861f2d0a48143c1872f0d3617bc87b893102461e642ec913b245526260dc94669307056435591290bde2624341897d104a2304879946f1305262689483d5169a12e42fb498382b244a41ea897d179a2094aa784731182589c5e4497d897206e4406948512eb187c931826a92df56b45b7487f89d219fc30b869b0c0e5192412d5ad178d1f9ea918e6b152519266f586d2884b12dc3ca93228757350c14d829d01ce52521cfc01d004a00bc01592bd114e1aac55f4361896a3e1a19dc33b098d05ce386870901ce470407387e7052e3f3479d81731e620be43fb8f7c82e7055c0738fcd1b3e05cc6e481751c7205ec7d5839f02de39fc06782971e7601043f38975104a355400586491f920eac1b088b5084a1eec1f787ca875701041d54423852e28dc51c83351f790e7e386870110fd05ce7e682971e76055c0738d9f0fce002c245870d0e0225bc06f913702ae039c3f382971e763f346cf817305f619241cf882482e70a5c79d803b01ce1f9c17d8fcd12ea055c6cf800b0e1a1c0473f817302da3eac71c842301a221fe2c185890f2e3f0a211c15701ce39fc0b69137104a3f346cf839f9aaa0e7c34388b481a30d7406883ab90fe46721cfc2971e7600ec07387e705f63f344ba8825113e055c6cf848b090a11fc26488c71066108c73f839f075605b45298e3906ca10943d8887b220e2552211c2971e76055c005870d0e02108c4b7ce39149205e47d5897512de2032211c12301160a5c79d897502ae037c0bf85db084525d63928fc88c930d741ca8a39078e294a211c2971e7600ec17d842508461ed2212c2ad07de3f22211c73f00d621ec4419107107e4adc8cd84250846) (ReplayFast.packedGroup 6 0x238c494876705fa3d5c9928fcb0f5a1ea47d694011f893a262ad8fbf0e7a01447b688491dfa3ad4724855902de3eb450e8e809c870c1c7204e2b85ee0cc47154a479f6e05c479f8d2b1eda156c7df8eb1148e0bdc18e83311eae390c7c04a479f6e05c479f8eb10ab63efc7b680511a56151c744880100f603140ba8e3d02de3a0406780c70e3601141478eb51dfa062c0348a4705fa3d5c9929525244206247f84a47948e11cc40f927d124a48dc7ab4e8980f605ec2dc80c51f960bdc19887391c5739047c04d2b8ab63efc29285371f423eb4a008c178b723f143a1c7a91f9505c67db8f6d0ab63efc0b885250a6e3e845568fac82e33edc7b681711f422ab42a3874282e33db46bc8fc50ab63efc0b8882d8f5e3eb23a1cf6d1af21ccc1948e4f25a245e20b8c55b1f7e1cf43998f6d0652393c71e80511d6215640bd81711ae603147408f5700ee0a447238efc8ddb470c7ab45c78a7616ec7d6459d9a6a48822adcf6d182e1cac7588d5d0e86156c416859d1b9a358c99c459d9d62305c3a1882d1f5a3a042ce85c70dda4cd42ad872b0ee52b5e7888fca8ddb35743a887fb1f020bfc1828f571d123cfa2e3c7430ab63ac460b8e81105a3eb42ce87f50072022c39586ed1f421fec90a85c71f02090c7e78807157d1bb649087370ee516760af803900c20bdc199832b063e3e0479f8f570b3a0fc404d883b03be45dc77e82ad242a1bb47d089218a463a2a416c55b1d0240a43fd8e3d1f0200fc4168dcd0b3a248417b832b063e3cfc1f882a6924340a471e872b0f0234ac92e87531f963e847ab82ff154120b62ad83350d0639623a1cc171d021cac7588d5d1f6e2b5c6e68d6300a2157c19a89211f423f2c267806d0e86388c8148d3302f638f47ab80c5007e033c14880771dfa422c0c5882c9c4735746b1872b0abe4ce256bcfb7182e3a04758808b00c200e41108e231df20bdc199832b063e3e041268f3f07e20a9c7d6930b0a72027475f883b1f4245dc2a282ad15ae1c84715817e854f3d5c7408061205238f4862883b107245dc88382a7055a0aac1ad86ed1f8a0b54a058f9a9df33a043958ef92052155c695925d1c7a3f2c7d085271e253be6740808b1f5a4c2c29c8ebf24ba3e8275fc061013a20e48d191c31e223d5c91d8fca9c473ac47db82210072305c74080610116005c7118efd010a020c7d08f570a4e1d2c75f8ef92616494277cc72b2052155c6958e3d1e263f2a75fc5270072018417b833306564ac47458f811e7e20ec7d691772052340c9168e3d06ca3f12711ceb11f6e088401c8c171d02018404581cb048a388c17b8333063e3e047ab81df2686026c71e90292615388e0458fb70b563cfc6b38f5701120bec3a8854516ea1e0429c8fac9acf3a04030808b0ea6021c3c08fa121164c2c293928a8b57005c0458fb71d02527c71e815b0b560224328908b0ea62b6c3c0817e8b57527c9c587510a8a17243c08eff0b55305e7588e23002e01f403a808100fe3bf46e68fa11eae084c01c8d671e7e3db41958ea5267e39c47db8c170a4e3afc8d591be9c47388c7db8e718fea3f4a711cd5d1c463cfc73f8fa1204e3d5c02e8eb11ce2373401c82210a4e3db41958ea5267e400475fc0651aba4ffc04e8f8102b23cbca484e7f80ba15149088d350b9139c66aa8f6c9c473ac47118f571c97463c7b64e239eda35546e682fb1c463e842a292110b9616ec3108fcb1f5a1d143d58fc50b8e0ccc7c08e71241a14e46e48efc9c473db46aa8dcd008a35741bf8fad1c46392c293902b1f6d392e17d92409c47087c1108e231f010dfe3a58f6d1aaa373417d837f0a46496a6b3cf6d1aaa373417d803b00fa020477e8fa1284a3edc30a8eb11f9e084c0c58d6686ff3db405f8fbf1aaa373417d837f06663e0472585150a4614e47d08fb72422172c30a86410c423f2c75896551df9392e05f8fbf1eda35546e6837f0666392c7c0419b83363e82738cf6d1aaa3734725c03b05f601942ce80a11c0320ec6eed1771bd11676112821f1f6e1854758437f9eda02fc7df8d551b9a0bec01d8e4b0b3a15142ad8fa11f6e509477e8e011d620dfc3108ddd25d6106c10891610d8a1814325437f9eda02fc7df8d551b9a0bec01d859d0a8a3e842ad8fb7284a3bf47258e011d6206340328d5d1ce220e46d880a11c7a08445e6837f23d6082c25e912c9ce33db405f8fbf1aaa373417d859d0a8a3e84725819a9c033db405f8fbf1aaa373417d8fb700ca38022cec0bf1f7e3db46aa8dcd05f6392c01d80650e5635745858a4502c238f402b80d509ea00cc2ce86090d4e1b0c9088fa1033620e443d80a1179a3edc30a8e659d62349c7e74e4b8a2a148c29c8fa11f6e172c90892150c2a1fec7e586211dfa3ac4b2a8f809aab01d40b783351a7502fe7b680bf1c7a03540b692311aa902fe0918d5b017e373429d8161125f1eb479140bf85fa1cfc38d8f6d00ea05bc0288e4b1f421eb42908fcb075e39942ae8fb7017e24bc7c0887d1c823bf4758818d110d02fe7b680bf07a539960288f6d018a030c1988f811cca3edc78492811f9e3bf40908eb09ccb0bf439f887d1c823992725c0511eda05bc03a82fd0e7e1c6c6ae8547018a030c1988f811c963edc29b8e412cc6399675882311df9392e30785c49c8b172c7404e2ba4c63f12712c7fb1f01))) (q (ReplayFast.packedGroup 6 0x1be181873f0082145401c8f811c423db479f8297050e08fc71e837b23ee3f3c38b892b00de248c77e91a326e2028c2d08179262a0472051c51501164c2c8e180a31f4208942a18fb6850f1cfc02085151c5508fe01b80650a2a36c49ff823e8267021c099423f9f5a15547db41cf839e3db2119c3151cbd073e01c805b1aba073c18583091f023f7c79f41cf82663e8439e82990082145401c8d5d04663f2c3ac83a924de26cc1898f811e7e073c01d8fb70aaa3eb44908e81047e05640b08e3d26e20a1c17a91e2847f00ec9f6423382663e8439e82990082145401c805b1aba08fc7db81cf1f020c6c7ef8f3f05ae38f41198efd043621248d58a8684670a6401c805b031a08cc21c82ed072644f47d88e8085af08fc7db80410a2a3f3c4968d7112462f348d192611d0108fe02085551d11073e01c82251ae23cfc39983131c9e346c71e8fc5006e36d2099c0410a823eb40998d0a82e34dc471e41339eda017c7e780410a863edc6ae8d01075226cc79f914b1f0200ec20d967880bf0bdc9378f6c808300e430a84d500723e040208f3f008b04841938f6c80833e0402080451eae0c6c7b640459f02017c02080451f9e1c5c6ad873f1eda0cc46e6803b00ca073c7db923705ae2494491892922ee441c41f890b055a0b5405083ef07ee0d1c10d88aa80bf010401c8f6d0662373429e805e808304cc7ab80411b9a00e411f8615008a00e47db81711dfa451411991e1010610e492686c50c2635d211fc2111ae211cc93e8fa0826701046e6803b008a00e47e7871700ca04cc108823f1f6e14f490f9236826701046e68065007601147e78717039e3edc29e923705ae249420d917702660ab20e7c615007105c629e821b16e9017e30a8fb680830a3c022803900b60c8475a929504763d5c77e805f00ea01ec0648e811f423db42678e5902ea3eb471e8521143a033c0208b7511ba073c91f404580720bdc0228f8102423cfc18482fd1b9a0c847ab41218e66397a022c2f70072016c18583070602373479f8f5715521ccc0df82c6807301147d081710b6e3bf442b80391f023db42ad8fbf1d623f3c4f681211b9a3d5c02893251af61d5e7e5817b1d1105c60228fa100723e040b8855b1f7e3ac428a855d1b9a0c2c0338d2a8b6f00e47c0855b1f7e215c2db8d090ead215e2ad8fbf0e2e3f3a3abcfcf00723e042ad8fbf1d6216dc79f919122ee24940228fa110ae05c47b689ed1256373429080511e12171e0bd8fac8b6f01147d080391f0205c47b6855b1f7e3ac44f68dcd06524b3a022c0391f0205c47b6855b1f7e3ac46ae8543008a3cfc68091791eae183c7e781211dfa5a643ab929d1f9616dc744404582e2150c01c8f811eda156c7df8eb1008a0c1c2e38dcd00a23f3c42e8efd024208547ab92ad0ebe0c74b5e485d9e125a640bd87571a163eb22e3c85700723e042ad8fbf0b8e3d5c7328e208b8f00e47c08eb10116156c7df9191110620fc18381710a8635748cb92211dfa41f49fb85c70c7a4c2a42bc0391f0205c47b6855b1f7e3ac46ae873d0e7e1ce47d08f571f96150c680919724424c941d48f3f1dfa18846e6914b2322018c109818b083633ca01ccf6d0ab63efc01c805d8e7a39047d0403982e23db42ad8fbf1d62357442b8f57063624dc6e6885d00723cfc02e87331fb634047ef8e4f058a3e8403f80831c7a0dc42948e811dfa43f40ad821315ad21767b688571eae0c6c0b889371b9a156c7df830910b924de028855d04823c2a42ecfcf1eda215c7ab831b02e2156c7df8eb11a4e21ec42e8937165e37340288a46965f145418d85291f424afc93e922124ce3bf249bceb11a4e45dc492855b165e3efa42bc9371e7e156c7df82fd1d161c6c7588fcf10ae349a745c9371e7e05c47b6855b1f7e39946e680510662291a732c55b1f7e0bf416580650a5214ec7d08fad0b72399443d910705aa16ec7cd493782e23db42ad8fbf1aba017419389370a2a183c5238dcd0a5214ec7d08eff230e3eb2523c5150482031c72c807b1f5a14847d0493780ba3db4193938b0e660b140b8855b1f7e24dc1818dcd0aba48e4b259178926f3db402e8733064e0b146ae82c729224e2c7e28e4f1c7a3f3c0b8855b1f7e3ac449b8dcd0aba090472c882c926f1c5c032803f0ece0b5c49189290836441c41f82d50142027c8cd83930422084c0ac8e811dfa09f4ac841719eda156c7df8eb11aba3edc0b88dcd0a7a291c7d089371f0239047458f3f1a023f3c7ab871706064772745c55b1f7e3db45238fa1126e3e047208fb702e2373429e8eb10e360c2474591dd1ead3a2e2ad8fbf02e237341848f6d148e3e8449b8f811d623edc110853d257e021c18d824524de2dd47e585411d131eb47d64e418e7e1ce47ab8fcb010e26ce18d926e926f291c7d0855b1f7e3edc0b88dcd0a7a3db4758830b126e3cfc7108e4113663d5c39c841b1f960ea48a549378ab63efc7db81711b9a0c2c5238fa10a7a3db47588d5d1a023d5c39f89371c5720fc494892b1f9d291e7588fb702e237342ad8fbf0a7a019c5238f81061634ae8e28ee0948f156c7df873d1d623edc0b88dcd044214f401c8f6d1aba291c79f805d1f9e1c5c8898e4d06063bf47ab80831fbd291e1108d7082e33edc0b88f3f148e3e842ad8fbf0e7a34ac38d8f6d1d6238ac7218f811d12) (q (ReplayFast.packedGroup 6 0x201c63440a38266373400f8f93004618849108fa10a3a1d4c97a8fc505323574845808f010653347c08d31014602fc1128f3f1d024fcc0b841338046188450f8565256a3edc15b908a819b007c7c987fb00db01b47db4023804600e63fb8fd280471d4c00f8f931f02008c6e680391c963a040668fad261614bc09980bf161606146bf83a91f8a1eac7e54133803e3e4c2978061007a3cf4a668fa11dfa086494540cd9c963a0401c80231b9a3e043a980a31e7a53341778fa11dfa0864066830502433cfc06dd44b1ed9033600f8f930a3a31ec7f68b7481473e0400f8f931aba02fc0668fa1010e549469885b11e7e028c29986111f6d03363a9801f1f2600f428e8f6d0752512c7e58f3f24c2377446e4039804637347c08d5d0a2a00e47d080871e7a34c405f8f3f0147007c7c992a31f9d00e628a801f1f26008c6e6803d1f021d4c27b806700725a7c9f794cd05de3a0477e93c90432028c985928a81471584125865117262dac09585f915b500e67258f810046373405f8515014600e205fcd5d060a3cfc7b680591d4a4cfc1d28405222d028e0118dcd00ce145400f8f930ac23edc27d88dd228e01b69238fce80733734033801f1f2600f49859285013d008e14c8079009a4fbc1c98023056e063451785150aa600cc0ac81391f420334740806d24e613ea011c07927de0e4c3a99553097635747578f3f143e3edc0268f8105323bf47738449043a0f8401980cd004614542b285531f5a3e8403880390083392c7404039803e3e4c27d88dd11be23848a3921722da406c09885e50cc9008e026829900f21d4caa983e100664fbc6ae8eaf1e7e287c7db801f1f26490c063813912fe008c7d089092569008e27b85190ca231ec66a82a11949007e6ae803900b6007c6e680231f4201047df872b0c2a157c7db8fcf01463d5c3a98eaf1a660c8403c832505e2554c79f8fad1f02031c15b896d27820fcc28f908b19a9028e01c80411f7e18547db801f1b9a157c0118fa1059601cc3a580a3056e3bf48458f6d1aaa415c7118f9b1cb208ec2808f8111ca107472840a380823efc00f80459b9a0cd47b64041803e37340208559004602fc7b680451cce3d5a022c0410146238c49480451e7e1c6c28a82fd246d02fe0228f3f003e373402085591f5a3db405f8d291ead028e051801f1b9a01042ac8fad0aba3edc28a80231f421cf401c8849143a3bf47408a2f02de3db2051c0451e7e007c6e680410ab23eb40118fa10146248c8d18a1d1d0202fc7ab831d1ed9028e17b80451e7e1c6c0208515004647e47d040459f9e010428a80231f421cf400f8dcd0aba3edc0228efd1092238c49485591f5a24b43d782f71f8a34547b640458e66007c6e680410a2a008c7d0873d0072016c6ae818d00ee08c48bf80cd008a3d5c18b80c1058a0b1c20681591f22101424f84411a465234740839324e9011600f8dcd008200e40c682311f9e1c5c03b851500463e8444382f7060204847c04023803e37346ae8d630a8e01047df401f9aba01147df80a31e7e008c77e801f1f42021473f401f807201147df80a31e7e0cb47c08d5d00b6008c77e8fe11eae0bfc0c686151f6e089414b852702663a0403e9371003e38f406d803725224bac41c8621220e491420d820f04fe47d2099c0a31e7e01147df8d5d0072016c0118efd1fc23d5c3a586151f6e149c1968f8105fe25447e5874d1eda0caca4f87811c7a3eb401b8920804700e40228fbf0c2a3edc0518f3f065a3e04112808b1aba072c12580231f42253c7ab8d31063201fc2d58f6c804700e40228fbf0c2a028c79f832d0116072c1258fb71f02089402d8d5d1cfe34dc2e480231eae3f3c17f846707ce47dc87381c8814700e40228fbf0c2a3edc6ae813301463e842a2861304663bf410d85c5039d08ce3a88d352d11073e01c805b008a3efc0518fa11a6e3d5c7b682fb1f9e1d4401d81cf1f5a1e04153833307e63e020e7c03900b601147df80a31f4234dc7ab8f6d00ca0bec7e7803b0c2a3edc29c80a1107645dc92e901506663e02051c03b007201147df86151f6e022c29380a305ee0bec1828f6d1eae3e048c78753011e3a043c08efd2616086c6b38ebe814700e430a8fb70a4e019c27b803b01463bf4845821b1c2d028e0e78f57007201147df86151f6e023c7c080a31f9d073e01c80451f7e18547db8527026600ec02d8d5d284a1d2c77e81cf1f5a40a468185971c7a3f148fa872105560d949f9887b070642ec1089107083605640ad92991d020e4c13f9590839f00ec01c80451f7e18540e78fb6826700ec01c80451f7e18547db872b00b6172427a8fa10aae3eb40998f5705f6073ea12874b1dfa2484740807d06fd04ce01c80451f7e18547db805b0b923e847e780a31f0200ec191808f1dfa086c7b6918f1ace3be2051c72500764ff41f98305241d011601c80410a2a01147ab81331f421cf47e780a30aaa3edc0e78f3f061235c449682250436248c7c08efd2346020c21c94112499073e01c8041014615547db80451eae04cc7d0873d0a2a1ccc0e7823301063e047f28efc814701147ab813300821d8c04580390c2a15c2022c045107e24a418180410a2a01be7e78717246d011603283030082145404580451e7e27ec03785550a823edc7d08e0f1f9d01be7d680bf2615011603780450071) (ReplayFast.packedGroup 6 0x3ac404e823b01464a540648e5900f605d47d68fa11c7a470c91a90128147008c7ab80471e7e3db401c8dcd00da3ac404e823b008a010400f8f930aca154c7d68fa12386237482c91471f8a406c80985831c7a05d4226409d80da3ac40238f3f008a00e46e680231eae007c7c98f8105f2028c7db809d0aa63e8443e8dd51df902760238f3f00463d5c7c082f900da3ac402280410072373415b809c8147011c79f80231eae3e0417c80391b9a01b4758804d008a01042b3921b013b3ff477e406d808a011c79f801f1f26259c46a89411f9e0fe4377404780da3edc3fd804680e3049c7e54047807237340368fb71e063bf40388eb10316007c7c98047008a3e0410a8d9d1f9d01c601c8dcd00da3edc7818efd0ace011402080231eae0cb411e8f81089610745d0846518e101b601c8dcd008201b47d092df052e01140118f57003e3e4c32b809d1d620cb40388fcf0c42194439191bf00ee063451788dd1f52451c051409d80723734020806d1f4201140118f57003e02747c940a3a6fe38f204ece631f9d01c67c080231eae00e46e6804100da3e843a592df065e12bc0228fe51dfa34b497092e728e501b6396875128410116020801f1f2614547388fb70a323e843a8804524d63cfa022c0410072373400f8f931ce23edc28c8fa10a563eb46b58e3d0a2a1d4497a8fc50b160d947b6817b1c3e01347e78eb107f2139a020c045007300e40118f5700ca007c7c9803d05fe01b4020888f107e238c9ff80a11f6e086477e9215013501b60388f3f003e3e4c28a851d1f421d4406d404180463d5c17f8065003e3e4c01e8041119e236442093ff01423edc10c8efd242a066a020c0411f4201c479f80231eae0bfc032801f1f2600f4045809d1d02023c2dc8fad2616027c0368efd0de2077c2718f6d1d6216141958d1b1f8901b600f8f9300823e8490a806c813b01047d080711e7e007c7c985bb1f5a3db4195949f1c7a161c38f89271f8a346c758404180e23cfc14b80231eae0bfc032801f1f2600f448a9299248a3bf41c9841b013a239442093ff0082028404f8fb71d6208440ac8059031a028c8ac9590814701c479f80231eae0bfc032808b2616023c2b08aa31ed9027601186ec80e3008c7ab82ff003e3e4c01e8e0100e1026e8e18fa0811f3d5c7e58f9b201101c60118f57003e3e4c03882ff007a4ffc83e8fb71dfa48547d080231eae3a346f4407180463d5c17f8065003e3e4c01e851d0a6614bc7d08fb71f5a48542dd8efd083a3f3c80a887b220e0b442dc8f9a8047008c18f8f6c8083147477040238ea6007c7c980231d6201046e6809b1e7e3db48c78e8100c201c47c08a79060a145428e85330ee63e847db95d7010e3f3cb488abe80e3026c79f8071008237340118eb1011e033477e88d51f9e062c42c8d6e81373db404d80411b9a463ca4f8e8102b638f204dc0a300e201046e6801f1f26008c75880470ea63db48c78e8100c2026c41d883d228e45dc8b680cd1f02027479f944b0a2a15842a58fb71f42170c7888efd2aaa3f2a04ec30519f1026e00f8f93013a026c28a853328963edc79f87fb060a3e02051cf6d00463ac400f8f93008237347d6852f017e028c7c089a71e7e01c4023918f293e3a0471e80610b0e0274270883a817f392c98540a3808237340478efd00c6007c7c9852f00e2008c7588047013a20ec8a393871f9d01c60208dcd00463ac410f82131f02023c77e4041803e3e4c0118eb1008e1d4c6ae8eaf00f2554c79f93ef0726010471e8e4b1d02033c0388fad0b0e05747b693251f96028c07c83651f8a35fc28a8553131a3e82051c84311a61eac8098fc50a2a35fa038c01f1f26159497a8fc50b160d947b68565003e3e4c72c84731f020fc42734041803e3e4c6ae8eaf1e7e1c9c03c93ef0ea6554c25d841b00463ac402580a30082463c1da83b102d6363470f924301823e8428a856703ce3edc77e8071017d028e2b2817680833a0402580790ea6554c0118fad0082028c7d092b50aa6031c239927a817f422c8d740a380463ac40518fce8083012c00f8f931aba3abc79f87270ea6554c03c80231d624b1c7d0851700825142051c01f1f26145c9c38041919e468c7b69261264a3f2a011c7530532007c01186210082373450f80792aa6013495a8fb727de12ec8458231145e4b8447d90fb0d36185a020c0a31f5a007c7c98d5d011600f429780411dfa018c05f8f3f065a34c47c0807f1f9e08649858723013a20ec8a384e30b0a161c7e28d051c7902fe0208efd01463eb405f803980723e0205fc01f1f2614bc01e81851f9d01060518fad0ea60a646ae818d011e020ca668f811a620e4c05f8f3f02423e8490a8fb7044a010400f8f930a5e00f4030815f2812028471e883900a621149498032824335740418d311e7e023c7c08753299a02fc00f8f9301463eb4297803d01160a640338a1b2616027c6b4883a8147008c3a9801f1f2604cc6e6803d014614542b0854b1f6e3e848458067011e020ca668f81017e0894050883923463db48c7923b1d0249847e540a38266373401186210ea6007c7c992211f4214740518fb71f9e05c477e8121003e3e4c01e8e25030b41f4182857a82e31d4c0518fb71f9e04cc6e6801f1f26008c31092211f42147497a8d5d011e020ca6687f51f0234c405f8f3f07e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eb46e68fb7007a3db40218aad023100f60118fbf003e3e4c00c85351b9a14b47d6851b1f4200f479f8aad1ed900f601e8f810032145400f8f9300463efc2968fad0a363e8403685311f6e14d46e68041047208f477e8eb1232221ec8838f011eae010c7b64041807a3e0400c8515003e3e4c0118fbf0a5a3eb428d8fa100da14d46e6807b0a623edc7b6804302f63d5c94080c31d62006c8c8887b220e3c0477e86410b76488a01ec0231f7e007c7c980190a6a37342968fad0a623edc28a824113ca3db200cc01f1f26008c7df8719003201046e6803d00ba3eb40228f81008e20ec41f914722ee24fc4948e1b0e263f1471e8fcf202a24ac79f86f30f8a0f9c6bb40478046007c020803900ba15b47d68dcd1f7e017c0238d0a80bf008c01c801f008201742b685731b9a01147c08f931f7e297c77e8641007a00647d690c11d0202846d88211043e38f45378c60808b008c01c801f008201742b68fad1eda3e4c6e6803d00323efc0318045124a24a48a3883f093a179c04f40458046007c7b680451f2600647598fbe80bb01046e68019003e3e4c0118fbf0e32017441c883f234624a427e809c80bb01046e680190072008c7df801f1f2601742a485bb0a06141c7db8e8100c213946ca8eb10422086c97e8efc80bb007c7c980411b9a006401180a31f7d011e0308e4480833db40118fbf00823f1441680190072008c7df801f008e3e4a020cd791e7e01747e593251eae01040118fbf0e7e007c7c98049003200e47e786531f6e154404d405d80463efc00f8f93003200e43d68fad008f158c0bd854d1f6e33ec7d040198072008c7df801f00ba3f1402f8fcb003237343d68f6d1f5a158c1d34019808e3d5c17b80231f7e357418583091eda3e0400c8f3e808f008c7df830305fa37340238f3e80bf008c7df8f6d00be3d5c18182fd1b9a35e479f405f9eda0bdc0118fbf1aba017c00c93251e7e0c246e6405d9eda00e400f80231f7e01747ab83031b9a0e9c2b1882c80bb008c7df805d1e7e0c246e693250e85017617b80231f7e0174937874280bf008c7df8f81081635b202ec2f700463efc00f8f931aba008400b807f00f2021c7408dcd1f420c2c7c08fdb00ba0dec1b88e3d21fa01c438f405d9fb60b0416284010df61bf48b982ef06b2251a01cc0391b9a01746ae82f700463efc7b6830b1f020c0c7ab83091e7e00647e287a91f96017c1d49357002e0f3421884351fb63ce200cc73106fa4e2c1618019002e101c20082f322e61c0c1ac894705d9017600f8f9300463efc38c805d016e3e8403787671c823db2037c0b71f42007c7c980391b9a00f40118fbf125220fc03780bf1f5901be0118fbf016e3e8460b806f1c7a00e46e68923220e02dc7d0805d1eda35740318d25273209a42dd85b91ff6023a037c0231f7e007c7c980391b9a24948a38929107e02dc7d08713233601bc7d640b7803e3e4c01c8dcd00463c3c7df405d807237340118fbf003e3e4c02e80c101473c3c7d0405d81463eb400f8f930072373401e80231f7e1c6441d8839107e451c8838929016e48dc3b38fc51eae1ce47e58f6d0ef20174ac640c181463eb400f8f930072373401e80231f7e02fe8608e810b96342a051cf81003e3e4c01c8dcd00463efc051892312523c948838fa1107e297c77e85b90b763a040308d95011e08946e492208147007c7c980231f7e1c648fc809d8ece01b47d0406f8b763a02036c0231f7e1ce46f5406380ca018c7ab92bf1df901760118fbf07260ea44aa8f56808b008c02e8fbe80733db403780451f4200e47ab831d2bce38f40368fb700463efc00f8f9318ea245c2e3406d80463efc01c8f57008a3e840368f3f063a1cf403c92971d6202747218f80813b00e47ab9325063a011412092d91cb2174a037c0391eae008c7df82f700de3cfc1838f6d1f024c947e5809d1f6e090472c8e88813b00e47ab80231f7e01bc79f83071f020c847588f6d264a3f2c0228fa10e7a007c7c988cd119e468c42492611dfa3a0411b882080df00e47ab8f6d00db35cc0118fbf264a1d5a022cf6d00723d5c91086210ebe549403c8299003e3e4c0118fbf0e320c74af3839124fa3cf4740841b2b96010c7db80451d62233446c882f00da013c79f91911f024b7477e8069235d01b603c8299140200cc0fa83e1032d011602682b7006606443274043abce0c7479e95cb074a0e4c93e841b0ebe0e4474092210c4201e414c80231f7e2a6c3208eb11dfa062c03480431f0218fc10a83e103c200cc42f804f22ee464479f4043abce38f4067801f1f26010c2668d5d1b2248e479f8159051e208a01cc0391e7e01147e280479af23db2022c0391e7e013c0118fbf003e3e4c3d78f6d1f5a0ca4556817b1cb23e840628045228e1c7c71e837b213e4454160404580e62374959403980463efc17e8039124a01ba01cc0391f4201ec7b6801f1f2601240118fbf05fa35748a39177093a242c2c1835b008a248c88380471f8a434c289806d1f5a1c4c71e804b02ea046c06280d918e618ec7db406d859616e42dd8e8100d6023a023c0231f7e0bf400f8f93009245dc48591470f161272022c02300de3efa020c01f1f26008c7df82fd159900e600f8f9300463efc17e8d8f00463efc03992b28047007c7c980231eae00e46e68041008a011c79f8f6d00da) (ReplayFast.packedGroup 6 0x28e44f086870d5645347a08a17099223041f490f321da56fc21384bb14810096016801d02ae17d4002870d0e120a6414b83c71eb23d047d78037004a01947e387ab0f4e3f32012c03702ae00741e385790bea1c343848025017a1e9c6f640659f5e160c0ac817f1b9e16944b48f94806f00b40ab801d0bea3ebc6af82971e820a647ac86e9000a0564091816f02da373c71f80371f060ccc7e0853b125d00de14c8f591b9e019401b82971e8220247e884b3202a0fcc4418a8f107e17a404f402b821a1b1c0a292ca803b0a640168f591ac200140ab806b003a44b40b993270056051425f8e83201a0e6405183c9147500ae035815700560f24831402b8e1a1c043cb880a803b00b403582971e82055c3868701003a00ac24584b71e0e1e5c08f8fc71c7e0d9452e809d0b1202842fd8fae80d712e411a402d80f615e40ab85f50b0600b400281590e1a1c2414c8025052e02dc0b680bf2382174c6f6851502e603040618db71b7236843a2806b07320b544449147203603446df40c38a2a160c14c829701863ca4737803b00c2027c41d914720363d1c068c7ab0f5a16942a28fba818714540618e6d1ff2000ca1a40c38a2a160c01d89691ff239d42d285451cfa1ebc73d40c185320a5c7998dc31cf23d2c4fd806b0e8a0e647f940bf80f6055c05b816d0af217d4016800502b21c3438487010532009414b8f07017e44b440180c31bda03043cc8d351e66370c7a58513007647f47cb86bf0e961e9c8d683c71292285c526844f1de5030e2bc9488818301ec2bc81570bea00143868709004a37b469a851323fa1afc3d383c7149a17a452240bf8b060a6414b84911a7e34f46a68cf712d235242d2880c816f055c03d85f5232a55ec2bc802d0e1a1c2401280c3078e034424b91c1017e175405b8ded0d8e151426084712cd502fe384870d01a2470424b80c302ae01ecabd85f5018215e401680250246051489b859b0d0e132446088c321e6214c3a4819922fa34d428985cf0d3602fc30d40d182ae01ecabd88030182160c016800510ea44b43438cf7004a345c127815702b20a5c2648d111ab234f4460872501a222d41f787bb0f960ab2061c15700f603042fa802d2899030608788fe817f1fd43fc966a813b1aa434385e311662864b2389da80f7001403d8b4d000a02fc03d81570e1a1c24060914d0f4e027405080c30d0e1322061c02b003a047c46090ed0232030c7d18a7282333e8c529409d828a17ec04e40c39186214c38687090f4e0a5ca27900d146d030600280bf02ae03041e38a4b1472591c4f040c1800a01ec05f881901861a1c06040c38186297471980dba1d256b2061c70d0e121e9c015801d023e38e47e180a10d5216244a58f4e8183403426480a31182230c87688530182513c9c98a2a81834e4c50c40bf80f6055c386870905320a6c14e82971b3e0f141e49495096e28ec1c7816d0f4e46f203dc1570e1a1c0414d829d0f2e367c1e283c9292a01ec51d89e104ae129c50b809b899200be46090ed272500b60ab870d0e121c04016809b0f2e4d241e283c90f4e00ba04dc15702ea05bc0bd800502b21c34384829901361a7c8cf92691a7e3484688905700d6033c6a8873f0f4e0e4c96b409b805a055c0ba816f02f602dc04d9194816f1c3438485d32382200c896409b8e121c0474b402d82ae05d40bd92d102ae05d40b7817b05360a5c0168491025a50dc1c78d191a22354c52e402d82ae0a6c14e80c1005a2032017c15702de05ec00280b70236418a016c15702ea44dc0b7817b000a1c343848701003a12cc016809b078e02f405c84f50f4e007401781c90312187204dca4b0f1628e2016c157000a05d40b7817b02b21c3438482991c6e3d4473e80cf286a108c3d383c7149628e407a89e0800b030c0168491000a2032016c09b1032055c04d80c3017e046414e87090e021c3c17b83cd024206940ba88032af6128414d829902de0f043cc80b702f60a5c16984c9118243b4719802d1116036ca52402d805a153c7c6412182ae05d40b7811902f61c343848701091647042e98e97232a292208dc5d30e12007401291930aa2031c99e85128233055c14d829d0183367ca4a40bf85ee026c0ab80c302de05d405f80b70fee11440bd870d0e121c04387829d023223fc96883cd0182200c00281a52382174a08cc64d02ae05bc14b8299294605eca52817502b21c3438084cb1182230c87990ed10a604644018797000a367c8964119851a036c51589651576280c86d90dd073e4e4c07cc18b007e007a06dc5e31c6a28cc3d69390819b1fdc4fe40c39512026a05fc4d702ad02de0ab914d1e0e367c1e6409b85ee055c3848701016e05ec0ba809b0ee6157c8ca84448137026c05f40c18e121c040028e97232902fe14b8f40816f0a5c14c8ab28137026c13640a394a6591c53940a18e1a1c24380870f29562aecb238a10813b54f4012802f0ba60cf490586412445026e17e8fc0811f47c4ad640878d06186a03fd0ed1f4501ee12a84b5225901c60e595a880df43cc87695e926c65112036c6050cd2193a031c4bf2929017e15a894280bb181433686c30a1635d2023d6750fee3dba022cfe32b1d010e93e844280832064402403d829e052401991ef2bf1007e03480cf1045006600f8f9300463efc00c85150a3614b429a85311f42)) (q (ReplayFast.packedGroup 6 0x13fc9308dd91aaa3a6a01cc0c5001300243b4874f0071031e03380c50fee1fd43a78753018e40ec81c9033205e002476140c780ce03143fb87f503ea1da43b5874f0e6e08c4769907721120be417f8e4d1fde379c78f832f25be013c03b84af018e565411ac459008108c606280670fee1fd43b4876b0e9e1d4c3a68737046201cc767906d20ea48f411a882711ba364c1089651228e01dc9c380c700a241a2118c067018a1fdc3fa81f50e9a1cdc17c82ff083e010411882351fd20cbc96f83db2cd108d6039923d11c2239448388911a720b643dc87a1211908c66f28de11b4e00261fa800880cf03143fb87f503ea1da43b5874f0ea61cdc11a806700e608fc12782ff083e010422582b71bca08c46f0426da4b248f2127c2350fee3d6a11fc067046a1fdc0fa874f20ee1da43b5874f0ea60bfc11f8de680cf08d43a78753207608d406287f70fea1da43b5874f0ea640bc033823f856e112c6c9804080cf375c0338cf5206508f6112823c84730a4417d8df51bee1ee439289f0846b1fdc0fa87690ed61d3c3a986fb046a52b411c823f056e112c020824f007210a4776424f85f24cc2120c2411be20bec7fb424185f20bfc6e942398df61dac11a94ad0fee08e411fc7f703ea1d4c884423d80ce209a11cc7690ed61d3c3a982b70896010401c8f4508423ba211ac0c50fee1fd43a787530e9a08d411c423ba1520be480f423980323d4c7d98fc91efa01cc91e87b9083e462c470423583321da43a68751046a08e41e2881922525664301823b180e2efc5758c030bde174c35481232cb108ee25396b11686545c6764239903256643b487a1198a46245f442358d8e453411a90fb0ed605141e942358fee07d43b4876b0ea6122c25f83d32a7a0adc406837d221103163a987511e9203143fb81f50ea23dcc17f8dc08467124c89840c58fee07d43a787530ea208cc11a80c5089601047b9841d1de105be0b794ea82f70f041238ea3171d03163fb87f50ed21dac3a78751056e01dc0bd841525be527c1b882bb095e0314063841302de565424981932536037434e927121f6083a0bdc0770ed61da415b87f70e9e1d343a8832f02f608e417c9019202e3aec68f9004847342848518ed71fea077c84a423583ea1d443a687530e9e1dac3fb82330ed241048299055046a0adc03b8ec71a3e41340bdcd551a7605ec2e942358ea21d3c3a9905520823c642258421008108ce3fb87690ed61d3c3a9875120d640c484182f9083e3f9c020832f25be112c1ed84af056e104a0fac2330ed61da43a9874d0ea21d8c11c881911621afc11a8c6918f208ec3db85db0dc61fec34481f508c22dd211dc7830f16202c25b8c54847308cc3b587690e9a1d443b18c7d0d6608e462a95ad1182232487688bf1f46317c11d87b70daa1e0c355880d09722f3a11dc5db0bde50642e942398ed61da463e86b3096e08e446488bf285a449c63c423984661dac3b48763225231e42f187b70f062d3426484a7179d08ce3b58769047231f4359823284731dac3b4893b106e56b49b08c54846724e449d88bf106e50b4ad68c79225231520fad0b1214a412c3d08cfc80831da43a687510ec607d43d08cb90082206467186b30472337c8948c9b094a56b446088c721e620cc11986ab17f62d3402e897d0f0633845d087b7243a176c9618c3c84671acc11942398bc61aa48a9942d094e244c5fd8833046f55345a642358d7e17cc96040418ed208d4671876b18e222c49b08041199a4bc464d90d308be0a8492f87fb200508d63b481f50f4232e43a687510d664eb45fd84a70d5608ce4d59153166e176c50342318c524a2491e41f58ed21dac3a687510ec608cc0fa881919c61acc40a895f10661ed42ed85e319be08c4894939f0ba507d63b587530e9a1d4439b909120ca431c0399609079a0e4c0fa42338ed21dac3a9874d0ea21cdc59b823107a60f541c9823320ca087c8634233903244a46718cdf0bde1c1a118c74f0ea61d343a887372122423c84090370fea470c843908d11c218a474a421f80e607d62de91c283c31de4afb41df87f2533a0b5c16b2ae5073e18b8aa8808b1dec0194005800a011201ec0050079069600294ca833700145404191800a26620c2c00526e105de002934682e7001439440ad800a02b20b8c0052a4d05b6002941682bf001488d415d800a2612084c0050211055e002928c829f00149294149800a48aa099c00523dd049e0028fea824300148e4411f800a1e8a08dc0051385046600291b081cf00148b840d1800a27ca061c00522cd03060029158817f001489e40b7800a447a051c0050fc5028600290f8813b0014812407b800a3f8a035c0051f5100ce0028710801700cc002c06b000a01ec451800a80f700147b7406b800a18ac0054065842e08846d940378d5200d6251967e805b128c51f400b801600141d58034801700b4005897a805b001401689e101ce21d2016c037000a29d451d802d04a20eac51c83472b5a230446188b510a60194355835e80cb0a5c00283ab1e563dbc51c829d04ca098c6e5819907da200c20b8a3c806f285c35d800b12f600b400282990992230487990ed1c7620543d08a3a805b001414d8297094a129c51c836113c100968b790f521b100761a39518800b00b4002829905360a5c00e86e91b0a01ac0128a4d079a) (q (ReplayFast.packedGroup 6 0x403cb0589f485fb193418d8a130d620b6426984cf05fa072c31a88f710f2436c4ee81ed05f227e217ec31b0c9a284c26984cf05fa50c4418895d1f490bf618d830912e2193450986a9140a1ac416c87cf0d0644a44f482f905fa27e42fa84732b5a200446090f321da09ec7d18815024627bc3cc93a30312174c92e86168613193418d8a1314e2246441b830885f71aa417d913685f31adc26984cf05f10cae9888aa48653079c0f8815c864f4e6489b80fb27b60a6a191c1212a7904f609e8322864b4f3c18b8323826e002a190c4bf017e0a0a18ed62700de0b6c1ea4319a73244dc9ed831886374dec16c431982060a6a16cc64d05b2275c4d483190d52273489489b5273626544b543198c9a275c17a864d13ae1ac426984d10fb2271418289af2c8625ac4d58483103505ee18b84bd050643ec0fb869d02ba05ec1834317827a4f22182c4d309a2094c40d42f58d62134c26782f528610b6616c81d3060a27740ea89f9097a550a18ac4a5225227a2188c4d309a21b4c324890d09062402182c30505b2074c0ea831708c21ac418986a9062228b49cd811512ed0c460e5831506220a0a18ac6b103a6075418b83130d5212f454c939b06290c5e98a81cb14462a149af831189724e6418880b6862b09540ea81cb0972203418a898b132612f4a358318862b0c543ca831702290c66363830b05050c5e10c84610bde1b5c489891910a220dc0b495ad01be520452c4315a62a04542308a8a86170c2c94e4313894611843244311810213342678f850c2a3e62185c60901810b6618286b1099e134c31a883112221b4c354830b11ee20dc25c95ad0e8e132c228880d05b2529c3ca8a8a8617133c26986b10c6a20c448888f7106e4a9c184c6a9140a44a4ad689e8860b19341828a12860f01ec13541198332070c0d8822b03960462182c64d060a032c51a43058c9a4c545488297154a0c0e25c84bd03490a5e35b87d903aa0a5c22b83d9085d0c063fc880885ff11b4a0742fd93ba25c44fc86c7028a175a17dc0df0b1e23ac93642f98fb218cc17ac83127390bce26984d10d6e2402178c6c1260d0b6698a8a5885ab0b5469a406d8d7a01b216bc5791d26181412d825905ae07cc286934a85af027400584f30c310b5612c825b099a133c6c38d830a1a0b4e279800a849f282c3ec824e85a319ec8e942c785220b16316944485871f940fa42c18cf63e7a15bc8191b090a9e344937c853b12d4872810121be04440b8424fac8627e2065c6b9049e032c90e429b8352049a14cc3db2a890a5e26984cf0fb218e2148c25309a6134434c887904f10a3628192712ad90a1eae28a0484ff02ec0bf427781760922136c5032a41093e26984cf03a618d2120c6c5269508fe16d8471097658b41d183c0847b0d1c2528276847712ec16d83b9067612642289512847301ec30e42358af212e4b51946b04aa1a9c5b7811f06ae182401980c32bb255bc287800a84632d34a3e8974843f01048a18d80800b095400241f58d86095433686050c9600162868e930b0200120efd1a70c2e169c303878d006505ee0ae86cb01b905be0d4815c818f0f0c6cb40c58d8204cc2c840738d8e15e4060806784aa271c35340418d5238c201cc4b923bd0046ae08cd6801307d43b5874f0ea61d343a887370fea1fdc06284cf00ce031c00480730022410c8568ed921520a443dc8e63212e00e411882408073396c68a83e7214e1c743ba948280231fd43fb80730ed61d3c3a9874d0ea200e482e90611d921ee468f83f5209e05bca4f8e5b1cd6345472a837920b600fc9b2871d0eea1f24020893d128a11747c5885b0022069a0b7cfdd060a08c46ed40398fea1fdc039874f0e9a1cdc17c80390482408c75e823b1a3e107c8038d551d1e0e6410f403985fe1fd43fb80730ed61d3c0b78e151b56347c20f8dfd007201020b7c7f7065e4b7c1bc9365046901ce3a7875320be42ac86882f905fe107c81081df1c2500260638067018a133c3fb87f503ea1da43b5874f0ea61d343a88737001208f40bd9047216642bc039923d11ba451c0b78fff12ce08e4118909a82df01cc91e88df242e1d8ca4f8e5d02de37dc110882682df0a7c03982910116013c188816f11263a7c87983991c8e033caf4813482f700240638067018a1fdc3fa81f50ed21dac3a787530e9a08fc83390d505f20bfc8168e19293e0cbc96f804f1cc20dc41bc816f08263a842498399131a05ec0ac94e2847f07d43fb8067018e002411e80c50ea608fc7aa40399cb600e4735423f844601cc413423d8e9e1d4c76e8ecb1dc60be417f841f1d8236b40efc041065e4b7c01cc37926c900260638067018a1fdc3fa81f50ed61d3c3a9874d0ea21cdc00480390462077c7628edf1b5201cc17d8eb71cb634541f390511db5077e0ef8ecd05fe36ba0efc1df047a36920efc0730c521ee420f826c8073019c3fa861e8013031400480c5007201cc06380670fee1fd43a7874d0ea2077c118823f104e08846de423f8e9e0062118cd550bb2186a0bac17506aa03720efc07303be48f446e9147270e3dc20efce63213900e606380c50fee1da43b5874f0ea600e482487b9046240fc391882b03be39a41f38fd704420cbc6ec42318ea61d3c82486290e6e393478b823111c245b494786631bb2084403b8d6484631d343a990450e6e) (ReplayFast.packedGroup 6 0x9de25b880c813f1a0413b4007813e001c26984d127ae230ca6941f587c61f020b9c7e10fba00ca065c0df0f0655ea04fc64d01962af404f91292b5a299a04fc1730d1a2304876864d013e4db48a68a7e83a31b1c0a285f524d105ce32680cb157a027c12b800702e6275c128949d152254bc3ca8a672b5a230469a82f31589032e00384a70992193400386ad094e094446088c305e6214c562960304c5027e326809f158a1b0c0b989d7146a1aec33686052b1e0664065934b0c9e140c3f28ab1154a116c97781d110e614f477687f11ded032e302864d02e6001c35d825d099a072ca068291040a1ab40fa89a2813f19340b989d7000e28d435d825d099a027c06581d30d5a195c32e8abd156215e416a85f109d245f4a3e84b323f63bba0b9c0070c9a129c1898315157a1a0c1988a7f0992230487990ed102620543e78799065628d4af494330396048c1998ac5262218b45528473097644cc5bc880106220ba4246817286671814b0e432b8c9a001c25384c9118243b41988a7f29ea531c1958ac48663193418a8abd2252299c18980db81b64db218dc8372b590c56003831309a2134c12886ad12025802189c64d0d761adc51a8ac52c9e53d44d18a7f0c9a001c12b95631a6a2af2188c6b909a6133c87988f104f24bdc31942978332503a145c57928ed09a63c9880c848319bc16b41f585a62af20c2c5030af217c4ab5400d84d2070c0068185016e020412041638d8a0284145409f83a60a42003c64d013e284c0038657008a2b140b189d703ea06c40e181c5152226dc14b8a35154a1b1c06092da83eb193404f93991425058e04f864d26f6284a04fc00703ea027c3548a050af2058c40684911a6a282c32c89ff050f17c4a444163800e195c04f86cd03ea1aa450283150992231c41988c121da3e943e7824f02c61e0c40187b705aa1d8c4ff88010eca11ec4f1424f900a55643fe409f83ea0a1c50586b1049e277404f85ef02c61b5448690ed1f464c444f794c713f10a1e0fa824f13ba027c2f7816329ea252c4f7424f813e17bc26984d104a61ad43f986d4813f07d44b884d3099e0a1c505809f13ba453412789ef2a7a1e840e59312813f07d4003828714161acc04f42878d6607d40b184d309a2593c4ee82531172256c487881526da27bc17c942d1409058e0fa89a9062207d44b886b3000e196c50586050cbe27fc32b84d309a21b0c28185f9240e1f944fc801312b60a1c35488b9090e116c0b1431183ea26a435980070cb6282c302865f13fe195c90387cf1026258445f8041050d0c16ad6831d11810c062ed93bf28ad0bee081811300150b660ae913684531434b4541f5800e1acc0fa8657008a12e4406878326f6274432c89c905aa08a44e642d589d25a8c2f881df0a0a5aaa114c4cd09a21aa42f19423285907d632d865f0422195c16a804504521b1c18d86b3094611843a395cd11921e8445f8a77285a08d455b40458972203412a860503ea017474993e50fba011216ac4b9101a44dc06f82d524c64c5c55542d584a612e440687830d66134c26893b905aa2a34a318ab70d52178c48142d5a772094c35984d309a2128c2308747147e50bcae688c1153e072c3cc87a121e643b44808a7728663e9435481230f9e2adc89984e92d4617c417481de858f185c9f284f4851b13a42ff91a70b5108e60fa8005276e5a2a114c9af0cb628c20f1c4790829027e26984d104a622ec1634013902620543e7879905190036362860504aa0a1496592ab0141001e18082d505b20cc400389d10972004c518800d156e027c4cd935d021a07145468747119222fc36b85db0af245f42f48aaa813f274451886b3099a133c2f7954f0dae29dc4868913046a43cc87688e90d3657a4a19916f288a4e4429f81cb02462a7c3e78799155644ccaec84e905ce08e2009c2d9000e0c0416a833d156e1acc009890d21da4db48a68a76802729c4015899a801b1aa4189400786620c0416a82d90666264435984cd09a2001c17d89cd0dae2464ad088370e8e2a2a003c19904aa001c4e686052b422a2c23087471182231487688651f4a08ac3e781cb0d863a4c32a85810a1a01ea003c6b30d5217942ee8305000e25ac19789ae800f1acc18286f70026003400386f50da6366c188891108b6119443287db129a2104431809f03c608a219ec6a909721acc26684d10bc61b3c48788eb26ea1632199d39905a90cc69bd82d486030b5416c8300865f1b1419643018c9a2b14180842d13ae193422884611522116c2328aa5149e0f6caa2934d146a299c35d95132b5a29fcaf088c0860344dc9cc84cf060200147cc430184d2185426683011ee10cb60a2828525964f6c07d80a086374c54546431389a6134412986b510350c2630681f9035e4d5217ac605101a19b4b0242d585b2282c3268a13099a133c17a86a9140a0c2416a866b0cde27fc4d485eb0a7e1b5c4738910861325c43268a1305ea1aa450282d914161334169cd350322096c12c8d4902820b4a17ec14703210be63cc814713050bd63268a130d660c144ee82d91416134c2688d9b10360c4422882f513520c4c22d89f5053227e217ac6c503de4434697842113f10b6617e864d0636284c358830505fa193418d8a1305b2232445f92a685b30c6c4ee864d14260b6417a82f90f9e27e40f68473097a)))) (q (q (ReplayFast.packedGroup 6 0xb546234379a26e037c35984b9005e30941af838f004a048c64f880d2d461e0c3c6948f1262028c1ea8799047d0d8601784830bde44dc06f931506f1034e01785ef0326034c5c386b3094a0c4c1b040d3805e064c0698487005e12241e895ad1182232487688bf14e2197c7d1914f1985122625c835f090f1b1c11a435f89123232069c4830bde12e412a835f094a117435983132b5a331c46088c711921b1c9628155101a12fc8768833117e1e0c7d2881514e21edc3e787990cae197c3b18ceb1002121c28380d32496127c3cb83550e5e01ec30f44878bb207849f2879686bf17bc65486a900820d7cb3f890d123212fc25190ed106e325c7d284cb21b21f3c2328c9f0ffe3162241cb8708ba2eba234d5d9026511762f786a901da1e2c21a942d0d2a164c18d88ee886b0c6c48c43318972095419843ed832a56921b6c0ed0f160db20c9c02f032610d422e83ed032600bc2f7844d08ce44a422244678d66454c36a84a70946243448c8bc317ee43cc8768837004a204caf484cb17fe1f3c0e584511dcd11768a683ec889b35045ad44458d561aa460443ed87da064c0178435981a1036a8b912919e10fb601785ef2252064c017837186e2331c7d38c0886e31aa4a8b83ec832700bc206834f22520dc45d9820519ba0fbc23084cb118e21440c9913701be05940b48123012a320c1e180c7041252cc775419386e200bc102840d22520fbc5d9844303250dc62069129005e17bc1b8913701be4c541bc8b6b175e27545ce43798d660de466c8c4b094611843a3942f022a231c10d88fc86f31aa4a1689ab121a244c48c84a321e6214441b8c3921b605a410c84ca86e312fc2f7834f04aa0dc45d786a92cfe44fc251879902aa4b1421a8b9c86e309541b884430bde064e12a834f097e52543638155258a064c105955707ca020c5a687bf076e0f0435383c3070216cc23e83791bdd0dc625f834f096e54bca4c87930f1e00cc25f834f02aa4b1408f959306e1110e9c79415033510d61e0808306e110be3c9878f00651036017840d085d10b63d0842c881b00bc2f7802f081a2e4c21a8cb5094659fc35490e7198d10d68948cc70082246441b90d9099632f4232841f18c5103621a90e7081a11062518422886b54bc3c191a88863128c189442f9766332c1028cdd0e8e1e84463883321ce0fbc216d4490f6506be23482b107b606bca3944238d660c4a206c40d19b1107e238945a883b01fc460440d8d52252a1f9cb5b2a2e2eba0d7c98f115e55841a881af00150c8625f834f096a0fcc2068321017e0484ac290fa881b06a486f440b89560992203d1432a11101603b820e880345345e143f3896a58d21dcc3a907710fc61f880ed01d62f821f8cca901d230221f7c5ef2a390fb66068a8317d90fa63c5951a87c7116cabf401f978628fc5ff4007800e007a1e7c0070e15005600380148773001c37c43b5800e24721d8c00712090eae003891a8753001c41443a7800e207a1d2c4b500a5059e04b8166873f45bc5ff4399812e17821c8c097269d0e3e891943286ff062430480c286f73e543708f8885531a1415441a5896a06921bcc46508c231b21b8d4e12232082a1b0d14d17250d7e2f7894b19190d6622d9492867b2a0c61840c5a1da543a029c26f21be014c25e80c501aa4b8a14dc10105350cc6185817681f312cc49a80c102ed00be0178aff01f21acc5a4829190320bc207cc02f15fe0a445a480f915de289c25e84bf16762ca4189936d0946258c5998837222a436456d40f9805e2bfc25380f9062743ac9b64291805e2bfc1488313163a439c5a286a90bc6252c07c432b83260caa189c02f15fe56b446090ed1f4603e2148c02f15fe0c4c1488b448657020c1054313862644a458e4313805e2bfc36385c115de12b4ad6967f1182176c876936d102a2ca43cc815524d10a46a16890d21da4db407cd14d165100be35d80f9165200bc9c9896112c622fc41b831321ce2d14a168b4905221322189c0f916524e4c4b1883729a62bba017c0f916522c7401795ac8623094c87990ed084e22d211dc3db08d2544a07cc0f9275a08ec40c8b4884770c4407c86bb1666128c26488c9117e50b45a291291666128c26488c9117e1aec46090ed102643ccaf481cb2866048c40a8799285a2d143e7823b07aa5674195423b963a2ccc25184c9119222fc35d942d168a12e418984a30992230487686bb102a1e6411d832b967600944be8ada86272c3c15096371e5503e6003831116660e4c4cb8aef095603e45a484c91182230c87988532bd250cc9748b450d5a3d9cb39819d0346007a07cc31116662bbc2558393132e1aac26488c1118643cc42995e9286603e4b39431186560c4412a86bb06262c7488c90e716762d14a16890d12324bccb4e431386221aecad688c1118643cc87688f52bd2204c0e587cf09620c4ca978ee70f062cec0128adb036e4ea4a38827086230c44195c8b116910c46577831115de2c7425686ab0d760c545a283132a5e56b493b91ff2312176c2f486570bee06645a08adb082a1b6412683cf0b5d0c56563942c862711b423c8b3b004a2b6a188c0070726265c25384c91182230c87988532bd250cc18880f916924ba45a28f6701e2062c00f40f9800e03e486e4311ace61ab48948b4485e71ab445395eb2ce50a4625188b11665) (q (ReplayFast.packedGroup 6 0x160440095870fc2191c3bf451b8a0619d4289c2dd07722344a97450bab222622282c5011312140433a8605008a5032052c5052b0e47a4052880c8a03138436486030a0114263f687f90ca114163f687f924e1140659f8f6089c309dc1e8442d8fda1fe432743e5960a2c34094c6a909ad011e3f687f7008e0b7409491a087531e84779412d8a0604b41d44389a2f2507c1c443a98a061b0ca8292fb0efd07a60f484e0825301dcb174125825204941d4401b80360acc1f24163850607e40b18581085913f6986880c84831b0c12044fb8d86174c2e892710afe1d543d3420d841a368c6de82231b89127e351849e89f3096444244f7a2964e549ab82ed272e54fa273c94b182113961c68731070d127e435849e89c7452c3fa87e90ea6459432844e18cee517226bc5e3129501462b480510ae11356217952e84ef09dc36184d089a71b14268c66d2b061814a978491085e14246ba44cf8cae004a266c5ef235112763548bfc892319b430284b72b1e2034894930080c70d3c03142d78b02027430d42c78c4610ba13bc05d0cda1b0c16385032c2e09da163c6c300ba12743368605008a124416b958f096e20340de82c6893b19b491387dd04ef10bc13b44918cda1814a0643f38cda12440f783f2892319b4302940d07e712dc1f9448984b256c2134c4b704d1120e7af84f91ec911d6217880c81c312d400580e12c65080e97d865483f7080c0fd800a87cb0f94382925688cf243448c92f311950a66236829888271fb4209444da172296c6f990b4885b07fc0508f9101b9109e060860d0b8a5a2a206c7690eda00ca200c50b0fc219421f9d487101a1e4c3c7817287df0d3c1e183ee87e3182c3e043ef896a551a1dcc5d92d150eae23a83c3056202ac9d243998bca59621c7c4a3148507ce30280052d1507a60f981e881c30404070438587c2525211cc66d0c0a08e2022c66d008907a60f4800a86f319dc00580ad27410dc625a866d21ca003486f435f8f9e203c1dd42a7856252f489042a5854244d2127cd7716990346363900b01a106de3c680a2803f06dc160801e836f00bc00f93b3103222c415481b7054a0d7c5d78ceb054e1a242f684c91896230446386bb21da20cc127881286bf00bc00f93b310320aa415288b1036e179c26483f32a2e230446382a70d1243b44198bc3067b5114127c7cf049d0a9615285e7116206dca8b84c9180a231c04b885102d24d841f8431f85ce44ca152c8b119b23024253819f08c2130c461885326c20fc412f42a38756248a088c8ed01ed015e249961a803f00bc02b801f040a33742518111181a103465680e921c61324a8b868d1182230c6788579062643b44298ccb0d06205412f879903320d5c8a6861b0c3e313c34d86090c0e13c427993bb00660dfc287913b2b96002a0dac8f509460d1cadd960c82234dec00f40e18222002a02bc057003e00bc2f780e106f20e3c3599277278656b422288c1118e23248768833117e3e9453887cf0cae45345e181b5101a122c24795bf1bc60f54885831f100106d6127878310061edc16a8763180a20043b2847b17a5038625b80e1224e06d20dbc4a709462fda0dac5ef088a1accb3f86d5094e128c486891917ee43b441b8fa509961f3c20090f304f24bcc0e5896d17fd03862f7912906e1015e017801f01c206d4151897d0d6a17bc25c8255036e1aa465484a52b5a06e4341880d240a5a1487b88c104d6187c34d812300ae1cbc27a93bb0a8205220dbc6b5097249dcb3f8e770daa128c4868919192e43cc41b81b704f2132caca8421193d0a8e00f897d005e03840da914d184a1174625429b8f120a941b54237895243b49c8874121e61f4c979842703ae0fec15182a5077106d6070801f097206e4a0a8683101a4814303826b0c3e1e4c304811f06fe2a7406185d883271d8c11b4135836e11e4a97838504d5038600f802f032617bc0da80e112fa04d20dac5ef09720d7c252845d0632108c6634193805e17bc00f80d301c2439c09a40e18d52038209acc4b2a9e331a070c6b313561b54251890d123243cc41b84cb08a20cf46868cb525e606dc95283db1979034e9cc81b5053644da046c8610029007e0178193003e2ecc1028cdd195a12a40468dc71819023600f802f03262ecc1028cdd08c2132c46188f5118243b48798cad095202340708c4f226e553c51f95e92722511406f8ccb19d2072c3d587cf130e034a070c3ef0af2176c2f68cef26061b1c198408d805e2ecc1028cdd08c2132c4638851118243b487984a9011a313c89b954f147e57a4a2280df199633a40e587cf27a6034e84c8c82811b081466e84a908c2132c463883310a2230c47588f504e61b1c0468cf1085a08d4665408d81da1e2c07b9455073205940b4951b01c20dac3d987b70e4e023409a879f10961d9a00fc02f0326034c2f7844d06f2120c252838f0d66119c9e195ad088a007c5e188c1119243cc87688bf2bd2511453881cb0f9e197c84c8c0507aa453a243c6ab21c5120e1bc914d071f1294ad688c310a64f1c2118bec86f335045f043618d5659fa069c02f0bde064c0699137005e0d8408193db09720de45b58b872a9e56b45c988c9117e29c440696a323b6195c2d185a5135a077a1bcd13701be12e401783792b5a230446388c921e6214445f839102d229c432b821b21b6) (ReplayFast.packedGroup 6 0x7e602281f886a711942308c6a83ff11842ab41f9807207e413b8bdf0aaa008c0ff914d178107fe35a83592b5a2ff446087e521e6436c0e5835283f300e40fc8023043a4534355827715fa438c61141f98072008c2ae814324ca156425f9569039607e40ff811b17fa0d3c1e2806b076e53a4165912113762fd22aec0390d6615645e0855d004a2ff22aec03900461814336958f0c2e016c2ad8bdf2b5a0ccc460455b89760d3c1e284b729e613e40e44559ac06462210ec4a70d5608748ff455788b6333a2aac4a5094e2f7a2a9c5ef27850fce01f83f28aa30734077800689232bb498e8b3082c712fc0a1956903fe07e4932834f078a01ac0b184b722aa26c2209c4a509462c5201cc023229a00e208dc6c504ae181433686a7281a185ca97872f2b11005eab481f903fe01ac9328257096e52541c3801702c500e608d80390d52104c13b8acb16be179493b44138072046c01185e30d661aa489f86d50f32246441b832d2b5a12445af4239ab5a2d3a06cd40d244d00e635a811b0d5208e413b85e30daa104c13b86c9227e12e489b80390f320364a0e42398bc6046c2a885530472246441b95ad1bf62d3a2a9c551121a43b4a2287cf27221e6487994330246008c1e2916b13be0eec249848b07e2017e1a790ed288a1f3c9c8879921e650cc09195e9039601c44d2927d085e492402f80328aa31ad4a164413923220dcad68acf137e2d3a1d9c4a708cd046e2f1811b04ee1aa401192770d661b5448c883708263664a2f87cf181e43641388c208237178c35486b50daa243487693910f3243cca198123076609dc01186c9023644dc9ed95f12cf603640054447871a180a21fc2db2746111c0e591cd087d036606c95868a9f43b487995e91c76072ca81454d897646e22a5c7cf1b310ece02283b28a9356b460f4051ab06014408f842f05d60eea2a3c4b5069e042c272454584e257d2289d61504d5104e3a38c1e817b11c41e382db017a565a079c0f3000d0ece01183b30a26120c354890f10a6178c2099277176d144e35a942d02371ad4486890f123243cc429883722de436c3a381cb0236151428995ad17b5144e3f28ee708a211b426384a517b10ece1d984838d6650b21d9c919106e0ecc289848321b22ef2289c52d00450ece01186b5076650b210ec4a70a8e144c2638867043a50e21d9c6b5078a0d3c486890f123243cc8768853106e45bc86d827b0e8e072c08d812314fa2fc46f195831c7651141d987cf00e2269493e842f1b15151e86e84a70a26088c26345458e8e150ead68bd88a7f0e3c5de4531894a2eda196c14706590ff645288f514120ff2296c14714f914ae2f1899c8a3732cc98e8bea871b140c038438b96c2197c61643538d86479a15fc06b085e0e341c583531f220afc0194071a1da43cc36193bb2bd251143508070879f0dac1e780f68a2b17a462244fd8bd2300a00dc05b09f9005e00b801a83e719b40f941af896a06ba16ac67f05a9144e35585f68a170954749450988f64522282c277003d07d63ef81f482d701d40b540c7869e031a138c4bb0ffd057e25d815e811b1b0cb2e407d8d722a9a011c08d004601f402286b30bd2330460180a5894e0c4a03ec0450046176c33a812d04e218144c49207281a01f43f284b3014a4faa138c14504e113ee09190fe857317a45d44215a1ba088c8d242038d56129c32440918d86080a046c5e30047008c11c80230d6a085431080e50daa5964486890f1232048c8798853106e09e40e5808d227e3664aa0874702361e643e78be501222f9a072c6ab0d522faa046c6b5172226e45a886a91b321b54b2c890d121e24648798853106e09e486e9673234a062c0348aaf007e03940464023842a008c6178b610d521acc36a8919106e1d1c61495ad183a132c22d84651856107c60842158046252c15c868d042a13ea280d3452a5d13ee35486ab0d1a4ee41898491094a2f7a15cc6a90d561a345e08215a68a2d3208dc4a721ba0854263409185ba4b24ac184b308da0f6c4a995f308223cf4a2180910572200431e811a89c701145ac44e1a952254a268c0f107e7062c003401590b20052196c5f92a09008e01182710d8a0cb435983f309a22fac0a292650d8a0cb45f3942d123220dc86c44d18d661aac36a8483921e214c209d60321b90fce6a08b5080474f4401186c5065a3e9c1f986b312961aa406d8bde87e71b1419684d107e50b2622d91a484e34f44011414f80d64482096c12d0fc2274a02cc6c50612016408280fb027a028414240598d8a0c2402c813d2595016625881c104e1008e13b8023291501563d08b2680a3053c13540478592016402a826a80471404011850b0a02140c33a85050a26140433a850309f6008c28284e104ee484c259804700a2047420984e30ee21594a60963122120f92209c80123b2029403b96312b2e59d41f240a5a2c2458c2094051a26e4e64af891608047140428186750a0a1b0c12b80a5004614242c88493091657cc21340238a0a1404052814b04ae19d427082770c42028402885b5008e120c27187e90aca247c01144838d86200432386a6808f140c33a85150c4211dc3fb953b008e3d9424187171ed5014628186752b061b0c028840d21ae4a1ca9740a584ae140428186750a0a1b0c13b86c90a3643ec249848b014a57cc20880a12982))) (q (ReplayFast.packedGroup 6 0x1e6436b81430bb613f41418189020909c632d86b304e22434487891921da214c41b87471b362fd43e791a5094e3e8c1a989ab0a36352c24841338cb61acc1ba82ff033204cc3558bc103a621cca7f84650f42113c11d80e4826704cc3de827086eb0dd43558bc1136e2fd21bac1332a96527461b43698072008c2228c09043a52746258cd904ae12f418bc4b307b651cc2368307aa5e1df4208837522d10ae6aa5827104da30fa0ead14d197505ee8a68cc682bb4c440ea84ce826f0d540054133aa962f02082c67f281902de18b817b026e02dc183807b091a04140ae813326a509d643b8961102d09c635894f6842b178c45941e1876e020c9699494835f0f14a79416386aa1532085c461022901f61ed84bd04ae52541a884af29de042a01cc6a90046144c0b181590bca010400f807d1b3249dc48989190fb220cc41b945f007206bc10a8c2118a611dc5418c872a5e28940c98155258a1b1caab820b2b4a020c0f095ef067d0856011851302c600e40d784b102b2007c35485e51b321f3c93b807d07b61594236952f2bea151c1388c1c835f056400f865b022a1144a53403982c6010448c883728be243c42995090046056400f86a90bca36643ec87cf24ee01f4289803917b62edc5e383db097a11b413888af25aa236c5eb82cb03ee010448c8837121a227c264848104ea0e6a01cc16302b2010448788532a1224348768023003e1aa42f28d990fb206bc01c8215229a2f9a10ac39306d106be0b181590082243c4299509123220dc011801f0d52179403e851307b6159420f945f176a29945e441638a261aa40b181af0cb6366c95387d9123220dc10a82b9282656b458b42b98d52196c9538919106e56b4354865b254e246441b94d315c5085635481af0cb64a9c48c883702c60854ad686a90cb6366c3ec954b18420ae48a68c86842b06bc354865b254e246441b95ad04290d7e2a3952e842b144c1ed8163035e1aa432d8d9b0f9e552c15c82152c86307215cc6a9075106be0b18023035e0e7c09482b92b5a1acc64f942d121a4534879916f184906be289802306be06ba1cfc8c9117e120a1afd4130a250856138846d2be906be359855f025206bc864821506bd0ae6ad68c8c835f1aa46cd92a70f9e243c42982b904e206bc1afd5ad17c106be8d2944f08ca31620b1c5130d52008c0d7839f0cb6552c6cd92a71de61f6448689190f3243b441b816328be4d242318af90af62c220b1c6a9073e196c6cd87d92a96058c57c85e306bd058e354865b1b361f64953890f123220dc429890d21da3bcc3cc954b09ce517c0b1834f078a136c01c8c15094e51ec132416397ce058c62e44e78d52196c1d44163879211dc0b1439f805e4d24359855f073d0f960c4861a873f1acc35485e3285a44fc4a5890d0f320f9487983c50db6139c1cf8bc289cf08748d2845b18810f9665e82c917d906be28986a90046152432d954b254e246441b855b04aa44642739349035e517c1f244e78d52517c2f1841f09cd156e35485490cb64a9c48c8837121e214c48690ed07b612bca2f8fa3083e11b417f95f303323d9c5e4855b15c1152601786b30abe04a4a2f841f18c60f14a798c628a271aa4011856102b21794020801f00fa366493b89190cb61f3c3ec88370e8e159c2a485691922252ca2f8c8518a2055428945678ac2010448c88370e8e1aa42f2913f0f32008c0ac801f1b321f6403e8567186a252ca2f8caf18ce15ee0aa84bf22bd159e0208919106e1d1c35485e51b321f6489f8799121e214ca84865b00fa15942b3857b2c1e04542328443182515ee35485e5227e1e640208919106e1d1c2b28d990fb2243c42995090ace01f40d28c288acf517c2b145658d522a0a2b1cbf117ca583c5e545618d52008c2b085630cb6366c9538ef30fb224643cc88370aca2cb42b385e31296517c590960f160d159e9538919106e56b458a45658d52196c9538919106e366c3ec954b0aca15242b384a52c8632422b4c567094a129c5ec45678d5213622b2d3490d52196c6cd87d9254e246441b87cf0aca129c5f885e31296517c5f28d4b1795159635986a90cb646022b1c5610d661aa401785e3129650b489f8cb5121a24643cc814721e620dcad68c9714fa0d3c1e28cd109b645bc61c45618d661d1c2afc8c9117e50b22aed643028a4ccc8ed95b28aaf128c15095fd090a0fea2a3d47308da1df48b494bc8a27512411f87990d250fbe1f7803d018d069625e81a4852f11b414b40d1a7b603449cc44e383324a92267c7d911e5118e7d18b2286bf45341af436992962f9a1afc94b16450af633f884c85733234a278bec84db55d44864261878e0b6c1af962c83f312a423182a1130e0da406f84850a25058e15882a704c21052085c46d057a57cc0518133201d01460a195b92a5500e6aa593111779008e01c81f9004609dc56c8b85094a132446088c3119243b442988bf1f4a4f1c3e78b5914e2195c3618605000a192a011c03903f2008c35584e2804707e401c8023028e058c25284a709462e145ac8b9b078a042c2a3938f00a254ba0b1c02303f200e40a386b30aae2e8c1368b6902c62e14ad688c12302133c93b426d83f200e43598467254e1b5432b85db04da0ae22abc02303f200e40a386b32c3229f45b48b852b5a23044599181099f43b42ed84cf0571) (q (ReplayFast.packedGroup 6 0xb861f48127184d02ce03084d101724d2423183c908f614d4059841f054e32fc0abc0df05e502ce0ac825301724d2429a833b079211ec67f815706820b8405941578696037c1a8815689a309cc27391372732445406f824f02de13442a3c6bb0a8e0c4c1f484a31931151e6478cbf2b5a559c4608ccb0a1a01c2268c47b01720ca4170824b249e112a231c53517dd0eae46088c31bc6214c231433b894e4694461918306750a5eb2384a718b6298c264833b1186117c22c88531932328414b8f66818b230433c80c50a9d0e6e35d83ab094e132418988c1118629ec87988532bd209ec1cd84d11ecd0eae35d8bd517de0c4c31b84a308b22fe4a0d8c00829f563c62740298756053c01491e48697129c35689bc86771aec25386ad234a4af4a178869118203c40c590f3000e09ea180ceb9029d017e36184b70676131c46094410c16017a014c029035503ce23791b712e62f8c60083f12b5a1b0c33c88c111865104876831100e223d4475864327220d2c32280f30f320c02237cc272c8e2f1215ac46f13821264a8940b388f60ad425b9597016613d43418337101914d635d87a106264e4c31b8481094e128c4af845117f22284a54936689cf0b6c1a1d1b706261aec61393e717890b6e647964717dd0ad63b782b506850146a958027097e050c0f281eb00a201ac26740c7878a0b6c44e80c708de139a28dcc1b08b2310a289c4591801139e09f81390166002a272d5af0d0611e405d910e829f0f141a7814e89c7214c7b344cf81720f1c0be4491814e4eaa0d5c1ab0376002a13fc5f904fd118e7b3849309c5053e1d5814e888f11bca85435186a24da221fd64719410d362ba879d0f0a0d343bb43f1978a30345f18c0107df56acad6429585260a5445a43e5896615321e7c34711790ef615d800a873f0a6c9c043858f160dd62528898853750a49974275971a1f645c9427189760b6c23880a32c2508f611e845922e908f65b9845f172d08e624783552839073e44182ac8307114c1ec823c82cb44044094133a8de1e8413a407b81da1e2c138889880c308e45d8807b15ba08142f38b9f0946545c2648b5d1182230c463913727b643b447a88eb10a220cc06f816902ca0184091813303060404363914d050a02847828b94830708e456e82051762545c5ae8b9f0946132446188f511d6231c41985e710a244dc06f816902ca0184099812311822db4aa78b95069e566487693910f3243ccaf48375077a111c25d94b2826744dc06f8b9f15ba2ec42f38b890f160a6c4c387b701ee14d4561407b84722ec403d813317124d245ae84a7229a2e5418984c90d6e230c5d988532c063d9a099c78b2b5a591c4608b5d21da44dcb21832f01be546c099407b84722ec403d8b8916da4d245ae84a70d760c4c5ca83c5069e4d245ae84b7028e29f45d382f32ace037c5d9818302fa0e1c272912b0bf2073c3c783bb21e205cc08f849307e101ee11c807b17610d268a08b9e80f712945b695ad2c8e230446188c716ba1aec87990ed11ea23ac4199399226e0c4c40a827b01f61e643cd812306922eb42fc85d30a0e01ea1a4cb9521da1aec3c585df0f6e03cc3b28ba704c22dea11cd361047109c63468932847308e41388b8517220d1c25283130f4256b435d86b711822da45d7889f24aa0074aef8ba284e308e49d994f907a209c4a98423984722e14a7c8ad927662d64074811d103238fa11cc23910324ecc1c242a988a62d5211cd3050552591c11c8b5e85534c149d98b4b04734ecc11c88c121da43cc40c94332722048c3cc86bf055217ec40485d30dc6122c2478671244256fa079d0ed288a4e443a090f32bd250cc03487d303ae0c441498349079e03b4079439b8d5a59ca11cd4d304710e1613895da86eb179c7b0436988e210fa1afc6ad10d10d4e253809a866f51fc2174317869e12ec1c242b98ae61d442b5427184e203b40758b4e84e32b2407a8ace83ab03ac6c4884f1b0104ce0ea931102662e9a0eacbb3260a2e4a099d305171904662f78b38820b17bc5934039820a00e401181190cb604cc0ae8a2917fa4c543598ccf09460c4c0ea417b8d5620920aec65b0d661f640ae868f1b3504ce01c82b90d565a3c0999315186e559c667413394ae26dc61f41198d66339400f8119189604cc9a48ca9094a0c4c0bd41338232312c22d86b3088a30242ca84a710d2195c32f95cd0332051467587990bf20f9208cc6b30049041608284b9026609c408c807d06bd046601c8105026609c425e865b09721accb218119166229c408a85ef12320d4c19b8837196656b41f78c948233196c35987470946118446288c9022a573443288bf00aa1e647ec85db167e04640aa867f07c909c6a09865b007209c418b8c37166248744378a70862f196c4db8461022a2bf2138c03904e230dc0e9921d241253fc87987cf0f42230465995ad28be4d246a58c5684e312e43598039136e1d1c25188c111860c4c40690ed11ea229461787831f4a4d243e78c231a9607e460c413380720414011801f0266590c62541338072008c099941319b104ce25c86b30072008c3a384a31182230c18990f321da23d44528cc704f64d240918ca904c2203463f878303f104161b480390266095c25e8317097a196c359803904e21aac5fa8747094611844648313022a573445f80e515da) (ReplayFast.packedGroup 6 0xd1cad694292bf901662c1805f02fa01645f186ad293a32640d082971942116c164886911820664876958f262232b214bc2570966160c1ed947308da12f418341a182fa160c02f805917c61ab4a4e8c9902b2309c2738343056a0a5c11d8ca080b305f42c1805f0342328422d82b5184e01648a68c8f098a43a416c405988b611fc25194591932016465642d9aa660cbc65642b58d7600920d0c17d0b06017c0d09643184d068635d81a1191e093c64c8461094626dca178cad0537072c0f9424f87b611b411d95f483431aec31b93930f420c4c228895f29fe120445081cb03a60e74a508cac82fb160c02f84a502fa068412796471802116c262962911823034714803117dd093e252964708de28fc60041a182fa1e2c2c1805f0342453489b80df065e12941278cbf1996116cb14424f894a093c44c845b0d6e33a20d0c17d0b06017c25295ad118243cc0d08c4308b658a40228c4e8343550490e804519d105f6b21817d034212cc1ed846d08220a7c3308bc509ce56b425d95e28343160c02f878b094a0564b23846f2b5a283c5fc826711861aec273834308c21f9447a88a5285e352cb2081cd17aa155c4c381a1000d05f605b817c83f3118488e874682fb011425c82550f1612942c1805f2b5a230446190f311ea05f41ed846d2b46104425d829f2bfa0d1c619921d199505f6ad688c3114a23d446090ed21e609743c584a50b06017c0be8c4f187654cc35b81f91866306c0a3826082fb48740f18cdd2866048c0be426797f226dc606424f894a0e7a0f1c09b199505f66068cad0d76204caf493910f161f3c0e5879903f25674641404789724e0c02340a782ae02c4191405f814e018402f8c4d03c64d2460584a72c9a339cb278157028a33c408380b12c5205f422c83c91901078e8a68cab094a33241a387a103c6339c92a889711821314228845308b2336c64095111e0e54f424a968102420a7c9c6936883c744349e786af09f5017e05380610d76078c673956719e2093c65593491816129c1898cc9078a017a127c1e319ce559c67886bb2b5a230487990ed0d8609e49da944483c71aec0f18cab2692302c25383130a5a33220f1c6bb094a56b418988c11186231c66490f321da23d444a8147056a09e4a2293911902072c3e7879912da44cc66d82cb08be0a8418687a90eca261c67680df04fd017e0f1867900bd078e229845919b60c04640405f99ce559c67886bb0626017c664416f878e111a028c3c5069e0142079d64f195902ce0a0800a814f018405980a701e60f148a6816f03c6306c28d845f29e630ea0f1d34903c6129c22883c5069e14b43e683ab0991078e5ea852d0a2505be8a683c5269205bc60d8bc5094e131446088c70a5a051c876883318864c4462781e30a5a310c9888c4f0cf2051c25b88110f9e4dd43d887b30eca176c4e98c4882df0e4c9a48159030e14b460081a9181a0f140a3816f03c71e6402183ba8353536c23f9628808749f42ec86790d86010c1dc416f97aa4e444b18837246503ee2fc85cc81e7029c9a480f308a203ec0d4845f02de146c5108c3a8353114460d816fac9a1f34a6f81579e0e54f424a81e503d60484035936881e74d2407d816f01e6129c26288c121da06a4b2680c72c52055c454889f21da1e849b682cd24aa1abc1d08485024610ac0e58284835322a487684b718661e849b6953310221abc62787cf1fda19e462184c1059a49541a284850856072c200864f0c16135424f40f3978a2fbc3d0964d180206a423f91d501e506a6b1480f282df306c5ea8c65094e131446090ed2a66593c64140fb896e05641cd40c7997e54cc0b740a7818e093c05391b701f6131422881a9229a146a0d4c027184e306c3c586df06ee0a6c61d40fba36e230c8a688f510a6309c60d8bc50f1603d4356898706d6099c61d829f0332078a053d137273244540d482d901be066405387cd01f60b6c0f5952a85b7309c60d889b1875093e063839302b24dec14b8bd512e60ddc127845108be11645fc8c01053712cc1ed854d295e4dcca5c424f82b20e4c14b8bd5236e094c26288c11186231c876889510664e44a2287990f9e093c6009311181a0cb460385df14a1093e47a8be317aa11cc12783450932123c1d183fd20e254345fc424f8976051c1bb83c10596093c1f28bf8849f0a844c3830d01be1d9413f8c06830f094c19d40fb99420a6c6508c7719a61e2c4c340a7a73206a416c80a7226e11ccb1c80fb0fd64eb207dc4730652092a063c0c701f6139c16d91b706261adcb2782e0818f0f3413986bb09ce44dc9cc911503520b6406f80c70a8e128c23983131eb6117c632416fac9e33a20abd64f199503ceb278c0c818f32641c28cb68167018405980f32692055c8a68bc50d5a031c8a68c4326922f140148c3b08a64af406f8147099d055e0639349017211ec0148157028e0d2c06f84ce82af1aec6008bf92ace128c2298c0d2aba50ba079c0f302de453423740f382de09cc1c98147056a133c0798157087d05be89b9399222a093c248816e81670184059847b01720d041e493490172061c6198323aa7a05140f281eb00d605f20c3c3c90f423da40c380df020e03f41a5832317890d0607d84e705b646dc18986b705c207bcaad42e1995a4f9c60640fba26e4e649ed81a901be03ec17081271865))))) (q (q (q (ReplayFast.packedGroup 6 0xb7e5fc84a70986230c4298f670332563cb148cdc822f093c0f184a300be0b7c3a383130f422304461868d0d2e1adc87688a5230652744088c01181630343e987d7069a580c1ec805f08c2128c08b83fb0e4a0ec44a087c28537313416d8bc483c7078c02f824f05be0bd42308bf91876129c9e895070625078e02f81e305f20b7a0f1c05f0d760be465b84a308c226dca17829b03c50be635d86370f420c4c9c9845108c253fc240895f0396074c45084e119b90b7e16f8cc885eb132c46090ed26da54cc34682f52a7230ea17ac4a3293a2f149e8832285bf2fbc65b82db8d5a527202fc00504e2017a164d3cd1d7204f2138c10f0f2a55ea127d349000907fe0588120835b0f840d6935282e719bc199411b85be4692079c5db02fd016605c911080af09c401940318bfe1a04a1e401d8d8a0bd2002c059000a46dc00e8cab17c600c402b8ca101e6095c08d8b89059223048769534823712fc0a193cb2a5632b40f581e50212133ca78962881e7007402b8ca1006201646558005236e309c35d8a3f2ace2e2465682f92b9a114422984591932316ca9786792b061e343c8803302e61dac40040578062016400e8cab033600c402c801d195600145f191b7184e015c1278c9880af015c5c489b705fa32b202bc6bb0992230446190f321da214c0a385f504f2511440a81cb0f9e1e641a5403180b20074655800517c646dc6478057194200c40798307193103ce6478453098e58a446090ed26da1a34079949d1711015e00e8c8f00b232ac0028237006346dc04d8c26803b001402c8057003a00c40ff82db02350cb6353860b023d0b6e1088267897e0bf416d411b842246dc673845b2c5233c408d92c483ff00c400e8057000a46dc02c826703fe0c1ea978297828a1b1c2fa829684cf339c664845b1c5251d20ffd5ad1182230c42981ff04ce0cb406f81450bea0c1a196c25f2d2e067c3468313196d0c1e363957b052f49a421e91fc84cf2fbc7148c0083ff302c12881fe8337050c93286c7258a15e42fa85d503fa07dc8fe81092636572c8ca84eb033508de25e81450d8e0a0c2bc85f50baa07f40fb91fd021210f4abd4031ac86007602b8005236e016400e8267052e56b446090f321da00c4621814708b658a40c88c4e8063084411b8030852f313451f8ce683ff302c66d81ff19ce067c3a383d9052d099e00e8057000a46dc02c8267060e54bc3c68791011f11b4047430787b612ec62695ad0dba2302133c3932c560564ad688c1118643cc87688f50686099c5e28c3b08c2067ca4e8307028e1a34242826101960a8460d426784ce05641c98237243a1aec66e8ac104f60cb413c426784ce08de35d823686872ae46058c4d19b657a4a19832d8aa2424a00ec057000a46dc02c801c852f0c1c461401d868600742bc95ad118243cc19686c309123d7414b434989e616a21a1cc4d01363322196c32d003a48740f1432d989a48746784329a3ee4e142d640cbabfa032c1b342e19e0e05142fa8177891605da063c5790659021e170913280af015c02f80c7229a021a16dc6c705b5021e5b695ad118243b40438c4326220ca2043c5f5010e0ca617e8c4e810f051c35b881504c2204c23987990f9e0624b1c849b183630ec1ae95cb013a021a063c05700be00148db801d06520d0cb2795ad11820d24ad688c121da4c440634349999638a4674432386461adc6064343972a2e9c714961e865346dcb268328803b30cc2bc83132b5a1abc35b88c1189e227c244801d02460a5a194c32916da1adca9b42db84ae15e40a282830bea1a9c1f692fa846f0be440a408f87b6028c2a240578d76015c02f95ad118243cc876827b102a048c5364057811e017c35d8237096656b446090f321da09ec13c8123102a204c3cc87cf06ae0b6ca9784790f22015c2fa81890ba652c43af803280af43b48798e3b078e015ca8642db84e6093ca594237846e0b66754827a846f048c1a4808f0726094c02f8005236e05642fa82d9068656b446088c321e643b442988a5230609e416d8815102601a43cc879b03121a0c30d819904be038c0778237000e0764674434388e612ecad688c121e609e40e58b7906850d76150845f2c450d0e87684bb0bea2054a7d806f0f320f8417382e906ae0d0a1a5d2690ba644cca92868116e10b6616c95ad1182230c87990ed10a609e440a881303961e643e792690ba644cca92867f16e10d26047827300be00145ae86bb07e256b425d88c10bea43cc8768279102a204c0e587990f9e11cc1ab9133089258e45bc82e907c20d0e084929f00650d062bc86c3065b122414b408f865a017c2bc86c309120a5c091808e852f1b0c2fa898323fa10f42868296865b00148db81e30d720fbc197832d1d5251e2197c313197d0cb60918005236e078c35c83290646017c23986832b5a230446190ed10a617d403788150f3249a42e98b71244106d642981b504bd06de968929f036d0ca61898b9486470c4c5f74307914a214c12f83fb07fe0d941ae8a0885c30b2c18642db99a651bc66e42d997660d245d3429782124b42002c05909720014b2d8caa800b12e4b2d8004806352ccaf44005894a0a5c02c8005189a590c673845b2c524cbc67888c1006238a4664400580b20a5cad688c121e64874678800500e10a5e25c965b00bd06863c8952e82fb) (q (ReplayFast.packedGroup 6 0x746ad68bd6818f56b45be407d8026007a00ec07d018e00740e881e3003a0744063807d0d56593cb2681c5196a32bc0bf8cb283a3031c03e801d171600e40e8939b17c9074600e84a7025e1e640e841e3864e2f920d9cbf70cb22fca063c01d018e01f40d980f903c61acc2f18f072656122c9ba41e3864e2fd20e3cf07092a54f48cc936903fd06ce00e81c5018f01f400e80f9018e00e45a98b9b26922dfc0a2c6b30a55031e07c807d003a4e6c5a980c717ee057411b8bf0818f00743628145018d01f60f1801d0366139403e8039262a2d4203ec1c700722e445c986b10d56178c18a8d9916fa01f413a41c7838e008a0d9c3070039065674381b3032a186a0f1c01d03c6081c9a480f90d6644a401c8b590bc614020f1c1e301f21acc2598217007208845a691370f06037c1ba86b3170a088e2f1932a84431acc5ac852b169d085e14b880c84172ffc22c8bd2840f12bc7838157092606ec15d8479081d0716b2781450d8e54f40f281eb0389078e23c8a932a461a0c88780b91cd5071e33c82c903760b240f780b1048907162fa91fd021249a413f931a825f1aac3598ef32b9a38bc111886c822f34d400f406b8b8205ec8c084a515c5007600e806b0a0a045c0978b21026a44a403e85c1164e2c8c0bfc5e3029d04be08b806b003a04bc0bf80d315cd05fe03585050d620292097c1352252170409784a709ae2bb2097c5050d620c4a08bc06b0a0a007408b812f2506034c5f2412f8d6204d4894807d0bde039409f814f17cd01ae00e806b025e2c4c59084a5222a17045729647164e59fc2f4969b164904be09780a9162904be88a80f901522b8a07cc4a7084501ae00e85ef00d603e4642845d1966433400f86b1278604ba07cc5ef096644546a08bd708ba2fac07c880c829f1f646cc40f99526548ca73969b0d0610ec07c413f8d56129c4d5412f86322f92066c7df0c45007612b801d019a2e2c0978505225201f43588b91171a09b4a16412f95a217bc5be845d17221acc9e195ad16a223042bc90ed1d26504c13a8fa4819b0074066812f225204a456c412f819a045e25b93750999033600e806b159e02a635980da811307148f2401d84ae00e4044801d164212cc8948b132b5a232445f85791d260b5400f8b250bd23f6200ec0890072007489484130845007601c9129003a007c32d86b10f4205741898ef3094a1704a098b16811300e4894806b0bde00e40448c85219a007c21a8fd8811317bc00e801f0d62196c7ec8919106e02240bd95ad097a03445eb401d807212cc12b801c811356b486c8c8680d717bc359932b06261e0c250880c80cb19bc808405fa4020ca2027c1e7280d005e3418473049100167068e0b0a4a380a001c085040d00060028271000a12dc00b804f04ae00041a783c509b6050c25f9499076e1d6426a4001802e4fac02f82110152001400b804f00fa53f49a484d300d6000400180890ff2186c30480cd049e045c176948d01063b440328ea70436369a08bc2111d8640cc10b82211e2a555c6eb40cd97aa078c6414089842253f41f392a501120f5c12794591905000e6008ce9094e1adc197400180d6001400b804f09a654bc134805f042202a403e94fd269209cc1f3835b02b206640d981c7022e04fc09e824f01121fe43fb87ed1cbe03347ea8e99207240ec37787b9127a25644228001000604ba044d075205e1bbc8a582ef272e1d4c176948d010624f4835873720ee41bc6ef8f1b234618c429484fe80d7001400b804f09a654bc03e805f042212dc1be806b082e105424987f90c365a1434d89f680d7001425b805f0422005c027807d2a5e0df403584d3015253f49a481990366045c09f813d029e1fe43fb8089019b452c176948d0106033497f85f92875033630b869b05090226002804f269202a400b807d00be0844a7e84d30332045c09f952f029e100c3f691cf085e095c1b98409036612dc1be806b0702033430980891a5a54f2044c7ed0fee013c09e8005002e01f412b805f04220224140820b010a1a9c0bf85b30ec10226027813d000a02241a8800a819b1fe40d9813d0c2e1a6c0668d2d050902262878088849f0b34a688ccb03c7129cb14414faa5e0df41c083e7096e0d6c20883d707be10bc0f1814f22964e5c3a9948d100219fc30a89d928b233ba0f1c2cd28b2332a0a7d0471ca60abc7eb413f98020d7c673411797aa0d7c640406b838e563c20b8415156a124c3fc92a10b21013e08b804f002e017c1088005027e01aca7e413f809e045c127962b027e0e4c02f81590d760094600833b19cd01ae1a784b7056211dc8f2968109f201aa08bc0a900be084402794fd049e045c09fcbc5189a310c35684a710d258a40cc814e822f0844a7e82b50c6e32fa054c017000a11dc9a683dd00d754bc1e482a7269a01ac1ef80a9085e0b949b3404f802e00140d78005002e107c25b83db08da104402f824f009e119460d8bd506a63192027cf5b096e566a00bc11700be093c02781e308b6005c16f8cda802f017c1278005022e013c1e2834f042204fc12b8143097e018c1db8017065654aa09fc4a303c628fc14d404f800a0f141a784b714fa12ec0a18139027e350c18b918d00d6002c15f8387009e0ba415989570e9a59d48788c1a83c7334c60082db19cd045e0f1811719b6017c669845b049e) (ReplayFast.packedGroup 6 0x32ea02cc683004e0c9c05c8bda804f009c02c40b98d060c9c8a6805917ce05145fe40b1838a091405c80f30d660a5c229838f0162232445f823681e70c9cb278be081730714122829705721aac12886b308a602c40c192bd284e10d406f8cc70daa050c05c80f28573091414b8453229a0ae420e932e85730c9cb278bec848b4c444b18837071e0a5a02cc47300b1077e3418031817600c427485ff05721e440ef41bb895206ea101c3470946114c99788c311ea547c5a64197a6222fc202cc4bd00b102c635993cb092607bc9e686ab10d2080c0cc8657032e02c4122413da62243a41c740b1816204f20ddc4532c5101660f6805904961d7405883e1064902d60dd80b50499098e2bc80c304c50a5e8a6801c84c71b0c19683be841f142458c40ab87ce083c00e80ab0049083e012914d015729ac51081bf08f21a0c4b787e70c12443c12380ab041d090e12682430cae59b212dc4a523fd08dea168ca883d7591c57e41e588f212cc09082fe83a31aac4df81d105260c42071c9bf0d561ad4ad691891182230c879885321b609ecb4b8069031603bc07181a70262211442a41758d6608da0b1d5e9000e50ca09bc11515d104ce0ee942e82430f6c9b981ab01ff096c0b140b9aa5607ac0f286ff0d3a009c0a184bf016202e40908175026d009601283e7014a023c1e294f3004a0f9c052808f078a0d3c212823b02664c5413182970562559c07f429784c60b345b4817f16c9098e01186b3052e2ebc5d28b5b076650b2047c02507ce0294047911902be1a8c0fa84d4811f08ec0478133004a141498a817d0d620b3413186d505622434879946f01fd098e565813f169508ee01c808fa252009202ecb6b0cb22d9a012c3e7014a04cc012805d011e1acc01c82630475023e5a68255096612ec1ed846d0822492c398808e84c700e401182b1285a243448c90ed106e56b41318b86856300e401182b1050108ee5b48b5f0d5204e62f1927680bb04cc1f380a5004a00e402e82bd09660e4c09c83db08da0afc11d94ae857f0f9c05283930266009415e803900ba04e41ed84b308da1044398952e827300e401182b1027203fe79b8b5480bb2da45a5964716bd009698a802503420f9c05284b3101a1e340478133072603fc02e813916aa37ec2f481ff85aa2e8209cd567003e2e1c4e78b5b02b256b435581fe81ff2d2c5b28b5f0d56129c24395ad0d66454c56588c10bd243b40a38b672622344c5b54025a62a06841f380a5096620343c6808f01fe1ad402e821d004a2ffc5ed8ea9243903fe0d083e7014a12cc406878d011e04cc02e80ff027252ec15f413997861aac953865f05aa311a07fc90d123243b441b95ad184a4c4461040dd86aa04e42be80ff01b90a1e2bc828685a7353c69a41859a260ebc0c242cd8d561aa45ac42c99d0a243a15ec03900460a7e1408b5b2c8e2e1a133c5232185098e9888b80826f04dca744217895a1aac131417d8bc617bc56c41418336099a09dc355266d04ce1f3914d014904262bc8141027604241a4800a814b031c11180a502664c543589129062604a42538b58826702948948038814b088c063801d09664c5410b82af014a0f6c23682ff0822066414f952f23121e0c0be8b4e814b1ac4052813316a9085e31084b30d620b3401c865b059220341ed846d05fe1e0c3c687912a1a028c8e782bd00661dac171844b23d602143b08799042d0b360528b4a85931ac432d817b057f05745de42bb90ee2584a9942b1aace2e8a157d21d10ee25847d1429b828a2eda140c039175d09fe06f828a846f46040bd8530844708dc063801d05020a6c35a801f04461114157847904fe135c604427f8d6a129c6fd918902f613242f185e90332195c460827f19d50abe01c8b5b1e6e2eba111d115169a00e43c18223175d0a6e62582970bc61aa488a89cb17850a5e01c8b6a850308dc00f80c7003a0a0435a912914d20294142c0db17c10a0689480a9184909fe05d90f31f720922136c6b504d909d62aa831284db0c4c4a585e30aa90176259880d0f22560c3c6805d006508de11b8a6b004508de11b824f8c0a19b430b84dd05a508de13b822187a2350c69a41e98c0a1b0c28185f9017615ac27781e90b0204ec2e842178d2617a45148bbe818f0654063822117ca007461482171e6e09c465940c7842e065400e8c29164226fc5f280c70bde09a4341897d282a06e4659920504d6187cb4286a9008244fc34d84f5121a1e649dd85411af908869a48217832a321410b8be50442065400e8c291bf646242f4819928fa32c2110d6471965085e9bd80c6820b178c08241ff83a223020ebc199231106560638479003a06542578277037e1a0c43f959507ba091c202910e832b031c23c801d037e548c3418a931cd6443c12380ab14d60654510820e83a31ad487992f321b609ec95e886903ae07fa063c0c7171600e400e8c2903a232d490e90f3118256b48948c8483a3031c5c5801d185208745f282551a6a00e2063c1d1003a2d8498a8b510d561ad406391291722081e2f19686818f1aac25389bf1372031c46088c3231243cc42990db28660fcc13241ff807e001a0e8c01d262a00e489481ff043a1ad40e8802511822f9c87983db08da53ec2bc921d092e3a4c5f641ff80722ee48c486ab094e1acc0cc918128fa0e2a0f1c5e91859))) (q (ReplayFast.packedGroup 6 0x1f403580e701ba02ac5ec89d517bd0376ad688c1119243cc87688bf21b63e94538862d0cae0372073cbc108ba2eda03ec07d00d6001c05580ef17b2128c26488c1119243cc87688bf21b63e940738a7081df01ac03e95ad118243cc86d88c9117e43b47d28a71000e039e3168241003d0376199801e80fb009c3598bb7000e56b446090ed102a1e647d287cf01562eec06d8bb90482007c09e8bbd0976005411f83d527a901ae013800715be1ad457185c12b5a2304035927721e643b432b85db0bd2436c7d28aeb0c5a01f2067c6ab24ed02f635a86ab0da60ea405e40cb831210f497d40bd921a43ccaf4890f10a61aac25682172d2e03bc0c580a9a1e6094c034c29502c500fe23981f1049100c613f9696802b01640274007800e01a401f8015015200c425386b51e6e0c4c6454031894e1ad432b8031017a17fc0968313191902f625386b5017a17a46fd4031894e1ad432b8659006202f61898c88815300fc0348007002a129c35586572c8e56b46fd88c10bb617a487990ed017a02a435a80cb025a0c4c66340cb84da3302054c0a921b502f625386b504220c4c06540158d6a02ac00a8bd908622f5a00ac6b5094a56b446488bf285a0054058c31317d50056ad688c10d6a195c00a80b106820a12058c33317d90056ad688c121e6436c87680a8800f01a401f82110162033c3558007002a02f4003865701ba07a479b8ca881bb37ec2f485e3194502f60038659094e1ad406e8f372ace327405e8c5708be50bc316811a81bb3cdc65140158d6a02ac64a85e3285a5964486890f123243cc4298837002a436a003c4a70d560e4c35a825302b2084407195ad2312230446181a3033a43cc42990db04f659cc8c18006819f1ad405580cf17be2f64132942c819f1ad432b95ad1182232487990ed117e436ca1680a906663022058c069007e02c41088393019602ac17e80cf192e060c64f86ab01ba039c02c85e90a96013a067c39301561964067818301cf17d435580dd03be326c02c804f0f9e06dc7d280df2d2a256a067c1df1925032e25386ab0d6a056407195ad2312230446181a3033a43cc42988f521b609ecb39800705260a3c06540b1807e02c417e8be10cb20ae2058c0dd00d200fc32b80ab094a56b446088c721e643b444a90db0396039c2fa82fd015202c49c88fa511661e643e792690312174c34f80cf0b3a301471d9133078e2ffc227820b08520a843b2830c81cf0bf45fb80a98c5a3e92034c03f00d202a407380ab004e03cc25181a7028a052661185e322a6462435881992b1e30920a2c0a901ce009c03fd5ad2c8e230403f8c2e81cf009c5e0829b177102a607380270682049c61280a91861049e25380270d6219640ef83131859039e0138bb701522ee2034c03f004e02ac03480f3034e128c0738127004e308c2518149184a563c0a2819909c6243a0a4c5e30d62454a093d647004e46240cc81272b1e312a093c6570d6219648a98c450bb6186cb4290850d361a8c276814881cf009c0d3812680d300fc03484a70d5646240cc86570c365a1484286b30d361a8c27891530bb60522034c02701562eec25184c9118243b406e86570d6620543cc85f505fa06242e98bc3019e19645df403f80d205bc07386b5007e1aa413a80e482df01a405580e704521aac3548bf517be0994ad686d71182231c27e90f321da225434090db03d2072c60481dd17fa05bc227808788be0a849c88fa50f321eb43e78086845300fc073c02701ce069e35586a9178101a60348229007e1aac0d384a304ca132436b88c10bd243b49c981df17d1069e01f86ab0d6a02ac5ec80db018d01a6114803f0d5601a40d382650dae17a415cc1df17b909962518690834f00fc3558069086a1b5c058d5ad118243cc86d81cb0bd2176c87680dd1f4a4e443e7879924d2260c0c485d301621a0406740b1980a450405840cfab9e141c04e40b1aa4a44cc5fd40698156150c46488bf0dae17a40ef8bf2807f1ad43698919106e243c429836f1e3a0844ad680b1002b01a4055854314aa4374b39803f0316069c06780148453009c11480e70d56077c5df42458312185a11bc27f2ce508a62f480270dae246441b80e70d5656b45db41d1a1e643b40dec2c52bd1060e253838f03a223020bbc45f142904ce229813282eb56b446088c3231243cc42981a3033a436c13d826523060c4c00341458906308a093cbb702722f02079cc1f186e591c5dd40e7804e05d2058c4a323fd015606f840a809f11ccb1c84bb009e002a013c25700aa009c00f866f0c0a07bc11486050cde0b5c749407b87b2114c8eb4055a6f6015405886b1229a007403d821f0d56154c5418c8a80f702c402a914d003a1b1c88680e700f604f45ed407b895201ec0dd8be681cf007409e8bfc8173178c01a40558d8e02c43588027229a443400e80b904a212ac02a914d003a1b1c886802701ce04f458b40e78d620c5202acb1b00aa2c9c1e78b3881732b8c576852b15c902c62bc86c704ae1a9c02c86090616039c093817721f6122c24a880d0b464cda02cc1bd09e64212013c0b100b2009c35981c5017203ca013c683004e593c64f40f380b202c43418027064e593c5ff40598d06009c05881c501561ac402c80f3192212ac8a68313190d03ce0e280b100b21ac405cc683004e453425683132c8e) (q (ReplayFast.packedGroup 6 0x2be0eb947c814f0b840144087a73600a203dc02b005300a403d801b004a1ad40118039014e2e6c5d782b1094614b45c284c91182231c46490f321da074444a88bf028e436c13086d70396021c5bb40a7805201ec00d80250d6a008c01c86a9014e2e74ab3942d172e243429681d104b62dfa053c029094602ba03dc0290036009435a803900f62e442188b9a80f704a435480290d6a031c25180b080a3009403f8b7e8053006c011803900a200a45b48b6b0d6250b49a4843516bd00a68a6801b007200a403d805180a2006c012803916c6128c0118b6b0d622da40c180b080a3006c0c180250072029c0288b531736178cb238b7f141a1e6489f40518036008c01c8051053e006c02880b30d62128c0a18183004a132401a817b1182176c32b92c521da38bc3cc8189281902ce0c1803916b204e45a74051878a12fc0a182570036008c02892c4814f00e400d80a7005102c62f19152814f006c053802300722e4c094818a814f006c0c186b1094600e400d80350bc60c4c5c8409f827a2d5203dc01b269202dc0118039226e037c03d8b93170e080c5d2407b8972006c9a480b7004600e4358880d0f06434c8f9953d0aba072c2ed807b265606ec5c6407b970e01ec5c04051869e29f40f04029814a00745b1401b800e02c40288043000e0f140a380fd00521aac00d80bb0bf2060405380df2ce6219c87990ed21b6072c04f809d0a0e570c2e9401b800e0f1400d40b180a2001c05885db096e00a425386b50d0620348c484c90332230430d90f31e1a032a058cdfb0051029e01484a70d6a1aac2289657275e4af2028c0a70052001c1e280b12312066413880f90bb602cc34584b7101a187c30d84ef0c12014406540f99a8200a2058c029000e044405885db09560d82053c007014e010c053814701f6001c053801b828e03f4341834f096e03e44068389013a006c19b850f0f4a1762062d42d186d029e0038271014d02ce2f18514814f00a42538007014e53242fc80bb0d061aacb3990dd01be06640c090850c3613bc3048050814f001c0538029094e1aac06286b3020e1b5418980b2820f001c2538251121a243c48c8853106e4374263819907d603e41a288b481f312dc1c49084818b03e406340b38bc630ba058c157020e071a00dc61b0036185a028c0fd016500a600393490052014406284a3000e043c35486b504e202c2087c007078a0d3c21286a90d6a128c2968bfd02660e3c22280e382e62302062c0070d6a128c0628271042a02c2062c00709460f141a784250a5a085435a84a317fa04cc1c784671812230436a838d09f9014607186a90052014408d8bc1018a0392071c0290946038c2f1967e81c700a4028800704e22f045f580c5824e3e8a028c00700a20d3c1e2842517821acca1689190a5a038a021c10f0bea0652014c043018a00a409480c68053010c35a80c5285a243435485e32cb2048c01490f3000e29f45f8946f02e62fda014c6a90bc61ad4a16890d000e59640918a7d069e0f1487690f308f200a489f8e771bc638ec3cc87cf092649f495280fd0bb206aca9794b105d610ba062c00704e22fd4062814d2ace28845fe40c5800e0f140d78bfd2ace30241808bd1018a48ca021c00702222eec0218149000e09c40948bc08087001c1a783c5084a06bc5e081a7177a178c6cc913f0fb21e640a38bc3077600a40214195878a4892090c46b024105060e28140825b1b1c096417d82fa01820c5c0230501060e01c82cc82eb096418b406384ae018a0b7c0c7196d058e108823a814b0f9c052414d87ce088a0a4c3e7032903f607e83508073084401c414584ae109a096d46b0661049e2518963106e290cb218bfc823709c4003411180a20072018c8530061042657a8553177103ce35a82c90da503be2f18111285903761ea83ba800f4dec003407f894a56b403f91fe815f1aa410a407f83a2230203ec8c121e6232445f90ed037a29c2032c77108f602ba00ac5f50211001e077801500fa1ad4003812304f643cc46091a508a221c442990dd033224344df807f01562c541c7845f162e2c0c03280dd041d03be03e86b5000e048c16c407d804e01fc00a8007024602ac03e80ef1846307c57980eb1b02179487040ef802a01fc03e8027090e07aa03ec07f00fa0054013928315e503764f5801e80fb01fc00a86ab004e438c03e407f802a001c091807f0d6a581c13d407f81ba005425386ab004e05240138007002a03740a3807e81cf079c0d640dd802a129c0038027028e03742118c1c81bb051c35580272b5a230446490ed117e090435986d3024e3e8c6184015800e048c013801501ba039c35a827b21e62304ad68ae317be1aa41cc40e781ce2b7a071c8370a7d005600381230156005435a827b21e623040714015804e03745db84a501562eec00386b3062656b45dc88c1029a0904876801f1f4a04f43e780151779037606e86b5000e048c13d90f3118202ac071d60b0a8503763598027000e2edc06d81471771033e4ad8871121e06f4369406b80be5892003c06b2506033c03580070156037458a80a98d6a129c18986ab231213240d1819d1182230c054969481bb084406e86b5094e1aac128817481bb1ad4253831301c5033e0358027000e2bcc0f5802715e601f635580cf2b5a17a44618afb10a608da035c007004e) (ReplayFast.packedGroup 6 0x40c17d81fb0a22194201ec03d017e037204ec0870c42232445f86d70972009c01a82d500b900d601b8159021e007c013802502fa00d404e86a9173604f45d1409d8d6600946cc87d922062e5a01ac027006e05640be810f003e12e43598025002a029404e8047024e128c01a84c90d52230446388c921da20cc45f8193102629c4ab887cf0cae2ea4962884d100207f421c83d516ee55dc6e8409d813a0296013803702b205f4087801f0d66009400a80a5024e128c01a84c90d52021c5b440a5a7b644dc25d84b9069e05d440695990f061f1c6c6403d88e200f423493a2813b110c00a407fa29a0052013c03700fe046c013809d002a001c19085ef014a1aa488a8c36814b00540038321003a36643ec81351869027600e86b1002a001c190813d004e454461f407f823600dc013801d2ace01fc354800702b2046404384c9026a128c6674087918223240e8965280ff007435885ef1cee1b543e7890d03a20454228801d0d621b5448988330d06064c4004027802a001c134802680f708cc8e74037810e00da032c0290036195c32c81d1051a587c5c1403f89462dfa01bc037008a00ba01bc03f0d66005401b8acf00ca2b2cad688c90d8e22fc11a942d15b1019601f808f027a2b5401b8acf0972128c3598015226e037c40687832b5a230446181d1063a23d48c08471130e113a01bc03f011e44a456c817d006d00fe00a8007007e0c8400e8269026a2bdcab38027165900fe1f38015000e12d400e8269225204f40dc94bf0d0650544069085020248143c78d7707024c3430486070066103405680e100ca0bac01f91a11611014605c8b38804f4e3c1a784b504aa12ec0ba918d292a038408f82e702a608ca00ec0070036141200ac07b004e00e40288015003a095c69a809d0cb6042c03f409d819e2fb203fc01d152e029c572407b804e005403d803904ae03bc00f865b003a04b42ed8142804f01fc0288015013a0294894802716fa121c5a840a580a2039405240c78d66440a052c6b3002a440c00e409d80fe014400a801d014e2b442e080072252041401a407f80a20054069807b15a217bc00e84a3006a132435488c9172204b445f8579027217c4ab88b8e80a30054220801c802f4f3c0f680e702a2052c04e80ad002d005603f801b002a01440638b61014a2ee4067d3dd10a6230c3a340a5802a014403f801b16c2031c014810d0e8e232445f801b16c200a4127828b1862078c7ec405180fe006c052801508821acc0148313094a44a460f401580a2087403f801500a2031c014824f019e26dc5f640cf80fe00a41278051002a031c086828b019e330c7728746819f26dc0634051802a01fc00d805116a21aac063802902b217d4138824f16fa2e4c0678853017a5a8420586570cb2066406f9035171d01460148255021a00a400d857904e23a4c1458b7d17262e3cad686591da900c61278b5a802b01fc06d821d00a21aac014801b002a09c45c38fa3129617a44ad803117550146355954b003600a413880510d6a12ac18940db81b601fc08b86b500fe00a4127802904e20a1208bc117003600a47d1827112c60c6c5a740159a6a0d0412c801481b701fc00d80a501b60abc014810d04aa1ad4abd8d3505161e0c0908cd50bd24caa06dc02900361ad4873843101b62dfa090c6b50861045e15d921c82132f045de85e5029d033e35a80ce81df34d4087407f8d6604a428280ef00fe045c0908109183904863598a830d56036c5db41178252045c0904129824203bc03f812902622d8406385ef0cb6050e36b8919106e1d1a098c6210bde3e8c26689610f0622fc36b865b050e0172094c13102431acc077807f0242031c8a88c2e82432a0c2669449034d03be03f86b315ea04a49b68afd12c222fc0778af7015600940a6946915be27ac54984e915f503be03f86b315ea4db44b1883702522bf40988747159501fe03f81492a9e05240a680ab004a559c0948a2122522ce203fc1570a0a050c077807f0d5605cc1108bec80ff01fc0a1812082e7055c08b80ee82af01fc2f790cf028603bc09881210d5644a45a88b4d07a212e4a474143aa9e01fa09cc50b003d045e12a811680ff03bc03f81390a0a001c568802f018e34d49dc8255164a2b942f486d08273031c09c85c1023626dc5684139aa962b44098d129000d01fe077807f005e04c44c885c082631e84a7f81cb0a0a00bc4a583a90bb6195c098869f0d4a4d2c21e8d56826334d4017407f81de1ad49b687a112c653fc41b81d300fe170408d90e701e356b4567407f8f4253fc0e99129000e01fc56740ef81de553c07880391722001c4df915d17d5048606386b5220503c64ea80c681df043c01780390d6a094c0908ad113022c9c0828007096e50b435496591b3244fc48687d10faa1e6c87981d12bd2076c0ec862f103615dc0988847074e0ed43c384df01de037c07894bf15c9048635a812908622cc207fc4af08d603fc09083db0eb64dcc1de413396fe08745ec40c5977630dc20380c4824f00e40038b7f15a611745cd411388c226dc32d812680e7044c03940d381a6001a093c11515bd046e87380068223001c5af410f804609dc003408f811e2b4a083c853081503f690092f904d503ee1e3836881f31234b4940bb976e0a845da40b7a0fe488481940b3a73600e2058c1410051)))) (q (q (ReplayFast.packedGroup 6 0x2489481a70211003e00380ab2252009c0038025003a559c00d801317fa2ba435480410bc62434043913f2cb2132c879879902461144af481cb037e001c055802529be006c00a92a523ca090c123823300f2003a009c007004a02ac00a800982ea03fa003c007002a02c40048007002e1acc01480150026008c253812f0f32051c4c1817b0cb630e2011c21d002d004e00480070036005c35986ab00520564013801516c6010c09995ad017a17d4b4388c10cae07442f490ed173a004c5cc40178012009c00a80070052010c5ec801b16a656b44608147028243cc8768bbb1c5e48743cc898317ed001e00b8007250600c2003c017000e007435886ab001217bc36a890d21da00b49888022800f00743588007002e1aac0049129040e2cc2018c009011e087414b8af6805b00743588007002a44a401694c70012009c062402d896e005425d90ed069e511403f95be802f0024013802d002e2d4c01c865f0cb62fccae38bf6802f00b4013800915ce17bc003801d04ee44a40d98bf50d5201046cc890d0fb207445f88017177500b6013800915ce17bc00a83930dae045401b890d1226114425084a521da20cc5ec8fa51c5e141489487d90f32065c01c856316a61a0c406803d0f062942011d2831659002601a8009004600a4019803f006a002401180330052006c0138031049e009c01680a48067005401480430036009c32d813d00662d52011c009006a014400f8559001200d401184a300f623048768fa50f9e009c028801f0cae1814a068e9080a3008c013865b027a2d549418ad48047001c00e80230d5644a4941813d00a1008e09e86b3004e2ba4894849d2205002601a8015004600240148043007e00ce355949d0052006c31080a7006602bc02e40338d5652740e8803300c900fe12786ab293a00a400d8159002a02a40a08b6a8067219c02a4009804612ac35580350012527401991892c06007a019c6210d561acc00a918909925a1c0cc88c102fa0744a3e914d00b9002601a800708e6007432c84b70cae0022011c035004e0054011801b005200fc25180310cbe1d1c23088c10066017c44695c7177d017e0138029002a066c5e1403f806a196c04e4023802a12ec01a8657004e00fc00e801f00461f94302958f2b8e185ca06805b244e49e40e4869f0b3a063a01fc035004e005432d803f1592031c0c1912900f900fe01a86590cae001c239803d896e0026b04880d04d21e3c0518623100200242174035807e1aac35986d3121e214c9ee8919106e00d401e838f002a00a402186b30d561b4c48c8837003656b45c0403f807e00d401e805f00d2057404f80a5805200540138141178501a60148027002a05045de403f807a056401f86b504a600541c986ab095603cc36981a3033a24344878069020d00fe01e8035014a00a435a801b004e00b4251803f2cae048c0c8402d936e00b45ff40a58036009c5aa801b004e559c04f8b5a806b00541c9803d02b21acc01a82510d5612ac369890d121e214c20596a10346067403493dd123220dc0148043014e56b40884069a1e601a202fc01b004e029c5a54035807a00a400a819b007a00a402f80a5004e128c3a38461118202b4019d0ed1f4a1f3c311801500521accae6879906ae43cc02184bb2cae50bc01a81230396579489982e900665364b5187910e6a12343fb94fa815b093c5e1405f807a00a400a819b007a00a405280ad002a010c3598027176e1d1c21a88c10dae43b42f481470af22efc130805f0cfe02ec79a40ad936e029601e80290036009c04e8030813f093c014409d8036009c0538b4b002a00a40218b4f2b5a230404390ed0bb617a40a3939116ae1e64274867f048901ee013803f098d00f601e86b300f6027435586d3121a243c48c90ed10a620dc9ee809f278a087c052838f17010296282931122522e8a04fc38f15a9027601e807b013e027400f80230cda0b4a04eca570139027e013803f026d0276013809e80f701ec2f782650dad01ee00e86b3004e1704369890d123243b441b931115d212ac264403d813a00f403d92830d561acc369890f10a64f7448c883701e101ee04e807b007a042c0138995169d01f68a6802702262d3c5a5807d2b5900f604e9129004e060c01e409d80f6001c25b880d08e61a0c13485ef0f061e3c36b80a31226200441995b480ff1f3c17482c7101901ee35980270b82128c8c0403f88c20aa201ec4a309b100de3488a70804f009c059807f004e00e489b81030972476cb51946b007a00dc0b180150af208d409c869b02ba20343c685a3135a00cc0fa8c350bde433a01ec0270072439c01b816304aa005457b8b15097251acb5191372b5a476c17d88c104c643cc90e801e806f009c01c939b004e00e412a8d35002a007c358802708c2128cae6879900720d5c25c96a328d61d1c46488bf1fb2176c46090ed10261f3c13791db0206030c4d682d50ba600cc910807a806b12ec07d4027806e17bc0138025006e056401a9129007e232445f803d09721b5c32b880d013a007c30289a0813b009401f88c9117e23048769571262207fa01ec037006a44a40138025007e17bc01e403fab5a00fc264403d802a00d425c880d0f1a5a8c051862300660ba4a35803702b244a435988c1119243b445f88150dae1e6432b8231036200f404e9137003e) (q (ReplayFast.packedGroup 6 0xb606a802d00bb22c4666402d987a2e8406a84a3217a1b9467040238046017425380cb06260242011c0b30d76008c07780f500ba129c09383132c8e114407f809f01d6079408082f308b2037c0168050804703d4059805d016a02b42558023013603fa011d129013e008c07dc4730609008e0568101004644e41c780e3003d02d605986bb01ea01740d0912908f254bc04f878d095a56b418988c101fe43cc876831d04f2204c0808429084206a47a28f5b003e02d4b30807081d702b422f80eb004503d605980f501de01740209129013e12b435d80fb147e56b41898101118203fc236831c81f701740209129013e04140568461095a1aec189942f21261544b2040f580ba02cc02086ad01f6027c07a96452d2d03ee35d84a70626049c51f80ff08ca0404075d61100a1036e25184a700bd032e35b800b005d0286005801e809b0944251804c80d31dac159833e80cb36ec0888eaa809b03a40da4005800a047c08d81211c09006e00d8f72801b116c23080dc801700349cc800a806f028c2308036801b002c33686c5038606c4060800d259500fe8a6803c8017095c034800b1a6a0192005c0690016095c01f8d35015d00fe02693d1229a01a400584ab219a001c01f80db293a57fc262406980d2032c050914d2c8e558c07d40cb814201a4065858302b20474036810d0016017c254914d27a2343c01e80e107b24e22065c0eb01da01b2034c04d0b06001c09893d1096e01a40aa82db007a01342c180070142048c065845707b2002c12b85e70f42128c1c788352b9a230404b8697072e4c2409687cf068a19d416e920704fa127a065c1d501c101a609893d1229a01a4098804d0b060b6c0034069814201342c18007001601a401e80e10bce032c99984a3071e0bdc0e588c1118e1e844dd88ad24aa0d344288833059e1f4c1ca81670f6a1ecc38a82a3246d04c69e8800b01ba017c0268583000e0f8c05040cb807a038423e805509ee1152050c001008a01740268041001602b412b819f08c204c2048d14d01fd002e000914d003a563c0cc804d00820a64080845b01fe1b1412b813300ba0c240e080c12a5e1e0c3d084cb1182231c876883310221ecc3e785db01961a9c2c0800b014214340484133809a010414c810108b6095c098c8690d5a34d4077412f825e038206dc0af08a6036a096c0792a2e34d401d404da79a04b40f78679048e092c0268144825b07bc362812d245104bea8480da825b1fb433993cd0fda1f3c23d94f508f211ccb278123002602b407f810100a2535c460838e82531dc42748df8824f18dc0c34121823e1484708411f800a046c29b851f1c0d046e29d853904cd00160028e0b0a7a149c85f4115822a113452d8978823353e40004117844a3bd208ac44d022a14bc28b8e06822b37fc29190b681a702c408380d314ae027203dd4c528f101b6036881900f501b603d806d05e22eda036c07b103201ec0368b4f0d124d04571925f17be22c45ec84a30992231c41988c121da179c19e406d822a2f6435d8461094601ec4db8747285e2f8446081cb21da51143e7806c822b22c403d40b59d7219dc0c280b5023a572c1bc4113a29a02ca088c3ad1d39043e020810114ae02b206bc08703a601f2030cb4d0972035c89b4007800e0182008c0070021043600389728217001ca594109800e2db2083c00717110416003899e8203001c59e40ff800e2caa07dc007191d03ce0038c3281e3001c5ca40ef800e2d1a072c007197d03860038c0081bb001c66940db800e339a06ac00719c5034e0038cac819f001c67740c7800e3032062c007189102fe0038bc4817b001c62640bb800e310a05cc007187502ce0038b008163001c64c40af800e336a056c007166902ae0038b9e8153001c66e40a7800e2e9a052c00716b9028e0038bac813f001c58f409d800e3282047c007184d021e0038b7a80ff001c637407d800e306a03dc00717c501e60038c0680d3001c5074065800e302a02fc00717f101760038af080ab001c5ea4051800e2c42021c00718f901060038adc807f001c664403d800e2fba01dc00719d900e60038b42806f001c66b4035800e3312019c007194d00c62568e26805b0f0c15340298e761ee43339402804f10b47ba40258d824b8c9ef816c8047001c59e8453166900760038204803736f4796803b05ee351c7a28339067e1d2c00e8f71003639cc49080231eea46b481485271c5a3ddc550860f1efa16cc7a6401b800e3cb46de8d47004a3dd400d85b50b7e167c8fa86a70c1e08341268060804b048c3a5803b1a8a148c8e191ad19fa48fc46e815902c245dc71680d524623dec390919d055a0d1c1b183d90f5622da011c92102b63dd48148e2c803b1474393803b25721d2c72b401b9e5a3dec390874b1b7a00ec8148e2d2cce0aac1c1887b1102220c20d91a3128220fc7bf801b1eee50942938eed27e646fc8cd8211041a18847048e7280371c8430a8ead07f21fbc00c87b90f8900060038000802f001c627953318650056003867d0001004e003881c801f03b43c5836a80131ae4abe4007802a453400480070156003c8948007004a1aac00e86b1027e001c012801b0026007457c817f15f9003e00380ab2252004c0048007004a0074ab3801b25063cdc59c4009800e009400e801b01560054013800f15be) (ReplayFast.packedGroup 6 0xf52008c6b721d6204a007c011001e0094534802c804b00440158011004a17c400890e7001e008c9bd80c901420f546dd40258022439c007937b004a032401180a100b90096008800f26f6009423e84bd006600bc68e4033801e008c025826b00b601d447c40258022439c07e800f26f60f547ad80490099003e9bd93150022439c08c802521be44bc137810302e20f2c02980550d82095423e82d10b3217f42d080670d4e0bec3028611003e003c9a88085007a00fc044823c801f0204007402580220a24039848b002209ac012915a80234dec148803b002100be3fb80428023001c0368159005e00cc020807108fa00447ad82250d0a3d8a038c02f097a289a019c15900aa36ec01983a507a900ce23e80331b7900be0038049060611f40178f5a809705ac0258e49050501b608c829100450176b418dba80b70a0c1358a2f1c390096309802480ab015403b8a2f2ae609aa02ac6c126a2164403a848b2aed00be8a68046800b00bc30a8004806f00dc009400f801e37141bd80711f31003e05a800f00f23e1201fd06920d60174836403d810e41fa01bc19f006d004e0008023003a036c00980bf001600fa009c023003a036c02f801300da1aec01e80e1015a114c51f80c721ee0594ae6942f014a19e409187cf0f32072c9df91292b0d00f6009806d0046007406d86bb2afa00f41a7805f00b6584425d80c700aa26dc22f84cb014a59040b295cd285e230423981230f9e1e640e5862d0c6256fc18f8f771ee60ba4b48405b8d76008c00e80db00be004c036957d007a58441a784bb00aa117c26588c1118e0e34adf8895012e0b2c04d40138026016a00ac089008208b2009c0010046004c0e5808d01c2129400a8201007f031c35b8313007d005605f80152b59004e009800b258a031c01e960b23a22302009c159011a0384252835b017e004c06389b70012029407d803c802702fcad688c121da0564009808d01c20d6c3f282dd272600f418290990fee01541ea80991ec90236252803b00be0e3c46090f321da04f4063800b0d8602fc51f94452bd24ed4052405b8076017a013c00d02b2009c00f9093099603a446180d310a644a452b812e804f004c302958f0cda503430b805b039209644c486c3011a024401340c5806e017a043cde100e241ea028c06b1032001c02882b707aa1804901406b80a2001c000912907a901460038051018a15e489480870156001c0358106818b0b0400340c3805a037205acdc100ba36fa059c0b928de0372056c05f027a0382051cdbd1eee086c77640a1812e0104043409f827a028204dc099061d003e299800e81331d9400740978132003a048c5ed001d022632e800e80f3149c00740718a3a003a02ec519001d00960e1802480af05e46834051916200ea027c4a303f100ce232846108b6319a006c00d00650136055810702ee021a023c11907a5010e00980228083025c007403b800200b201cc001004500de00e825d01b608440ac9517099202bc46088c721e6214401b80b9243a02a4ae38d35001e350c04b8167072233dc09580e9019205bc1e180b0806f007412e80db02b200d6264800b229a230400f91d102dd00ce0538453015500162b88005001d00be2b68115001d00b600e8023806a027c252802d005e00cc23683db004612c412a91372a5e037c20895f50f061cc444c80ff02be12ec9258056806b00bc019846d07b6008c25891372b1654ba019c101005e008c88a8041006a027c01b931112c620dc01940378082028415a80b2806b116c01684a506b258a405080b28067010401780230112517c028402d8d7600b2017c0ad00464dec020802f016626dc00f8045004500be017802326f600cc0878371003d00ce01781a5004500be056802326f6010423084a3006600d401790bd022500d600580ad00464dec0208461094600cc26388c121da43cc02384b9013e09540599445272228fca1995e90f9e1e6408081230396567401a805104720a849768f2c806b26440114033813e02b4011937b0082118407f932f118243b49b69393005b032c0594015a1ea57a2008c3d3053a0f52007c015006e0004008802d001e04f402e402d806e00040088039003a00b49bd80a30e8e2304876800b003e1adca998813102a00d43e787990886055411f8033008e0f5402180c9054900de000801100720074016937b01461d1c46090ed21e600dc12a80c529da4874af4943327225114aa08035019e072c09187990f9e003c038959d2266010c06480951b7636f425c8ffa805b000401c8079005a03a400890930146128c264964721c62304461803b0d1a43b4429804d1026205412f80350f9e1e6434182410332016400f90850c3604f4304837f001e030c2d0813b009d01e60168033000200e4a8b91290075017600580ce80931194230807e805b01e400ac8190cf6201497296a714c21baa007c0d51032012461e800f005a005434496ae80930a4406a402981d2424a00ad37b17f6545c00a8b36801f03542f98cdf0bb61aec54a80d50bf62cdca8b8bfb26f62e8402e8c9b2b5a12943c580ed1182230c46390f721e643b447a88a511d6214441995e9243a5114007836d01ee51540b487b7039a1c6c24280490426086401481252c42073a02ec0d50bf62cdc66f951717f6206420c402d97420354016846100b9))) (q (ReplayFast.packedGroup 5 0x1bc165868322520b541e880b68027128c26488c310a605649bd8013118243cca37868322523d8c7da809d07aa00c423d83f51eed001687693910f32001200ac1cb003e1ae408580f100d6204c3e79098801f003425184c9118243cc876800f00761aecaf4881303961f3c36181f30059003e00684a301c61322006c1590076000c055937b00be036ca699517118202bc35d954f21e643b487b816f04f2204c09181cb0f9e003412080a8801b43b49c8879921e600ec059800588e612ec899959d01f22de4b1382e90049000e0ac802b0006001400e801f136e4e640624005800600140009399003a009a002c01d000a132c462886500060564015801f2732004c01b801528fa00ca002c211001a118400080b8800700740078003000a118405c400582b2000c00e804904220034015801f243a43cc46084612b5a553c058961102dd000e0018865118a132a001c00f033200740ac802b003e000c113822f03a618b431380b909460592001c159008600ac00f8199002a08440078095005e000c11581cb03a6035c26588c121da11c400b80230fd64262001c0950116086c0ac80430056007c32b8211001e00a400e84b9226e00640c691eb101a000c01080831aee00147b9801b1efe3cb4314862500fe0fdc0b24005a7b644dc25c825502b2010c3fb8471086610dc00294b700fa018402b90f12839006600c80a2805f0564021802b003e066400a8211001e042c1048eed00331fb43fb80191dee3bec39d87b9005d00560208089045d003e0078211003a000400681590056007c26588c121da00d409e8014805f1c5c8e59550802b09cca9992c5000d003e014800f05ee084400e8001001a09540cc81590056007c0e58d2d031a569425c880d09961e0c46088c3118e231487688a51066219400a82270cfe1dc40948093287615bc2ed86c70f661edc017873906b600d401e83d707b2018c07286b7265500f6251804f07f61c94485917b2aa100d698880c280530074062801302b200ac00f8027000200d4894803d0052023a01ec01d136e031201ac02b003a05640138001018a004c00f89b70067545c05e402f8972184c8fa880d27ca5622015c02b003a084436182c30fca00b6302866d01b100ae00e8045004f084400980270189008e04580a30432045a003c0f301ca00060008023008600b49e8801f097a4aa436380d1229a164487d80db03ee0304017800708e21fe43f68051008e3d8c00c80371ed602243dc806509de235a003c023005a03347ad83d1225212dc003880d006e10bc7568e9d0056011a017c001229a00b435b803506261184078402b88e20b8c034402588ea) (q (ReplayFast.packedGroup 3 0xe400181590076001400080070156027c053400782b20014005801f00764dec06d84c9118243b413993112a66453400340058076000c0ac800501720424251937b017e00cc26488c1118643b442982410d0644a400f801700b2023c98886b7002200c405d88150f9e066423980e70f322004a4294e5049a0cd44f3400582b2000c00684a30992230487990ed001e007ca368009002a001425184c91186214c9bd88c121e651b40e5946f0d7243b4097881303a21a0c23987cf1a9e46d412588011d5e01ba002c4a3099223048769445094613240ac801f00f6048c46090f328da072c3e7862d0c62004c23980f9000a) (ReplayFast.packedGroup 0 0x1400080070005000633d8000800f1afc000400590320002001c6e70003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39627 : (runProg 6 (evenMask 217) (s39627,get4 s39627 0) p39627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h32 h56 h63 h64 h80 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u122 := (R u126 (R u124 (R u106 Z2984 106) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s39627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R Z3102 u122 122) 124),Z7520,(R u1 Z3 1)⟩,⟨Z557,Z4152,Z557,Z557⟩,⟨Z1335,Z5133,Z1335,Z1335⟩,⟨Z2071,(R Z6847 u64 64),Z2071,Z2071⟩⟩,⟨⟨(R u65 Z127 65),Z3493,(R Z7656 u24 24),(R u65 Z127 65)⟩,⟨Z769,Z4404,Z769,Z769⟩,⟨(R u29 Z1470 29),Z5385,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2283 106),(R (R Z7080 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z281,Z3733,Z281,Z281⟩,⟨Z998,Z4779,Z998,Z998⟩,⟨(R Z1791 u39 39),Z5994,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2510 113),Z7307,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z402,Z3993,Z402,Z402⟩,⟨Z1137,Z4954,Z1137,Z1137⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6538,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2731 u125 125),(R (R Z7442 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3320,(R Z7549 u122 122),(R u65 Z24 65)⟩,⟨Z580,Z4202,Z580,Z580⟩,⟨Z1370,Z5210,Z1370,Z1370⟩,⟨Z2189,Z6903,Z2189,Z2189⟩⟩,⟨⟨Z165,Z3540,(R Z7702 u122 122),Z165⟩,⟨Z894,Z4492,Z894,Z894⟩,⟨Z1500,Z5449,Z1500,Z1500⟩,⟨(R u109 Z2322 109),(R Z7170 u122 122),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z299,Z3773,Z299,Z299⟩,⟨Z1023,Z4813,Z1023,Z1023⟩,⟨Z1824,(R (R Z6110 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2529 49),(R (R Z7342 u24 24) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z473,Z4030,Z473,Z473⟩,⟨(R (R Z1173 u24 24) u31 31),Z4992,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z1963,(R (R Z6733 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7459 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z7579,(R u1 Z41 1)⟩,⟨Z611,Z4266,Z611,Z611⟩,⟨Z1403,Z5252,Z1403,Z1403⟩,⟨Z2224,Z6946,Z2224,Z2224⟩⟩,⟨⟨Z188,Z3614,(R Z7775 u64 64),Z188⟩,⟨Z930,Z4673,Z930,Z930⟩,⟨(R (R Z1604 u96 96) u127 127),Z5542,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u109 Z2412 109),(R Z7212 u122 122),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3847,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1040,Z4862,Z1040,Z1040⟩,⟨Z1845,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1845,Z1845⟩,⟨(R u49 Z2586 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z502,Z4072,Z502,Z502⟩,⟨Z1200,Z5064,Z1200,Z1200⟩,⟨(R u103 Z2013 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2942 u122 122) u125 125),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2942 u122 122) u125 125),(R (R Z2942 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,Z7616,(R u1 Z89 1)⟩,⟨(R Z693 u16 16),Z4348,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u32 Z1425 32),Z5331,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z7034 u122 122),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩⟩,⟨⟨Z250,Z3647,Z250,Z250⟩,⟨Z970,Z4752,Z970,Z970⟩,⟨(R Z1734 u42 42),Z5666,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2478,(R Z7277 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z366,Z3885,Z366,Z366⟩,⟨Z1112,Z4923,Z1112,Z1112⟩,⟨Z1861,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1861,Z1861⟩,⟨Z2626,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z536,Z4126,Z536,Z536⟩,⟨(R u93 Z1292 93),Z5096,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,(R Z6822 u24 24),Z2043,Z2043⟩,⟨(R u124 Z3033 124),(R Z7498 u122 122),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),Z7525,(R u1 Z9 1)⟩,⟨Z561,Z4166,Z561,Z561⟩,⟨Z1345,Z5159,Z1345,Z1345⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6855 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩⟩,⟨⟨Z139,Z3500,(R Z7671 u24 24),Z139⟩,⟨(R Z774 u80 80),Z4430,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z5421,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u124 Z2287 124),Z7084,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z286,Z3741,Z286,Z286⟩,⟨Z1005,Z4787,Z1005,Z1005⟩,⟨Z1799,(R Z6018 u122 122),Z1799,Z1799⟩,⟨(R u113 Z2514 113),Z7311,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z406,Z4002,Z406,Z406⟩,⟨Z1143,Z4961,Z1143,Z1143⟩,⟨Z1940,Z6578,Z1940,Z1940⟩,⟨(R u56 Z2747 56),(R (R Z7446 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,Z7555,(R u65 Z28 65)⟩,⟨(R Z587 u16 16),Z4216,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1380,Z5222,Z1380,Z1380⟩,⟨Z2197,(R (R Z6933 u16 16) u80 80),Z2197,Z2197⟩⟩,⟨⟨Z173,Z3572,Z7714,Z173⟩,⟨Z905,Z4556,Z905,Z905⟩,⟨(R u29 Z1505 29),Z5475,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z305,Z3799,Z305,Z305⟩,⟨Z1027,Z4820,Z1027,Z1027⟩,⟨Z1828,Z6154,Z1828,Z1828⟩,⟨(R u113 Z2549 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,⟨Z1181,Z5012,Z1181,Z1181⟩,⟨(R Z1972 u110 110),Z6753,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u56 Z2841 56),(R (R Z7463 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,Z7586,(R u1 Z45 1)⟩,⟨Z615,Z4276,Z615,Z615⟩,⟨Z1409,Z5272,Z1409,Z1409⟩,⟨Z2235,Z6952,Z2235,Z2235⟩⟩,⟨⟨Z192,Z3618,Z7797,Z192⟩,⟨Z934,Z4733,Z934,Z934⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),Z5554,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨Z2435,Z7220,Z2435,Z2435⟩⟩,⟨⟨Z340,Z3855,Z340,Z340⟩,⟨(R u29 Z1050 29),Z4889,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1849,(R (R Z6310 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u49 Z2590 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z506,Z4083,Z506,Z506⟩,⟨Z1239,Z5074,Z1239,Z1239⟩,⟨(R u103 Z2021 103),(R (R Z6789 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R (R Z7483 u16 16) u80 80) u122 122),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,(R Z7633 u24 24),(R u1 Z99 1)⟩,⟨Z714,Z4352,Z714,Z714⟩,⟨Z1441,Z5342,Z1441,Z1441⟩,⟨(R u106 Z2269 106),(R (R Z7053 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z261,Z3656,Z261,Z261⟩,⟨Z980,Z4756,Z980,Z980⟩,⟨(R u106 Z1749 106),Z5693,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7294 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3974,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1117 u24 24),Z4928,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1865,Z6378,Z1865,Z1865⟩,⟨(R u124 Z2662 124),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,⟨Z1309,Z5105,Z1309,Z1309⟩,⟨(R u56 Z2047 56),(R (R Z6828 u24 24) u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3083 124),(R Z7505 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7532,(R u1 Z15 1)⟩,⟨Z565,Z4170,Z565,Z565⟩,⟨(R Z1355 u122 122),Z5194,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u106 Z2166 106),Z6863,(R u106 Z2166 106),(R u106 Z2166 106)⟩⟩,⟨⟨Z148,Z3506,(R (R Z7684 u24 24) u64 64),Z148⟩,⟨(R u49 (R u1 Z846 1) 49),Z4451,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),Z5431,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z7089,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z290,Z3760,Z290,Z290⟩,⟨(R Z1015 u24 24),Z4794,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1811,(R (R Z6042 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u113 Z2521 113),(R Z7317 u122 122),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4014,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1147,Z4970,Z1147,Z1147⟩,⟨Z1947,Z6630,Z1947,Z1947⟩,⟨(R u126 Z2777 126),(R (R (R Z7450 u16 16) u80 80) u122 122),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3333,(R Z7569 u24 24),(R u65 Z32 65)⟩,⟨Z593,Z4231,Z593,Z593⟩,⟨Z1388,Z5229,Z1388,Z1388⟩,⟨Z2209,(R (R Z6938 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z178,Z3581,(R Z7729 u64 64),Z178⟩,⟨Z920,Z4571,Z920,Z920⟩,⟨(R u93 Z1532 93),Z5511,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3826,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1032,Z4829,Z1032,Z1032⟩,⟨Z1832,(R (R Z6234 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2555 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4058,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1186,Z5024,Z1186,Z1186⟩,⟨(R u103 Z2004 103),(R Z6763 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,(R Z7596 u64 64),(R u65 Z65 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4296,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,Z5314,Z1413,Z1413⟩,⟨Z2239,(R Z6958 u64 64),Z2239,Z2239⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R Z7830 u122 122),(R u1 Z200 1)⟩,⟨Z957,Z4737,Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5592,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2457 u16 16),(R Z7231 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z344 103),Z3866,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1076 93),Z4907,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,(R (R Z6326 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,⟨(R (R Z1251 u96 96) u120 120),Z5079,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u103 Z2025 103),(R Z6794 u24 24),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u63 Z3011 63),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u122 122),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3462,(R Z7638 u24 24),(R u1 Z103 1)⟩,⟨(R Z722 u110 110),Z4384,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u124 Z1448 124),Z5353,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2274 124),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z265,Z3716,Z265,Z265⟩,⟨Z985,Z4763,Z985,Z985⟩,⟨(R u106 Z1755 106),Z5802,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2494 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z386,Z3979,Z386,Z386⟩,⟨Z1122,Z4939,Z1122,Z1122⟩,⟨Z1869,Z6426,Z1869,Z1869⟩,⟨(R u124 Z2674 124),(R (R Z7434 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,⟨Z1321,Z5115,Z1321,Z1321⟩,⟨(R u103 Z2057 103),Z6832,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z3087 124),(R (R Z7511 u24 24) u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R u124 Z3302 124) 126),Z7537,(R u65 Z20 65)⟩,⟨Z573,Z4194,Z573,Z573⟩,⟨(R Z1359 u122 122),Z5199,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6881 u122 122),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩⟩,⟨⟨Z160,Z3528,Z7691,Z160⟩,⟨(R u113 (R u65 Z872 65) 113),Z4479,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),Z5438,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7095 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z295,Z3764,Z295,Z295⟩,⟨Z1019,Z4803,Z1019,Z1019⟩,⟨Z1820,Z6070,Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z7323,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,⟨Z1167,Z4981,Z1167,Z1167⟩,⟨Z1954,Z6666,Z1954,Z1954⟩,⟨Z2787,(R (R Z7454 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R (R Z7575 u24 24) u122 122),(R u1 Z37 1)⟩,⟨Z600,Z4254,Z600,Z600⟩,⟨Z1394,Z5241,Z1394,Z1394⟩,⟨Z2215,(R (R Z6942 u16 16) u80 80),Z2215,Z2215⟩⟩,⟨⟨Z184,Z3594,Z7742,Z184⟩,⟨Z924,Z4601,Z924,Z924⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5522,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2395 45),Z7205,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z329,Z3831,Z329,Z329⟩,⟨Z1036,Z4840,Z1036,Z1036⟩,⟨Z1836,(R Z6290 u64 64),Z1836,Z1836⟩,⟨(R u49 Z2576 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u106 Z498 106),Z4065,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1196,Z5059,Z1196,Z1196⟩,⟨(R u103 Z2009 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2895 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R Z7611 u64 64),(R u65 Z69 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4319,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u32 Z1418 32),Z5321,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2247,(R (R Z6981 u24 24) u64 64),Z2247,Z2247⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z962,Z4742,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5619,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7241,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨Z1091,Z4912,Z1091,Z1091⟩,⟨Z1857,(R (R (R Z6338 u16 16) u80 80) u122 122),Z1857,Z1857⟩,⟨(R u113 Z2614 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z525,Z4104,Z525,Z525⟩,⟨(R u29 Z1255 29),Z5089,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),Z6807,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 Z3018 63),Z7491,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R (R Z7642 u24 24) u64 64),(R u65 Z117 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z4400,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u124 Z1455 124),Z5373,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2278 124),(R (R Z7074 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z270,Z3726,Z270,Z270⟩,⟨Z991,Z4772,Z991,Z991⟩,⟨(R Z1786 u39 39),Z5974,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2505 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z395,Z3984,Z395,Z395⟩,⟨Z1132,Z4946,Z1132,Z1132⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6506,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,⟨Z1327,Z5122,Z1327,Z1327⟩,⟨(R u103 Z2063 103),Z6839,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3097 124),Z7516,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3199 126),(R Z7521 u64 64),(R u1 Z4 1)⟩,⟨Z558,Z4154,Z558,Z558⟩,⟨Z1336,Z5148,Z1336,Z1336⟩,⟨(R Z2082 u120 120),Z6848,(R Z2082 u120 120),(R Z2082 u120 120)⟩⟩,⟨⟨(R u65 Z128 65),Z3495,(R Z7658 u24 24),(R u65 Z128 65)⟩,⟨(R Z771 u80 80),Z4422,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1471 29),Z5403,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩⟩,⟨⟨Z282,Z3735,Z282,Z282⟩,⟨Z999,Z4784,Z999,Z999⟩,⟨(R u103 Z1796 103),Z6002,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2511 113),(R Z7308 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3994,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1139,Z4956,Z1139,Z1139⟩,⟨Z1924,Z6542,Z1924,Z1924⟩,⟨Z2734,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3321,Z7550,(R u65 Z25 65)⟩,⟨Z581,Z4203,Z581,Z581⟩,⟨Z1374,Z5213,Z1374,Z1374⟩,⟨Z2193,Z6918,Z2193,Z2193⟩⟩,⟨⟨Z166,Z3542,Z7703,Z166⟩,⟨Z900,Z4494,Z900,Z900⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5464,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 Z2324 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1024,Z4814,Z1024,Z1024⟩,⟨Z1825,Z6114,Z1825,Z1825⟩,⟨(R u49 Z2530 49),Z7351,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z476,Z4031,Z476,Z476⟩,⟨Z1175,Z4993,Z1175,Z1175⟩,⟨Z1966,(R (R Z6749 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u103 Z2829 103),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,Z7581,(R u1 Z42 1)⟩,⟨(R Z612 u80 80),Z4268,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1406,Z5253,Z1406,Z1406⟩,⟨Z2229,Z6948,Z2229,Z2229⟩⟩,⟨⟨Z189,Z3615,Z7776,Z189⟩,⟨Z931,Z4674,Z931,Z931⟩,⟨(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),Z5545,(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7215 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z334,Z3848,Z334,Z334⟩,⟨Z1041,Z4863,Z1041,Z1041⟩,⟨Z1846,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1846,Z1846⟩,⟨(R u49 Z2587 49),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4074,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1228,Z5067,Z1228,Z1228⟩,⟨(R u103 Z2015 103),(R (R Z6785 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R Z7479 u16 16) u80 80),(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R (R Z2967 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,(R Z7617 u64 64),(R u1 Z90 1)⟩,⟨(R Z694 u16 16),Z4349,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1427,Z5334,Z1427,Z1427⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7035 u64 64) u122 122),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩⟩,⟨⟨Z255,Z3649,Z255,Z255⟩,⟨Z971,Z4753,Z971,Z971⟩,⟨Z1735,Z5667,Z1735,Z1735⟩,⟨(R Z2482 u110 110),(R Z7290 u122 122),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3886,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1113,Z4924,Z1113,Z1113⟩,⟨Z1862,Z6350,Z1862,Z1862⟩,⟨Z2628,(R (R (R Z7427 u16 16) u24 24) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z538,Z4127,Z538,Z538⟩,⟨(R u93 Z1293 93),Z5097,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),(R Z6823 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3034 124),(R Z7501 u24 24),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u126 (R (R Z3208 u110 110) u125 125) 126),Z7527,(R u1 Z10 1)⟩,⟨Z562,Z4167,Z562,Z562⟩,⟨Z1347,Z5160,Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6856,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z141,Z3501,(R (R Z7672 u24 24) u64 64),Z141⟩,⟨Z776,Z4435,Z776,Z776⟩,⟨(R u93 Z1484 93),Z5422,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2288 124),Z7085,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,⟨Z1009,Z4789,Z1009,Z1009⟩,⟨(R u103 Z1808 103),Z6022,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2516 113),Z7313,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4003,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1144,Z4966,Z1144,Z1144⟩,⟨Z1943,Z6586,Z1943,Z1943⟩,⟨(R u56 Z2750 56),(R (R Z7447 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,(R Z7558 u122 122),(R u65 Z29 65)⟩,⟨(R Z588 u16 16),Z4218,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1381 u31 31),Z5223,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2198,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2198,Z2198⟩⟩,⟨⟨Z175,Z3574,(R Z7715 u122 122),Z175⟩,⟨Z906,Z4567,Z906,Z906⟩,⟨(R u29 Z1506 29),Z5476,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z308,Z3800,Z308,Z308⟩,⟨Z1028,Z4821,Z1028,Z1028⟩,⟨Z1829,(R (R Z6174 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2551 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,⟨Z1182,Z5015,Z1182,Z1182⟩,⟨(R Z1974 u110 110),Z6757,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u56 Z2843 56),(R (R Z7464 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,(R Z7587 u64 64),(R u65 Z62 65)⟩,⟨(R Z616 u80 80),Z4278,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1410,Z5279,Z1410,Z1410⟩,⟨Z2236,Z6953,Z2236,Z2236⟩⟩,⟨⟨Z193,Z3619,(R Z7802 u64 64),Z193⟩,⟨Z936,Z4734,Z936,Z936⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),Z5572,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨Z2440,(R Z7224 u122 122),Z2440,Z2440⟩⟩,⟨⟨(R u103 Z341 103),Z3856,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1051 29),Z4904,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,(R (R Z6314 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,⟨(R Z1248 u96 96),Z5075,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R u103 Z2022 103),(R (R (R Z6790 u16 16) u80 80) u122 122),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2971 u42 42) u62 62),(R (R Z7484 u16 16) u80 80),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,(R Z7634 u24 24),(R u1 Z100 1)⟩,⟨(R (R Z719 u80 80) u110 110),Z4370,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1442,Z5343,Z1442,Z1442⟩,⟨(R u106 Z2270 106),Z7054,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z262,Z3672,Z262,Z262⟩,⟨Z981,Z4758,Z981,Z981⟩,⟨Z1751,Z5755,Z1751,Z1751⟩,⟨(R (R Z2487 u80 80) u110 110),(R (R (R Z7295 u16 16) u24 24) u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z380,Z3975,Z380,Z380⟩,⟨(R Z1118 u24 24),Z4931,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1866,Z6386,Z1866,Z1866⟩,⟨(R u124 Z2663 124),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u122 122),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z543,Z4132,Z543,Z543⟩,⟨Z1310,Z5106,Z1310,Z1310⟩,⟨Z2048,Z6829,Z2048,Z2048⟩,⟨(R u124 Z3084 124),(R Z7506 u24 24),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7533,(R u1 Z16 1)⟩,⟨Z567,Z4171,Z567,Z567⟩,⟨(R Z1356 u122 122),Z5195,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R u106 Z2171 106),(R Z6866 u122 122),(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨Z152,Z3508,(R (R (R Z7686 u24 24) u64 64) u122 122),Z152⟩,⟨(R u49 (R u1 Z849 1) 49),Z4452,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1489 93),Z5433,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),Z7090,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z291,Z3761,Z291,Z291⟩,⟨Z1016,Z4799,Z1016,Z1016⟩,⟨Z1815,Z6046,Z1815,Z1815⟩,⟨Z2522,Z7318,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z4015,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1148,Z4973,Z1148,Z1148⟩,⟨Z1948,Z6638,Z1948,Z1948⟩,⟨(R u126 Z2778 126),(R (R Z7451 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,(R Z7571 u24 24),(R u65 Z34 65)⟩,⟨Z594,Z4234,Z594,Z594⟩,⟨Z1389,Z5230,Z1389,Z1389⟩,⟨Z2210,(R (R Z6939 u16 16) u80 80),Z2210,Z2210⟩⟩,⟨⟨Z181,Z3582,(R Z7730 u122 122),Z181⟩,⟨Z921,Z4572,Z921,Z921⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5512,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7202,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R Z325 u39 39),Z3827,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1033,Z4832,Z1033,Z1033⟩,⟨Z1833,Z6238,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4062,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1192,Z5042,Z1192,Z1192⟩,⟨(R u103 Z2006 103),(R Z6767 u24 24),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7470 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3397,(R Z7602 u122 122),(R u65 Z66 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4314,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u32 Z1414 32),Z5315,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2240,Z6960,Z2240,Z2240⟩⟩,⟨⟨(R u1 Z207 1),Z3635,(R (R Z7831 u64 64) u122 122),(R u1 Z207 1)⟩,⟨Z958,Z4738,Z958,Z958⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5593,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7236 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z3868,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1077 93),Z4908,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,(R (R Z6330 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2605 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,⟨(R (R Z1252 u96 96) u120 120),Z5082,(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨(R u103 Z2026 103),Z6799,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u63 Z3012 63),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,(R Z7639 u24 24),(R u1 Z104 1)⟩,⟨Z724,Z4386,Z724,Z724⟩,⟨(R u124 Z1449 124),Z5354,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2275,(R (R Z7071 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z266,Z3719,Z266,Z266⟩,⟨Z986,Z4769,Z986,Z986⟩,⟨(R u106 Z1756 106),Z5962,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2496 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z389,Z3980,Z389,Z389⟩,⟨Z1125,Z4940,Z1125,Z1125⟩,⟨Z1870,(R Z6446 u64 64),Z1870,Z1870⟩,⟨(R Z2677 u120 120),(R (R Z7435 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z547,Z4138,Z547,Z547⟩,⟨Z1322,Z5117,Z1322,Z1322⟩,⟨(R u103 Z2058 103),Z6833,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z3088 124),Z7512,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7546,(R u65 Z21 65)⟩,⟨Z574,Z4196,Z574,Z574⟩,⟨Z1360,Z5203,Z1360,Z1360⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z6882 u64 64) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩⟩,⟨⟨Z162,Z3530,(R Z7694 u122 122),Z162⟩,⟨(R u113 (R u65 Z875 65) 113),Z4480,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1494 93),Z5444,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z7096,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z296,Z3765,Z296,Z296⟩,⟨Z1020,Z4804,Z1020,Z1020⟩,⟨Z1821,Z6078,Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R Z7332 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z460,Z4027,Z460,Z460⟩,⟨(R (R Z1169 u24 24) u31 31),Z4982,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1956,Z6694,Z1956,Z1956⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7455 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R Z7576 u24 24),(R u1 Z38 1)⟩,⟨Z605,Z4258,Z605,Z605⟩,⟨Z1395,Z5242,Z1395,Z1395⟩,⟨Z2217,(R (R (R Z6943 u16 16) u80 80) u122 122),Z2217,Z2217⟩⟩,⟨⟨Z185,Z3595,(R Z7753 u64 64),Z185⟩,⟨Z926,Z4602,Z926,Z926⟩,⟨(R u93 Z1590 93),Z5523,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7206,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u103 Z330 103),Z3832,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1037,Z4843,Z1037,Z1037⟩,⟨Z1837,(R (R Z6293 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2577 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z499,Z4066,Z499,Z499⟩,⟨Z1197,Z5060,Z1197,Z1197⟩,⟨(R u103 Z2010 103),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2902 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3420,Z7613,(R u65 Z70 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4322,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u32 Z1419 32),Z5322,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2249,Z6984,Z2249,Z2249⟩⟩,⟨⟨(R u65 Z233 65),Z3642,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z967,Z4745,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5620,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2466,Z7243,Z2466,Z2466⟩⟩,⟨⟨Z354,Z3882,Z354,Z354⟩,⟨Z1095,Z4915,Z1095,Z1095⟩,⟨Z1858,(R (R Z6341 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2615 113),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z530,Z4122,Z530,Z530⟩,⟨(R u93 Z1281 93),Z5090,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z6811,Z2030,Z2030⟩,⟨(R Z3023 u60 60),Z7492,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R Z7645 u24 24),(R u65 Z118 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z4401,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u124 Z1459 124),Z5376,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R Z7076 u16 16) u80 80),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩⟩,⟨⟨Z275,Z3729,Z275,Z275⟩,⟨Z992,Z4774,Z992,Z992⟩,⟨(R Z1787 u39 39),Z5978,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2506 113),(R (R (R Z7304 u16 16) u80 80) u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z398,Z3986,Z398,Z398⟩,⟨Z1133,Z4947,Z1133,Z1133⟩,⟨(R u109 Z1905 109),Z6510,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z554,Z4144,Z554,Z554⟩,⟨Z1328,Z5128,Z1328,Z1328⟩,⟨(R u103 Z2065 103),Z6840,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3098 124),Z7517,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126),Z7522,(R u1 Z5 1)⟩,⟨Z559,Z4155,Z559,Z559⟩,⟨Z1341,Z5151,Z1341,Z1341⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6849,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3496,(R (R Z7666 u24 24) u64 64),(R u65 Z129 65)⟩,⟨(R Z772 u80 80),Z4423,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1477 29),Z5418,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2285 124),Z7082,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z284,Z3738,Z284,Z284⟩,⟨Z1003,Z4785,Z1003,Z1003⟩,⟨(R u103 Z1797 103),Z6006,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2512 113),Z7309,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3996,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1140,Z4957,Z1140,Z1140⟩,⟨Z1936,Z6546,Z1936,Z1936⟩,⟨(R u56 Z2737 56),(R (R Z7444 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3323,(R Z7551 u64 64),(R u65 Z26 65)⟩,⟨Z585,Z4206,Z585,Z585⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨Z2194,(R Z6931 u64 64),Z2194,Z2194⟩⟩,⟨⟨Z167,Z3564,(R Z7704 u64 64),Z167⟩,⟨Z901,Z4495,Z901,Z901⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5467,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u109 Z2326 109),Z7174,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z302,Z3794,Z302,Z302⟩,⟨Z1025,Z4816,Z1025,Z1025⟩,⟨Z1826,Z6126,Z1826,Z1826⟩,⟨(R u49 Z2531 49),(R Z7376 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z481 u42 42),Z4032,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1179,Z4996,Z1179,Z1179⟩,⟨Z1969,Z6751,Z1969,Z1969⟩,⟨(R u103 Z2832 103),(R (R Z7461 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,Z7584,(R u1 Z43 1)⟩,⟨(R Z613 u80 80),Z4274,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1407,Z5268,Z1407,Z1407⟩,⟨Z2230,Z6949,Z2230,Z2230⟩⟩,⟨⟨Z190,Z3616,(R Z7781 u64 64),Z190⟩,⟨Z932,Z4675,Z932,Z932⟩,⟨(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z5546,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64)⟩,⟨(R u109 Z2421 109),Z7216,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z335 103),Z3849,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1042,Z4870,Z1042,Z1042⟩,⟨Z1847,(R (R Z6305 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u106 Z504 106),Z4075,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1230,Z5068,Z1230,Z1230⟩,⟨(R u103 Z2016 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7481 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R Z7629 u64 64),(R u1 Z91 1)⟩,⟨(R Z695 u16 16),Z4350,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u32 Z1430 32),Z5335,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2267 u60 60),(R (R Z7038 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z256,Z3651,Z256,Z256⟩,⟨Z972,Z4754,Z972,Z972⟩,⟨(R Z1736 u42 42),Z5674,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z7291 u64 64) u122 122),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3939,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1114,Z4925,Z1114,Z1114⟩,⟨Z1863,Z6358,Z1863,Z1863⟩,⟨(R u56 Z2647 56),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z539,Z4128,Z539,Z539⟩,⟨Z1304,Z5102,Z1304,Z1304⟩,⟨Z2045,(R (R Z6826 u24 24) u122 122),Z2045,Z2045⟩,⟨(R u124 Z3035 124),(R Z7502 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),(R Z7528 u122 122),(R u1 Z11 1)⟩,⟨Z563,Z4168,Z563,Z563⟩,⟨Z1350,Z5178,Z1350,Z1350⟩,⟨(R u109 Z2122 109),Z6857,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z146,Z3503,(R (R Z7682 u24 24) u122 122),Z146⟩,⟨Z830,Z4447,Z830,Z830⟩,⟨(R u93 Z1485 93),Z5425,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z7086,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z288,Z3758,Z288,Z288⟩,⟨(R Z1011 u24 24),Z4790,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 Z1809 103),(R Z6026 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2517 113),Z7314,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4004,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1145,Z4967,Z1145,Z1145⟩,⟨Z1945,Z6606,Z1945,Z1945⟩,⟨(R u126 Z2768 126),(R (R Z7448 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R Z7564 u122 122),(R u65 Z30 65)⟩,⟨(R Z590 u16 16),Z4219,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1382 u31 31),Z5225,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2199,(R (R Z6935 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z176,Z3575,Z7716,Z176⟩,⟨Z907,Z4568,Z907,Z907⟩,⟨(R u29 Z1508 29),Z5494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z314,Z3801,Z314,Z314⟩,⟨Z1030,Z4826,Z1030,Z1030⟩,⟨Z1830,Z6190,Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4054,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1183,Z5016,Z1183,Z1183⟩,⟨(R Z1975 u110 110),(R Z6761 u122 122),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u56 Z2846 56),(R (R Z7466 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,Z7588,(R u65 Z63 65)⟩,⟨(R Z617 u80 80),Z4294,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1411,Z5280,Z1411,Z1411⟩,⟨Z2237,(R Z6956 u122 122),Z2237,Z2237⟩⟩,⟨⟨Z194,Z3620,(R Z7809 u122 122),Z194⟩,⟨Z941,Z4735,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5588,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2446,Z7225,Z2446,Z2446⟩⟩,⟨⟨(R u103 Z342 103),Z3857,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1057 29),Z4905,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,(R (R Z6318 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z513,Z4087,Z513,Z513⟩,⟨(R (R Z1249 u96 96) u120 120),Z5076,(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨(R u103 Z2023 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,(R Z7636 u24 24),(R u1 Z101 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z4374,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u124 Z1443 124),Z5346,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z7068 u16 16) u80 80),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩⟩,⟨⟨Z263,Z3675,Z263,Z263⟩,⟨Z983,Z4759,Z983,Z983⟩,⟨(R u106 Z1752 106),Z5756,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2490 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z382,Z3976,Z382,Z382⟩,⟨(R Z1119 u24 24),Z4932,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1867,(R Z6398 u64 64),Z1867,Z1867⟩,⟨(R u124 Z2668 124),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z544,Z4134,Z544,Z544⟩,⟨Z1315,Z5109,Z1315,Z1315⟩,⟨(R u56 Z2049 56),Z6830,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3085 124),(R (R Z7509 u24 24) u122 122),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7535,(R u1 Z18 1)⟩,⟨Z568,Z4172,Z568,Z568⟩,⟨(R Z1357 u122 122),Z5196,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R u106 Z2177 106),Z6867,(R u106 Z2177 106),(R u106 Z2177 106)⟩⟩,⟨⟨Z158,Z3512,Z7688,Z158⟩,⟨(R u49 (R u1 Z850 1) 49),Z4473,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1490 93),Z5434,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z7091,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z293,Z3762,Z293,Z293⟩,⟨Z1017,Z4800,Z1017,Z1017⟩,⟨Z1818,Z6058,Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R Z7320 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4016,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1160,Z4974,Z1160,Z1160⟩,⟨Z1950,(R Z6650 u64 64),Z1950,Z1950⟩,⟨(R u126 Z2780 126),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨Z35,Z3337,(R Z7572 u24 24),Z35⟩,⟨Z595,Z4235,Z595,Z595⟩,⟨Z1391,Z5235,Z1391,Z1391⟩,⟨Z2211,(R (R Z6940 u16 16) u80 80),Z2211,Z2211⟩⟩,⟨⟨Z182,Z3589,Z7733,Z182⟩,⟨Z922,Z4598,Z922,Z922⟩,⟨(R u93 Z1534 93),Z5515,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R Z7203 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z326 u39 39),Z3829,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1034,Z4833,Z1034,Z1034⟩,⟨Z1834,Z6270,Z1834,Z1834⟩,⟨(R Z2574 u122 122),(R (R Z7404 u16 16) u80 80),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,⟨Z1193,Z5057,Z1193,Z1193⟩,⟨(R u103 Z2007 103),(R Z6778 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7471 u16 16) u80 80) u122 122),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,Z7603,(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4317,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1415,Z5317,Z1415,Z1415⟩,⟨Z2241,Z6964,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z221 65),Z3637,(R Z7849 u122 122),(R u65 Z221 65)⟩,⟨Z959,Z4739,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5611,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7237 u24 24) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),Z3875,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1082 93),Z4909,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1855,(R (R Z6333 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u113 Z2612 113),(R (R (R Z7420 u16 16) u80 80) u122 122),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z522,Z4102,Z522,Z522⟩,⟨(R (R Z1253 u96 96) u120 120),Z5083,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u103 Z2027 103),(R Z6805 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u63 Z3016 63),(R Z7489 u24 24),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R (R Z7640 u24 24) u122 122),(R u65 Z115 65)⟩,⟨(R (R Z745 u16 16) u31 31),Z4398,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨Z1453,Z5357,Z1453,Z1453⟩,⟨(R u124 Z2276 124),(R (R Z7072 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z267,Z3722,Z267,Z267⟩,⟨Z988,Z4770,Z988,Z988⟩,⟨Z1761,Z5966,Z1761,Z1761⟩,⟨(R u49 Z2497 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z391,Z3982,Z391,Z391⟩,⟨Z1128,Z4942,Z1128,Z1128⟩,⟨(R u45 Z1879 45),(R (R Z6490 u24 24) u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z548,Z4139,Z548,Z548⟩,⟨Z1323,Z5118,Z1323,Z1323⟩,⟨(R u103 Z2060 103),Z6835,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u124 Z3095 124),Z7513,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,Z7547,(R u65 Z22 65)⟩,⟨Z575,Z4198,Z575,Z575⟩,⟨Z1368,Z5208,Z1368,Z1368⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6886 u16 16) u80 80),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩⟩,⟨⟨Z163,Z3531,Z7695,Z163⟩,⟨(R u113 (R u65 Z876 65) 113),Z4490,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),Z5445,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z7120,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z297,Z3767,Z297,Z297⟩,⟨Z1021,Z4807,Z1021,Z1021⟩,⟨Z1822,Z6086,Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R Z7336 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z465,Z4028,Z465,Z465⟩,⟨(R (R Z1170 u24 24) u31 31),Z4985,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z1957,(R (R Z6706 u64 64) u122 122),Z1957,Z1957⟩,⟨(R u56 Z2791 56),(R (R Z7457 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,(R (R Z7577 u24 24) u64 64),(R u1 Z39 1)⟩,⟨Z606,Z4262,Z606,Z606⟩,⟨Z1396,Z5248,Z1396,Z1396⟩,⟨Z2220,(R (R Z6944 u16 16) u80 80),Z2220,Z2220⟩⟩,⟨⟨Z186,Z3596,Z7769,Z186⟩,⟨Z927,Z4603,Z927,Z927⟩,⟨(R u93 Z1591 93),Z5526,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z7208,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z331,Z3842,Z331,Z331⟩,⟨Z1038,Z4844,Z1038,Z1038⟩,⟨Z1838,(R (R Z6294 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u49 Z2578 49),(R (R (R Z7408 u16 16) u80 80) u122 122),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u106 Z500 106),Z4068,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1198,Z5061,Z1198,Z1198⟩,⟨(R u103 Z2011 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2933 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3422,Z7614,(R u65 Z71 65)⟩,⟨Z671,Z4334,Z671,Z671⟩,⟨Z1421,Z5328,Z1421,Z1421⟩,⟨Z2251,(R Z6989 u122 122),Z2251,Z2251⟩⟩,⟨⟨Z244,Z3644,Z244,Z244⟩,⟨Z968,Z4746,Z968,Z968⟩,⟨Z1712,Z5638,Z1712,Z1712⟩,⟨Z2467,(R Z7245 u122 122),Z2467,Z2467⟩⟩,⟨⟨Z357,Z3883,Z357,Z357⟩,⟨Z1101,Z4916,Z1101,Z1101⟩,⟨Z1859,(R (R Z6342 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,⟨(R u93 Z1286 93),Z5092,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z6817 u64 64),Z2041,Z2041⟩,⟨(R u124 Z3028 124),Z7494,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R (R Z7651 u24 24) u64 64),(R u65 Z125 65)⟩,⟨Z767,Z4402,Z767,Z767⟩,⟨(R Z1460 u96 96),Z5377,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u106 Z2281 106),(R (R Z7077 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z276,Z3730,Z276,Z276⟩,⟨Z993,Z4775,Z993,Z993⟩,⟨(R Z1788 u39 39),Z5986,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2507 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3990,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1134,Z4952,Z1134,Z1134⟩,⟨(R u109 Z1906 109),Z6518,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z555,Z4150,Z555,Z555⟩,⟨Z1329,Z5129,Z1329,Z1329⟩,⟨Z2067,Z6841,Z2067,Z2067⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7518,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z7524,(R u1 Z7 1)⟩,⟨Z560,Z4156,Z560,Z560⟩,⟨Z1344,Z5152,Z1344,Z1344⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6850,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3498,(R Z7669 u24 24),(R u65 Z130 65)⟩,⟨(R Z773 u80 80),Z4424,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1478 29),Z5419,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2286,(R Z7083 u24 24),Z2286,Z2286⟩⟩,⟨⟨Z285,Z3739,Z285,Z285⟩,⟨Z1004,Z4786,Z1004,Z1004⟩,⟨(R u103 Z1798 103),Z6014,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2513 113),Z7310,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4000,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1142,Z4960,Z1142,Z1142⟩,⟨Z1937,Z6574,Z1937,Z1937⟩,⟨(R u56 Z2746 56),(R (R Z7445 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3324,Z7553,(R u65 Z27 65)⟩,⟨(R Z586 u16 16),Z4214,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1376,Z5217,Z1376,Z1376⟩,⟨Z2196,(R (R Z6932 u16 16) u80 80),Z2196,Z2196⟩⟩,⟨⟨Z172,Z3566,Z7713,Z172⟩,⟨Z904,Z4496,Z904,Z904⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5468,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R Z7176 u24 24),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩⟩,⟨⟨Z303,Z3797,Z303,Z303⟩,⟨Z1026,Z4817,Z1026,Z1026⟩,⟨Z1827,Z6146,Z1827,Z1827⟩,⟨(R u49 Z2532 49),(R Z7382 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z483 u42 42),Z4050,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1180,Z4997,Z1180,Z1180⟩,⟨(R Z1971 u110 110),(R Z6752 u24 24),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7462 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R Z7585 u122 122),(R u1 Z44 1)⟩,⟨(R Z614 u80 80),Z4275,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1408,Z5271,Z1408,Z1408⟩,⟨Z2231,Z6950,Z2231,Z2231⟩⟩,⟨⟨Z191,Z3617,(R Z7793 u64 64),Z191⟩,⟨Z933,Z4676,Z933,Z933⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z5553,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7218,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3854,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1044 29),Z4871,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,(R (R Z6306 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u49 Z2589 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4076,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1233,Z5073,Z1233,Z1233⟩,⟨(R u103 Z2020 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,(R Z7630 u122 122),(R u1 Z92 1)⟩,⟨Z696,Z4351,Z696,Z696⟩,⟨(R Z1437 u60 60),Z5340,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R Z2268 u42 42) u60 60),Z7039,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩⟩,⟨⟨Z259,Z3654,Z259,Z259⟩,⟨Z979,Z4755,Z979,Z979⟩,⟨(R Z1737 u42 42),Z5675,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7293 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3973,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1116 u24 24),Z4927,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1864,Z6374,Z1864,Z1864⟩,⟨(R Z2652 u60 60),(R (R (R Z7429 u16 16) u24 24) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,⟨Z1307,Z5103,Z1307,Z1307⟩,⟨(R u56 Z2046 56),(R Z6827 u24 24),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z3051 u127 127),(R Z7503 u24 24),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7529,(R u1 Z12 1)⟩,⟨Z564,Z4169,Z564,Z564⟩,⟨Z1354,Z5193,Z1354,Z1354⟩,⟨(R u106 Z2164 106),(R Z6862 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩⟩,⟨⟨Z147,Z3505,(R Z7683 u24 24),Z147⟩,⟨(R u49 (R u1 Z840 1) 49),Z4450,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),Z5426,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z7088,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z289,Z3759,Z289,Z289⟩,⟨(R Z1014 u24 24),Z4793,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z1810 103),(R (R Z6041 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2519 113),Z7316,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1146,Z4969,Z1146,Z1146⟩,⟨Z1946,(R Z6626 u64 64),Z1946,Z1946⟩,⟨(R u126 Z2769 126),(R (R Z7449 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3328,(R Z7567 u24 24),(R u65 Z31 65)⟩,⟨(R Z591 u16 16),Z4230,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1383 u31 31),Z5226,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2205,(R (R Z6937 u16 16) u80 80),Z2205,Z2205⟩⟩,⟨⟨Z177,Z3578,(R Z7727 u122 122),Z177⟩,⟨Z908,Z4570,Z908,Z908⟩,⟨(R u93 Z1531 93),Z5509,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R (R Z7195 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R Z322 u39 39),Z3823,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1031,Z4828,Z1031,Z1031⟩,⟨Z1831,(R (R Z6233 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2554 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,⟨Z1184,Z5023,Z1184,Z1184⟩,⟨(R Z1976 u110 110),Z6762,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u56 Z2852 56),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,Z7590,(R u65 Z64 65)⟩,⟨Z618,Z4295,Z618,Z618⟩,⟨Z1412,Z5298,Z1412,Z1412⟩,⟨Z2238,Z6957,Z2238,Z2238⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R (R Z7816 u64 64) u122 122),(R u1 Z195 1)⟩,⟨Z954,Z4736,Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5589,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2456 u64 64),(R Z7227 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,⟨(R u93 Z1070 93),Z4906,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,(R (R Z6322 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u113 Z2603 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z515,Z4097,Z515,Z515⟩,⟨(R Z1250 u120 120),Z5078,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u103 Z2024 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2999,(R (R (R Z7486 u16 16) u80 80) u122 122),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,(R Z7637 u24 24),(R u1 Z102 1)⟩,⟨(R (R Z721 u80 80) u110 110),Z4382,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1447,Z5347,Z1447,Z1447⟩,⟨(R u106 Z2272 106),(R (R Z7069 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z264,Z3679,Z264,Z264⟩,⟨Z984,Z4762,Z984,Z984⟩,⟨(R u106 Z1753 106),Z5774,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2492 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z385,Z3978,Z385,Z385⟩,⟨(R Z1121 u24 24),Z4937,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1868,Z6406,Z1868,Z1868⟩,⟨(R u124 Z2669 124),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z545,Z4135,Z545,Z545⟩,⟨Z1316,Z5110,Z1316,Z1316⟩,⟨(R u56 Z2050 56),Z6831,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3086 124),(R Z7510 u24 24),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z7536 u122 122),(R u65 Z19 65)⟩,⟨Z569,Z4190,Z569,Z569⟩,⟨(R Z1358 u122 122),Z5198,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6868 u64 64),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩⟩,⟨⟨Z159,Z3527,Z7690,Z159⟩,⟨(R u113 (R u65 Z866 65) 113),Z4478,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),Z5437,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2305 45),(R Z7092 u122 122),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z294,Z3763,Z294,Z294⟩,⟨Z1018,Z4801,Z1018,Z1018⟩,⟨Z1819,Z6062,Z1819,Z1819⟩,⟨(R u49 Z2524 49),Z7321,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z4025,Z455,Z455⟩,⟨Z1161,Z4979,Z1161,Z1161⟩,⟨Z1951,Z6658,Z1951,Z1951⟩,⟨(R Z2783 u120 120),(R (R Z7453 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,(R Z7574 u24 24),(R u1 Z36 1)⟩,⟨Z599,Z4236,Z599,Z599⟩,⟨Z1392,Z5238,Z1392,Z1392⟩,⟨Z2212,(R (R Z6941 u16 16) u80 80),Z2212,Z2212⟩⟩,⟨⟨Z183,Z3591,Z7735,Z183⟩,⟨Z923,Z4599,Z923,Z923⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5516,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7204,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z328,Z3830,Z328,Z328⟩,⟨Z1035,Z4839,Z1035,Z1035⟩,⟨Z1835,Z6278,Z1835,Z1835⟩,⟨Z2575,(R (R Z7405 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,⟨Z1195,Z5058,Z1195,Z1195⟩,⟨(R u103 Z2008 103),(R (R Z6779 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7472 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,(R Z7604 u64 64),(R u65 Z68 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4318,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1416,Z5318,Z1416,Z1416⟩,⟨Z2242,(R Z6970 u64 64),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z960,Z4741,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5612,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7239,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z347,Z3880,Z347,Z347⟩,⟨(R u93 Z1083 93),Z4911,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,(R (R Z6334 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z524,Z4103,Z524,Z524⟩,⟨Z1254,Z5088,Z1254,Z1254⟩,⟨(R u103 Z2028 103),(R Z6806 u24 24),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u63 Z3017 63),Z7490,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R Z7641 u24 24),(R u65 Z116 65)⟩,⟨(R Z746 u16 16),Z4399,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u124 Z1454 124),Z5358,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2277,(R (R Z7073 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z269,Z3724,Z269,Z269⟩,⟨Z989,Z4771,Z989,Z989⟩,⟨Z1765,(R (R Z5970 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2502 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z392,Z3983,Z392,Z392⟩,⟨Z1131,Z4943,Z1131,Z1131⟩,⟨(R u45 Z1880 45),Z6494,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2705 u61 61),(R (R Z7437 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z550,Z4142,Z550,Z550⟩,⟨Z1325,Z5121,Z1325,Z1325⟩,⟨(R u103 Z2061 103),(R Z6836 u122 122),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3096 124),Z7515,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,Z7548,(R u65 Z23 65)⟩,⟨Z579,Z4200,Z579,Z579⟩,⟨Z1369,Z5209,Z1369,Z1369⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6887,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩⟩,⟨⟨Z164,Z3536,Z7699,Z164⟩,⟨Z883,Z4491,Z883,Z883⟩,⟨(R (R u93 Z1499 93) u125 125),Z5448,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2321 109),(R Z7125 u122 122),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z298,Z3771,Z298,Z298⟩,⟨Z1022,Z4808,Z1022,Z1022⟩,⟨Z1823,(R Z6098 u64 64),Z1823,Z1823⟩,⟨(R u49 Z2528 49),(R Z7341 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z471,Z4029,Z471,Z471⟩,⟨(R (R Z1172 u24 24) u31 31),Z4986,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1962,(R (R Z6716 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R (R Z7458 u16 16) u80 80) u122 122),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z7578,(R u1 Z40 1)⟩,⟨Z607,Z4264,Z607,Z607⟩,⟨Z1400,Z5249,Z1400,Z1400⟩,⟨Z2223,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z187,Z3613,Z7770,Z187⟩,⟨Z928,Z4604,Z928,Z928⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7209,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z332,Z3843,Z332,Z332⟩,⟨Z1039,Z4859,Z1039,Z1039⟩,⟨Z1840,(R (R Z6298 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z501 106),Z4070,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1199,Z5063,Z1199,Z1199⟩,⟨(R u103 Z2012 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2939 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z88,Z3424,(R Z7615 u122 122),Z88⟩,⟨(R Z692 u16 16),Z4346,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u32 Z1424 32),Z5330,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2260,(R Z7021 u64 64),Z2260,Z2260⟩⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,⟨Z969,Z4751,Z969,Z969⟩,⟨Z1731,Z5663,Z1731,Z1731⟩,⟨Z2469,Z7246,Z2469,Z2469⟩⟩,⟨⟨Z360,Z3884,Z360,Z360⟩,⟨Z1102,Z4922,Z1102,Z1102⟩,⟨Z1860,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2617 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z533,Z4124,Z533,Z533⟩,⟨(R u93 Z1287 93),Z5093,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2042 56),(R Z6818 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3029 124),Z7495,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R Z7653 u24 24),(R u65 Z126 65)⟩,⟨Z768,Z4403,Z768,Z768⟩,⟨(R u29 Z1469 29),Z5384,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z7078 u16 16) u80 80),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩⟩,⟨⟨Z277,Z3732,Z277,Z277⟩,⟨Z997,Z4778,Z997,Z997⟩,⟨Z1789,Z5990,Z1789,Z1789⟩,⟨(R u113 Z2509 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3992,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1135,Z4953,Z1135,Z1135⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6534,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),(R (R (R Z7441 u16 16) u80 80) u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z556,Z4151,Z556,Z556⟩,⟨Z1330,Z5132,Z1330,Z1330⟩,⟨Z2069,Z6842,Z2069,Z2069⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7519 u122 122),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39627 ok39627)
