import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s36240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007731) (lf 57349) (lf 57349)) (node (lf 12148121765) (lf 864777994370547742) (lf 12148121765) (lf 12148121765)) (node (lf 16980091037) (lf 138552827412566) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 1062939682415673380) (lf 1892581) (lf 1892581))) (node (node (lf 1188989884648439812) (lf 3490077) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90673421238059478307602444) (lf 963875879145463872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745161) (lf 8855220876281263800364) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 792708306576998408) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 6420178585566483398790) (lf 3391829) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751783057) (lf 7379409277394614468624) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327403610133) (lf 8855446060660679245876) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974385) (lf 1044913185855504398) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 900799095143686160) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642742935) (lf 112161729380396) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043081) (lf 85221278613512) (lf 136903762043081) (lf 136903762043081)) (node (lf 9150688575524852891828) (lf 1044931877553176624) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1335431) (lf 16510730430) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 900814494413422636) (lf 15503581351) (lf 15503581351)) (node (lf 1564847) (lf 9297933718055750565916) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 828759096714264624) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3260711) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 1008918473160097859) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 8855355984270085161004) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 8560262102494514708488) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956877) (lf 3318163) (lf 9731956877) (lf 9731956877)) (node (lf 7717969971) (lf 8855247882485865283600) (lf 7717969971) (lf 7717969971)) (node (lf 14832803989) (lf 9150539929242110165056) (lf 14832803989) (lf 14832803989)) (node (lf 7584161841) (lf 8707754996888236507156) (lf 7584161841) (lf 7584161841))) (node (node (lf 1286173) (lf 11544059948) (lf 1286173) (lf 1286173)) (node (lf 1405189058262908980) (lf 136351119769646) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 104576584825608356753915930) (lf 85221547048972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775440087) (lf 1044943972181082182) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 10000375941) (lf 3227907) (lf 10000375941) (lf 10000375941)) (node (lf 12416589961) (lf 963865983540813870) (lf 12416589961) (lf 12416589961)) (node (lf 13758963845) (lf 8855446047466539712540) (lf 13758963845) (lf 13758963845)) (node (lf 7047274535) (lf 1062958374113345606) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3424565) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971431) (lf 1080987066810892384) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480269) (lf 9150404811357684154414) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091597) (lf 792710505600253964) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 9298275985030361579536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 9150666034429723279432) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 1062931982679932950) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 14227767363) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 123157516910646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1071941932995690510) (lf 8389369933) (lf 8389369933)) (node (lf 8121147481) (lf 1071984262045827152) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 1135006073083625524) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504384708614) (lf 8855301933377975222302) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1108013062084804712) (lf 15503777959) (lf 15503777959))) (node (node (lf 25839664226311) (lf 3506497) (lf 25839664226311) (lf 25839664226311)) (node (lf 62125695688721) (lf 98965710602256) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192777) (lf 8855446057362144362542) (lf 62128917192777) (lf 62128917192777)) (node (lf 1648379043718709294) (lf 8560027918612425900046) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 954848892909928580) (lf 3375485) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772796967) (lf 95668115193886) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 9298276023513268551766) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576213) (lf 1098968476817162276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123158188507292) (lf 819740898585133084) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389140541) (lf 136352864600136) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 792716006044074006) (lf 1843297) (lf 1843297)) (lf 136905775554777)))) (node (node (node (node (lf 548869) (lf 114852565098911132447113276) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 1008895937332641822) (lf 15369281669) (lf 15369281669)) (node (lf 4362592303) (lf 136355548954736) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 792724804284579878) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3440927) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915728511117) (lf 1080969471201927232) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512009) (lf 8264952087519248678956) (lf 13490512009) (lf 13490512009)) (node (lf 16712081641) (lf 8560117987306438590472) (lf 16712081641) (lf 16712081641))) (node (node (lf 44531361898509) (lf 3359063) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686381) (lf 7084324422609508073488) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262509879316) (lf 9298276004821570879540) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584211049) (lf 1107963581578215438) (lf 7584211049) (lf 7584211049))) (node (node (lf 963870386419851410) (lf 1008895936393117712) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651925158) (lf 131952938975276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930377) (lf 1071941932593037320) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440148023) (lf 8781695110963702595632) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 729663413244969092) (lf 8389533793) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15637733541) (lf 963864884029186092) (lf 15637733541) (lf 15637733541)) (node (lf 11806208975238779568176) (lf 8264952078723155656732) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908965) (lf 1044931880975925296) (lf 1908965) (lf 1908965))) (node (node (lf 24740957888523) (lf 3391789) (lf 24740957888523) (lf 24740957888523)) (node (lf 34637770711055) (lf 1117004865827602499) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 9150548925446248644652) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 9076842994153359736840) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11879456911) (lf 3514795) (lf 11879456911) (lf 11879456911)) (node (lf 12282388627) (lf 8855301925681393827856) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 9298122889031309770816) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 738672807629848598) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663780156267462668) (lf 12080930868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639157) (lf 109963242962996) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 1071941932861472780) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 1107994367903793222) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 828759099600830600) (lf 1080959575597277230) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295867525) (lf 6641602572536254922782) (lf 14295867525) (lf 14295867525)) (node (lf 7986798663) (lf 118757658394704) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552868493) (lf 3178809) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 1135030262339436640) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 8855301942174068244526) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 9002803818478277361676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 98966515908636) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 9298122895628379537484) (lf 118211661586583) (lf 118211661586583)) (node (lf 1108019665060905138) (lf 6789194542823244169252) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10671595665) (lf 15033172035) (lf 10671595665) (lf 10671595665)) (node (lf 1548443) (lf 109964048269376) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 738675560972320788) (lf 15101305037) (lf 15101305037)) (node (lf 66528440164409) (lf 1099008059235991632) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 1008906378532118582) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036103) (lf 8855401012569777553438) (lf 14430036103) (lf 14430036103)) (node (lf 66527500738633) (lf 1099009161364930670) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81604190059559036492267526) (lf 3211591) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62126769446929) (lf 112159850332176) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396644407632368042000) (lf 9298239972726016966702) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194343) (lf 792711605111881742) (lf 16175194343) (lf 16175194343))) (node (node (lf 954862087519248516) (lf 3383707) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 30239992635415) (lf 109961766567966) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 9298276037806919712880) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028053) (lf 9002803832771928522790) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 303139) (lf 1008895937198424092) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 123158993305676) (lf 4094009373) (lf 4094009373)) (node (lf 15101296856) (lf 1044920335768289302) (lf 15101296856) (lf 15101296856)) (lf 136905775325369)))) (node (node (node (node (lf 155659) (lf 139104597409980) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1116979577060089886) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228243487) (lf 7895918118056491204636) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 972868789379727398) (lf 1925283) (lf 1925283))) (node (node (lf 13490069641) (lf 3178789) (lf 13490069641) (lf 13490069641)) (node (lf 8707709976289488486564) (lf 1135012667535679552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638143177) (lf 7896071249239915102252) (lf 15638143177) (lf 15638143177)) (node (lf 1925227) (lf 8707754990291166740488) (lf 1925227) (lf 1925227))) (node (node (lf 26939175837705) (lf 3178841) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460881) (lf 8855211853688846254096) (lf 12953460881) (lf 12953460881)) (node (lf 14295916693) (lf 8855446061760190873654) (lf 14295916693) (lf 14295916693)) (node (lf 62129856716849) (lf 9003056021156922195982) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 1116971880478695440) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 698139315498287116) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113038991888536552793096246) (lf 8560181064089500958776) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 2483101701) (lf 8121098305) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 1080958476085649452) (lf 12416508041) (lf 12416508041)) (node (lf 12953559217) (lf 7896071240443822080028) (lf 12953559217) (lf 12953559217)) (node (lf 15906676901) (lf 1107982275759226928) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 3408175) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 1008922871206674499) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 9150666019036560490540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 8707538819708075819020) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11879456905) (lf 3211625) (lf 11879456905) (lf 11879456905)) (node (lf 31339638579221) (lf 7896107262643771342864) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 9150666030031676768320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124990184) (lf 792716003158392854) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14832345229) (lf 12886237248) (lf 14832345229) (lf 14832345229)) (node (lf 12953526453) (lf 123157382692916) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 738675560569667598) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 9003056051943247773766) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 1543577607) (lf 1543577607)) (node (lf 1044936280432230536) (lf 819754092724666420) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125358017413252) (lf 7379481342685233922078) (lf 125358017413252) (lf 125358017413252)) (node (lf 16577798375) (lf 134150821412944) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 3359035) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651726) (lf 1135039058432458864) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15973564558) (lf 8265042160611307880494) (lf 15973564558) (lf 15973564558)) (node (lf 9298240007368016167084) (lf 972854491232206860) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182836931262867980292) (lf 3211639) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322458773) (lf 112160655638556) (lf 134702322458773) (lf 134702322458773)) (node (lf 972895731106496662) (lf 9150666036628746534988) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66528305913909) (lf 9002803831672416895012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15100797073) (lf 16643981379) (lf 15100797073) (lf 15100797073)) (node (lf 1466539) (lf 123158187999296) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 85222083919892) (lf 16980353237) (lf 16980353237)) (lf 66528306077785))) (node (node (node (lf 11208417415) (lf 3326229) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 1116992771199623222) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 9298167906335885885470) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 6493884492663606050824) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9731956871) (lf 3342663) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161333661712) (lf 131951059927056) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430150867) (lf 8855301945472603127860) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 9002803819577788989454) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832446984211) (lf 9664225296) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855638) (lf 131951999451166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900403601495457864) (lf 698136016694919176) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905641074869) (lf 8707691961886615994416) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1400995) (lf 1116978477548462108) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 117661971955796) (lf 12953559213) (lf 12953559213)) (node (lf 827459) (lf 747687708499165220) (lf 827459) (lf 827459)) (lf 136904835801273)))) (node (node (node (node (lf 1204357) (lf 2015470) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 810742501865848876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581247) (lf 6641602571436743295004) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 1098969578946330662) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3309861) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1117002666804314179) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044953874296258696) (lf 8265042159511796252716) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 1044909887320621064) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750796) (lf 3359067) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8855301943827497320592) (lf 7379481334988652527632) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16443449557) (lf 7896125303430559924288) (lf 16443449557) (lf 16443449557)) (node (lf 7584194641) (lf 8707655917696434176020) (lf 7584194641) (lf 7584194641))) (node (node (lf 1286299) (lf 10940022812) (lf 1286299) (lf 1286299)) (node (lf 66524816023607) (lf 116559910174766) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 792718755963994124) (lf 1007709) (lf 1007709)) (node (lf 136905775538359) (lf 1098979471933440056) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 9463472261) (lf 3162371) (lf 9463472261) (lf 9463472261)) (node (lf 15637815461) (lf 819750800632234030) (lf 15637815461) (lf 15637815461)) (node (lf 614467) (lf 8265060165114212745244) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1107986673805738040) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 3211569) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 1008923970718318659) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980237) (lf 7379517380278345973806) (lf 13758980237) (lf 13758980237)) (node (lf 130307900154029) (lf 738667310071709708) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82814444134824463330082835) (lf 3342697) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 9150539902853831098384) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038389123694614) (lf 8855355999663247949896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507124957360) (lf 828744800177422358) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1302559) (lf 13422362691) (lf 1302559) (lf 1302559)) (node (lf 1116998273120780468) (lf 105565330604086) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321693) (lf 85221681266702) (lf 6510321693) (lf 6510321693)) (node (lf 66528440393833) (lf 1062968266563715152) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 1080962877555081268) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 7822230222052832739358) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 1108004265991782488) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189365777) (lf 85771570872336) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388905489) (lf 8265096203806836424750) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007367613317292) (lf 6493929531958414721038) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108525670547) (lf 3342711) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 131951865233436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 9150593984532266614870) (lf 1777753) (lf 1777753)) (node (lf 112434528969722038816768052) (lf 972867685371740196) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15101075613) (lf 774708756574732316) (lf 15101075613) (lf 15101075613)) (node (lf 1548349) (lf 112163608428616) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 738675561106538518) (lf 16980353181) (lf 16980353181)) (lf 8121032761))) (node (node (node (lf 40133315338247) (lf 3375389) (lf 40133315338247) (lf 40133315338247)) (node (lf 90673421238059478307651620) (lf 900825483422752832) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259986953) (lf 7084333445201925619756) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 7305577260705321746440) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745222795) (lf 3457357) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849709) (lf 6641530507245635469328) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 8855337974269622157364) (lf 14430134419) (lf 14430134419)) (node (lf 1958119) (lf 8707691943194918322190) (lf 1958119) (lf 1958119))) (node (node (lf 10256777044238822162438) (lf 810727101253836816) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669463) (lf 98967589650476) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764553) (lf 747682759421771784) (lf 119311441764553) (lf 119311441764553)) (node (lf 134705544077493) (lf 891809488611885104) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 55528894341157) (lf 783715955963707422) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058205) (lf 138552693194836) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 891802896575283236) (lf 843843) (lf 843843)) (lf 9187586568371679461560))))) (node (node (node (node (node (lf 90117) (lf 1007723) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 918821190502998046) (lf 11611185285) (lf 11611185285)) (node (lf 9298023808193998979228) (lf 131956428636256) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925349) (lf 1071946881670430756) (lf 1925349) (lf 1925349))) (node (node (lf 1188989885118226438) (lf 3522845) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 97318390292621) (lf 1008911880586788928) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532535098593321030) (lf 7527082324569524437036) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16712016101) (lf 9002803816279254106120) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 132503030849681) (lf 6420241635954756255760) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308438262711230546) (lf 9150593965840568942644) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856946281) (lf 1062927584633421838) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 918813493921603600) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 116559775957036) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493385) (lf 972862740790706184) (lf 123709622493385) (lf 123709622493385)) (node (lf 9298262528114529304756) (lf 1062946276331094064) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1204363) (lf 8389599345) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 900814488306475052) (lf 12282290311) (lf 12282290311)) (node (lf 1564831) (lf 7895990175650529263644) (lf 1564831) (lf 1564831)) (node (lf 7852564517) (lf 891809493645049904) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 1080976071694614604) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925323) (lf 9150503889449974857772) (lf 1925323) (lf 1925323)) (node (lf 68727060930605) (lf 8707836055084459556872) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 97316511015053) (lf 3375457) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282405043) (lf 9150395787665754980368) (lf 12282405043) (lf 12282405043)) (node (lf 16443416725) (lf 9298113881832055013440) (lf 16443416725) (lf 16443416725)) (node (lf 62129454063665) (lf 972858889278717972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478020865789331144716) (lf 11543273516) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1405189058732695606) (lf 138550143057966) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1810643) (lf 972862741059141644) (lf 1810643) (lf 1810643)) (node (lf 136905775440055) (lf 1062958370958999622) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 15637881009) (lf 1008901984982138926) (lf 15637881009) (lf 15637881009)) (node (lf 14295834757) (lf 9150593952646429409308) (lf 14295834757) (lf 14295834757)) (node (lf 7986864231) (lf 1071965573368102982) (lf 7986864231) (lf 7986864231))) (node (node (lf 112709673787525) (lf 3359031) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384971407) (lf 1080987063388209219) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464460) (lf 7379562416274619760686) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 7969786150348663422988) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161207443) (lf 3309935) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 86871887822876) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 9298239987019668127816) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662547) (lf 1071939182068891670) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546511) (lf 14362632278) (lf 10671546511) (lf 10671546511)) (node (lf 1564861) (lf 131953610063926) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1098963530759962638) (lf 6241755165) (lf 6241755165)) (node (lf 8121147449) (lf 1099005860212703312) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 864791188510081078) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430052551) (lf 9150449838557864919070) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 1071986464089030764) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 3522881) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416605713) (lf 100065222246416) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 9150593962542034059310) (lf 53331750363153) (lf 53331750363153)) (node (lf 1648379043718676526) (lf 747675608838094862) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 954862087519248530) (lf 3391869) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 31339772698647) (lf 98966650126366) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 9150666047623862812768) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664576181) (lf 1107975676206120996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1008911880251736208) (lf 864780749122306076) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4094074925) (lf 138551887888456) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 828747553654112278) (lf 6510288977) (lf 6510288977)) (lf 136905775554745)))) (node (node (node (node (lf 90119) (lf 139104664527069) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 1080953531370700830) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 138554572243056) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 828753601303609382) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 3473695) (lf 13490004103) (lf 13490004103)) (node (lf 130304007577741) (lf 1116998271643877440) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906183) (lf 8855247897879028072492) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145161) (lf 891787498379329544) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175854089) (lf 3408215) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 7379472327789397770256) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368595) (lf 9150485880549023481910) (lf 14564368595) (lf 14564368595)) (node (lf 62129856913489) (lf 8560262105793049591822) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870385950048390) (lf 1080953530431176720) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 136350985551916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638600) (lf 1098963530357309448) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13798705064518622167126) (lf 8781713125362212110384) (lf 13798705064518622167126) (lf 13798705064518622167126)))) (node (node (node (lf 1089541) (lf 8389533761) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 1008900885470511148) (lf 12416589991) (lf 12416589991)) (node (lf 12953575609) (lf 8855247889082935050268) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 1062946279485440048) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932939) (lf 3457325) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 1135019267223158860) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285802504266) (lf 8855446056262632734764) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110016382146554406048989228) (lf 6493893502061884063756) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731940489) (lf 3162467) (lf 9731940489) (lf 9731940489)) (node (lf 16308953267) (lf 9150449830861283524624) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 8855446067257749012544) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107185) (lf 6494001593950499291158) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537312397) (lf 12080144436) (lf 10537312397) (lf 10537312397)) (node (lf 136901614297269) (lf 112162266251316) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728667) (lf 1098963530625744908) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 8560262136579375169606) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 1044936280432230564) (lf 1116988376039227438) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15369609349) (lf 7895981169550786134046) (lf 15369609349) (lf 15369609349)) (node (lf 7986798631) (lf 127553751547984) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3211577) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 1135030259721961539) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 9150449847353957941294) (lf 16040648847) (lf 16040648847)) (node (lf 130307497500845) (lf 7969822179145682452492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465171) (lf 3195253) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 100066027552796) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 8855446073854818779212) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 7305703376888051138596) (lf 2007157) (lf 2007157))) (node (node (lf 12953313437) (lf 16107462768) (lf 12953313437) (lf 12953313437)) (node (lf 1564851) (lf 112163071557696) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 747682760227078164) (lf 16980386013) (lf 16980386013)) (node (lf 8121131113) (lf 9003056061838852423768) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10134610055) (lf 3358995) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 1080963977066709046) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035945575462789254) (lf 9150548917749667250206) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642313) (lf 1108016360619688046) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215908654132681342992) (lf 116557896908816) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396716465226405969936) (lf 9298276001523035996206) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194343) (lf 7969786151448175050766) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 3342721) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 112160789856286) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769417) (lf 96767426125872) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104933028021) (lf 9076590809066900946982) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 319523) (lf 1080953531236483100) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 131955086458956) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1062934734277804054) (lf 843877) (lf 843877)) (lf 136905641238745)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104597278908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 1134996726899245086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575607) (lf 8264852999531353325596) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1044926383417786406) (lf 1990819) (lf 1990819))) (node (node (lf 900799099506311300) (lf 3195173) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 1080973872671359048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270217) (lf 8855301941074556616748) (lf 14564270217) (lf 14564270217)) (node (lf 7449976939) (lf 9002902895471056437256) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 3277145) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174817457) (lf 9150359758868735950864) (lf 16174817457) (lf 16174817457)) (node (lf 14832836821) (lf 9298167919530025418806) (lf 14832836821) (lf 14832836821)) (node (lf 7584194665) (lf 675621313334919188) (lf 7584194665) (lf 7584194665))) (node (node (lf 237595) (lf 1134996725959720976) (lf 237595) (lf 237595)) (node (lf 1515577) (lf 105564793733166) (lf 1515577) (lf 1515577)) (node (lf 1117015867454554312) (lf 698140415009931276) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 13798705064517816729654) (lf 8707755016679445807160) (lf 13798705064517816729654) (lf 13798705064517816729654)))) (node (node (node (lf 1409392645) (lf 8120967233) (lf 1409392645) (lf 1409392645)) (node (lf 15637880999) (lf 1116987276527599660) (lf 15637880999) (lf 15637880999)) (node (lf 12953526449) (lf 9150449837458353291292) (lf 12953526449) (lf 12953526449)) (node (lf 2007269) (lf 101165472284728) (lf 2007269) (lf 2007269))) (node (node (lf 42334217707533) (lf 3457327) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943849737030778894) (lf 1080980466318344259) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249124504285601153036) (lf 7379508373079091216430) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057873069) (lf 6493992581253686394892) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 792713258540826760) (lf 3228009) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 29140480991253) (lf 8855337954478412857360) (lf 29140480991253) (lf 29140480991253)) (node (lf 103366625961301253300994070) (lf 9298239982621621616704) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919587504) (lf 7969786155846221561878) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832607389) (lf 12885450816) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184565) (lf 131953475846196) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510321749) (lf 747682759824424974) (lf 6510321749) (lf 6510321749)) (node (lf 9150697582724241866934) (lf 9076843028238220197958) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 2617319431) (lf 2617319431)) (node (lf 1044936280432214152) (lf 918833285130903604) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 125358554284164) (lf 7527055295275178770462) (lf 125358554284164) (lf 125358554284164)) (node (lf 15638257863) (lf 1044953871208480856) (lf 15638257863) (lf 15638257863))) (node (node (lf 7526974222789667537028) (lf 3391803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715618958) (lf 1135039055815114819) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15973531790) (lf 8855337970971087274030) (lf 15973531790) (lf 15973531790)) (node (lf 8855504637150434525356) (lf 1062926485121794060) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981046450943836164) (lf 3252619) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6936804533563976614036) (lf 116558702215196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270019068054) (lf 9298239989218691383372) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329169461) (lf 828752496758816804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15101075615) (lf 16912769148) (lf 15101075615) (lf 15101075615)) (node (lf 1466523) (lf 131954281152576) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 1044920335634071572) (lf 14832803997) (lf 14832803997)) (lf 66528306077753))) (node (node (node (lf 13355901063) (lf 3162391) (lf 13355901063) (lf 13355901063)) (node (lf 33538124849165) (lf 1135007172595253302) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453641) (lf 9150666011339979096094) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196226605860044872) (lf 630578719991365640) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10671497359) (lf 3457353) (lf 10671497359) (lf 10671497359)) (node (lf 11879702701) (lf 136349106503696) (lf 11879702701) (lf 11879702701)) (node (lf 16309199059) (lf 9150449850652492824628) (lf 16309199059) (lf 16309199059)) (node (lf 1958123) (lf 828740402130911246) (lf 1958123) (lf 1958123))) (node (node (lf 47832447049751) (lf 774708755769425936) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 136350046027806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987498056) (lf 698139315229851656) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104664461525) (lf 8781478938181588418608) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1466531) (lf 1134996726765027356) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 123159530176596) (lf 12953559197) (lf 12953559197)) (node (lf 827427) (lf 792723697592205339) (lf 827427) (lf 827427)) (lf 1121531563521933528)))) (node (node (node (node (lf 1335429) (lf 16510730430) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 810742495423397932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 7379472334386467536924) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1107976778201088038) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3162407) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 954875276826345539) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 8855337969871575646252) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1062924286098538504) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750792) (lf 3391835) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 8855220860888101011472) (lf 1466419) (lf 1466419)) (node (lf 14564368533) (lf 8855355995265201438784) (lf 14564368533) (lf 14564368533)) (node (lf 7584194609) (lf 9002803822876323872788) (lf 7584194609) (lf 7584194609))) (node (node (lf 1302683) (lf 10469531676) (lf 1302683) (lf 1302683)) (node (lf 66524816023605) (lf 117659421818926) (lf 66524816023605) (lf 66524816023605)) (node (lf 778315) (lf 792710508485935116) (lf 778315) (lf 778315)) (node (lf 16712130791) (lf 1107986671322398776) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 12416491657) (lf 864786796906020910) (lf 12416491657) (lf 12416491657)) (node (lf 680003) (lf 8265096193911231774748) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 108862053679174) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017446539126980612) (lf 3244337) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 1080981565829988419) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871693) (lf 7896026214343152943150) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 9002749775282748817420) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 8855401004873196158992) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 8855392028460266979400) (lf 119311441748167) (lf 119311441748167)) (node (lf 132506990739632) (lf 9076626829067826954262) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10551816850382935736334) (lf 13691543628) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499763) (lf 109963377180726) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 972862741193359374) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393817) (lf 1098997064119550032) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 1080962874132160564) (lf 11611234443) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 7896017198347805163550) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 1062977065811017832) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582788) (lf 3375425) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 62125695688749) (lf 86871082516496) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 8265105211006091182126) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 675618014800035854) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 3449251) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 136349911810076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 9298167937122211463254) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104933028083) (lf 1044925280483409956) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15101075601) (lf 774704902311346204) (lf 15101075601) (lf 15101075601)) (node (lf 4362575925) (lf 117661166649416) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 747682760361295894) (lf 6510338135) (lf 6510338135)) (lf 8120901689))) (node (node (node (lf 1188959098322862084) (lf 3391773) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90673421184014633310388236) (lf 918839888039215168) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333810761) (lf 7379481350381815316524) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712016103) (lf 666607517010395144) (lf 16712016103) (lf 16712016103))) (node (node (lf 10671480967) (lf 3490125) (lf 10671480967) (lf 10671480967)) (node (lf 12953460911) (lf 7379400270195359711248) (lf 12953460911) (lf 12953460911)) (node (lf 16309182611) (lf 8265060178308352278580) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 9002839848374808018958) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044239291965446) (lf 864780748316999696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 100067101294636) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043093) (lf 792718755695558664) (lf 136903762043093) (lf 136903762043093)) (node (lf 9298276040563618513108) (lf 8707755012281399296048) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10773132750418740527108) (lf 810734798842003486) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16980091061) (lf 123159664394326) (lf 16980091061) (lf 16980091061)) (node (lf 942187) (lf 90170356006948) (lf 942187) (lf 942187)) (lf 1121531562716496056))))) (node (node (node (node (node (lf 155653) (lf 2072701) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 954849988058832926) (lf 15369347237) (lf 15369347237)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1098968479434702884) (lf 1990885) (lf 1990885))) (node (node (lf 1188989885118226436) (lf 3359007) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 97318390243469) (lf 1008911876090257472) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270279) (lf 7822230229749414133804) (lf 14564270279) (lf 14564270279)) (node (lf 15638241481) (lf 7305739390291907379208) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 3473749) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953460909) (lf 6641602564839673528336) (lf 12953460909) (lf 12953460909)) (node (lf 12544200349672429731860) (lf 9298167918430513791028) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856946257) (lf 1071934784022380558) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 819742003734659206) (lf 954842291477176336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 117659287601196) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930389) (lf 1044920334828765192) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298276040562678857908) (lf 1071953475720052784) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1335435) (lf 8389599329) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 918828892922937388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 7527082315773431414812) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 96767425773616) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3326247) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 1080976068271767619) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 9298077842039919706156) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 8707908112678497615880) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956873) (lf 3408225) (lf 9731956873) (lf 9731956873)) (node (lf 12148170899) (lf 7379517363785671557136) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 8855401031261475225664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7583965233) (lf 1044916484390387732) (lf 7583965233) (lf 7583965233))) (node (node (lf 10478164998020038606868) (lf 11678277678) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1405189058732695604) (lf 100067638165556) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1810635) (lf 1044920335097200652) (lf 1810635) (lf 1810635)) (node (lf 136905775308983) (lf 1071965570347958342) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1155205) (lf 3293443) (lf 1155205) (lf 1155205)) (node (lf 15637815433) (lf 1008901980485607470) (lf 15637815433) (lf 15637815433)) (node (lf 15369576581) (lf 9298167905236374257692) (lf 15369576581) (lf 15369576581)) (node (lf 7449927751) (lf 1098987171132375110) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293082253) (lf 3424567) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015105872015) (lf 1117015863829921888) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040681671) (lf 7896071250339426730030) (lf 16040681671) (lf 16040681671)) (node (lf 132507057627309) (lf 8560081960708442816524) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161436819) (lf 3342703) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740181) (lf 94568469331996) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 8265096220299510841420) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 1098960780235767830) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095703) (lf 14362001475) (lf 12819095703) (lf 12819095703)) (node (lf 1548467) (lf 136351656640566) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 1107970730014720014) (lf 8389369885) (lf 8389369885)) (node (lf 66528440295513) (lf 1108013059601662032) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 10134560903) (lf 3375377) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 918834384642531382) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 8265042151815214858270) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 1099008061853302892) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 25840603750411) (lf 3547567) (lf 25840603750411) (lf 25840603750411)) (node (lf 62126769446957) (lf 105562780467216) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843385361) (lf 9298167915131978907694) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194347) (lf 8560036925811680657422) (lf 16175194347) (lf 16175194347))) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508519) (lf 100066161770526) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526426882121) (lf 9298240000213807661152) (lf 66526426882121) (lf 66526426882121)) (node (lf 134706483601589) (lf 6789194543922755797030) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 123158188507280) (lf 918823944650850332) (lf 123158188507280) (lf 123158188507280)) (node (lf 4094074909) (lf 116561923440716) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 891797948437413910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905775456473)))) (node (node (node (node (lf 155655) (lf 139104664527037) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 1080950779504255006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 138555109113976) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 891803996086911014) (lf 1892515) (lf 1892515))) (node (node (lf 9731907717) (lf 3490079) (lf 9731907717) (lf 9731907717)) (node (lf 130303739076749) (lf 1116998268757762112) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 9297969755648862617644) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712016073) (lf 7969885227341442498568) (lf 16712016073) (lf 16712016073))) (node (node (lf 44531361898505) (lf 3424599) (lf 44531361898505) (lf 44531361898505)) (node (lf 132504104607917) (lf 7527046280379342618640) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704738771155) (lf 8265105215404137693238) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856913457) (lf 9002983963562884136974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 963870386419851398) (lf 1080943082922860560) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 138550008840236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570708) (lf 1107970729612066824) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 13798705064518622167094) (lf 9003074054247129382960) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 872488965) (lf 8389402689) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 1008900880973979692) (lf 11879637129) (lf 11879637129)) (node (lf 12953575601) (lf 7896026204447548293148) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 1071953478740197424) (lf 16443613413) (lf 16443613413))) (node (node (lf 42332338626565) (lf 3506477) (lf 42332338626565) (lf 42332338626565)) (node (lf 91276186993368266130636814) (lf 1135019264605519939) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249052440094493458444) (lf 9150593961442522431532) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 110016824881924623227781164) (lf 639588118269378572) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 97316510998665) (lf 3309923) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929043885775664726162) (lf 9298023783451228373008) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 9150593972437638709312) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192074417) (lf 747680006884605974) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12684861589) (lf 12215148598) (lf 12684861589) (lf 12684861589)) (node (lf 12953526455) (lf 116560312827956) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 1107970729880502284) (lf 1663131) (lf 1663131)) (node (lf 16577781975) (lf 8707836089169320017990) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 1044931881714614408) (lf 1135002774548742190) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125358554317000) (lf 8264916051025648255006) (lf 125358554317000) (lf 125358554317000)) (node (lf 6912794663) (lf 129752774836304) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 3277113) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 1117024659922944112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15973564614) (lf 7822320302841473335342) (lf 15973564614) (lf 15973564614)) (node (lf 139104127393965) (lf 8560117989505461846028) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190509587) (lf 3277173) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 105563585773596) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 9150593979034708475980) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867093) (lf 792723699739787300) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15100797085) (lf 16107044931) (lf 15100797085) (lf 15100797085)) (node (lf 1564843) (lf 116561118134336) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 792718756500865044) (lf 15101304989) (lf 15101304989)) (node (lf 8121131097) (lf 8781713156148537688168) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 1080963973643788342) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 8855446048566051340318) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044900) (lf 1108019659154571380) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731956875) (lf 3260743) (lf 9731956875) (lf 9731956875)) (node (lf 11216124826914795126800) (lf 117657408552976) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461164236816) (lf 8855256909476329340980) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974511) (lf 8560081961807954444302) (lf 1974511) (lf 1974511))) (node (node (lf 30238650327059) (lf 9663963152) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 117658348077086) (lf 65424633159703) (lf 65424633159703)) (node (lf 103972048137830297584173128) (lf 129752774959212) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905641205973) (lf 891803991053746214) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1351843) (lf 1080949679992627228) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 136353133035596) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 1071941933532561430) (lf 876645) (lf 876645)) (lf 136905641238713)))) (node (node (node (node (lf 1106053) (lf 139104060407996) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109418018) (lf 1134993975838007326) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575599) (lf 8855148809891132719132) (lf 12953575599) (lf 12953575599)) (node (lf 1089999768121016482) (lf 1062940781927301158) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 1138699) (lf 3227941) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1080973869248479299) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012041) (lf 7527172396562072010796) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 9076689871766028861448) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398541) (lf 3293529) (lf 44533509398541) (lf 44533509398541)) (node (lf 16174686353) (lf 6715398548333900709904) (lf 16174686353) (lf 16174686353)) (node (lf 134705007239381) (lf 8855337980866691924032) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722695761) (lf 6493992585651732906004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 253979) (lf 1134986279256612880) (lf 253979) (lf 253979)) (node (lf 35737953558581) (lf 109962840309806) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 738675560435449868) (lf 778333) (lf 778333)) (node (lf 16712130803) (lf 972878680488017976) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483134469) (lf 7584096321) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 1116987273641484332) (lf 15637733513) (lf 15637733513)) (node (lf 869299194305118384) (lf 8265042150715703230492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 1044936279022436408) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674757) (lf 3506479) (lf 42334217674757) (lf 42334217674757)) (node (lf 97318524510375) (lf 1117009263874179139) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285802504204) (lf 7896017207143898185774) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127639757) (lf 6789140486433576091660) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1204243) (lf 3260777) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 9150485859658302554128) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 9298276011418640646208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587504) (lf 9002803823975835500566) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 121506572181645) (lf 13422362659) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622837) (lf 136351522422836) (lf 16711622837) (lf 16711622837)) (node (lf 6510321741) (lf 792718756098211854) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 9003074066341757288518) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 954862082686738484) (lf 1400875) (lf 1400875)) (node (lf 125358554316932) (lf 7895990176750040891422) (lf 125358554316932) (lf 125358554316932)) (node (lf 15638257831) (lf 1062968269717995608) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 3473723) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1135043456478969976) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 9150485876150976970798) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 666610815545278478) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981059645083369476) (lf 3277175) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 117658213859356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 9298276018015710412876) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 112434676557187077582389332) (lf 891802891542118436) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12953297041) (lf 16912449603) (lf 12953297041) (lf 12953297041)) (node (lf 1400987) (lf 136352327729216) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 1062934734143586324) (lf 16980353229) (lf 16980353229)) (lf 66528305946681))) (node (node (node (lf 13356032135) (lf 3277079) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 1135007169977540662) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 9298239963929923944478) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860028488) (lf 6493893499862860808200) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11745239183) (lf 3391821) (lf 11745239183) (lf 11745239183)) (node (lf 106114751783085) (lf 138548129792016) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 9298023803242437673012) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 7969822180245194080270) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256632915856606773254) (lf 774698305241579536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 138549069316126) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987481672) (lf 698140414741495816) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 139104664461493) (lf 9002839867066505691184) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351717) (lf 1134992876326379548) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 131955623329876) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 792723704772952100) (lf 876647) (lf 876647)) (lf 1121531563521933496)))) (node (node (node (node (lf 1138823) (lf 2015422) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 864785697394393132) (lf 12282355879) (lf 12282355879)) (node (lf 12819292319) (lf 7895981168451274506268) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 828759092217905179) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3211559) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 963882476215304259) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679563) (lf 7896125292435443646508) (lf 1679563) (lf 1679563)) (node (lf 1071986469458493610) (lf 1098953083654373384) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10035389090457605734408) (lf 3440987) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3691421747) (lf 7084360451406527102992) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 9150503900445091135552) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722499121) (lf 891794095449096212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269907) (lf 10940039198) (lf 1269907) (lf 1269907)) (node (lf 1405158271937331252) (lf 123156980039726) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 680011) (lf 828747552983023628) (lf 680011) (lf 680011)) (node (lf 16712130775) (lf 8707908139066776682552) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 11074084997) (lf 3195139) (lf 11074084997) (lf 11074084997)) (node (lf 15637880997) (lf 864786790463569966) (lf 15637880997) (lf 15637880997)) (node (lf 14295867593) (lf 9150539909450900865052) (lf 14295867593) (lf 14295867593)) (node (lf 7986815079) (lf 972886381565771846) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017453136398098436) (lf 3309873) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403519221903) (lf 1117010363385823299) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906611405) (lf 8264961095818015064110) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823949) (lf 6789194529629104635916) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013707411) (lf 3244397) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 9150666003643397701648) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 8265105225299742343240) (lf 135804250415315) (lf 135804250415315)) (node (lf 1990771) (lf 891795194960723990) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399830) (lf 13690830915) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499755) (lf 112162400469046) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 1044920335231418382) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393785) (lf 1108004263508508752) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 1116991674574110772) (lf 15772000427) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 8855247890182446678046) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 1071984265065775208) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3408193) (lf 1171471) (lf 1171471)) (node (lf 35737416622097) (lf 94567664025616) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 8855401021365870575662) (lf 53331750395921) (lf 53331750395921)) (node (lf 1648379043718709350) (lf 8559964868217642598414) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 117110136348821) (lf 3187075) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 138548935098396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 9150666042126304673878) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641320661) (lf 1062939679261327396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 105563720745104) (lf 783715955829489692) (lf 105563720745104) (lf 105563720745104)) (node (lf 4362575917) (lf 123158724870216) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 792716001010737174) (lf 6510338079) (lf 6510338079)) (lf 66527500640313))) (node (node (node (lf 9740205138888510980100) (lf 3440925) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238059478307651596) (lf 918839882200670272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852041) (lf 7895990184446622285868) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905372803301) (lf 8559955857719852957704) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745222791) (lf 3539277) (lf 11745222791) (lf 11745222791)) (node (lf 11879702673) (lf 8855139796094808195088) (lf 11879702673) (lf 11879702673)) (node (lf 1089988771796639890) (lf 8855355988668131672116) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16040911023) (lf 891790796914212878) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532435) (lf 864770297789153296) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418983) (lf 105564659515436) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 828747552714588168) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298276040563618513076) (lf 9002902917461288992816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10773348923200854310916) (lf 819744752982736926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12684992669) (lf 131955757547606) (lf 12684992669) (lf 12684992669)) (node (lf 876579) (lf 972867689868099620) (lf 876579) (lf 876579)) (lf 1121530463204868280))))) (node (node (node (node (node (lf 286725) (lf 8389566573) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 963857187447791646) (lf 15369412773) (lf 15369412773)) (node (lf 4362592311) (lf 138553498501216) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1107975678689460260) (lf 1876131) (lf 1876131))) (node (node (lf 9731907719) (lf 3408159) (lf 9731907719) (lf 9731907719)) (node (lf 130304007577765) (lf 1080969474624847936) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012103) (lf 7896017206044386557996) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 828737103596027912) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854093) (lf 3539285) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686289) (lf 6715389541134645952528) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 9298239976024551850036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 1098956382189256718) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963857191810515078) (lf 963849490866397200) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762026697) (lf 1062934733338279944) (lf 136903762026697) (lf 136903762026697)) (node (lf 2023543) (lf 8707908134668730171440) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 8389599297) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 954857684640227372) (lf 11879637157) (lf 11879637157)) (node (lf 4362543153) (lf 7896017197248293535772) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 972874286937866288) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3375405) (lf 15944059559947) (lf 15944059559947)) (node (lf 61026049810471) (lf 1117004868713644108) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 8265105209906579554348) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 9003056017858387312648) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015049) (lf 3440993) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308936883) (lf 7379562399781945344016) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 9150548936441364922432) (lf 1761367) (lf 1761367)) (node (lf 111225344864161882050265136) (lf 1062930883168305172) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10478164998020038606860) (lf 11677491246) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719541) (lf 105565196386356) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 1062934733606715404) (lf 1810587) (lf 1810587)) (node (lf 16577880279) (lf 1098987168514834502) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 15637880969) (lf 1080959579020197934) (lf 15637880969) (lf 15637880969)) (node (lf 15369674957) (lf 9298239962830412316700) (lf 15369674957) (lf 15369674957)) (node (lf 7449927719) (lf 1107994370387132486) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479126669) (lf 3522871) (lf 112710479126669) (lf 112710479126669)) (node (lf 131404458746023) (lf 1117015860944044099) (lf 131404458746023) (lf 131404458746023)) (node (lf 13624729743) (lf 8265006131814288850990) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590605) (lf 8707655913298387664908) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 95667980976156) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 8855401037858544992332) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 747687703466000420) (lf 16577880243) (lf 16577880243))) (node (node (lf 855771350710796430) (lf 15033720928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548459) (lf 138550679928886) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 698140415546802196) (lf 15101305045) (lf 15101305045)) (node (lf 66528440295481) (lf 1071986461069115472) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11208302727) (lf 3408145) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131661) (lf 954863182198366262) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 8855337962174994251806) (lf 13490512007) (lf 13490512007)) (node (lf 62129454227529) (lf 1108015261108060268) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 25840603750407) (lf 3162439) (lf 25840603750407) (lf 25840603750407)) (node (lf 62125695672337) (lf 109960827043856) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 9150666020136072118318) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 6789194530728616263694) (lf 16175194347) (lf 16175194347))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 105563719991326) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 9298276029010826690656) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028069) (lf 792724799251415078) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 123158188490896) (lf 918820090991370268) (lf 123158188490896) (lf 123158188490896)) (node (lf 8389107765) (lf 117661435084876) (lf 8389107765) (lf 8389107765)) (node (lf 15101305049) (lf 85222218137622) (lf 15101305049) (lf 15101305049)) (lf 136905775456441)))) (node (node (node (node (lf 286727) (lf 139104597410012) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 1116982328389730334) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 6641539521041959993372) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 91269867634726) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3522847) (lf 13490004101) (lf 13490004101)) (node (lf 6936768500368374268044) (lf 1135012670153392192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147913) (lf 8264961094718503436332) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 8560181037701221892104) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44533509398543) (lf 3539287) (lf 44533509398543) (lf 44533509398543)) (node (lf 132503030833297) (lf 7822194185559232315408) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443416787) (lf 8855401025763917086774) (lf 16443416787) (lf 16443416787)) (node (lf 7584210993) (lf 8707908115977032499214) (lf 7584210993) (lf 7584210993))) (node (node (lf 7896026205551422750854) (lf 1116982327450206224) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 98967723868206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117012018962530504) (lf 698136016963354636) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 13798705064518622036022) (lf 891813886658396216) (lf 13798705064518622036022) (lf 13798705064518622036022)))) (node (node (node (lf 1409359877) (lf 8121098337) (lf 1409359877) (lf 1409359877)) (node (lf 15637815463) (lf 1080958479508570156) (lf 15637815463) (lf 15637815463)) (node (lf 12953559225) (lf 8264961085922410414108) (lf 12953559225) (lf 12953559225)) (node (lf 1941733) (lf 1098975076504469552) (lf 1941733) (lf 1941733))) (node (node (lf 24740957921293) (lf 3359023) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 963886874261880899) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124497688531386380) (lf 9298167914032467279916) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104396091627) (lf 6493920523659648335884) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11879456909) (lf 3178857) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 7527172381168909221904) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 9298167925027583557696) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856689) (lf 6789194535126662774806) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684861581) (lf 12214362166) (lf 12684861581) (lf 12684861581)) (node (lf 16711622839) (lf 117659824472116) (lf 16711622839) (lf 16711622839)) (node (lf 120960373571738) (lf 698140415144149006) (lf 120960373571738) (lf 120960373571738)) (node (lf 16577781943) (lf 8707908146763358076998) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279761125512) (lf 819754099167117364) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 116561924391044) (lf 9150359766565317345310) (lf 116561924391044) (lf 116561924391044)) (node (lf 16040927463) (lf 130852286480464) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 3309881) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 1117024657037197379) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13557612686) (lf 7896107279136445759534) (lf 13557612686) (lf 13557612686)) (node (lf 9298240007368016167116) (lf 8707754992490189996044) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801187861) (lf 3162487) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 109961632350236) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068102) (lf 9298167931624653324364) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727597867061) (lf 8707655926492527198244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12953313425) (lf 16644333688) (lf 12953313425) (lf 12953313425)) (node (lf 1564827) (lf 117660629778496) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 891797948303196180) (lf 14832804045) (lf 14832804045)) (lf 8121131065))) (node (node (node (lf 13355835527) (lf 3277077) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 1116992774085738550) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852103) (lf 9150593953745941037086) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960349040712) (lf 5239505895649074839560) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96216999387271) (lf 3293511) (lf 96216999387271) (lf 96216999387271)) (node (lf 11216124835161333678096) (lf 123154966773776) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 7822284277342989189172) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 8707655914397899292686) (lf 16175194287) (lf 16175194287))) (node (node (lf 47830836371475) (lf 10939924496) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 123155906297886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691900407449987498068) (lf 698134917183275016) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905641205941) (lf 828759093828583472) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1368227) (lf 1116982328255512604) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 138552156323916) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 1107970730551590934) (lf 942181) (lf 942181)) (lf 136905641107641)))) (node (node (node (node (lf 1138821) (lf 1139544861982818492) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 783720904101576748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575583) (lf 9150296715071022415900) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1071947981182058534) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3260709) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1117002669690388552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 7822320301741961707564) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 972852292208951304) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 3342681) (lf 44533509398537) (lf 44533509398537)) (node (lf 132504104607889) (lf 7084333429808762830864) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510599237781) (lf 7822338327135587500096) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722695729) (lf 738671708118220820) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 221203) (lf 10469269532) (lf 221203) (lf 221203)) (node (lf 66524279136309) (lf 112161863598126) (lf 66524279136309) (lf 66524279136309)) (node (lf 761931) (lf 747682759690207244) (lf 761931) (lf 761931)) (node (lf 136905775538391) (lf 1044936275599687736) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 2483200005) (lf 1729450434685173824) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 1135001675037114412) (lf 12416589989) (lf 12416589989)) (node (lf 581699) (lf 7896125283639350624284) (lf 581699) (lf 581699)) (node (lf 1876133) (lf 1062950677531951160) (lf 1876133) (lf 1876133))) (node (node (lf 42334217805837) (lf 3178801) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510351) (lf 1135023662652096579) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906480331) (lf 8264952088618760306734) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639725) (lf 7305649320498383061004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 8855355968876922372112) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 7822338331533634011208) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507124990128) (lf 9076590800270807924758) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8117414155484147122316) (lf 13423108168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711688377) (lf 138550545711156) (lf 16711688377) (lf 16711688377)) (node (lf 8389402717) (lf 891797947900542990) (lf 8389402717) (lf 8389402717)) (node (lf 8121147509) (lf 1044953867785797712) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 1543626759) (lf 3293449) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 963869282075697204) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 8264925058224903012382) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1071975468972752984) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582794) (lf 3506491) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622125) (lf 1135043453861691459) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418185) (lf 8265060175009817395246) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 8559955861018387841038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 3309943) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 123155772080156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 9298167936022699835476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 112434676557187077582389300) (lf 8707755005684329529380) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15100780689) (lf 734173611149213724) (lf 15100780689) (lf 15100780689)) (node (lf 855787295240175770) (lf 138551351017536) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832738461) (lf 1071941933398343700) (lf 14832738461) (lf 14832738461)) (lf 8121032793))) (node (node (node (lf 1122313) (lf 3326231) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 900825489529700416) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964745) (lf 6715398563727063498796) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145191) (lf 639585919246123016) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671480971) (lf 3440973) (lf 10671480971) (lf 10671480971)) (node (lf 97318524526737) (lf 6346382602065745772560) (lf 97318524526737) (lf 97318524526737)) (node (lf 16309215443) (lf 7527172400960118521908) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 8560117990604973473806) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777031044682629126) (lf 783715955024183312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 738675560167014408) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664330421) (lf 9076626843361478115376) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29140078338053) (lf 774708756708950046) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058221) (lf 136353669906516) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 792723702625468452) (lf 942183) (lf 942183)) (lf 1121531563521802424)))) (node (node (node (node (lf 1204359) (lf 1949886) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 864785690951942188) (lf 11745419399) (lf 11745419399)) (node (lf 1564855) (lf 8264916049926136627228) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 828759098861748272) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3227943) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 1008918477656555596) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 8265060173910305767468) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1107960283043332104) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3539291) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691405331) (lf 7527082309176361648144) (lf 3691405331) (lf 3691405331)) (node (lf 16443482325) (lf 8855392024062220468288) (lf 16443482325) (lf 16443482325)) (node (lf 7584161873) (lf 8560181044298291658772) (lf 7584161873) (lf 7584161873))) (node (node (lf 1269899) (lf 10603749406) (lf 1269899) (lf 1269899)) (node (lf 11511308769138242404404) (lf 131953073193006) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1007699) (lf 891797947766325260) (lf 1007699) (lf 1007699)) (node (lf 16712130743) (lf 972886377069412422) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 15637717129) (lf 900815593925050414) (lf 15637717129) (lf 15637717129)) (node (lf 15369609417) (lf 9150548916650155622428) (lf 15369609417) (lf 15369609417)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 3391797) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 1135024762163740739) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738445) (lf 8855256906177794457646) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823917) (lf 7305703363693911605260) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 3162479) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 9298239956233342550032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 9150548940839411433544) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913395) (lf 1044917583902015510) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399822) (lf 14228414548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 417835) (lf 117659958689846) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1062934733740933134) (lf 6241820701) (lf 6241820701)) (node (lf 8121147497) (lf 1062977062656868432) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4764917767) (lf 3162383) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 1116991671687995444) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 8264961087021922041886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1099005862830047336) (lf 16577781927) (lf 16577781927))) (node (node (lf 25839664226315) (lf 3473729) (lf 25839664226315) (lf 25839664226315)) (node (lf 62126769446959) (lf 95667175669776) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418129) (lf 9150548926545760272430) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503521126143666995246) (lf 738668409583337486) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 810733704834072708) (lf 3219847) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 94568603549726) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 9298239994716249522262) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641320629) (lf 1071946878650286116) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 123155906789520) (lf 783712101566103580) (lf 123155906789520) (lf 123155906789520)) (node (lf 4362575901) (lf 131954818023496) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 792718756635082774) (lf 6376054815) (lf 6376054815)) (lf 136905775554793))) (node (node (node (lf 9740205138888510980100) (lf 3473693) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238057828838834188) (lf 954868679756505152) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 8264925065921484406828) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 738665111048454152) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745353871) (lf 3244369) (lf 11745353871) (lf 11745353871)) (node (lf 16174686383) (lf 9150287701274697891856) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 1958063) (lf 972855590743834638) (lf 1958063) (lf 1958063))) (node (node (lf 118209782145171) (lf 900809545336029200) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418967) (lf 109962706092076) (lf 135801968418967) (lf 135801968418967)) (node (lf 136904298930391) (lf 891797947497889800) (lf 136904298930391) (lf 136904298930391)) (node (lf 9298276040563618382004) (lf 972874282441506864) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10773348927598900822020) (lf 864780749256523806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091053) (lf 136353804124246) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1044925283906158628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1024123))))))
set_option maxRecDepth 524288 in
private def p36240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421284bc06320d5425603f88939126257c428509392a622ea848c66f042e423e471892ea11b257445b5085a0fa421403f508b886e1174844c07f210f239c842c95d109d240e4ad8902a107124c840c03f08a541fe30a87450b5d41f621b81eb1136239c10c878908bd41ee248868ea0f3012422950778782236c4b488d0a0eb2574473507383d207f2838c7430b5d41be19b861d006e07fa836c3a111362574464506b84b2027c08050698eee204a833c13b02c14196211881e81af035c00b80daa0c7137408c50618f62207282fc4191e2541763b987610c29165e20c881d0cae0fd42e584b5902a1a5479e44af895e165c25a505b8832207a29ac53520b3211c444501790463012621c82318853e966018c0710562f427bcc5d510293d1625186f3103e0f3434e4f3d902620543a0862d0c29058e0b1801902d13ce6024844e907f004c41f883c9e271e5440e4efd884220825ecc6290899210e386863b0ce506ce30e81fc801f044c02880550366003c79e4079883e206a007c1b317b20444089807900a2014c027804d1e623b6c7969017201e08bc79f822704563ca479c87d9001e132c7a1438b8a3a1632007cf3f0c76187479c8103001e00043388931126a20fc4218893119a07fc0fe83a3065e0cdc19c826504ea10947898f451e820c6402485230c66115422986c1090a1e143c187990ff50e061c58553064613c40b2437b8a8211aa0d9c111022601e4081805300aa013c026800f000206cc77e8f791c763db40e182b903de3b8c080822f002e008c2528fa120ae3e9432d822506ea0e141c0837b044e3e3c7d483d71eaa18f43e3861d0ce224c441f889303fe0cbc19b8f1d035a057a82bc6db0999415617d81e4a0a7143c7dec51f0b5d3e6e27f84529ecf18ec38486729dc7027c15f810090772324466883b1086253c49a82b78f2217bc33841b397b2044408980790206014c027804d03663d9c7078ee31f36070c15a818d030e106c15b814102860f5c26384311e1216ba7cdc1c31c1e15342a48463098e132c5dd85af1e12104c4104f0983ca17340ee4f078a2616ba781c32b07ad06ce026866103663c062a18ed5890a11aa15ac1c320a604020d9c1b3009a3e6c113822f056a0e141ba811300f2040c027800f00023c0c7de8ef31e123c0476f863d0c3a19c4498883f112607fc1978339066e3c1c76a813b1e0940c602481649f7b070c0808023030e118c3fd8be09f37087415a4f058092148c0b24f039e063e547cb87c51f353c0e7818fb70f923f12781c7dd0f8e3ef277fc33b1ec10ad60d981ef17b2044c03c80a5009e013480782b905760ad4117822704560bfc1798db91de63c147808edf17762f0c5bd870301663c0c5de8485096e110477f80a3206200a409d8ed4a0a7008c0c341b38226013c0888ee9009a06cc80783850702132c41041b3843a06ca81fc00d000240fc1d041b38222044c03c804f009a06ca828c13b0315413e49a904d928223325ecc1110226014402a8bd91e7a0d7c0288053009e01347988f2d202e403a5ecc35f0222044c081805300aa013c0268bd91dfa3de47b682b92071412e0f6804b0051410e27885aea0630cdc818503f82aa41044655031801e000431d87dd0c3a40fa5ecc35f0226040c029804f009a2f6480790391dc52f661af8111022601e40818053009e01345ec8f671dc6070c0c684c720620bd482150498c5e12f422650478c5e12f422a50458b9e16ba5ecc35f0222044c03c804f009a003c000866103660aec15c82f3045e089c1158f051de63c0476f863b0c3a2f640c5846b0276121476a8eff066e1f7481f4bd988c613445bf849d01662f620d9c1031dd238940e182bf058a063481184c70a920f5c82185af03660fc40ee50438a92118c5bf80af01662d3c5ec81990bae16ba820c95f10d924fe4ae893e9b8337042d7503f8ce207fc81ed037126140ee31b804b08a140e60e181850046040281bc95f112540d62938570a0671d043d950319c1e3b8c0e184c703ca07740c685cd0a9216ba817c13d07ad40b6023835102c940ae0cf80a2a04f25044895017a04e3b6a442d017110940a6112865b0cbe2082813c2b91e5940960f78224a04705040c250218e8e185280fc13b030940765b381cd1699406e12c82f305a1406624e84d0a02f25a449150158c1e1df2809c1d303b22d0a808c6ff103d403e0f78661044921764a9885c90df2504437493d92a624f2806c923121325a4484490d90f62492454c9651151211e423890c9ffb0fc47fe500b9182256c43e5009876e1a343fd500785d20b7c58c50058d2a1b42801c25905994006328868e928f189c3be860b0d1d212642489469fff07c40f983d69ffb096414a4fe99fd22ccc1718c9a9ff7212443481189ff3237443dc96510f53fde10083f7051d3fd646e88bf92ca22fa4bfc97f00513fce3a0877e9fe313bc29a4fef8d4609f27f6c25907ee0f5a7f5c1930b8a06927f4c2e505d22c2a7f3c4fd0b5d3f961fb8201052d3f8e204840719713f8618e83709fbf18cc22948e392ba226a426c84d11c524ae41d892b0bfd22ce4a488b2915f25a4457496392ca258a7eec8db1fb725a4442488d925222327ecc3f70521212e42588809faf064c05781a71fab046443d896510cd3f4e0c985b907be06927e8c69d07aa16ba7e7c4a30999) (ReplayFast.packedGroup 6 0x46568c290aaa3272f845d0868b05be30228c8c65503de0894117823305363d348c58f52a31f19540f78233070a3d4c112918d845e0a6c7a6918b8e36462621382eea30f01548c2916b00fd4616015802f1e2e146c31491838922114a8c0c1eb06c6427684e8082a2fb070c76f50339eb240cc3ed8f5322fa45fe1198f46a2fb45cc7aa517b853e085a889c38522263ca28bcc43703d6193410c845f06be149c3d950ada15a117a8bbcf551eb201547b190ad22d945d64779143042d40ce7aa8f5d20663d1c8b9c05522e3020c8b5c85922d3236447890a6a06708cc819515f85923d7a819cf5500aa3d647a9808310b22364478916d1ec6215c49088bd0caa07bc03b90331dbe457c7948385044a08bc14d82c91e9a3d7c8b5870702420bb41388eb8a0673d5402a8f591ea6020c42c88d911e245b47b189170caa07bc03b80dd22d23ca41c28225045e0b1c7a6916b206604ca8b7c1ab0082419a819c3850caa07bc314804508a6114427f85cf017e15c401485270276050c29287df206545b621b86490a52117a8b5c65503de0e1411282c7166a1a2438d8b32a2d33d5402a8f590106216446c88f122bf10dc889c52b08b53db67ae804d222639fc034806500ce018c7aa8f291e8e3db476f915f08ea3d6488f8f610f963d1c0f58f6d22ce09047a6829f0e2e445e88b8216a2cf3db47a38f291ea60d8c8ae9104a2cb1cfc3c85163826e05d28afd15f1eb2447c7b090dd12ba24bc338866f0fa61c5c7a9916184823d328afc4370a56117c4778921126e456e3eb8670a227040c889846d08f212047aa8f5900ea01cc0378f471e523b7c08581051d72455c7b091531e2e45643e58f530c823d647ae915b0fd23d8c88c915d8e26445e88b88a4a2b73d847a68f5d002a0074389880718123034184880f0baa03528acc3630fa60cec8369104a2af0054319913f8a32114a889cf5d02060134889807500de3d1c76f8641020a3ae48ab8f17005e44fc0405157802a007c00e8dfb0356034c25c84bf21ae0582889d1131eaa18fc026912d01014556473895d109e02028a9c1ab22a5444e7aa80770cc6005400f802f22223c5c0d591531eb212648aa815f076a444c5f051558c7e10dc331804d1ea61f7486f892f12ba239c22f852b1e5201c41275153802a007c8a8c51b02c1453e3e58f60a27f216446c8939227d0a26144828307ad45361bc85450312071440f914b8cae1f2c8778f60a293236447851478a3a0d3c0b25145826e3c5a8a1c921114545063df8f62a27f1c4c337513b802a007430c913aa27b44dc89dcf5d22730a2c26080d4a26f1864338453f8a7e16ba004c671214a41d4497400780e23d1c0398f550c9a01ac76f80030002001c004829f2202085c0dc88a511b223c422f85270a52062489ac3791ec544ce2368083226300bc78b813b222200ac6fd8103035605842888521087a034c04e85ae8bfb17f42fa90b78542085a163c221093218a41178e7f08da121c2488f55058e42dc7af512fa1d23ca285bcf5500aa44bc0408083005600bc8888f17035642da897c64500aa44b642c88d911e24292894c33b02a90b1e73f8f5900aa3d340f78dfb05920b041638edf0216020c42c885711b2248447888cf225614ac2948f291ec644a43a087471ec20f5c3ea8427074a0cbc19d8f17009206b43bf512b886e116a894c6f50c2942de7a6810302163b7c85b82c909721332893c43711da116a840c489210144962788552a2471d04890c6330c29447e3198519210544760288179000a020288dc1ab216d44661b69104a22f236449c866ca22b10cc0ee51138fba1f447a9834f1ec14446018802d1d7143a621b845f02ee43a4476510f8a562f6a886c6490a5e117a885d0df00aa24dc04091099242215a1c7c65d00d211aa1c6c38d07960e3a883c057012e004a837c1e920dd44160f590f0a20707ac1b28219211e19ca880c1eb053e085c07490ff913e43f64a98860a1f7182c87cc54308d543de00c8015030943d610b90f3a1360202878c64100ba0862877c7410fc61eca876c1eb026e0d8c10c90eb82f22284874c94110e90d763ce879f03110d661ae83c506b1439e231854ea1cb1bb440c501188424042646c3e107b60f74646418d883e20720c4c18d003e0622871c79f00f11e1624e84ce8eff04ec0af46d98f0a18143bf46d58db2180c36a50e18786207a455c9491155348e3a787511a45028626984cd0142040286fc63f0ce1437647390a6a1b7095c15850d98c6e083286bc5110b5d435604c80d0a1a71d043be50cf8e8218cc3be50cd88360e1a861d0c3219e43347db50d18276061a867d0c31f2d43363ea8fc29e171f64785504fa09e0e92865c0b31871432646c8938a18f2574862c8e721493db631f86411ed907f60f4803504ea07f2861d0c31f761f4c7ca50c38fba1f447cc50c1813204027c2c09901a93e0e7ff83d70e8e0cb27c0c7410f011c0e7c18f850e063e0285fc1ef217b197c11250bb8b8e172422a48c592b6231285cc2910532096c06950b78132034a85ac19f0332034a859c4f30e910d161a2815ea16307c412d8028a15f4294856d087010542ae02a908aa1530d9410c50a78c9a429621b845ca1470124292494d912e25044a650a186460f5a84fc1ef0cb6185284ec2192137238c4275099828614fc27e508588e6)) (q (ReplayFast.packedGroup 6 0x47228c9c29b06be08928c8c42707451d5e2f590af0be61d547a380530106215c49088a3042e47048c88f530a9a46047944755845e3d348c385ed0bd6185c3aa90af0eae3d648d38857124222f446781ef0ca6471c8c9918905361f6c112835f0745471e30b90af0ca646c28dec37d07060f5a3abc653091611ac34785430e021ca47948f5f00a2020c42b87570db946562f590aaa15f3d5402a85eb215d41f62f591948eab185c2f985eb1eba187c7b08755090e41f47ac91bd1ec6472c02991c71e8d473642a91a6a397020c42b89211146471c7a391c98432085c1b291c11ea5471e1198f530f922f828dec653090e11ac3478f5d0a9a3ca4028808310b223644a291791e8e46048de8f52a2f307bc11791230dce1cda83ec4870a32114c5ec8045093a130c2e485928eab17ac7aa80550eaa19543288f471ec645dc8c2849100fe213c4ae907d17c11d5602a8f5d0c3e3d842f885eb238e3d648d3885911b223c48b68f630e8217c42f5885910ae236449088f11146117c8bc85270a561d547a351c780aa4614248851900fe216446c88f108be4666293858ea06723644ac494b9242255a4a1c7db15e5000e00180ea8eaf24844a145fd8a460d3c3c045f792961d5a141c041025e06ac04d828301a10bae7ad85f70c4a0bac8198f590bfa1ed48cc8f530fda3d841198f4700a6020c42c88d9122e46ba8ccc5fd0f6a40cc7ac8625234e216442b88d91242245c45191991e8e07ac02991af1ec21f7c8df8f62a35f194c81ac48708d646ac81a5199a332404480751ab89fe46ba8ccc5fd234e215c49088cf0f6a0d7c8cc479383de469c42b8921117a194c31291ab217a0a6c117868d1e9a11ac213879705de1e4c30a51c5853e470e7af84cb1dbd46fe32590a8a34f020c00080848bfb194c31291a71e8e014c041885910ae236449089451146121c34787010e521cbc7af8f4d0c8e17f415086dea34f461c81991a6a363121c34751a1884e0e92819c653091611ac2a185411e523d8c028808310ae248446790330f6a1fc47a98367233242b61c68bbaa0671894872868e85d717dc7ad82eb1e8e3d54326903300aa10dc31291a11ea641e4015802f2222461478b8f5922ee130422a84ff236242b48ddc5270a56414479451b180aa0d7c1bc91a31e52229429588d9236146867aa864d00aa10dc8c08f2920f200bc78b813b0106216442b88d9124223c4451845f2346467e293919d86be062a175c5f71eb6467c8c3865503de3d5402a8625233a3d64041885910ae236449088f1117a45b47b187df2226089411786890d1a0a6c7a6842705d60bbc132870f1ebe1a5436986d10baa204c1fa8bc8a33b3d548c287e52339467e7ad91871eb619540f78f5500aa17dc3128077233e3d64041885910ae236449088f1117a444c112822f058e0a6c7a691890d1d444e8b68f63086e444a8cfcf5b0caa07bc2fb8f5500aa18948c2807f10ae248445e919f06be0894117829b1e9a41ec8c4c7012311467e7aa8055230a01fc42b8921119e40cc8c78bc4a32f108440f518fa31e0e8a8c9c72f232d463e117821d23263d32819cf550c4a40cc7a982331e8e41e4015802f2222461478b8f590982115429191baa0f31934855503380aa1f6c7ac918500fe216446c88f1234201543ed8f59230a01fc42b8921117a233c3da862503de19541ce835f07320894117829b1e9a0bbc380907a8f271a543878f5e873b0e748cf47558f660e1479445f79eb63d74819918f1eb21e4c7a380530bee3d4c041885112be252c8df86e10fce1fb47b18f610e7e201c3aa84ff0a0241e478b46e190b223644a2848704861b847a651b7a36e0a847af46e18ca618a4370868ea37f216446c8945090e194c8df51c1a36e3d7c12182a11e9946fe3da86290d1e46f612186e11e9946ee3e68f608dc31c043768f5f0d260a8437051b98432084c3238f5f236f132c76f829f2353090c7a645f780a6463c7ac86530106214442b895f1242252c45188cf0fb646dc2fb836306ca3ca47b1854d235117de0f58219074217dc3258f630fbe3d84403833b0eaa3c5c27f9079890e18a483c51b7a31e469e7ac87db234d46d61b19191236715347944793a30e1e4c7ae51b1922e15c28d7c50120f23c5a8d6c87b110d464632991a88f2746442438be1045e1a247a6871b17bd1e3e3c985f70f1d46ae32987a52353121c23551a7890e2f828c8d18f0fb63d628c7c653091611ac2a185411e523d8c028808310ae248445188cf231e3d1c0f5864b06da08628c7c653091611ac2a08f630a863ca48c78367230d463e329848b08d615047b1918f2332461a8c7c7c3230f08cc7a950339eba3d6c7aa843700aa40cc8c2807f10b2215c46c892111e2228c8c8835f23463d1c8c38f5306ee0dd47b1910d1e51461e7ad8055230a01fc42b8921114646441af91a31e8e461c467885911b223c421b918f1e5244347b1839d845e0e747a651838092460a1cec7b50f9e109c7b0839d0c4e1d0419791a58a321e028c7c055230a01fc42b8921114646441af91a31e8e22f48c7919ca34707ac3268218a32301548c2807f10ae248445e885911b223c48c891a1a14e3d1a8cfc7c31ec5461e8c29187233b3d8c8cdc6492155461e8c38f4700aa461403f8857124222f4467919106be0ddc7a99199874608bc8cbc4271e99) (q (ReplayFast.packedGroup 6 0x45b4294864911de24844ab878aa35f014c1178f46a30f07ac8df515f8c5246ba67cccc3058e1ed4341868d0cf608bc7a381eb00a633e47aa846b21ea449c040885910ae23644908917114608643258f630fca1f7c7ac91af1ec1449e8f29110a1eb0d941b191b31ec533e6661822f1e8e014c163868d0d0633e476f810521ba3ae44ae884f21ea3d8c8f488a511b223c43ab8f59230a43ca87ac0530fbe3d84040802b08a2130425f8f5d101e201c5f14cf9845e3d1c67c911123a933e61178f470c9a014c0f591d70206014c86090a711de248445191a306c6070c7944cc39e9a042c76f82c70206330c3f382331ec63d1c029918721e9330e163868d0d123d340888eb902163b7c08180771ea609246618cf91ec6449c87acf550996206267cc077049207bc33d868d0d121f943ef8f591ec233e411290f50f4a11ac7aa4cf99ea602647a682c5059210d47af81af07de0fc43878cf901a20cec8e550f583de08943d28385221e3ca2661c4271a2a0b84387915f1985116e09b8178858f040c163845b00a60144027800f1e8e3ca476f8eb903864304370c2c50592208222dc2c71ec6040c3708f4708b63ae488881051dbe479c79490f30c9607ac10b91bb0431116e3708f4708b63d541638f6323ca43d476f810b1e9a43cc8f4c64b03d608641b282431ea543d622d8f5523ca0b1c7b186e11e8e192c0f5810323d23ca40e190c1053643d28e0c653238147a68f291e78c9607ac1b690f30431145e2f385170b2547966fd802b005e3c5c314848723c7114422984bf0972435a370c6e123b9470624590f88dc3116c7aa91c10dc23ae28a4c629008a121c2288453097e452401451c1822247028eecedf021647028ecc6c50e6d471e27c8552a2d7183401447bb80aa429a22dc055058e3d8c8b58f47236a3ca422d802b005e44448c28f171eb206ac8b6852920ce239c27f852312ba3d8448887bb0ae146ee1af829b207146d621b836d221a468c8c7d14311dd116e1638f6300aa116c040518783d619248c3445b90b22364478845aa30f116c47789211146468c10b835f06da0a6c81c8f28a2d70b1c7b1822f224f07bc02a8dfb1e9a042c0888edf1d72026422d88e712ba213c893802b005e3c5c899c793005212fc25c813f0b5d449e02a808088b7192485242c7858e08bc7a382431ea6116c7aa91dd2369116e163865108b6189439782431ea608bc7a380530d1e45ac8c38005230a44cc8938f58a30f014c04042c788b63d340888eb9058e3d54897c625008a121c889c4c108a11b866fd91c6858f116c1ce82c7225d0e760888eb9005e3c5c2608792858f461c0f7805508ae044475c810b1dbe116c312865100ee37ec1ce8f590102216446c88f1222608941639176873b015404081ef00aa10dc328885911b223c41ce822505923d7c322845c873b215c49088cf06be0e748c7445b9eba116c7a391bb1eaa477437091d8a3bb19446fd802b222218a4243846b23ba11428f0c4bf23bf12e42d746e180a646d43708f52a36b014c04088571242228c8da805303d6194410c86471ebe1cb48d8c629236147668dd8f550ca237ec7a681111d7247640178f17090e1e4c23591dd897e12e48edc5470b5d47668dd8f5508b63d1c0298f5d23a61b863708080a3a701dc1245127a24e3ca28e8c1c3218146ee22d8f4700a644bc7a682431ea645ac8dd8f590102001489391d11e51449e02983630a5605e443a8941224d47460178f17222206ac015913120ce2f8429187d51ec146ee22d91d11e8d44be7a3864d086e014c0f5810300ee0b54085811104923b7c75c91d11eb2474c8ea8005005e3c5c8dd845f11de248445182170536430481c81b9225d475e14d821722d345a445251d580a645528e9c64d086e0d7c1bc91a31e52229429588d911e2117a8e8c053239f46148aad155214d472e0208f16a39318a4248909c88b7116c7aa8dfb045e3d3408581111dbe3ae48e3c629090e45da1bdc65109160dea88dc64521491e4e02081030216446c76f445b820637ec1178f4d0216044476f8eb90f26116c33f868b22ed46360d5804101a545de04c81ef008a11442298029097e12e48a4c4f50b5d116e02a80771eb202641198f5308ae10dc0f786510c5201143478029058e04d411290c106be0e140dc8f2902ea14ac43b914908b51e4e6fd87930cfe1a2c84ec04508a2114c83ec4bf0972350628585ae8f2708bc7a682331ea63d743c986270d0a3d843e7871b1a811e4e328907a8eab0fd440842eb9eb60bac2f985ef0bd61d543da87931ec641f47a38053213a3d4c3f891770ca6020c42c88d9090e2564896509d80a60d9484e507d8f261d5483e8f55234e216446c8959231a3d8a8e0c22f1e99463632a87b50bde17ac346912d88d6149c3c550a9896e16ba83ec7931ec641f47ac8757206b421c8d347938eaa1ed430b86510fca1f7c7ac8f61234e216446c89170f2640d47aa47938eaa469c2f590a91eba1e4c7a3805322591e4e3f38f53234e216446c88f10f263d5402a90a4a15f1e5430a50a98eaa1ed42f985ef0bd6187c7b087eb0fbe1fb47ac8f631ea6469c42c885711b224844788959114622f43ab8f55090e42bc7a38053215142be32a846b0a4e1e441af918d201d1d5e02a916c8eab17cc2f590af0eae3d8c3aa8f4700a6020c42b89211146) (ReplayFast.packedGroup 6 0x46a40418f5902160a7c31491a710a2216442b895f11b2248449d8917114622f416385f50bd6191c7af848708a2250c22984a70e021ca427f82ef1eba1aa4413882d0ae9020e8d4848b03d6194c085829f0106215c49088a3058e084c325864706be3d8c7af85410f661bb4111c6050d1d0226039806900ea3d1c73f8f53003a0054026806f1dbe022479482230c963d8c3238f5f00421e5432986f30d061852111c2230f6a0d8c0f591810432040c082889b11423ae44ae8941109e232443a808107460014017842502ea3c5c0dc8629090e114425f81ab0bd2078a111d185129502267a38f531e520d8c0448f4d0446191c7af872d1287194c8d8422386c602247a681eb0ca6460410c8103020a226c75c895d109e02040178f170c52121c0d5868f06120342044c1eb02160a7c8d3909b0425001e0198f5b0112091c003421f8a36420a003cf5b0066088c7aa821f1e8e193473f8089009a250c7ac91a900d63b7c026810b000e43cc1634943a39e3d52163c1eb22f5088e10f8f291eaa3d1c3268e7f0112013400a801f04463d6429582c6892f033c0b042c7886e117c473895d109e02048d38005005e444408190e91e2e06e40d591b302bd088e7aa821f1e8e39fc02691ce843f08cc044cf55086e01347a9821f00ca019c7948f470c9a02241118f590a56450a111cf471e521f948da8f628113019c7a3864d03d63d4c0328f2906c6018c76f8437009a0b1c7ac852b0446117c04488ef11da24844a088a310ea086c0bd80e312850b1e033806300ca125c111cf471ea63ca41b18edf177609147a6829f23ea2e5210fcf531eaa013400a8e7f043e3d641118f4722d23ca40358edf136a1ed41638103020a437475c895d109e2324040802f1e2e06ac8df877f084a0cbc1d242c79eaa0b1c73f49b5809a3d4c73f821f1eb23d1c8b48f29002a00744da810322aa00bc8888f1722de06ac29180d31ec210f43ea8be0a2d314ac8b449b59cfe3d1c163c04d22e1088e73f82c71eaa39fc10f8f5900e23ca42958f53002a007c111802f22223c5c0d5816109fe148c7b087d52399088e7aa8e7f043e3d640388f290a560134111807c843f013410f8071239e3d1a4a5c7e51ec643cc8c3421fa30a3d4c21b804d1e5247747a3821f0f6a1f943f58f631ec219242978367221a1cfc4a5421f9e52005400f821f058e146c0b08491136947fe31291fd8d2a1ca436949b595ce075c2c9421fa30a013410f82c700f9087e21b804d10a22164427895f11b2257441e88f110e644347b18491043d088e42c88d911e244aa10fcf17026e01b476f8655009a26d48fb80130e82088c10f87b3172a149c0728176a2d310dc8b451f98c4e1d043c0877b0f660c8c1fd8352a3bb020484d825ea39b15c44898941239945a63269143a3d2097a163c06d23b9097e1b191a280673d6c1638e7f0066097c247810302fd42b611a8f4700ba192c8764a978076024a12fc033058e39fc7ad82471eaa3d4c12f8f29020608d41228f471e9a2a5c7dec49501252a5e326806103d6040c00b801900723ae40838edf038604040c290a705360d7c8a188ee84bf017c21b8103046a3d1c32683632346229446c88f108be14ac7ac849702ff00fc0494033858e39fc7ad8033048e3d4c12f8653091e11ac3418235048a3d1c7a690f5152e15347b1864b02fe00ec04981eb0256049475c8edf012e0a7c02c821b1a1743fc075417f8a9237ec57389b723ee2eec046817f005242042528fbc952f08d454b8bba99ab461c39f87912066229254bc7a50719097e12f82471ea5097e329848f08d642b42a68f6323823d643e48b35091e194c235854d1ec647047ac87c9152e37ec11a8245011a3d1c7a683651a1605fc095812500523b7c252829f0146097c66a50ad848e123c7a990ad1eb21f6c5f050ad891e0dec7948f531ec60d9c11a90ac80670b1c73f8f5b0066091c3468f5523f208d47a38f5322d23d6434486830cf6091467c8f630fbe3d347a9842715ce26dc5ef91f70e1e1c6c5e48f5f1eba073c34a901f0f32185267cc06119f145a63f28f63046a3d1c0309169230d47e634691f8a3f70fc414751f99e523d4c7aa82351e8e0d8c5dd838d0fca1e948878f58a3ef3c5c7a98f6106b20cec5d440339eb60b1c73f8247006544d62938529226a062a8f8c2711eb947a68c7845e80673d548f491f100663ca28a1d143043547ae2d4854e80673d4c11a82451e8e47ac75c8ae71e9a00cc0928ede8067193403081eb086e0a7c04b82172202227445281b912be236441e88f108be149c86881871e2e04d40198012a3e347c47aa51f5a19a106c1e882caa3e7096414951f180be3d4c21b8235048a3d1c0f5864d06c6086445288d911e2117c293852b1eb2125c5738f4d1ea616440ed8427179147be8608edea3db085c177908da11a226a8f4cf5323d247ae24b809112863d628f4c12b15cd479e01c91e58256024a175c95d10e50b1e7ad82c705d5475e1b18218a3ab130422a5113808a444a8e5c5f10bde17ac297910d06ce252e477894b0f2146ce1d881dca35f15141bc8188a2bf0d3c28e878099f345b48c7918699873d8439f878c858f0b1c3da8cc3235e33e47a987f10fce1fb47ac8f631ec21cfc8d9915f1ea946fe02081ab20ce079c8ddc5c70bd1457e893808110b2236448b915ea367)))) (q (q (ReplayFast.packedGroup 6 0x2574464919085ff3d4c7ad80071eb218a423684771cfe00fc22884a708a608d47a3856f1e52173c3da87df05fe14446fd908c85ff3d347a984271ec2018478b8525067613c427a83a5119a2504450919d234502267a980830f6a3d547ad87e50fd6022473f82ff048a3d3217fcf5b0fd63d843f28f630f6a001c236839f05fe3d1a1cfc4270e7e19240308365230e229444d88d912ba25644648791073e149c297832f06763ca478b803b152e43440e4877e85ff08d47ad40899ec23d8c7a9800708da3d6c02a91850c52054478b833b01123d3446582ff1e8d232e1b2906d230d0bfe1178f5a8113109c1d288cb119a257c4a0886d114221548c3807b1e8e042c08881ef1dbe0bfc75c40839eaa001c7ad8083011245c67ac84772287091c73f5129928223b42304089828e022284ec95d10bd051e1218f5a81133d6c1238e7f1eb6001c0a88f17011219547a386511ec63d3405c8f290c7201540f5864f1ebe0a8410b889f12a62184314846d2286011475c8111028e06e40e18edf012e03a20a3c00708da3d3473f8f5b0c52022432a8f470c9e3d7c0a88f170ca23d8c05c8f292286006431c805503d60a8410b88a511b223c48bb40b980aa04dc0a340899eb6001c73f86291e9a11b46fd80890222427475c40899e9a39fc0448f5b000e11b431482331e8e19343478701230a01548a18019008a3ae48948edf02660a7c1638097130a2274880842512be06e40f2885b030e07742bb81a117b2129c05c512980323d1c3268437038643dc0c3835f0a4e44a48d151439bf6114422990eb8b9e142c846c49d0b5d408684682ec81133d6c6fd808902221f0e8e48eb8828f0db429790eb2345022602a80071eb611b4314868f04663d1c3268f2902a23c5c09b81eb0e02461421b807b10a2216442b895f11b2248449d883d10da23c445188bd0026468c10b809506be0db41508f631ebe1ca47ae8089008a3ae413882f1084a0ee4197815509fe45c42c740899eba37ec2288453094e173c28585191ec2203c403861f13a61aa401486912042051a041cf55000e3d6c0418f5908ee39fc1228f5301123d1c7ac8f5b0c9a018421b87c30ca23d8c29491872253229446c88f108c11f0e7a980891e8e3d6400384771cfe3d6c314846d1e9a193403081eb0d1e1f0c76f829f042e226c4ae88b722851f0e003846d1eb211dc3e1498583d647b22b7c4ff0c9a01841b1852b04be43b444e88a51136228478b895f11b225744a0852310b6245c46488751ec205e40bd87d5000a00440dc856f0746178421281e503c2040c09581a101723ae2041cf551eb6261404182451cfd020e7aa898501123d1c32680611ea610dc003846d1eb618a40a880831dbe44a434786511ec6461c45288d911e211842938eff22f714642c751298c9a01840f587010e5a1cbc7af8f5d05561a4c10b88cf8dbe229446c894482a318a446740839eaa02247a380831e523d6c00386291ea6018423681510ca23d8c8c388a511b223c40e18eff0a32114c00c917a9dff3c5c8948f5285ff011404c8453005213fc28c81351dfe05520a8cf5501123d1c0418f291eb6001c314898508da1a3c18a82ff0e5a070c05040839eb6001c3148f53230a193403081eb086e11b412f889d1136257c4ae883d10da213c041807b08a6460c0228f171d7243b409b85270a5e004c7b180a70ca247e477f8150930b02248e98e7f1e8e3d34326806103d6001c23689851dbe26d614f8217113e254c43090f301d6025c4da517b8c9a01848bbc437030e45c62938460a2ab3d8c2978460a2874624879c1071369437613889b5a3ce3ae24c2c00708da02248e987c39cfe04940bf40899eb61f0c7ac808900aa252a3e1c0071eb611dc4a540899eb608bc7a98f5b1e9a022476f89850f863d6c32a800708da15141c287b3046a181473f868f230a042c86e49859e9a3d6c7a98f29136a3ca40448f5b129625e676f8f4d1eb619540f78f53086e001c2368077230a042c03d862920f621444af883d10b621b4041845317b2460c02284a71e2e3ae40998137012e441c05d80b9130a09c40a78f5d12f21ac4891835881133d347ad8f53011243cc3e1cf630c521f0a467c51b23051f0e7ad800708da195411a8e7f230a1a3c38081ef1ea6450c22980451d72044403d88571242233c45e842705de464c3e183a291a325a446883c0a2873d4c28d85191e2e44a61ac8f6106761ef45da45f58bea2332879cf5b0caa001c2368545070a1ecc30282350d1e39fc8c2803321bb01ec32a81ef070a089414d8857124222f48c449b59ec6086c4a5c2351cfd086e1b3852f0c92001c2368f5b230a18a410d84532306011478b8eb9026e04440bc807b10e321d42fac94110a9086e1b3851901063d84438873f0f7a23644ac879081133d347ad82351e523d6c32a81ef1ea6001c2368e7f230a18a483d803300f6214442b884f12be24844ae886d117a21cc041918301120d7c112829b231102267948f17026e001c236919902f1020e27f851b0a323c5c7b08137225100ce6fd811122ee3ae2003cf5b00660134003807500e601a40378f471e5239fc76f81eb0112020c3da87f10fce1fb47ac8f631ec20db4325852d0e7e1e444aa895912822364450885510ee086c0bc817b000a038c03e4083811201bc76f80691cfe01d47a3804d002a) (ReplayFast.packedGroup 6 0x11b434782490e021cb43978f5f1eba191c1558693119e08620a9c0331e8e3d4c73f805303d63d6c0418653000e11b4235852721ea054c7b082351ec61534794862912860924380872d0e5e3d7c7ae86470d26201c30f821921da227478b895f009224ec22884a70d5108d6029864b04371ef466a41538106001c2368f5b0ca611ac7a980331e8e43d473f805303d6189c34782490e021cb43978f5f1eba191c3498219114a23644a286dc80673d6c11a821b006639fc0a987f71eb6001c73f8629010601d4019846d0ca611ac0f787970f4a185411284a304c21a2411786f709a21a747a68f5f01ea44bc3878eb902222bc20a9cf5b000e18a40418075224e3d4c01987b508da194c23581ef1bf61f7c7b18247045e132c2628f4d1dbe013c085815300f60d7c1b38857044a3ca4490829b0dee152445e909f0b5e462c3ae90491eb9091e0198f5b0fbe206210dc0330f6a3d6c7a9894b1eb6020c03a837b1ec64704794836700a220640a9cf5b0106449c11784cb04363d32019cf5b046a00ca044c33b176900ce0418f5b0ca6001c236807508d607bc7a980890c52250c01986e7098a1bc484f822509ee1eac19585670e9100ce7ad8e7f000e02247ac8629010611b4329807508d607bc7a9815306be08940198f6306ce1f247948549048e0bfc0448f5901063d6c003862908da3d848d5822f1e9a01d40f78f531bf6131c07c80f50b5e452475c81111672148478b835906762c8a123cf5b0106194c0f7807506be089414d822f1e9a250c38086291cfe449c003846d048e3b7c268804f02161274251807b08a22f6430a8857008a1d944908133164622f41ca82ee848f3d6c041822f1e9a001c236807503de37ec26382bf01f203d42d791490a3e3ae482481111eba0a4c1388b1280673d6c041865303de01d47a9808902a60d7c1128007128618a4236846b1bf6151c12382ff1cfe02247ac80831eb6001c314846d1bf6194c03a846b1286151c1238f611ea61f541178f4d006603d457941539ebe3d6c0418e7f000e3d64117862900ea11b4329846b0a4e37ec0a98f630f92190c2b785671ec21cfc3c8894f12ba23241d0833b1e2e01242298521208515be7a68f5b1cfe001c314808308da131c24e8edf08a2042c022813315e5159e7ac8f630f923d6c0418007128611b4329846b1bf615bc2d7851f17b21724602856717ed15be31485a309e21d0c3bd845317b2011436084c282a73d6c04180071eb2250c314846d0ca601d42358dfb0a8e091c0a982ff89a2169424e845121462f620a9c0831eb6001c314846d1bf6194c03a846b1286151c1238f610faa15347948051045e3d34893803302a5091e0f7917922461a5c35885af0a3e2f62044cf5b0c52022210dcedf0216054e213807b0bea0e8a044c00708da3d6c04186530d1e01d41bd90e481073d6c7aa84370106013404487b502a639fc03280671e523d1c326821b1ea61fc43f387ed1eb23d8c7b0852b06da091a10dc1531cfe0bfc10d8f5885ff020c0a98e7f00ce3d1c0328f2906c63d5432680890f6a013421b8f5b0fca1fac7b18f610a5e091e39f8791225225520a9c0890106013400a8f55000e11b47ad84771eb21fc43f287eb0c5205442298f531ec63d8478b83590af60cec0538baf1e8e14bc0388f2881133d6c0448e7f048e3d5404180891cfe019c7a3864d00ca3ca402684371eb63d4c12f88a511b223c40a9865122a9086e04180671e8e019479480151eaa001c2368f5b0c52114422984a70add054e10d81531e99086e0448e7f048a3d6a0a9c083011239fc0338f4700ca3ca47a98f550c9a013421b825f114a23644789155010601347aa80891cfe019479480671e8e097c45288d912d63d6c0a986270c4a3d847ae87cf084e1c6c403883682a7020c0448e7f009a3d540328f2900ce3d1c12f889b12ba232445288d9128a018c76f829f06c61934010800708da3d6c34781530e823d843e7919082a71c0430a86910dbe1b947af414783620342044c083009a00547aa800708da3d6c6fd84771eb218a48ab815108a2114c7b08f170b9e142c04486390caa193c3288f471ebe3d8c0f580a71ea6051c7a682a10172085c794889f00d6254c76f88610216054c07540a786761ef446540899eaa001c23b8f59010600547ad862908da114c28584510b9e054478b804d1bf61a3c3808089028e08cc7a68f470c9a029c7b180b91e5201ac76f829f02160b1c44d895d116e0bb42d784b9096e47c475c40a7810601340038f5508ee3d647ad846d0c521a3c04481471e9a08cc7a3864d002a114c28584ff08a2173c8ab8f611bf6029c794806b235e3b7c0dc810b2202054e2d7809709723ae2053c64d03d61c042539185086e37ec053821705423d7c3948f5d0c3e201c0a991df1d71054e088827100f61ab4428895f1275029e0a88f17026e46146fd889d1136257c4ae883d10da213c009815300f6029c3e14089810600547ad8f55000e18a4236845308a2173c23b8f5902a23c5c8ab8f611ea60d6419d80890e5e3d7440788070f9e3422044cf53000e3d5423b8f59010601347a691d300e201b4794821b12f23d8a041cf55000e3d6c04180890fe245c2044c0831eaa001c7ad80891eb211dc73f82451e9a001c7ac8f5b08ee39fc7a987b5046a3d1c03082ff1ec60d948c3839f9136)) (q (ReplayFast.packedGroup 6 0x11e40a9910d08be3d8c293865f21de3d8430d824504c33c5c01787cb2215091628d858e82a7000c23c863f11de239c490895d126e213c04091a7073a020e7ae86190e2e19ba003c0511bf6020c78b802f026e001c7aa80750cc211ac293853b02f221d44a0885500f6042c76f84c70b5e144c1304083800e3d5403a86611bf611ac29d851b1e72164c019c5c92119001e0288003086e11e45dd8377075a08747b18bc9172a443416e903480073d6c01991431eb600cc001800708da020c32982451e5201cc23585490fda3d84893815300a6149c3f38f630e7e192c3da82431e9a0e7c03d885911b225643c5424580663d6c00187ed1ec21f9c7b1873f02a6192c3f88f590f6a07ac02e852d06da1e444aa894111420862001cf5b0066450c0a9805303d600cc7ad80830ca6001c23680031e5201cc177846b224e3d8c2a4864b04863d34290839f05fe085a001c00306be054c02980331eb6020c329800708da37ec1b68f63048a18a44a182430e023d342b3801500de114c2288edf0b9e042c14f856f23b61ecc8778745057e14922b7c4b9096e3ae48888f5d00f609c442b82ed124222f22b3c0331eb6020c003800302a60db47b182431e9a250c02981eb0ca611b423591270a8e14841cf807b10ae248445182170c8e1bb47af439f9eb618a4041800708da37ec1cf452182a600cc04191b71eb50916001835f02a6014c0f580331eb6020c329800708da0dec2a0806f0f663b7c302868f04861bb47a682451ebe0a7c3238216874701cc8e040039eb600cc1218f4d0c52000a17fc89b12ba05ee427807a8007054c02981eb1eb6020c329800708da37ec0018f630c96086444d895d109e05ec7ac82ff1e5201cc23591270a9201ec1cfc10b02223b7c75c84c7008a16bc25f845085ff001c0a981eb00a6192c10c88a1128221d444d895d109e11b46fd852d02f2001409b807b1e2e044402491e31d7108d629090d682f7054c0f5805300063d8c3258219113625744278f5b0106461411a815303d6014c0018f630c9605ec10c42618bce164a0bdcf5b010647047948653000e11b4235853b0a4e4614450894110ea226c4ae884f02a6014c6fd807b02f605e4081810b022206e409b8edf1d723c5c2638793035616bc2e481de8007001c2368f5b0106194c0a9805303d60bbc794826100de3b7c14f82131136227c450895d12a62504427886110ea000a130c00708da020c7ad865305de3ca40a981eb0066098443a8941114246e2177c0730a9a11aa001c15300a6020c130806f1dbe042c14f800300f509867ad80830ca6001c2368dfb08d6149c2a38179057e4512122c89b12ba213c0a980531eb6020c1bd9185046b01bc76f821b821601ea0a9c03322fe3d6a019c0331e8e08d47b1864b0106001c2368f5b0ca6054c034846b1ea643d40f5824504361ed47a980331e8e020c7ad8653000e11b40a9806908d643d444d895d1192098210dc2ff1ec63d4c0198f4701063d6c329800708da054c034846b21ea149c325821b1eb20bbc7b087d50e7e1e444aa8941114207ac122c245043208547a680590542470a17fcf5b0c520bfa008c05d03d60a7c109889f1142254c4a0886110ea05e4879801101d50bfe7a9821b1eb20bbc7b087d500663d1c0418f5b0ca6001c236815300d211ac87a868f048a3d3417f86471ebe132c37886e71dbe0a7c6608a4b0f56185217fc1531eb6001c23680830ca609147a68f5304363d64034846b0a9a3ca40198f4700ba0bbc7b087d521ea07ac1cf821885df086c7ac8f5300663d1c0418f5b0ca6001c236815300d211ac87a852703d6189c34782450e023d3411a8f630c961f2417780591dbe132c7af82a1042a229446c894512b21b7c2fd879085df020c7ad8653000e11b40a9806908d63d4c0198f4721ea086c11a8f63230e226c4ae88c91eb21f24130c24523223d3211ac1531eb6001c23680830ca609147a6821b1eb23d4c0198f4700d211ac87a81eb0a9a3ca402e87db084e0e8c46689411142086410986472389086e7a980331e8e020c7ad8653000e11b40a9806908d643d4293837b23823d8c794864b00ba086c3da87eb19aa3d8210dc0331e8e3d6c041815300d24704794805d06f63d8c3258f530ca6001c236846b21ea149c11a821b1ec108d60198f471eb6020c0a9806923823ca402e837b1ec6194c003846d08d6149c7a986270d1e091485691871e9a3c5c44d8a9712ba040c45b9189024a0a7c76f415380663d1c7a98083000e11b47ad8e7f00a6054c130801500e63ca41b182ef1ec6192c17f8f590a5a08d48768f611e2e18a4288c52308a50bfe3da8053230e229446c89590c961fac66142ef84c2008400a81531eb6020c329800708da37ec314845308a2173c17785470f2e16bc24f861485df098400a8f5b000e054c3f28f590c5211b422984510b9e1f7c7b08f531bf612742f485af0a223c5c1ac833b176215845d7426182a639fc0198f471ea63d6c0418653000e11b46fd846b0a4e43d41308f61046a3d8c2a387a50c520afc78b835906762e9215fc04908a61144290908c84c33d4c0198f4701063d6c329800708da11ac87a85271cfe054c3da80530fbe3d8c8c388a5048f23644ac878e82a7054c3148f5a82a73d4c73f808302a601cc79480331e8e0d8c0378edf00a607ac7ad8653000e) (q (ReplayFast.packedGroup 6 0x43bc7b0861b0ce221847af82ab1dbe01bc76a4b2594961eee7a987bb164a39fc0298f4700a23ca402680071e9a013c76f82b9234e040c00791d11d712c960018f53166a3d8c3e3863d09722c9433086591e8e3d7c3849102966b001c7a68e7f166a014c028804f1e8e3ca476f82b90f912cd625c865d164b1eec54bc4b9000e3d3473f8003234e0204081802f22223c5c242851b1e7211ac260913b1ed91eee25c8e7f0f7601340298a968f7712e442b892111461eec039893b1ec6461c54bc4851e8e25ae330846a9277197424282ee8f8707ac10c47bb90ae248445184b900063ca42b38f4700ea198476a456783d619048eb44b99cfe000c7aa84370c7e015425c852708be23bc473892112ba24dc427896b21be186c7b085190ace4444040477f8536000c31f84371cfe015422f88e712ba213c8d38081020600ac002911121d2187e3e181b901c647ba28bc2bb09a512e67aa8e7f00aa187c7b1893b1e5225ac3bf8f4709722a5c73f805503121eec4778921126e145c42f917c8f771eec73f45178006145c7b085190acf01142b34a97800618fc21b845d86be11748d144b989723d523bfcf550efe292e003822b1e9925e615c84d292d7187c4a5c5211ec524ee30f8f631eaa1dfc73f8055000e3d348da88cf84563d1a438c2bb0f9121b60f5911b055645d230fcf55097221b473f8055000618fc21b8081005600bc8888f170a36187a436cf5509721dfc3f48e7f00aa000c040802f1e2e0b148a74861a296000a22ec8a511b2117242fceb9222220de082807e88bb23c422e47c980e207bc1c290bc8eff3d4c73f805509720204015802f22223c5c28d8e7f00aa1dfa3e1c103000e3d34001801d227644e47b6479380061ed43e987b30e823d823bfc0030c7e10dc2b7861f8976159e001863f21be44dc30b91d51eb912e673f80550583216446c88f1000618fc85242618c8207ac10c88a511b2054e49c8959056d020e46c885910ee4472003c77f1cfe001c041852702a63d5400182d50cc609341308f290a9a000c7b187c50c7a054c7aa807506ea403c24084b911b2216416044b98ace000a130c0030902014425c91a70f56098478b44b98006120442c88d912721e4c29381531eaa01d4001848110b2236425c900f127219840f787bd0dc617ac30f47bd8fae000a25cc9591272000c1af83771ec618f43e282b6848b01443d5887108b5054e0018481086e18fc02a8152828f186c3e890de810b19c430d8f61069e3c12041c77f0106000c73f800709020b54331824d00ea091479483750972236442c90511e2e00bc0a380848f5700bc04044b98972000a122c07503de000c24080510f7a3c5c3d582448f7b01440018481005e02043d5c85911b212e649c84b90f273d8c31e87c50a7d12e64a284b88eff000c16a866304a503e607c80288ecb469c8988080848b01248d380810216444476f8099005204fc12246e38006210c3388f5f0c361bdc8918f608dc30d7c8c846a98a56117a003c0071eb11a460f590b68c9301cc235461f8e4219d22fec5c908d6007c24e8fe68bf7000c03a91571e8e45647b0414780e60b546fd81030216044476f8eb903860ad404c8189030e106c1ba80190286131c26582cd0b5e09640a345f58c820b1a2b7c7d90005159e49c853f8e4219ca28bc61b0f72437a25dc92f12ba239c22e40839eaa020c73f42c58e8218cc2fe415382a6117a041c055000611e431f843702a61172003ce7f00060b54331824d04a6001c3da87e90fde0ebc7b18f610e4218f430d873f0cda24bc49b895d1242239c4a7885701063d5403a8661058a11b489642c580ea403c0018f630c7a186c3da87210cda24dc49088570583469c08586e11dbd020e001863d086e11e402a845f221a149c7948071031604ec1628f16800f0b540018663049a001c7948071010606d63308f0081070b54001866304a6001c794824d00e207bc73f8dfb1eaa10dc31f847900aa020c16085270af2117c473895d109e0b1478b813b00920984833802900fe44440da809d0a7d0b060418055000611e41ba807103de37ec0c581890046006409d814103723c5c1628859109e07140e188d912ba3b7c478885f0216446c7af865b044a0a6c16080e907ae025c2178eb9077206bc7f680d101b2074421e858c8107015400184790c7e10dc1ba807103de12ec293845f11ce257442782c51e2e04ec02a8dfb0a2e14fc041802b2222027401442c580aa000c23c837500e237ec017807f0206042c0888edf1d72070c81c90231dc60b141eb81af085e077225dc0030b2206240e881c31dbe042c5988b35164a1e248a68f6284c301240f78dfb0216044476f8eb900da026489942459bf6044475c91e10f25020e001863f086e11e4122852708be239c4ae884f11de248449b807f02223ae43c984bb0105001e003848504c112e60f7800306ee42f414d86ff1ebe18ec38686e284c3001c2368e7f00a20b54001866304a609347aa84370c7e054c886845f1ec6149c32f83770f6643bc30287451ec2186c13080030c7e10dc0a9845f0a4e37ec28d80490b1a115485d85af097212dc8888f5d01021c5c1cec859219219ba003ce7f05aa000c3318253049a001c1af839d1eaa01d4330900f08d615041cf45218f7e000a289d0c910b10e7e37f8efc873b014400184370c7e) (ReplayFast.packedGroup 6 0xdf47b181c50cba05a40038f4d05121eec31d86411ebe3d1c15d87b104490a2604c80031cfe020c7ac8f2906fa3d8c32e87dd010a149c0038f4d125e24d449b895d12822484439889b1226215c2b385730102469c88e8f470bc20014888810306be08940bb81ab05f606e40f141c58006198c0f7824e82d33d4c04c80831eb239fc00187dd010a149c78b87ab10b2236449c895902d215347b1863d0ce217bc3c54169810a149c0418f591cfe3d4c00187dd1e2e1eac42c88d9122e15cc2f0884f12ba21cc42b8921114602640038f4d1e520df42b38245026e3d8c7a3835f02ee07bc03a81b9217a0bf482a409981063d6473f80030fba021429386631eaa126421b863f00aa117c47788e71242257449b884f0ce244dc04086171eba444c8884085800e3d3473f8003013212fc0b481c51ec618f4144813b068a01cc11590511e8e0d7c0f580530432229446c893901090d161448003038a3d8c31e8169097e02640418f591cfe198c7aa849900aa45b429488ef1a7e24841d7893720a219c40a380150c2e14447b042898132001c7a68e7f04563d1c02980071e9a12fc0018e7f01063d6478b81c51ec618f43d5885911b224e43388617226e3d74339870105823ae42f988571242228c04c816905123d541158f4704320d7c2f8885112be20f4039802f031604d400980971dbe132c4388f5e8583000c14584c10efe1b4a144c05522da421c3d541c582d202640038f4d1cfe37ec1bc84b91e2e04ec8288189003a0054026807300d607147aa8edf0582217c0d5812f068a0a2406844b9813205a41bc84bf000e3d3473f800309723d5432e90ef04563d847a3861b0c82014c33885130f5512e602a82c10f5505a625f80831eb239fc0018f2900a21aa47a381691ec614b41b6826082d3000c794878d0cba02643548f47000e3d3425f86411cfe020c7ac805109721eac78b8081005644448d38103127624d44a089131bf605a2141cff9085105a621981ab050607740f385e10aea13fc0b08169027a0d1c21183d69277000c89e80250f751e360418f590006198c7aa8499221d12e6001864110b2215c46c89211272228c33891190c363d8c25c8f608d53292c04c44bf81061ef47ac44b98006036c7a3864110b2215c46c892111e2228c882835f21de19747aa8383886e1aa206dc65f06ee43ba04cc0030cc6093c25c80db00e6020c7ac8e7f1ea6000c3ee81ef0706013c76f84cb1ebe12fc78b813b009200a44388099126e3ae4490800f10ae469a25fc0db0972198403981ef000e3d3473f8383009e3b7c15c822506be132c7af84c70006020c7ac8f530fba37ec3c68871126a24dc4a08921119a215c1d091a70676003c7b08eb90c661d9402284bf08a921c67b380028f1b37ec27f903f0676414c7b043838972036c03981ef1cfe37ec1c187ab01023c5c0159111027600a404e823522dd0e0e00183831ec618f404184b901b601cc3308f591ea61f740038f4d10b2236449c89590ce217bc43881ef057608941af878c90e3000c49c85168ecb41c42d7814309f90e0e00180830972036c039866108d607bc7ac8e7f1ea61f740038f4d0f9221c415c8f5f1dbe18ec0278a970ec9036e0418f591cfe3d4c00186631e520df47b180db049d0df6296893a81b7000c04184b900ea19840f78e7f1e5201447ac8f530fba001c7a68dfb12f21eac04091a71e2e4444081828301b61eec2f5863b0cea3d7c38082bb217a0e0c1be91bd051210c418c40db9cfe020c7ac8f2900a225e43d58f171ea6020488884b9234e06ac081802b00061f740038f4d1bf624d44a088cd1226330c08180750cc211ac0018f590fba37ec06d81ab166a2eba06dc10309fe10f42ba85e10356079c18280da998701d40f782bb098a42f411a8b34975f01d40f790bd05720bcc068809d09a12cd61af838306fa0e84144832f01a2008c0b34a9790b2236449c87ba92f3216446c89390006020c25c80750cc207bc7ac8f530fba001c7a687bb0bd618ec33a8f5f057642f400187a90de6427c389862f1eb91eee0018671226e186c7ae8f6122461dfe34a85179ece3d7a25cc0831eb239fc7a980030cc63d5424c84b91e521dfc7b18517049d1dfe02a80030c7e1f748b6852911de239c490895d126e213c4888671010215c430b802b1f35145e0038f4d0f9221c44bc44b99cfe3d5402a80830006198c24c8f59000e3d348b4852b1e8e1dfc66782b90a2d020e0038f4d1cfe000c25c87bb0a4e15042a18f631e5224ec7a98a9701062c961b688ce952f000c3dd84b90a82450249dc7c706ce020e04181538c7a054a3ddc0071e9a39fc3dd893b00a6233a49dc7bb097239fc0018a971e522c9459a893b1ec618f45d787ab1e2d2ebe039800320a20d7c1ba8f4703d6086445288d9127219c4242861b0a363d843f7858e927712e454b893b1e512cd60019141152e3ca43dd91af06f221848324b2589722a5c79480730006216442b8b2511b224847a38939114607ac320821906be062c00c893b1ec6148433884850c2e186c89f8f60952f1eec25c8003175e3d1c3208a971ec6446445288d912722cd433884850c363d84660c7ef22f52cd64a58a97966a12e432e8a96975f2cd425c8661152d2cd63dd84b90006216442b88d9124224e44518b251e8e07ac3209119042e44147b1835f0cba))))) (q (q (q (ReplayFast.packedGroup 6 0x3d341608edf053e085c45288d912720b16390866c8583001c01f80630126049400340a79eb2029c123c003048e453a15dc1eb05421c3484840a781323d640bb8f471eaa001c0538f29236a3d8c3f4849317c1029e00382411e9a07ac001863f086e091c7b0861b21be24bc4ae889b11ce086410b845f06be0a7c29380a6848f447c0034177813208c400340999eaa02647ac8f531e2e000c31f81771e8e091c794852b21d9091e7ac8007000618fc23a8f530fba05dc7a3803f19f23d8c6fd824712ba24444978671028e44dc30b8f611eba0a24293854b0ae213fc15d42898e82000c31f843708ba001c03280030c7e06240c581c3004e3b7c4368f5f04c3195c34a8614848f000c31f90c482ef000c7a987dd08ea3c5c31f8437000e07bc03381771ec6197c1238f290a56117c47788ed1242250449b887508b60d7c85e822d0dc63d32123cf5302ee3d8c32f800703de000c3ee84750c7e10dc3e4822d1e9a12ec371417780061f7423a916d11de248449b80030c7e001c001822d0ce61c847a6409982ee02620e2c1790f2240cc43b41779e2e3d4c0038003223e3d8419d803f08da198c0bb8f4722b23ca412580650262024a0bbc0031ea6001c7aa911f1ec21f4c30d863f045a3d343908427209e19b20bac7c7230e05a684786708133001c88f849323ed0256175892e8107127426640079cfe000c002846d08f212047aa8f59000e013402980511e8e3ca433090f8800f39fc001800509023d6423c8f5508da001c7a68dfb0106025428d80491e72114c30286010c663d840b485270a82150c7b18f290c7a2c943dc873f0f2202644aa41698bfa162a04ac0831cfe000c00284811eb211e47aa846d000e3d3404a854300e608ac2358f470c72197432c8f631ebe05a445288d9127233047b0861b0f721c24336416980e611ac32c8f5f03d618e410c821706be0aac053d17d0311025673f8f17005e020c001800509023d6423c8f55000e3d347948137012a149c2a08f63164a05e443a80999282228488288ce812b020c0018e7f000a12047ac84791eaa11b40b48f63012a01bc8ab80751dbe3d847a3861b014e446204ac0071e9a000c73f800508f23d54041846d09023d640b48f63164a18f404c846b0cc219647a38f5f03d6446444e88a5113622844af88d912ba250441e8939128a213c43a807b02ea040c0dc81770cda17b42f886df00260a6c155809502023b7a0bbc709000505a600187e90cba11ac03791571dbe3d8430d80a70006197423580751e8e19040f5806f1dbe00546fd8219042e0d7c15587b31ebe18143a284c51e0e114a04cc00308f23d5423686690cca252c001865d08d601bc03a8edf1e8e0264053c89b12ba213c03d8f6d020a18bc8898eb8813307ac10c821706be0aac4308f5e810739fc001800509023d6423c8f5508da026428d804908a618040418f290a861922041ce7f000600142408f590132146c236804908a618cc7b08f3908f23d547a980831bf6029c29385410a763d8c31e83670e7e1e444a7895912ba23644648877093a0e840bc85af065e04d42eb8166814f39fc001800509023d6404c851b08da0124229860108f23d54331828908d50266002846d1cfe000c23c8f5509023d647a980831bf63c5c04c854300e611ac87d86010cba19847b18f471196029c1978f610a3211343c1849d0baa1d9204ccf531cfe3c5c002846d000611e47aa84811eb2020c79481370132149c2a08f6306ce05e412388768133001423680031cfe11e47aa8f531e2e12047ac8f290bf6198c2358661049d02164b289008107000c3e987c71ec23d8c8ab85410cba11aa002ce7f038a3d1c0298003038a3d1c32081690132021429380831eb2001c7a68e7f0f7a12e478b80051e5215242a680731ec609841af901f068a24d449b89411242244c42b843303863b7c42f812f22de06ac27f81e70bc215b2002c4b91e2e39fc0418f59013207147a387bd000619040038f4d000a19c433991370c2e186c3808f5d1ec20b04888808110ae248445191191ec61f8c162400589723c5c0018e7f010a07147a38641009207ac293892f126e257449088731136215c10b8081234e0a6c00291110206187c0bb44b99cfe020c7ac808502d207147a387bd0006190429387ab10b2236449c89590ce217bc25c8f290a9a1e2c7b144b9800e3d3473f80831eb202140b481c51e8e1ef400186410f56216446c89390ce2185c33987010a4e44dc7ae82c11d7207ac42b89211146085c14d85f1109e2574439885112be20f40178137002605dc883809503723b7c037837d825204020e2ca4b013105a604c80850a4e020c7ac8e7f0006198c7aa8499086e18fc02a845f11de239c490895d126e213c0a387ab1ec23c5c0b490df0c2e012428841698f563c5c00187b50f8a0b147b14099810a149c0418f59000e3d3473f80031ea61f7404c8169009a014c028804f1e8e3ca476f81ef0cc2153415c8f63044a0d7c0c1815311b221648d38103001e430475c41699ea602640418f591cfe000c3ee80850a4e05a40e285490a9a3d8c31e8345126a24dc4a089211226215c2b8808109fe45bc88843458092000c6fd8671226e185c30d8f5d1ec2148c15dc455208e42a20e2cf530132000c33181c5051301d412741c5810a000c0418f591ea61f7404c8e7f1e52) (ReplayFast.packedGroup 6 0x11ac7a981ef0006198c6fd85590fba00fc1d08093045a02541c7833b02560a642a987f90b5213e45e2802907020f3405142999d723d346fd8547057e18bc7ae827105262dec3d28b8a85270a4c1e3829886773d847a980030cc63c5c1ac833b176a2e943d287f8871f0254008800700ce05e40ba846d000600fc1168f4d1bf60024330846b07423d840498f531e52198c1af8367201e3d8c2a3821f08ba3c5c15f862f1eba0e3c0958eb904e247cc5c4445d8ab20524280833b06b22eb45d985250de204d62d284d0812b0044003806702f205d42368003007e08b47a68dfb0012198423583a11ec2186c0498f530fba149c0f78f29099603d40768f5f201e00a431d870d06be04d404a866c874300fc319908108a2147c287908c871f1bc439a421f800e00fc6fd80030e2e1c347ae8f5f0c5e1314840904508a105e600382310021025604a817880233ca47a38011043d0b16093810080230174004800709120b147ac800700ba0024001864103d637ec008836d1ec60e3c2a3845d1e9a0e8476f84c7099616bc7af870d0542085c45288d91272251436f85ed0d2619b47ae87d11ec200fc28f90468743000c003805d001201a432081eb1369004602e8009058a3d641d0800700d2000c12091051e9a22844a0887508b605e478b81350076024c0088edf099603b407a8f5f00520a844d242c5800e017400480030c820a247b1836d08ba3d3488288a511b224e43df8099058a000a22ec241000d087e0038f291e8e01740ba846d007e087a1d0c3a1000d087e7a38003000e017400480690cc6024c098824a82eb05d47ac8f290012001c0018f530fba087c7a381eb0c820d8c87888a511b2245c49c86710c2e122484084ff0ae20e86293852d071e3d8a10fc007045a087a15bc9411269087e0018f5302ea3d6479487dd000e087c31e852d06ce20ec0a983a111b20cbc43b845b02f23c5c09a803b02ca13fc2b88913122a2504490893512ae0ada10fcf53001219840ba8f59000e01a47b1821f08ba11ac3d284a1201d12e604b80ea89433d3400186630e4212845ef417f82fe001a250c6f10e71117600483a58912001a1c2c1ab02be008c068421f80061f74003848917c105d679480070012000c1448f6302ea1efc003800905123d8c04c8003043e18f40b49118843f001c1188f4682eb000c003800905123d8c31e80991e523d4c0ba8f47043e001c24680690cc211ac29382891ec60d9c00187c70c7a20ec003800305123d8c1b387c723210a262468541071d029e00187dd014e3d62123c62f222505de44083c11252235a04cc0070006186c88f8f608013000c00480990fae3d6204cc09900121ed4001856f1ea614847b18177229d089646c88a482ef001c01d851d069e1d048a381631fe6457c01384010bb218043018f3c814f1f1c7b1865f0a8a0e143c9400980063d540048f5908ea026431f8437014e05dc4e782471e5214ac22f8bff11de155449089370449091e144800308ea001c31f843700ca04ec89a82468513273c00184750c7e10dc7a98cf91ec612ec112c00308ea18fc3dd86570a2d05de0018f5500123d6423a80070c7e10dc0bb82251e5214ac22f88ef124224dc8b0853f000508960bb80031eaa00247ac8475000e026401d863f086e019409d913508be239c4ae89110ae213fc1da816482ef029c0018f5500123d6423a863f086e3d4c0bb8f290a5647a42b341779ea63d540048f59000611d40538cf91ec6001c04c863f00ca04ec0bb895d1192244449790df028e44dc33986171ec23d742919031065e0a241d28527106a15ca0bbc1eb086e226c4738219233e117a053c00900063d547ac847502ee3d1c0f7863f086e029c794852b08be2ffc47785551242197c49b87ba814f00247aa8f59000e3d1c04c821f0276029c4778921126e000c23a863f0a7d05de0038f470462001c7aa80091eb202647a981771e52087c001863f086e11d4295845f11de248449b81ef1086437c7af91cb0cb61eec7b14177800e3d647aa813b014e23bc4908937043e000c23a863f21be051c89b88430c2e3d847ae8f5f0a461a54818875f213d029e0038067000611d431f843708be45b42938f63070a062a004c00701323d5428d90830c5e05dc0048f5d000e000c33182410449002600380991eaa002423680030a36420c317817709423ce4303845d1eba029c8b344a19eba001c0018663045a08967a687170e7630220bbc007001211b4001851b1e72420c303862f08ba3ca47ae8601223e3d84053863f044a3d1c2508f530fd23d8c403852f06da1cfc0bb8791026a2544818895f065e17da250c0030c7e0024236851b1e72001c84186070c0218bc1128f4708ba3ca47ae80a722ba159a22ec03b00ca0d1404942259eba029c003803b0006019c0498231045a040c7a98f4d0e2e19b4499893512a6250445d88cd08ba0a6c370822488bb000c38b800721ba0bb21a2c13b20ce00a406385d70942130a004c0a7000618fc004421f845a3d32053c0070c2e087a04cc003014e1f5c04c424788be23bc4909161126e228c5f081eb0ce6085c04882e115e502667aa80a70132001c8b0800308ea18fc21b84bb0a7d029e7ac8247014d071624e84c282ef1cfc297836d0389029e00180071eb23d54053911f1ec2186c236809902ee3d1c0f5863f0482)) (q (ReplayFast.packedGroup 6 0x18740188851109e40dc47181b303fe187c1f1825711cd02060188111212a2352007c00f0101239e32080530c3e1f0c18e840d04330ac4459821890eb190430e87230cdd0aa630e80310c82013c428884f206e238c0d981ff0a4a187c3e1831d07c60a9415488d1114e09f22b9c84f05d6238c42881eb10ea0d8c09b85f9042615cc8b148e5890a114a46cc33703f5231e31b88c689db178c27648d78c460cf40ff8899221201ea3c7c4850f1d235630e887691a718dc0258454919f18fc23c8031119b18741ce48cb824e0f5a464c69b024d21ce30e863b0e1a21cc43b4837805a013c41b400f801e469a463c04b08a5230e016863b02261c2c1cec39d00fd230629d85ae90c321840ff48bb8696057a452d0c711211aa602486a88d23191c34848a1857e214a44dc3390c4607fa24fc49f0d3921864308154912f191c029810d055601fc84d8216911f121c22846458c8a015401681132115220e2f081e691031c8c238866e90ef00d4136907290eb01741b187c290e740dc498866e90e3173c0e2486f8e461eec337486d80b20a7c320898490d706ac0ef48698a5611bc22f486385ae2b72009c85d00252186437889690bf193403082a10b41216e16488598cb640921c1c05f0705215e3ad8614908b1c942754843894e1b3a420c413086916a62d484d0907b16b4267483b8a46115204dc69b0136049a39fc6410e7d20e60dc88098bc207823e9c41f07ad1f1e2f081de8f7b172c40746758bea1c8c471867482df05bc41f47bb925e41d40a141b181aa06c484647938d2a448a3c8c8e30f851e3e28d84528f1b186c38f866e8f17108c04a477f807e1d9631484508eaf1f3c579473f853e17c2384cd0b04251b8e1b185fc813b027406946e183de00a233ac92f0ce719d42f586728dbf18bc0e246a98a463f7a2bac5e30ae919a603485968ccb1ecc20ec41d012919266fc85ae8beb01642fa461f8c82085a2ffc65908d517f60a1918f02fd17ee21389848bdf1ff43a087fa80b7016c2f745a18b42050a2fbc6830fca1fac2f9c7490c2917c607590ff042d17be0a1864d053e16864788225042d165e329846a8ae7039441f45718b4a133a2b7c64b210915b623c910a8acf0fa47eb438580820e1215dc6410575153623b910e8a9701ac81c453f83de40a2294c3eb1fdd051e23a81468a4b013c2fa452180a60b1a28fc7ef22bd145e03091b48a2310dc886425f80c2097a0d9c1e90365143e2cb905a898f18a483d44bfa02640720d2c193034906ee0ca81ba837f06540df44bb8ffe20220fdc1e903f507fe0f481fe834f064c0d341a9832606a20d1c193034507060ca81c0837b06540de421383d6084a22fc43708bd085e0f58216842b07ac10a4461886e1182250c8e5118d1176472888e88b3239444143c1925223ea1d2c8d910b1071e49081c687432484477438f9242218a1c0c94911f10d164a488f286772524434432d92b62302116c965045908364b2820c85df259447a424192d2090209cc96902710b064b488c2857f254c47f42b792be216a0fec95d03f90ad649685fe8533247c2d04263923a1682120c9190b4108b648d85a0843f235c1e0421991aa0f02106c8d3078104e643581388027210400941fd9072004a0e3c845002506de02d911a82ff01848d1417988ee1d5a0bac1ed21b105a631081fc82870184853412783e2098a053c199036d028e0f6820c813307cc19640958336071a008c65d05dd002620f9060800f01d48074003813211b404a8f55086e000c31f80a30a4e11644778921126e00240308f470022001c11682311e9a3d4c053853e8147026404a8f55001201847a3805b1dbe001c00880650122070c15a821d0311026604a8f550012016c1608ede812b001c0018099012a3d641449140813302641d280110cc20bbc7b1800700ca11ac2a48543046207bc00186631bf600fc1d080930ff23bfc09d82bf005218bc2528235068a113a04ccf47074a00440518549024e3d4c04c8edf09963d7c6fd84c70b5e001c00883a500ca000c331803f0126090407a8f4d043e0a845cf87350c5e12f42284099874a01640038099000619040f582411e9a0a7c10f9116824f00442a68f630a4e000c7a3800700ca198c1c990f50286016476f803f0126049c1254143800619046fd8007230e229446c83a112b245947b040a3874a001c008806508d61964300803f08a2127405184d0823f17b436f40a3800e0044032846b0c0200fc228849d2102173c3068dfb0b5e050c0bf40999bf6001c001861b07423d8204ac01100061f743e287d11ea63d8c7b0854d0cba0de487740578c8207ac0b48218802305e47a980070022019c7948003012a017c02b8f551dbe19841168f4d014611ac29384cb1ebe18ec3868175023e3d6404c82891ec61f1c336892f12ba253c3c7411f82ea3ca404a80571dbe017c7aa80110cc2001c03380a308d608b40bc8f5303de37ec00185590fba00fc1d08093067603b408f80290532471a0bfc09301da00a20bacf29012a017c7aa8011000e019c05180571dbe0d7c80780f502fd028e794809500be0e947aa409582f23d4c003801100ce3ca4001800902ea1984236846b0a4e02547ac8099051214ec7b1863d06ce1f1c88f8f61045a1cfc7a68791043e255415b866c812b00240088661000e019c0bc817508da) (q (ReplayFast.packedGroup 6 0x18866c1827107920f5414a85ad0b4e130c6c084a90bd2178c64f42eb87920f5414a820905d60e7445e82710b5a169c01f84c31b021c742548115161a04cc39a86210c86325426581691afe2254238893d1b0a1ab45ec8519100e362a321c621092212146c28d7f0c7e220481e816888b7189c3f5868e873b06740cf904b08b6368408b871d073a367c03b82eb041200ac0cc819b1b8236543108643112a424c1788425099604cc0ee439d88b608240158619073a36946d0847300aa01fc85588510bd6193481b8d970452190e6e090731b29186608b8da0873b015438b861908f218fc1ce445b88b60bac104802b0dc2190c2548e4b1c76012c0018eff91aa226488484cb043636e2321c6e10b5a169c261845b022209c403b82eb04120f241ea8295161a04cc3218eff1e0b11fc2658e3e9dff012c01584cb1bf238fc46a8dd19132442400746e18b5a169c261845b022209c410483c907aa0a543708dd10e3a3b7e39d8ca09ba301540ce819f1c961c5c467904b00051b8602a81110952392c0258717119e000a22dc11105d60824015845b0c4221dc44c91091256188443b88992212225442e811104e200ac03d800b009e02ec25486e09257015403d473d8e7a38ec23e8e3c8e7b11cc23b8e488dc336e4321c4cb1c75116e175819d033e412c088827100ee0f241ea82950b5a169c32184c30006116c38e8ca10d16132c64a84731bf1116e1e483d5052a16b42d384c30266000c2548b0c85d70bac14d820908b61b8401f8d6f022a3602370c6e10e7a22f601f8d6e8e7b1c1c13882ed117240dc0b48735809600fc6bb46e1807e362222dc2eb053608240158f471b82116c3109073112a424c355871b05d91aae08b81111b411a4e1ba90f688b700ac6e08d951c06044438382ed117222f415b910900f6002c32180ba85d73d1c22d82eb07920f5414a8dc10b5a169c261800309522e02321c4a90005116e31082eb1dbe08247a386e10e0e1a4c6e08169112a24f435584a91b020bac1048f470dc21a4c6e087070c4205a444a893d0d5612a4849811105da0a847078dc104120f241ea829500922e246e883c907a61cd41198e3306a60cdc5bc42eb9dbe0f241ea829504123d1c3708dc10b4e16b42d58fd1005636546b7862120e6224447182eb1b2e014c34842eb8d261c1c6ca8621005641cc81b893111220bac22d8da50caa08cc8128d9d1b2a07a400d83c907a601243148d9106a6185419b873d143624ac32187a91b59116e31d866f08da11e42408d9f1b4601240da896b000e36446c9852706be014422d4edf807e0822370cdc11c0636a40158169112a226442e9109007e36240888e4f095202ec005807a841306740cf904b04120f241ea8295033a0f3c0cf8eff1e0e3b7c37082cc9dbf37040ce819f1dc63b7c7828e6305421b8470a4f059dc63ca40ce819f0952393c15086e11c1d3b7e771819d033e36a415086e11b2d37066e08edf1b4d370613682711c010a8e6e082a3053e385a6e0c5ad0b4e16ac6d982a11b813bfe1e483d5052a16b42d38e2b1dfe3662104c3c907aa0a542d685a7041238ac6cc8f471dff130c6fa82751e5212a47124209833a067c825819d033e00a41048eff0c0e16b478284ce84133c5c1e483d5052a3bfc2d685a70986132c0ce819f041209c479484a92096383c71d802900061934030860702d21144448846d218d08260ce819f0336368438e8f471b2a09bc01486130c0e18343088a2f08a21bc4104809102013d1e0ce819f20953ce684d807e9e5306740cf8a2500513c5e1e483d5052a3bfc0ce819f1c2a00a40f686071e0a39043268da703da3804136819913b200d43038f07144a1144058846d12e642ac0488d869e0f16b42d384c29e0b16b42d38f0109861142780c489090e093277fc19d033e1b8277ec63f21553b8e0ce819f142e00a276fc26f1b293ae62e883fb20d139fe05b81a684131a2c12681ed0052082430a46bd8d621af430a4dfb8802176459a88150eb6342a34cc6990b5d34fe0be818100511436286858c9a171aec35786149a131d8c3ba861499f3182c300878099ab16e466742818d52029a13dc281077a09ea667c3e9015e069a661c56b0aca2fea660c5d30ed22cd25d7c8c1099d2cd62008812929317644a449b587ba0b5c4da42d38f3a2072167c2d3079a0b3a592c79d21c92a5e3ce839e949701bc23549b584ae09f24c2c6ef232d25e618e893492d3172c40a49658ea60d024afc4690f0925761fa881492b70b6c12b86a5016e09f24acc74509f9255e46888a704f125561588953911a22d24a8c25705b609f24a7c6a70b8212ea4a5c077049d25262008814928b1dac40946b38d7e1acc30a49418b960ffc20f8815103a207c35b892c923b0ffc48e42d184b20bdc07a86ff08420b4249dc62f08a524e61ff85cb102524d620785df02e61e240e0837112672314444491d8b962472496c6571e7924a622c8906924308041aa491f82920d6248ec6c31029246e36280c90529246683887808b37166c25849179206140a48ac50d0b5d244e18e88d092032404256491187c616ec05b81a9829e06a2480c38110fd23fe147825d0d9d23ee10e82ca91f302cc07182d9037e418c334c33b1115123e24786688437013c10d48f590ee044484a48f391920f5a477c06d10b523b628e902c8c3f) (ReplayFast.packedGroup 6 0x2044398053009e01447218e0d1b6e379442d837504a50a260078057001618f40ce819f0512150c8258dfc8a870204439804f1cae132c6dd428980ae002c007863d0cc61ce438086ab033a067c32c8289221224dc339904b0f7e150c2a08ed4851300b441b807f00a20a2433846ad810221cc0278051051237b4338c4cb1b5d18f635587011b4615362a68f471b2a18740188671221224dc337863b0c7a12146d485430a8217fa338c07f00a20a246c9454d833a067c825854c8c3300b477e454d9b2a367c139c055119d08c616b8b0a81b716b4266400f8016360c6b7805704120f540ce83c9033e412c1478d7704da187446a8873206e362449886950462003c380866f0c7a18fc32087cb0fb236346bf8d791b1635f42a080da801f18bc0ce819f0da636043918c9b145e1104014400b80ae06740cf800b1ade412c6bb88d5206e24c43eb823080171f5c02b820907aa06741e4819f20960a3c0058d950062003c49b9109031d003e33987231b41002e317800b033e0674825800f221224dc33987230005003e016800e80170444016826d11aa02044398895113240dc005805510ba442449880bb0ce6129c38087230da609cc34a8e428a8736b4703808110e601540278e6b1c8e132c6e2439d873a196c32b8e1a873b39ac32f8e1684e736847278837099636e2118c6730e4636020c7d1a7001e186205cc695213d015e6cc80b91c52063c02b8e1f046235ec0168481001e21448849037126e1f740ce819f20961ab46fa80290c3a07bc33886411c1108c605c805702a608560f681ef0495054e01f805f833a067c0144057831e02e4714819d0336017c0c3818506be0dd41bc8e091c62054c1ce87350f8a015c029827282a738c43e286410a4e06740cf819b046200a40f68df50c3a015c0a9805300b208946bd8db5042a0a6c1d2c1250201017e0ce819f00be0e9401481ef1c110e9605c8e29041e063c02f82311b320f540ce83c90332067c8258029051e26dc4d08999015e0934048896e846311ec712405f831e02e47148d990412017c7048231073b1204139c03f1af508c632087351b32456c0158937221200fc0078d7a80bf08c402f8e230cc238a46ef8d7b00a2120439a802b00360f3c02580491bea37343d58851221240dc49b81ff067a38bc1398e3122461a5440f42738c7a1f14338405f8056377c2ac8e29033216ac22b863f08ea14ac1c1805f0aa223c41d2803f1af615345aa807d088202c45f3418f817238a40c78273007e35ec23f8e24851306740cd8543030d09ce0c7803f017238a40c7873504e600ac7138d991af60a243dc86e1073a387a3dcc26900fd1cd630e804b1be90e7642890370e6a38c43f4839d0056012c0248df51b9a07fc197833d1f0238ba1ced0370056012c6fa839d03fd1cd688489370c7a1efc33846e190a240dc356c04b009237d48378dcc8513015402980511c4638240da8dde84e718bc1044269822638920c7ce27017238a46b58d99041206740c8819f1c4a00a40f681ef0c0e37d470480350c3a19040c782890cde24c44978937206e238c884907303fe09cc134839d1276420c2428d7b1c46191441b88e6873b146c28c8dcd067a38ba144c1ed1bea181c1ce83c907a611b423f847108a635ec711851b0a320a242358dcd06b638bc718857b067a1ee452e418f817238a438f8e24817306740cf80b9031e00a22fbc45b1025063e0c78e270172082431281ed1bea0f241e981510922373422985191c5e0d6c19e89a8831f36640f68df5006a07bc05c839d041217dc2368e251e0212547118d7b00aa063c089884f00fd17de0f683c907aa0a3c30886250b4e17dc368868f08a618863b488128bef0f3c394881e831f07bc70480610c9a06740cd88e320ea0e0c22f8ddf0a4e063c1af817e873b06740cf916a846716b43278653099902e61048d9907aa0f24025803f00920a3c119849101720e74222c3cf103d0e7600d862507a616ac163c7290d2a17dc34740b99b9a35ec0cd86390caa194c3288e091c4638c402980b91bbe0b1c29390f706be05fc45183a108c10b1e0ce819b030d08ce119803f1af618942368441090e3894711864523fa38b2119c03f1af6389c712811308fa469c42982bf1c4a389c0cc85a70bc617a461a8c99016e13a2104c209046638ac6cc82c7009637d413a803f1af600ac0b4889511322174884839d1c523894254811308fe02ec005807e873b012c02484911b3238ac6fa82751b9a0f241ea82950b5a169c1e984c31c4a2f6425485191c5e0d6c19e8c82858f00fc6bd8e27058e0bae23e8e24858f00fc6bd804b1bea00ac6e8816884670bac1e483d5052a08246d3802b009600fc0248dc11c02361c6ea8111073a08cc1638e55088637ac2228e5b001e01ec23c80531c8206d470a44458056110c6f583a312563902221c05100f50b1e007847d1c9908ce6d38851109e40dc471907303f6235446c85eb0c2e188c1978e5b1c6e39943f684451caa110c72082331c2a014c16386911b7e132c7314445879214642268f790db1110e23b8b7e873b00fc6c38111009638040248dd500561114221839d10a2213c81b907520e607ec46a88d90c460cbc72d8e371cca121c2488e410fda39540bc87810e82399a1cec46d234d0bae104803f05d608241ce86211179190e04b81070175)))) (q (q (ReplayFast.packedGroup 6 0x115c00585ad024a133a028c19d033e412c6d0800b00ae0f540ce83c9033e0a3c001826d12e600d601f80288027383c6d0800b00ae0f540ce83c9079e067c1658db9053e25dc014803d051e000c1368b02801f115c06d400b80fa36040098e3b00aa02f402b86ab1b42002c02885ad099a003c83c8e0f045200d4001400f802601f46c080570016014410483d5033a0f240cf846d0e7a003c0a640bd833a067c825820280fb01f425380570016004c02882090b5a0f540ce83c9033e412c14780bc80fb06740cf807d023e412c6bb40f581ea04ca08fc07d002616b426683c907aa07d41478d6f00ae09b4104800b00260144312819d033e1a54394864f23fe1b4408f818f088206d4014418f8792169c347854104910536312818e80fb082402b800b0026014431283d5033a0f240cf807d08da11cc39e904b051e0534721818f8d2a1ca432782890da105362d6905680fb015c355800b0026014403e8d9f033a067c0a6904b1b29053602a82090c4a015c1ea83c903ea00c4147807f109e214c83a82bf015636a434a872923fe1b4408f81431b2d01f603e814d07920f540fa828f17020f241ea81f5051e015c005801300a206740cf818f0052288434581b58e4a28ba0c7c3c907aa07d41478057005a1aac0098199009211042248c1b192e063c6e7814f234e224c0fd418f805a015401a414d80ae002c0098051041216b41ea83c90b4e16ac7a3828f0c92015401686ab0c4a191403f8e03109e1a5439491ff20ea0532055c71109d501f603e884f20ea015c13682650412002c00980510c4a02ac3228f471c061a5439491ff029b1b4408f81431be1047e327819d0792169c0cf81ef213e00a422085ed0d1d02f68ff84cc815709b40ce819f209637e203ec0570d56469a028cda51b0a392c71f86ab00aa11cc016819d033e412c6ff8035a32a23d2009c00b00ae08241ea819d0792067c01a81ef005200ac0558da51b0a392c35580131cba1c44317904b00920a3c6ff8dd304da014403e80bd1ca6063c4288853206e424c46c82ed1c6a0a6c003835f06ea0ddc6f48e610a5a091205ec48516fd01f6253819f033a07bc01480491ba6412c6ff83c907a611b423e84d512d6113472985190aee397c1ad833d191101466d2819f033a412c6ff826d03de00a40248dd30d56392c015807d08fa394c0da8de900a2110c46b88511cbe0adc81b8519017a07ec0a78b8280fb36940cf819d209637fc13681ef005201246e986ab1c9600ac0cd807d1bd2063c428903711b21a4c71a401384121a5400580ab1b4a067c0ce803503de00a4330805707aa0f242d3862f2096427c1478dff03d209b400986d71e7a392c2d383d30b5639843a4905d0eb611342428e530bd2178c3e08cac802701246e98d850d5636940158199094e112426581331b7a2c3c57b8975009e025c321814d002502ae0cf819d006a07bc014820907aa0f241e985ab0c4a111434a8729213e08a414786d30da211044a1896b0f2e1d6c3a4407d80a213ac450807c806b015c0ce819f015635bc6c08d79022a0bfc6c482a10c8e1c448258d77006a09b417688b9116e40dc49f811f20e50bfe0558d6f00ae360408a863c815702ac6cb80570d5606740cf904b0c7a080c17f8da88157015c355863b0ca60824312819d033e00b4055846d209618647078df108fa09b470881510746372c6ed80510886235c4288e19206e116c3f5851903f6113419786c10db1186602b86ab015618ec31e802d00a61864727847d1cae0dec1d1807b1cd637b4427864b06da1e4231ec3c907aa067c0ce904b051e18ec02b8209079e1ca4265894302660b2c12483b70a85186601680570d560bfe02982ff0d21003e14781ed001d17b63ad88128157015c355863b0ca608241ea819d07920f3c0cf904b090e0a3c30c80ab00a601446ed8011104102ae0cf819d209600b4312807f109e24fc0558e0f1c2e37c438888f50bda17ac36e40ab805a01fc42982bf109e238c4289037033e0674825819903d61a44701826d11ea07ec5118a211836188c01482491cd201243f68dd70d1e052c380883f015613ac7274619890e1ca42658943026609241db86188c7706740cf863a808f06740cc8047117518ee825824c8c333fa459345438a8617dc58482db165117de16b82df1621150e58185431635153680a86d08a870b9458b45418fda204a144c3c90b4e17da101c031005a36520bcc055211205e2007c2030051002e104800f0d2a002c236805707aa06741e483d30b56067c317904b051e0a246b78d771b0209b401a88d508e211ec08a88951afe360c42e8659099617fc6b881330a82190c4b984a70c2a113436b87610e910a260cf819d0016412c007805708fe11e46d0911100063bfc71d400f833a067c825800b08da015c0078d6f1b1235dc6c0870d0c7609b430e88d508e211ec08a8895206e35fc6c1909312620bb433682a11af225ac2a087bf1b19003e240847f08f21aac7248da12222393c0018e3b0e1a09b446a88951132424c88482ed0542383c0da84431bcd002e02b800f00161aac1448da31b421c8c2a64289833e06748258057001e1aac00586190ce20a2435685428513015c00786ab0c3219c4144800b1bfa000c391848517bd0a2602b800f00161aac31e802d05123d1c77e86718cc616b42d385ab0c92) (ReplayFast.packedGroup 6 0x213c83a81431c820b1c47187c306be07f2163c6410c96396c733848700210b16239847f08fa390472d83a31ca907f64279075033a066c0a18e4100e606120b6c2ab0c8e17c2074c1eb213a238c10b821301d217e40b681fc854311fc32088cc8513067c0cd8063058a0822134c4731e09091621488ab11bd08ce1198245020a04246c042459ade04346d042339ae2363c0898db883d306740cc9150831f06640b4c19b03b903ae03484ce815338546f58e411c6e39343268473230100f6009800b07aa0f246bd803d1ae201bc036806b1afe35e46ba80a901d60a540b4823d1afa097c44f909303d21a240c741e99af603ac1e483d5052a07a20b4c00b1af600f46b8806d01520f241ea80eb052a004c6c38d6f00de35fc6bc806b1aea35dc124816911222254471909302fe0db46c687e7031e07a66b78d8704e216b42d38d8109861c742548ca0831f35bc6c382710b5a0f242d3870105e2360426188150952328c4138ca481d735ec075818f0e1e36220c7c6950152193c07587010c4a002c01e8d7100d635d40368d7900de35fc01083d50792169c0f4823d051e1b440c7846d0a2e3cf46c641e980d635d40368d7900de35fc6be836304be228c1d0864d009a17f4230846d0a56047c6c140eb8152002c01e8d7100de35fc0368d790c9a01ac6ba8d6f1af6004c02683cf07a616ac0f4826d1aee08f46be838706c608cc39480eb1b0615442958d0e846735e46bd8d89054217ea0f4c0a9001600f46b8806b1aea01b46bc806f1afe35ec009804d0b5606d46c4872901d6360c2a8852b01e22cea075c0a90016047c23680ea836b0a848108690823f189401083d30b56193c16340eb8152002c01e8d7100d635d40368d7900de35fc6bd851710be36346c486510fca1ca426340a9801600f46b8806f1afe01b46bc864d00d635d46b78d7b002600846c280a9054236246c084710a2e363432b80eb0d2a448c6c5861b10dd03ae6c28d811af61c8c6b785ad07aa0f242d382951b0e130c13884a91dbd02a66b8806d1af235ec6c2806f1afe1934035804d0042085c44f88e3212624bc0548d8704a203ac077811f036a3604326888110be186c6c48d8b0d2a195c89141b59afe11c46c0411f9aea35e46bf83cf07a616ac6c683910aae14bc1b68cba81d735c40368d79009a01bc6bf864d042e227c84980a91b0e227481b88d51aee18c400a8199033603ac051c2652366028a075cd7100da35e4026806f1afe193410b889f21261c84176403d9af6002c01e8d7f00ea35e414f83cf01ba0f541658d6f00260f2407582951b0e09c40998b0281d703ac06e85ad023e1ca4268411f807a35fc0058467023e03ac312803d1afe194c6bd800b00ea35e414f80731aea0f3c06e83d5059635bc04b8013009a0f2434781b51afa08f43f383af051e36341b68c76836b0a7c6ba83630e11047e075803d1afe35ec00580751af20a7c0398d75079e03741ea82cb1ade004c1e9826d1aee08f46be838706c604cc58a40eb801600f46bf8d7b00ea35e46b780970026013439f8d84815309c438b82ec807b037402840358332066c0ef4013806a004c01e86ab1add015e0ce8199005e080c45d8d90807b00d400981150222360201ac0130016018c01a8d8f022a36e201ac107021e3682009c00b1b32004c6da81091c49004e03182691af5002e005801303de054a009c00b07aa0f3c0cf819b006a004c16683a4802700d408f83c907aa00f4147801300ae067c0cd80eb00fa04046cf80a90de2045458881e90e4638fa075c035024a002a054c5ad0b4e16ac6cf826d0c9100d61e483d5007a0a3c009800b00ae00d405482a301d609b40a986ed036907ee6de829f1c2503ae6f8829f1b6102a60098057006a04541e783d50596047c1e4803d051e002c10485ad0332169c0fd86070c22285c4ee826d015237e46f88db100b2420426880eb071e228c1198df10bea37fa0fdc153001500d6005819d033e00d410485ad0016004c1e783d50596047c6cf803d00ae365c6c7810f053e134434a83c9051e169c3038977012217fc51f908103f63694119c7291286188436841fb821e06640cd847b0e4621b46d184250aee078208fc5ad08ae133c22b83c907aa00f414780130016015c104811f01b607a40fd4229965e2bec05b8b0a83f704540ce819f007e00a40fd8229046609b40488972846704540cf819b1bfe1c8c09281010de2262a114c19d033e04944bf41fb87920f4c236847108de24ec6ff8e530a32146c1368e5f1ba60d6c19e8a1883d3082434a83c907aa00f4147800b0b4e189411987290da200fc24a893b0c421a3a08fc4570b5a06740cf8d971b2a00fc014811f1b4a12540f4846f1b46053426641e9833a067c42f8a211b521ca40928a9305ce25fa08fc4710f7621d205ec6f1059901462d68457099d00f6005819d033e00f2009c00b033a067c009803d83da00f401440138026383c6d0800b00ae0f541e483cf051e000c1368125059636e414f808d1dc5004e0288e3b1b42015c03e8db9020e004a03ec3d5079e067c0cd810109960b32028ce0f1b42002c02b82090b5a0f541e4819f0336115c030864d00a2040c0838db90202133437e86f105361a547a3828f0006085c44e88a3206e0e8446a88770286392c30b862308da1a3c01f893b0da21da4728405180a2)) (q (ReplayFast.packedGroup 6 0x3982109c63908f209cc03f884f221241d449b86730cde1ed430d82131bb6379c2b78dee842718e428883831c0e386c72c8e6d2302146471c834d19f107ee6d28d931b2e36b423c851680af1c04005814300d601b4051804d002a004c10781fb005a36946c98d9708f218fc8c080571b3907ee009800b009a028c0a1806d00d61c0410781fb01d241e4709420f9c7e367c7068de51c7600b423f807f109e44244718937223219cc72387cb0e823912104c3c90b4e3cf40fec3cf103907ee31f8479002642aa0a1c0a3107904b63c98e5e81d311cc72540a3801601dc03a80a3049902ee3238691042e0aac6da40a380ee002c03a825100de01cc0268013026607f405180bb1b7a11fc6dc40bb817611fc6f38da11c1e00b404b8142817736946f48e1303f600b404b80e8814701bc0398075009a028c6d28de91b7a384c0fd812c81470054026807500e601bc05485ad01461342054cdb91bce36847078209005a025c14f80a88147008402386950c62196430a806f00e601d40268723014636cc6d78d8f0c8200b403f884f2212238c49b91190cde371430d87411b85028e03a804d002a0824428884f056e238c2fa8d97005a025c0238631002a06640cd80a30176129c233903a841301fc41b805683fb002c037807500e600840238e091b6a38a46cc8ddf1c4a1904016847f112e20dc716884f22121a5432c88e3126e446471891230f1a38ba0c8c12b001505ee0b0835a82ab0f242d386d50da618b440940eb8b5a018c0754047808e39320a9c623067a21820a1c29f01d303a40bd412d805a20dc04b80a981d2213a03dc29f06c6086c84d821280870f541e48199033e034c06b80430521011e2d68143099e01ec0238da701520f541e4812d052204ac09b412d808e369c022807b091201a4096809280f7011c6d38045028636fc0548e011ada06446c38031021a013c0aa815302e238540fe8e3700f601fc44b8851109e0aa4731903711c6396c396889b230e250c73287df1ccd01ee0fe8e37008e369c022815302e238546c381431b7e013c08680a91c0200c423f847d058a396c72a8deb0c521e3c6ea857300f507f60aa8d87041211fc0fe4209808e369c022815302e238546c38155028636fc027810d015238040188d6d032201fc15481fd8486396a0aacd8702aa050c6df804f021a02a47008031008e369c022846d08e611fc23e8e411cb63954314878f08a6375428c88d71cc905c60ce819f03de01d40144155815238040188e2b028636fc086804f00fe214c15f819f008e369c022819907aa0f2414880d9094e21120a9c83d0287054c0238da7028638ac091815500da385472081431c56011c6d3812302aa018c6c3847300d637ac0cc819b0dc6445471b41558b5a067c0cd8101057a13320a9c0471b4e050c7158123026e067c0cd806f05e604020a1c0a9008e369c1ea83c905aa0a4409081378332067c02280d0815306740cf904b028616b426780471b4e010c0cc819f015238ac091828501a102a60318d87015238540a18e41026e045c8b9414380e601bc0348d87009a36fc0868deb026e02a470a80471b4e010c0a18e5b0c82460471b82371c560a7c2928723113e228c849910905da01fc132802f02ea0d2c6ea41439bd636fc70a83d5079e0f4c2438239047a38ac1658e37070e0a7c1b18cb8826f02a470a8f47009a04dc6c3847308fe11f41628e411cb639546f5806f02a236fc6ea810d005e08f422185731c6d04de7a380691c8211c411f8e5a815316b4054806d054102a60238da700bf010c0f6805e808f029409b8dbf028602a40238e1500da089c10440a9828616b42d380a5098611b481d40478286054c6c38113026e36fc05280471cb602a411c82088153014c107806f00d608f4054404782a6361c089802d00a601fc427907511c62144820820f028604dc6df85ad0b4e0294261819d0792067c0cd86630c821f0c825903b11a601bc03584ff1c8212646f580a908be011c28c858702e605c46ea8e65102e2dd45b9874f02a9050e0a98d87005a044c09b8d6d032238040a18e5b08fe18740fe8e1500a6230c03f80810c3d07f609b8dbf014a067c0cd806d04120ae41be4143826e36fc05281431c2a08bc036800a828707f41ea80a507920a5c0a141fd8c52054c6c385ad0b4e029426183d30b5611b4239847d03fa11445ec8e411caa3f4400a801b0ca60dec28c85f28287054c6c380530c5200b408981371b7e16b42d380a50986066403f884f20ea050c2288229002a04a41044143890e050c7204153826e36fc2d685a7014a130c031828904120af40a984cc826f04dc6c380dd0b5a169c05284c3099e054e034803f02a612243038450826f03742d680a5026e08ac00582a180ea133a115c0dd0b5a13441158e37026e00b4052819d033207f4113822f106e380472d88510c3a40dc0ff889b20de0cbc7328dd50092148c0b3422b845604de70a804f0212025c052816d1cc607f441b909b026d07f62d685a7098611b4239847f08fa390472d8e550c52223c5ec8015041217fc396857b128504de04b8109009e38540fe8deb03d600b441b8851109e41d40748143053e390471582a10f8644142fc8e5b107e04dc6ea85ad0b4e029426186290092223a150c02d06c638dc1218e5b046e380438f82a083fb385402782c5106e) (q (ReplayFast.packedGroup 6 0xa346b98d77006e050a009c491008e18941e78013005a195434787e5103900b600980470c4a036c32780e9029a1a3c005828d0fe2479c1244013808e1ca406d400f8d8a034a000c0470b5a00040078013099a11b407482470015004e00080470b5a00b4005806f00261342016c00f08da091c023400f805a003c02b8055008d00b6096800e8027008432986250d2a1ca430a84670175003e051805700a6003c005801300f600bc0268021008e00043128d9f005a01fc42788e3107a01b470686911c861a54394864f023e1b3a051c05700a6003c005801300f600bc02380010c4a223a03dc04d1c7636840b8807300de00b47078de7015236e403d8e32805f129c00580210026014c02b80470002189403b83d5079e02ac017865302e201bc165813316320a8c34a87290c2a028c4a1402f80160134009800f00a600040238d9f01d200b403f8853057e00ba055c4a700160134009800f00a6000424384911b3e38f4016807f10a60afc39284ec805f02ac721400f80a6015c000819d0332003c016802f02aa004c1018d9102a208f46d18d9d234e2154826817902ce0cbc1a88dab0faa46820bcc00102aa003c016802f1b2205446d18013040608f46ce91a710aa409c6d084ff0a4636ac3ea857482ab011c02b845700ab16b426081b32169003e0078055008e000431286950e52055426086ce82df067c0cd82c900da04020aac05700aa011c0aa84570b5a06ca0aac199033e034c36680d0823f1a5410440558016000422b811f107a01ac0368055002601fc427907500aa41e48958ddb0a561244708411f80160004023800f01d3008431286950e52193c30a80bb8d1e028e1e78f1280a7000402380531c4602ec712811f014605e471680e9001605bc0aa41b38242133a0bcc047023e38940298e23017619141238d9882df194401086250d2a1ca430a87950d1d028e01680a31b31047e0008491023d05567188155021a36d4036806b1c12145c6ef4155a33638c208fce25008e014c71180bb00aa000431283c90b4e389c074800b00263664010802d0c8a01fc0bc8e2d10a638c434a87290c9e0afc79e85e30d9e129c27440e9808e015c0298e23017601540cc819f0146130406c90b504ca0a340818df500fe214481b919520e502ee2398e2480a7055402982eb1c4d014e0aa846d01d201bc6da805702e238240298001008e047c71680bb0556227c87e912f002612e46cc415581d201bc6da805702e201cc6ef8e0900a607ac03b819b025a004c6cc91a7005a025c428813308d2119c5988b01130205ba096c001225e011a074c001008e44bc0054057802a0114005404f8c9a1682015cae1029e2b62002c12109a100060238057000211b412340018002015c7148047033a06640cf862f008a1304123845501b242d4132828d020637fc01880051c2607bc0b880291c7e0134036807100fe36f46f48851109e40dc83a9073036e14443118e5d1cc20e7409640058062040c03b805300fe2144427903711c641cc34885eb0c4639742908e5f1b7a146426584988003015c03b80470332067c000804f005600c42608004809f00040aa8057009e0204074404f80ae05540278081808a05c2027c155000202040ce819f2096000c7278e251c1e18740274081809a01d40378e250102383a074ce0f00a6389426580819b72042c79c8524809f014c15d400180ae011402b8047098205540b8800100ae06640cf80d9216a0994081808103662264884807f00a6013c0908db2810342d40818047033e066406c828d04ca05c46fa8df10e46014c0da807f1c06213c471852501d100060aa8057008e06640cf8001005600c401780a302e2045c391862f0982091c22a80d9090a09941468dfd1b9237c429181b51c0a02043e8867501d3132c074415580ae01dc02380db0d2a05540f4802b006200bc2608199033e03641468dc90c5e091c22a851b0931001606c828d000907a60238199033e01140fd810303d107ee0fd8efd1c7507ee0228117041e214403f804d00aa013c0fd81211b6d083e81b811700ee011c2d681990b4e16ac0cf862f0982091c22a80d909321464132828d0366192470280550c7e186c03f8513110107ee0cf819b00aa014c0278e0d1b6e0b240804155808e06640cf8e2300aa18fc0fd80a300fe21448849037126e083c26080d90e6a19bc3808154841f011c132828d036637d2051c199033e028a0fdc103008e06640cf804503d313040694143914a06ca040c199033e020470140e98332067c0408db0814700ac0188df50103130414680d880af1114005814300da028c00980e900ae38fc6d28e13005a41e202bc0a3028603a4005806b009a00540098057114644241d0807f005a00bc6cf8d931b2207a431f83831b45015e051814300ae03a40238695001601ac036804d0042004c1e485a7010218fc85590a5005a23ac3178d991b4207ec15f87230cae3cf442184ea8103028c0a180e9008e1a54005806b00da013401080130b5a169c2d58e231b3e38346f28e3b0102446439186491c8e18c432b820f0c2903a61348e4b08f238ea02bc0470d2a002c0a1806b00da028c026801301d2015c005814300da008403b80470c2a18c412640e98e02195c0748e3f1b3e38346f28e3b1c8e00b423f8f39223103a60fd802d042603a47098de90a2e) (ReplayFast.packedGroup 6 0xa3a060c5f501822f4231cc0f70129030606083f70869187e73a8eab02263ba2084ce751ce20424740461d80ca061230dd06b21820a5230cc31b041917f623184cc818317d4060843317a117ee1be8823056d17e600b81008a5f02e403f881e82b7301c0abd017180504ee24d84b081830c142f580c10bea0c141848c071a56208c0758d2d0f3e01b2060c3050bd617d418283091a56301c4118d2d1506040c075820103ce030412787df0d060d640d5852e81830fdc2f8820101d61e74060813b0f1503061008063018214bc29a815702b603da065c6db103d030606580c0827704ec178c065031503061fb81ab01820bc41a9425386a621ac7fb406784a6092c03390be8bef094c125806710b117d621285ac8be709cc2f8c79f01d517ae08181e48b5b15d47d245a18dda1ce2130c5d304c1161e37690e28aeb040c128452b8206079a139c2730a550c964a6875880db108c036413b864a04ec1a9457387f6148a2b7c6c301d1127e358849e8aab1e7c0c645498db6438a2a3c76b040515063528d4e8a6b1dbc10383588a5f4194075805704ba1a547f24053a0ca1b94029426989461bcc34e40718d862522036c06d00e209a2296c0b11fa914ae6b388311ac914963c390e48a471b047bc452187be01ea28dc6ed00c1145e66880e318c9144e34687fc8a23136425744ed8676237c21440ff8dfe03fa275c3cb06a513a612e83d689730fdc105876f06a90b360ca8fdb115e0b344684361884620ac139906501d63c4c038865706c2081c341824a89531a8c12b827886fb0df467042c9819e0b2224bc20b0ede0d6220dcffb111503ee20d8c8e81ef03ec07b44938d120c24100824a88bf0c6c46843bf882206fa1b9c3731a5503e607e80f886e7208c69642ad855a0efc1b9423f81c6104411f445b936a1136455887e888732f40718c5e883b03743c5441b845e30ba1d2d0c1002a3e121bac0db06e90e8e7b888071ee90e8620f839d8dda207a1c8c8af10f10bb620f83230d0e3c4c871879f05da1b9484f8388871f30141cc8bc087071a54148437d81c631b207bc0f7005101b63e4853f00da1e2a112c58104490dde16e82e919c10dd64158c0280e323bc29f807101290106020849686c31bcc1a1435f90560d0a1a6cbfb02e62dba193c3270e910d2e515861486872b0430a42ff8d46327a07fc42101fe406a17cc4a30d390bc6192802885db1dbc3fa42eb88222552166c2ad06d206ea164c5d7014d097e3d7825e858f169c2d6813709850af620482bc858b080412642bf8d0e1ce215ec40719790aee19383d6857330ec03d8d44856f338c0718c6e8553181430087b2850b0fdc14242a39fba10a2150c04508a90a7e011818a8537018c3c54289813e049a142c29106860f5a139c8271056358a134c423104109860ae80a684bf1ea430a425181b60792114c6a7045108fe2ef81be84731bbc17c8732846f05cc11ac5df037908be2e28cce84571e643d18614845302cc13e42278dce1bac30a422588c61552110c41111f105b601b88d680b301640b6412d8bb604b210ec2dd0bed086e187891a832f0fdc4904139832e04e20dbc2f3036d085e1f481b481d30fec07440bb87da02ea109c5c90389083e1f5894e805b18cc016420987ea25a2101c5d9166907ee24a877e80eb01d44b54175809605d20f4c41920b6098440e41b788421bec1109002836b170c73f41b38b860a0c73f4191a076091c1474183843a43320bfc3dd05c610a20bcc5bf199d01ee2e1807a80e71e1424e86f900e616bc2a4846a82e319742a3846a82df1bbc8324167830610720aac5c90bd1053629a81bc823706fc334811a828f13442d285e882870b9c2b3412d8ab63fc208fc41b11f503ae211881c81d31dac40840db8dda419205dc5c5034d02e637c80ab8f362062054c4df0231028e03690be811710645e4406180c21342043c049046a24ea040c6cd1ef101fe379861480fb17840f2407b8162069a030d0c100de133202dc4210dde206a02bc79b215d014e2119065103a1ba48574051877e101c0268428809f101c16b82570852087c026c361055900f625b84bd0b5d00be31680b8805b012441d40138b9e12748214001808e0004017803d002600b48978d7e805b00b40284013805e0004009803d008e013424c8246809b00040178d811b0a35ec391802d1ae2043c01e80470332067c02681711af20a7c2fa889f0982424c06c826505d90136022803c805b0004017802d00de35fc0098d8300d635d4295806d1af219342d58551009a35ec2d38d8108de217c43485171b1223c41d08d8d044a24dc32b817f04be0d7c6be90ef0bd2362c2f181470f9a34f46c2868d1ab100b60098001005e360c01e819b009e430414d8d8100a635e403e8d7f08de00b2029c04f02de00bc000803d0b5a0204266404f800200bc090803c805f00bc0438190805f013c023802f0016130485a402f8116013c0758092802700bc0098069091a014a02ac0c90d9d00be009848500020152009c02f0002004c02ac047048e00f2017c0130b5a00bc029d1e70015004e2498012809f005401c800a805f018c267402d80c2013a009c46d00260004023803d1af635fc0168045098235e485a805b024235c2016cd851afe18fc0f7846d008e06740cc819f0c5e0114260802908aa0364026851b04ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30412447c98d061b3a3e2c0230032034a3e1c49b0b5d0f4e1e990b281530b8405442b987ca1dfc15c47c1a06e41ca3dfc87b0efd1eee362873a8f730ffc04047ab86ee0b8469546218ba218823acc14f0eb11e8e01c80d28f2715ec89245f78d82203a135c26b11a10e1602b814b8baa0e1207dd01101f504e60a58138883b0edc21a43a387ea204a1c2c6c70ece203a199c5d51ef2204c35a86c710ad0b0e20983ad086903ee07d829a84fb1d441a041c38baa1b040e241838ed2203a07dc52b170e036c07d410d829e2fca07dcb9d006a03ec1fa819b082e3ffc349810d03060ccc1c983e301d61e1c83286db05b2095c1618c4104fa0eb44a88c2f114e0c7420688af0582070c1b842c384ae0b6401a83f5021a060c1f182c2830730a46808cb7030633ec1f481b592a211340da4333973a03ec5ab825707c6105c1fa843505aa066c7ff8693021a0b0e6018be90d4a19bc0da427d8d3e1a947bc8c3883071a7c3528f7919f505de199827682af236c0bf40fb81f60a6a08fc257197903ee07d852a813f0b0c04f40fb980e03ec0bb8b57170e1e4c08f815706262e74117887f115602bc1f58035030619fc5d88257045e21fc45583eb015e0b6413e869f04ee00d408180eb0f521df41d18339066e3b241c28f1a838705ac20e82b0823f105c08f418385b2095c3d1827c82ef17c407d411f85f610d41e283c70306070c08f40fb970e404401a80fb196e30a416c8257015e08bc43f88ab0a52036c68040fb8f2240443c9817707d632f461780fb05b2095c057887f115614a413e82771a221a7c0fa8689062617dc399417796ae0c74808817717391e8e34f873a8f3330141cb8bc08f270edc3c8c0db02ad1536316854c86570cac3c7c75d21651e360a789648eff0f942df814f034908de20782368ebf05cc2ef8371126606f20bbc25707d608bc20687ff02ed1d6680583408e7f1db430a463b8b8a0fb431d80ba8e7b33940718c708e6b009400d80d28e5b46b410b427987ba09e2384c3dd04f91bf676587d71d991bee00e801501a90e3e1c78bd08def1a9c6a546ad880e10a2348c74b123d00d680880348c3f183c30487b28aeb3dc47a482751d790dd637b86fd0c290dce1fd894484e709cc1b98d2e821b1a4460f80b1193d027e04f88c8806b040c1ba83fb006a15d40cc81e5084604267ff86ac820b042430f8105021a3b02356c5d91292192434a9064806b0ec401a46938baa3de435a86488d2302bc865468b80ca024a31ecbd1104e30122f9c49d0dda13421bacc070be615d41ba81cb17a1186634587388be7301c01a810303ca0ecc08181e5085618f22bac03502060ec40f3436b89f216ba1b0c36b041903063468092806b00d41fc8199018217644a48691084641947ff86950c91030660386190d2615d42f585f301821864349857502060c641b085ea86af0d4c31a83568aeb18642ba46938c322f4224fc49d09a21b9c24f46918bd6186601a83f90332186434982028c33301c5ce86ad0cd200d41fc8419086a0b5434881cb16de300c07186188d23301c01a866907f210640cc8fff08321a440ab46dd8b821a8425d46b1911a087a355c595097519ce3438730806b00d45ab445f886a105c0ef40358d56117c1fd80351d722044409869f0baa19ca355c0c118fe1aac67080af08be0fec01a8eb91022204c66c869f0baa05e466b887f09be12be1c084ae8d57117c1fd80351d722044291869f173a19ce35683e9015e0b6412b86ab0cdf113413e46198822065420c83ef0ffe0fac12b80cb20b6229c36d84a9056207d4458861906a9117e5ab810303ce301c0608b9d0d6219cc1f780350dba02bc12b845f064619ba36ec6fb0d62030436e406b80d60612337c3e906aa0d5c0fa81490cdd1bee37d85f105351bee5ce86b107de00d43568c0708bf095c05783e9018219cc0c987ff045e21e443f88ab04ee14a40fa8d1106aa103422f466f8cde068a378c04521a91b7636e8caa806b00d429546e3a182005486a46758d121cc201ac1030cea00d41f7869388323ffc34946e18d4a3b4a33ac29b0d6219d46228c4103360fbc20b8fff0d22310a33acc0705362e743588675015e095c0608673045e21fc4558529180519d60608417033632bc65580c10dc20fbc7ff86750db91b863b786dd904632b2358c29b082e0e72356c0c1170d032e20888af01960ac2355c3e902f20ae2349c64320b51a463b786758ebe14ba339c2e105b232aa338c6890e7519be2268276809b221c445820d1166013231dc4590c7519b620c84348cd310641ce46638c5a189c3984177832605da24fc4d10dd64482129c6e5093d030606086630bb2066412983f7020619a435b81e508463ffc324466981822524331c2530a5519863c4865589de05362ef814c8c871bcc321464b8406079a324c0eb125a41921a8c3f706a20a34053425387ee0c141d88103086a08041d8830507ee0f2c1e6841704a5191e3b5820303bd191640f881d0de6097a321c6f91a1118fe1fb87750d9220422fac3ed00f516b61f68fea818316b4060842b018217d420b83cd07960fdc081863e8c8313dc3cb875f064d0be635982f90c2918fe10082528beb10b4060d01101810a6e08181de818317d40608bd080cb019414d40c18182301c1d9863d980a208c1ce8c028c77259c25d400f801e) (ReplayFast.packedGroup 6 0x10647ff905b0cae1bcc018805d8bb23cf2018c845023e40442fd8845023e04f404083f30586106421a83b12022301482d86f30cae1b6c0ac82650726066408190cf0362149c3d3821902ea3bc439e80a3099601ac34d80991ed23df479a8617040a0f5c02e864d1ea2425c2308e8311d200c43e04219a0b61bcc04083f3033210647ff813d023e06642e98013208618542648ef11dd208643e586291dd908666b184df1a9906c63c38845010206643d9874707ae095417581b11a0631bc41d8d5882b302041f9841903323ffc0ac820312921d0431681e882b304f420c808107e610d41d882c3023e05620d8cc03104606c46894159883202041f98435108a06640819011109e416c36d821902b21b640ba85fb1de105668088845010206642fd865702b23bc43e587cd1dda3bac8d78ed9056e3bbc3129004856f201c2f68d1300260d320acd0ef0a9a004c2f68eee827b04f40ac8419103a02040cc8949040618b420084191ffe1d040f44159823e09cc0ac8223883220720acd01102b106c66828d5b12f231c20bac1750f2234120bac74f0fe10566422810303ca10cc04083f3033210647ff830502ea047c422803502b2416c36d865704320bfc0d880090f4e088c342807e84470adc2bc86d904461e6460188231a09088e77b87cb1df506c608f88450db6086417f808103621a1486987ab0cae1bcc0cc8fff0916088c26742ff908a17ea0d8c8450db608640408199056e16342e986571ffe1bcc0d8907f044718542528747119506c604082b70b1a174c0cc81b10f9e1f64788854d0a1a0e2c31a8f0f0b5e3b5c770849d066e150468041b19dee1f2c77d854d0a1a3be42d78713093a0bfc6b2415981020fcc20c8035060a05d408f884502060df482d86db0cae08641118159075a251c2fd87aa82b3066429e85930ba616bc34c84a5024e0f5c41e81590362029a111c7b304461bf21bec035108a00242c8905b0db6086437e89470f560df428b84e519863e543e78fba8f571eac3e787db1e191eae77a87cd1df51bf62c883ad908a17ec15bc2b71dee1f5c77a42b78fb63c2a10cc2b7043105d6422810303ca040c42280dd023e02040cc83f308320c1482d86db0de6195c04f83d70e8e1a6c37e80350d0a05d410c4099875a0ec404c46fd908a416c32b86db060a037408f8035043217e40ba469b84fa18522fcc6290d1d05d604083f30832040c0cc8845060a213c1d6905b013e46f400483d70e8e132426586570de609f40ba85f90932018c86786152182430c21f862f0d361f3c3ed87d91f951a6e37e869b0a821c7c7ce469b8f5632aa2fcc1990b1a174c6a041758206211429f8175049d08666b18d03195a31bc6718d670822086229fc0630bf2024a08fc103108a047c04081e508870fcc3ea414182820f5a08fc11f027b040c42281e480d71cf4035411f860a0bec2aa869b20b6007c01181030102066442283f308320edc01a884f05a606247ff86f3103a14fc093805707ae1a0c6018145027a047c221834d0362029c2ec85d716de1b542a080e31d6231fc0598cd68363006401181990361047e0c4885310aa214408f8c8e8d37106440e81030102066442283f3060a0bec20c83b7006a155442782d31ffe1e5441e83d704aa300c82d869b024e007429f852f0d0621545b780e31739215636d818910a60bac428c8510e3e0d3476d42eb98be343465e82eb047d214e77b871f1de5214677283631db9213e20c873d20b6207404f8f828653008c19488f28a6b0ed429a48458102072c7d2810988460664200810886ff108c2f882d3031505061bf81408e7b008c00f81008bf717ec39e48438d9220fe3b388108d27066c7ff86928283050441ec747013120ee18e875f881e1d7a0d4c3e50b7e06a241bc193032a304a164c3fd05912086071811a8fe31d3467f47eb8f4a061a3d5c0b31a951e4e18e829a8eb30fd4310434187b60d022a0c2ff0a8232ba37bc4f70b5d1afe3cb84f70a9d1aae2e99042853b0a741b746498cba41fa1f1c25707c60832254c3e709750cd626f8f6e8563160480442198d46095c1f587ff032a086415888b1116a22a44b1888d095206fc19a86aa8bdb0bfc6a78caf0d4a359217fc5ed0d420bfa2f6c6f719550dde1ff85ec86e30e54151433f87fe0f5a196c3af07110ae61bb87ab198d0a6e1f287590efd09f6012802102010436211819b1ffe192440a40fb8f3a1e4a040c52b2022040c0ef829b01f62d5c01a8bb107e21064182843507260b0c036841d0fd61744040803502060f9415c810d10fa0cb419f837119c632f466c831d04f90cfe1f283f108320c1421a8393058610743f585d101d6020436186bf1022096c3a58741067e1e040fa867f05261e8c12643718fd617441f88305021a020415c8419086a0e4c161841d178230141b88c028fd70fc420c819b1ffe2574324c6b70c910dc618e840d07ca03ac3c3887910fe21f4160833b065a0dc41a0816b0e961d443c5881301ba17446a280b101510a6e14d80fa8f231d446ab429b8f220a6a3f2c0a5051d1f762068912867f0cfc18e8bc08d7f416c37280eb0dd20fc420c819b1ffe0c141eb87dd0d7e1f923c8c3f1060a1f543c847e581d61d1c0f447918f22301a3eecfff07ae0a443a382050c291f5620c841c8f1b0f943bf900b0f191f4618e833e8183)) (q (ReplayFast.packedGroup 6 0x26ec4988154818307bc00d802103da030410a487783de07cc43b478d863a1e323fcc3af0d1a1fe249bc1d703b624dc49e89be927f20ac4e5493d8b8e16142f44937926626a44e9899913621d4c0838555135924ce4398589003616143038452926316144df492f8036009448e852301a924b64ec80b313c924ae00d802501a21ee439a49298d120852490c6110c0e18840c183ff0da51fae0e889c682bf057c7ff436393520e544d8433788320f5a0afc01b004e066448f815f124226a4013802103361fac0c281ef066e382c6f1836d1c7226740b9879d13850cde0f781ed12520cdc6ec83631be124a66e583631b8d24864d687eb879e066c0f78021004e07cc3f5491f8036009c0f981ed06aa0d4c3b88160923706642008ffe922b07bc0f9841f070d1d3e4e789a90e9e274a3f5c3870fd60e22489c9cb0d46274a41dc793151e20945454793905a20cc56a469d8f361e5468581828b4b0e5441d41158d5e207c1e183cd102a169434e407984be01e2088c7ad1031041e1ca8792820b041408381151cee0444756401d803a005406948fd88c61e1247dc173072e1e242078fe08cc3157c33048f98ffe16f411648e38812238a47bc4b5103923d63c3814c91e71eb43d386148aa7154c478c5a30bd123ae2ee810a91d302bc3378cd491cf1e743ad807f1031238e8088cbe823f17644a4820306ee047a46fc59d0a6523661fd881291af118c26748d58b96207425a881e912b16fc0a7889480ff1be403f436786ce0d8c7b543659e6e0d9479548d19026169c40e8fff00ad0dde1ff83770f82205435b8614896b195c25a48cf8c42060c1e18f1310361ba468544618bba11842f244eb89461bcc26843ad875a1eca150c04505421154319881689130fbc27543038f3a2062167c303059d01a601f8069091211ac840801308a117ae1f188dc817f02fc2f545fb8bf62f4202fc05f0015233648188f6818b031414748cb8d861cda20ec3f50839232634487389187036c0ee48bd81c63ab245dc5d90ed2059405348b9847a10d2420c3ef108122de0948121001522d62ee85e4836b0fa40da41bf883606fa450c3ef114122c620784e382e61952270c4e309b61382452c42305a5228e7ed8236910b22142f248a1876610d2358cde10d612086208882089d713ac21a489f8d82252244ec3ff0d86204244dcff50851225e1e1839c912b1dfc49485069127031c130489188320b4a447c401014d21061d38840910317541b9475f863a0e5c3c4875e90ef104c1c34875876a08041ac48738b9617a217ac2f51ff921c63c187fc90df3dec7a582751d7d21b62ea881290d70fc418287d490d3217c2fa4861860e0804149485f8162240242ec3810955216e3f6877c90b304c40958ed1000609b47bf46098c0218243694857902a25242e581e08747172c1d145798af2234a42ad00d0bc9214e5dd83991791214647e8459042d196e327865b0499213e3ef90d282eb102c1ed831d085205d446d484587f6172c4a24843893a41121e2c87108a500461e183c5002201d41c344e389c62ccc26a8b3689c7138c26e8d3889c313842738b2e907b0f3421a48378b5a46b40de47f18d82060a3edc49d03360a6c83280eb0d8e1ad437c907e870b060c07586b507091f5e1fa85228fa71be426647cb8d8e1dcc40b42ed87560bb2249c3b509251f061ff88428e7f0f54000869f07920a52027c8b5009d06ce1f481b2877f0fa40d341178c521cfa087c63308a9042e07183be820f04140858107021e39ca08ac117022a39ba3d5c01d002a0342150c4c105410be630a825d05f11e661e583c306a91e46011801901a91bf60f686fc8ebb176440b426187f209822b5c56b15cd159e2dc85668e7f0114229471387be069a37ec1f105211a4e2da85b31a2d193634f80008c2f18a422945fb979a156c5e745ed97f2156c600451783da145a2b5c56b15e517ae06180288a9b005c00a81008a2b145448a4541810a140a28bc1ef049114367cf8fb708f23a5a150c62f054112a61ef83dd07c23082230c88503790df61be85630ad22fc21d6c3230fa50e2e3a086330ef50df65ff855b17ed0dbe2d284cc86bb03140f2434d979a15a45ea433985ba0b8c5bb42ff8bb614c214fc01d053d0bae2d1874885831dfc15cd1ad046d05d6208819502e90ade3ae873e854b108c349429b8ba23d14407881520ba0f0c37c881e830717440c142658172099435a8f4484cb0ccc1c28219878620720dac0b70d4a06d20adc431085e3cba0a0c19b0282025208fc62d0da5028e2e8905d1025020680881590622073c0ea8081176210641c9843507e20fd441b8c03023e2dbc5ce84111782301c5c3831d04ae0b6c10c8b5681032ec40ac81cf0622106440e905b0df21bcc8088c0304ca02040ad83f516ae2f0418e89c7180a3cf42e881b117e50206188878708320edc169835d0faa01ac1f88f2f01460b6c64780811899099660182c307ea301c2aa901684330f943ff85c50d4623444ab8961067212a20d8c751053505d67ed82c111a206ec152836e82b300c4577413d863a0f8a08fc55502b5028e65b8c57197a20ec66d4081863a1d7c653403180620b54040819920220ae482d83f30832110c37986f91ffe2074602805d18060b844118ce4806321142f5841900622072035c34d178100c604083f30332) (q (ReplayFast.packedGroup 6 0xaf42ba87b5059600441c980d903c2192c1d483490b22215c34f80011ffe20c44d0899913961084291848e8c97181c30983470f0115d60d6819b0f6a0b2c00880d906ca108c1a4881d07720de4079c0f3012906b60d6896e859706b42ba82cb0fd625ba165c2cb10660af2165c2cb139d17de2ea85f68b23102c20389fc8aeb0af416581ad00220e4c4e789a1133a25bc2058833104e20c44e389d31396075c2e585f7130a2664247c9bb134a11b616b81b2871b10240d943478aee46ea165c0d91362036400883b502be0b2c0f08203138e0cf641689d28597004416581ef0042009c0f6837f01d61e2c3f382cf824a0932165c011076a057c0d680d912f6079c4c48203105a264a0d6c0d9035a26c2135c7e901d506b6081801103f603641da815f03ca06b43f180ea835b06b4081801103f603641da815f03ca079c1d786cd07260d1c6468365035e271c16780db04d629ac4158a7284d7184430386d101b2040c02c81ed080e0c7421488db04d60b2a167c82d14c10b2e4168a3684d70b3c165833d1bee37cc759826b1e9d06b608186cd002207ec06c83b502be07940f381ad06c90d1e081801103f603641da815f0c9507ee00881fb057a0e3406c8103068e07744e7834f04060f1641389d2868f0d1c08186cd06c90e364e78103071a07ec1fd82bd003600941e285d9014e03541fd88310a46272a1e2c1030d9a03641b281dc871b274c4e7882705790d9e1b38ad510622b421b3c82710562b321b2c4231ffd07ee0fd801101b20ee21b1c793158a209c564432d906620d456641fb83f60af606c89b083f7273c15e81fa859f216c7c642cb9e2a3abc13a8f18857b036c140c831139507ee06c810303ba107c48d8831104e0e7456840bd884207bc0f880bc8023004428b8215092a26da04bc42910660af2039c5d9111d004628b846d042a004406c89b1139e26840398097030b20cc4e340978a2e006c0108093024a183410a86070d1e07bc01381f303ae07444cc899d012e06143d8841f0711025e4e7809703f60e643d889ac83f7102c0c987b107ba07bc4d68985134a0b5c12b8e211eca3cbc214836920ed025e0f7838d135a0d9416b89a50dde0b3a039c9cf0036008423680930c1a009c30989c300e607440c3899d122a26b43d983990f1205cc79d4073939e270c2b2848f003600842368093024a04ac30686070d1e07b42c889c710b213544dd84d30ae21ca40e240118022030202cc0590f8625cc172898a80b325ec54382e71439004610a86890a2e03640f781f1024a00441b384210595004610a85170d121a3414080210256002c092810301b2184430381ef00223d9475e8f6f1dce025c02c8f7303f61b4436985d506e6057c03941fb83da3dc42ba8719145d01ce30886070da21b4c10185d500e61e2c0f04011842a145c344868d0502049406c86110c0e07bc0f981fb0da21b4c2ea881306e60f0c1b1832d0f4a00443c241fb8a2e04ac10a868d0a2e181c00d83c503f50a06303801b0fbe0a04354877108a51aa606c815f01d607821b1c36313590a06092812b01b207bc0f88021004e07cc0e4828107860b2c1c48367030a0d944d642818d520a043c1c01b004e22ea140c6070c261e0c2e982808d5307cc0f686a906a50db64148a8686cf0d9c50b8a3b05ca291a1b3c367143a0b7c517436785ae0b6c5434365926e0d9c1b28f2e86cf0db41b38f64926f3ddc1b38f3681b3106406c4913876e03023bec5830bd11d3e4a18a37145e1a84512442f946e28ac4148a2e81b3006c0f8802103e6009421783f512360f5c000800b0d3e3de406c442f8efa1d3c0f8802103e610bc489477d93421d3c3be89369287250c56886a51555250e35386a3154524de0f8802103e6244e1eb8199126e002a3bec3f307de1d3c4a189370efa085434489128efb181c30981ed0efa216c4a3894d04de251475a494d8d3e07b44a28574928f07b413a82711e92251640387cf15a9216e42d827504e23d4249bc01b004a04ac068485b9d7609bc764474f926e250c30381ef03e2184c0f981ed07ae10d41db824d0762216c3a781ed1c5e381413789a0928700047ff8943126e0fbc217894513a625344a389c6929b076c4b74947842a251c412898e928f18343038091073a1a3a4a2c9d3042a1a240af89c71052272a4a1c0011ffe24dc4a1842f0429250e00d810300423ef249bc42f0a2d1b3600d8021004a0664068800a8c9b07c40f983f10dfa19341eb44178d9a0ffc37e430d882e0fd47ff400f87e2006c0f881ed004a0c3400786fc92631b3c37e47c385c60ba4517415f926e25bc0af8393128625141f08931128e102c3e1842910560b744e5898513491f0e4cc85cd0332251c0ca80270c2623744a685850afe26fc27e89c309de177c3e188f8929b26642e685e8926326a44a28943084a24dc0d081dd129a20ac49889ca929b0b7417489a502de272a4a2c93313a5250e0af83b71361057e49b80c1128610c4216815e928724cc4e98943136224dc4a2894d1056262a4a6c2d51251251616a82dd05d208543449011148d250e4a1893f1361250e4d8893712de26a44a18945128f26740e68998928b0f9c2058555135a0e5421488db1fb608dc59289c2928726a4498c555130a24c42038409147124c61f38555126221ec46e8429072a26b2498c5f50efe) (ReplayFast.packedGroup 6 0x184c41a8a4313d206d41a54343945e27ac52c827d14d50cb62459011085a0bf619686110c1a181c309834310622b12165c0d11292074449985cb10ae17a41e183fb07fe122c17e82d5085a0b2c1bf448b94f62a8c4188aa686ff10b41bf841b036628bc4188a3286cf0344218830b0e9e1d721afc6110c1a181c309836715060d7c564445b862a03421c4c0b708b6085a1c3c64d08a90b2e0f78021004e07cc1c982cb07120e1c2a28186885f1834303848b0d1d10b654389e3143a06d451d43f3950e2a0c26d8a7a86ff102420589f886f728744f180b714f50db62bf815481a3404406841ad86fe1e2a068c0d1035a1cbc4d8893f13a50d9e1b3882d06d90d9e547883515a1034618280d084eb107c7ff425186ce2a1c5478823151506b618480d184a210c4216872f0c221834303801b0c2600941f9833706ca034434d905b06f606b450b86ed0da2291c3518046835b0944218833720b6184c30386110c1a0d9434d801b004a0fcc068842d0e5e0b5413a89f713b2038c6c781ad06261b44109842e84eb0dec308860703da14a44eb80e31b62363c13a86ed0da2011a294c257045e02bc43f8d8f1156038c29486ed14150dee5268a3713e6284c05780e31b1d0946397831906f62a3c3bb825086f70c64397837b0f621e9406d89ff104e283a3d2c68902be0ed437687a48f631ec441680db13fd1ec606d8a0886f706e41bd81e48f4b057c308860703da1cc440f88190dae1e643f08154885b1cbc4c9842d063225ec41689890eef1e4c1bd442d885a10c440f86ed0eed0dee30986070c22183434d80210be61b5c1bd4793839a06121bdc6ed028e0284872837b0e611e0e18e820c87e706641f983368efb0ff41b2477793161cbc4c986110c0e0c1436889730d461d760238336857b262c09d82bc8e5f04ec4b7436390760d8c541472b8ba6078a38fc7390d2a1cea283c5bf029e141a2a8c4f31085152e2b8854b0aa11b3678485e88d3b10043ae418b803200540c546618d3a233a0bdc17b02bd123e207848e8c9b171c3be464b8baa1f2a1ddc627109d0136206804c859b1034166404f91c2013a156c40d055901461dd80508653067419442f9844e0be2114c3eb045104361ff810c8c8b107c32245ff91e620722c8c3f50832145e47b905a88071e1c111428387fe0a0a19bc1f103e60cda1d4c97705ba0b7c4c540c587fa031202ac6110c0e07c40f6828f00aa1bf21a9c35307522a3c411882915160d3c54143a986ce20ac41a83b502be2b221a9c6110c1a181c3098ad1150e20b41b38343069f0ed40af42158bfe1e12048c60d0c0e085428b80910d1d0d2632680d88683102c1b88236861b1d2c08342bd906a20c44c48933131d0a5e1ca831d06810a0e36186fc85030ffc14b427d872a06ca110c283034d06be0588348827706bc1ff8365020604ec110841903c908860d783ff06ca04ec081827c835f040c00d80250442034448d81af085a03620d7c10302760794081801b004a088406881af06c9088609d810305020af41108364857b04ec08181e5050304ec081830d075210b413ec91b03bd088620081e683f71774110416187ca01ea09dc13b0802058408185cb123a07344a48203125e029c49981ef0036009c0f6898504fa0a040fd872f10e612348a3824e85031cac0fd4161850205820b4c34f0771058609d81d9136104ee49981030c1a24ac2c8813b0806058454389e315160af41a9864b1d8205a438f84c71d89192e2c8816113c60af409d8a87020624ac32583ff0f720bcc53d8a3b09be0d944ff827d1179192e081813b02c2192a1a9ca870806172c40a83ff06a6192e808831886a73b0438c8ec6857b02bc0588a1d0f7229ea0b4c1f103da3b0c3e68ec9101a0a3c15e416183e20fd40f9810312560ea421683d70746074c2e585e905f609f488f82328277040c495813b06260ea209dc8970b22278c08181610c9629ec48e8a1d042e21fc1c085c30cc224cc2e586070c262054409869f0f0205a43be85e914ee145426c813a82c31644081892b03e607b41fd8eb902c20d4c4d886a988660ea20b0c01b004e0582330c1ad1259192e49985cb0c0e184c3608155234a203a165c2cb14de0e5452e45918502109408188c2891b006c0108093091a134a140c9330502273a2bac0e30a5b137c2968520883727ac41889ee80b3006c01282d50806016420b80d2880707c40f682d5075201641ff828e875307c40f683f5051e0362186c19b06190d2647580e308350cf60f981ed07ee0d4a165c39b0732293a0d6c0af016228920c2c9d3030a209c4e7418593a606b449f417b830a08640bd41858036009c0f68184835b225c0d641858b0a05840c241ad82be006c01381f303da247c0bd85e90b8e05841ad87e321c905ee48f801b004e07cc0f685850fde05ea0c2c7e90fc20d62008c1ef03da004416581ad0692075c0c283b50fda093409583a9138e0cf415e43a988021e0a0c2c0d9136206b41a481d7030a273a1a4c3490752273a1e2c2d708510ea606c82cb0e9600441da83af07521da44d889a9135a266408389be87530d2400880d9139e0ed40af840306ca07821a4c0d906920f144d8436583360d921a4c2bd0692107c1ce828086930d2415e85750596004406c859107521ddc4ce89ad138626fc247c1730cc10ea63da83b88693)))) (q (q (ReplayFast.packedGroup 6 0x17142e089e686a70d4c4e289d506ee0de64e88827136619a441189cc86ef098c3ce88f121cd0d4e131835313aa0ddc2d885e886ef1ffc2ef8195087610e414c845d06eb08dc1b3c555135d0d9613185e886a70d4c4e84363887610dc1afc1730a66243c22e823686a710ec1a98789081e05cc0a64353935e27541a985c51336076441389b286a706542ef87ff087610dc1a4c439045a242c1a9853084c706542ac85890afa160c4e289d11382177c24789af069227542de82628693177c0ca843b086e0d4c298890b069216fc4cd840106950d4e3c3818c869f1d342de85028697107c1284263887610e43ff874d122e098a1a4c439087623e44ea85cb010a140c3a5875111b226aa1a1c3ef2141059e0b3866486830804033433f887210ec116433d8d6a006a19bc399072e2e9a10cc5cb0fde1fa410c881286672ed41ca8bd4865b01bc2cb43258fda189c3a0837907761e041dc82fd8ba20a6a17cc6ed061e232a15bc41907ea175415b42cf864a07fa15ec62d0d2e006a007c00f0cc10ade00785168537003c2c84283801e17fa03cc00f00f101fe007807e8503003c4794275801e12d2132c00f06ed047e007811e84bf003c4734251801e235205fc00f017d092e00783848493003c3ed422b801e0be2113c00f20fd028e00780a280bb003c02e4221801e09920f9c00f053507c600782b683df003c32441ed801e0cca0f4c00f06e906b60078642832f003c24f4187801e089a0c2c00f0a5d05ee007863882bf003c32240f9801e03e207bc00f01ed014e00780528277003c12f4057801e015a098c00f0d650366007822a818b003c0f440c1801e34fa05ec00f1bf502460078d0a80b3003c35e4055801e3422020c00f128100a60079122804f003c82e4025801e143a010c00f1e79006e00786148027003c014401197722dec16b8b90801f06b400d800f00260044010828305f9008600783630037003c009801103e207b40108025004e0a3c1ff801b12520d7a00dc1f100260044013801b004200940f6828f07fe003c0f78041049a049409840418d120d4a013c021004a006c00781210261009600981ef03da03641db812b0491008600d800f0026244c0f3401b801e004c00881f103da0ff4062801b12260d940f2401b8036003c01081cb06c5008600981ed03e20044062800f035a079200dc01303da07c400880c5001e04ec1418989131e20bc4c5400f802600440f881ed001e04ec14183ff051e008400d81d704a1006e0098011001e105c0f681f107fe0a3c39a89330506024400d86fd0d3e00040f9833f00420e4c20280a51362122c20d85c307be0882010c1d903b624aa007c0130022008401281d9001d0096012815f02f500960098011004207b40f88fd90d8a00941d881ef092602f2012c1f1002600447fb81ef03da0094124833d02564632010c01303de07b40108249004e01040c3402783de07b40098021049200440138059030a0ec41fb8055018100860098011004e008402cc0130c22181c1fe80cf126100860098027025600840c280c1008310ac1a44027802600440f880d91fee061a010c0210026183430381ef03da092c24a868e8043004c00886110c0e07c401381f303da057c1a78021032d006e00980110c22181c0f781f1004e07cc0f68059003624cc0af834f032e124c010cfd9067a3fdc3b880410d9d006e00d8059002600440f781f103da008406281e104ea0d7c0988689059d09d61ff836484a30af44bd40218036004c00881e70efa079200dc059002607bc00d802103da03641db824b04921a348f2405980b206b6009801107e21bf434f8001066d01660098011035a04ec14183ff05fa1bf434f80011ffe108402c81d7075225ea02cc013002206b41ff828303da07c414780a50dfa1a7c3dc848b03de01640958121049a0bf4439842f099e126c4d8841b0b861c4c43f838113961c9425841ad86c605ee12880bd9362004c05e80110c22183430381f10c2607b40c2879302f606641fe85cd0d361bf414785e9035606b4376848c835b09d4009860d0c0e07bc0f8861303e607b4124824d07721ca41ad88190ef615dc1d640c192f604ec009825106a603020c3c15f04a1003e0ed800e81b3004c0f881ed23f603620bdc1d7030904c60108027035a0782068c3db0681004e06886110c0e0a0422d80130d9e1b44185835f04a205540eb817a80270a0419684bd01a2116c094812f0262181c0f7801b004e184c0f687850026114c47e8487090a13f40aa803d03360f3c1e4881d1026061c3f1824e830f183401080270c260bf43d986a9030e21da009c0d108b604a419687850c1a008421e846b068e004c1e782d306220bf2196c45b05020344308860700361b4c228845512420c2c32682fd85fa2a1c541882f15150a0619680d1025e0a040e285a70baa0d0c1af8431066d0d0e00d86070502034409781c50b9e114c2ea832d06850a06068832d0c0e006c2288455050217441a58343862e0d0a140c32d08b60a041a5c36706bd0a064ae828086870d8c3768672865b0344303801b217604bc0e2838708a10b2e09484d285030344097828105aa0b2c196428183e207b4140432d92920cb40748343150e29ec50e837b07e61b821a1c32d069640441a1434b953e20d455143438696291c204855506850d2e308860d0c0e) (ReplayFast.packedGroup 6 0x16cc2da8a9a86ef18cc472437585c603421afc35f106a20cc567435f951220bc54643498e961502116c1f31392266c11685b30b6a16dc4e089bd13aa10040f989c90c42227c4e88345905e2732116c1f31392176c21d843708720d143c382ff12160d244ea87ff045a06541a7c99f105a072c4d94349880207cc4e4843708760d143c382ff121e1284485808502122524101899f0e961d0428189c10c423ae44e889ab105e23ec4e689af0f5e02421a2c34513aa07cc4e485db087610dc084899f103a107c1af89ae868b07cc4e4882921ca2732024c04910850a862918ace809313d407b402d880217641508073009200b422a862f0d390906484878705fd07ce0f981d903a609044cf4299887610e41a242638aba1412120c02513aa098c4e287ff032a088c3c38241087610dc21c85df1372266c2e28299067e117448582370a6226bc2aa834884c7098c4b881db03e50d162dd84ad119a1412131c345137a098c2bb89c106ea07cc131857f0ab20ddc2dd8381120a07641a783bb06fd0d3e4fa834f13e10e061ba81f308720e0425680b103b2266a1bbc5bb03e6098c2ac843b087208241d1869f0e96105a1bac24113720d1426c89bc868b098c2bb89c103e6098c2bf855904820ddc1c283bb13a224141a2866906e90e16131857f13a20ddc1bf89d5120a0d140f982630ab209043eb8375886e26e44e684e506e90dfe2df81f304c6156421d85030e960e8c4ea437786ee266a1a7c43b069d0dde0ec81f286eb19ac24141f383e626ca131c1f31366098c2538241004a22440ed81d906ea0e14218837713aa208c1bf89f0870b09041c2842d0cd22632216c4d90cd22a521c2c025094e0dd43348ad3131a27b41bfc43910d10dee127843304990dde0f98385132a2244411899086eb0dec4fa85c31559098e0aa89bc83e707cc13189bc86a712742e490110be6146c2a686df08a5098e1a989cd093a172413187b50482209c0aa83770aee0dd21bbc241085a27521bac58f13aa148c36083c90a2a203a1a9c83104c727440f989bd0b92098c2ac85e884c7098c0f989bd0b9210ec21b81d1133e15542f489af0afe27142ef835e84c707cc4de837501b60ddc1318375084a0dfc4ea837713a216141a943678dda17cc05c8a4b01050d4e3ff89c1133e27142de840b0bbe0d4c0b98366885b172436081c3101e01147ef437782aa07cc4de4375939a10b41bb81f3087610e44de89d1133e15fc2c28195138a27042ef8375110e23e422843758afe0dd44e2437783e626f44e6837702aa1724120882b091616141248ad68917163c228c22113a90dde0aa82638afe27420f9c377139a07cc2288873164a098a228c1f30482051e37690e5028e17a41b7865d14950d262b289d083e7109421c845109260d2448e81f3091625c40e889a31336170c05b821710fe0e04259869f10ae1ef41e187e11039122e258899a83e7127c2498349123a122c120858f1346170c21c80b7042e21fc1c084b30d3e07ca258c241096226e224fc45113350d26228848b0ab2090421d8437137227144ea899b09621ffc2e0819312e207444cf85df0692102c24f44b189b20d92228c4510916124c25882410b1e275410180bd0fc212d63748818896317043ff8451091609042c78555039a267c20589c5093f26bc2ef817306a5114622884a7093e124c4c281d7039a209c4ea891d0406252428e876100e6024437686fb21ca1974050449f8f6a122c120858e891709042bf848b092626e44e8897109b2209c1b289d51336126e10189490c5a1256357828121c9124e1bb89cc89170ddc4e685770afe15644e085bb091610ec004898503ae27844ef89f1080e0e6441389d50b9624744ed83dd05ae10a446e80850a061d2c246c6ed21c2204a245c57f13a2209c4ea8009130a24744d789a71346101c1cc846c84c7098c4ea445b8c66203a228c58513a10dde41589d506ee20c41f989d0882f12ac466850287e72524101862d0b9a1d6c03f88190fc217a21bbc2411372135c1bb882b13a90dde4cd85c3085a20c44e885cb07e60dcc2aa857f135626bc1bb89c487e7105c1f9443189ae137c4c04417933e105c0e88970885b20ac216442f816e240410b4377887208dc06888870e360dda216c87313a90ea61e783c904a10e1e2108250848309040e8838684830ea44ea824110e5105e26f836484830ea42ac85890b06105c4e88241087627544e0899f084609441fd89ab08371d4444a441784820fce4cf81cd13350ea61d4858907e50ea620b83f312e205542e283a9048210e4415841b1406283405885210d0e21fc1c086ed09661a7c398441b88460e744e644178bd217344cd43f3875209041f9882714210fce1d4882b104e036c56743a9875226ca1ddc5c50876140c3a689d08753074c1c3c241133d0e16012897c86cb10e429085c310bd090612085cb06c90dfe291840103b90dde17784aa86a7065421d8439053211740de42f58f3a439a120c35313aa09041bf840b032a10ec21c82f511f2221c0de882713a215541bb89af02e6271217ac5df138a0ddc131c82713a10906131837f1366076c0ec8971133609042ef89c508c617a480880090b46152a120c3ed0b7a1ffc0ca843b087223e4120888710f2258408585ad199e02ec4d385011346029425d869f05e90dfe32689c086f7)) (q (ReplayFast.packedGroup 6 0x7cc3aa869f0d921b1c51a8349155107ce04b822d0b721d2c02a81f314bd07c60f88298854307c400789d10532008c150862f0ea90a8630182990c02008c1fa80a3045a20bc559805506f2296a14cc22d053220944178ad28533003c1168ad710522b3a120c1f1068a08b20f8c6690045035635d87548047008c007822d073a0d7a029c5d1004e203a011c00f045a0d7c38083c3004620cc4168ad70542108c20f8aa9142229c42ee80530bc613541b18a9901aa2af2029c00f045a20cc4168ad7012e16e421c836513220be42178a3480470f3c1e1800f045a0d7c54688251522108c20f84211402298c51e80530046158c2e88a811026205482186ed0ec2044415e4053845a17742918a7d06c62a0402984d514f2035637690e508c6044408a836f0041014e04b822d0bba16e42f28923124a3f6c43d88eb042e25f417c8a1e801f003c116809700a620a406a852711220b4c181879d085a0f2c2108a3d0172088453e81b5143e1f04132818384be0bac03f40d5845a014c414800f012e26cc20c8183085a1d6455780d504820dcc07483b30ed63c4c2ea80c50c622a743e0835909b628a40a480b7053103560078053045a20a44d9818301aa10b20c1c00f00a608b441489b30306275406ac75901a9060e0c181f1045a0cac26d833f142a0d8c2aa8a74867f15541108a0306c62992195c9b303e2100c17f418383e2025c11685b9087203ac3c3832b15022a4419f82ff06fe17440c1824b021a1a7c53e8a1f06932144255433f845a136c1108a7c865703ac3c381f1138a0cac4ea42ff812e08b42dc843b086e215417f432b812e08b42dc843b086e0adc3ac83a305fe211c49385e509ce136c0e7898283e308b404b85db0bba10b40f88a071502108c15b905f2022061454e8a410f8206d451441f1912222945004053939a014c00780db164a19a48728a8114021e1c11685db087610dc19f40538aaa014a0a5c1f10fea19f4195801a80a7003c531866914d9003e007822d106a2c944e6400f845a20b441a800f00a62b4c55b8abf0ab6176c2aa8a7506c6036c50a4053801e08b441a8097087610dc0298abb1566176c2ad837914b60dcc07485550baa29b45528363141a03ac83287870d2a0bfc02b890b0f8221ec10b8a3080a7003c0a583c7092a08b412085db06920de450d87c100a615544fd836314a10d2611685db144e1f040298555140a0d8c5334241955e0de452b414b892a052c1e3849314ae125412090e5012e08b42dc843b086e1e1c3ca879b05fe02444858349101d090611685db012e10ec21b85d50aaa294c528821706c621e412089fa892b0dcc07483fb0ed6168c35d86af11a2015c1e5874910321ba40484493878e025c557849314aa21e41b982170baa2a6a1e3c0d50459052e4e2822d01aa025c1bc849310f2085c54d852302960f0c1e3825300ae2072249c22d087610dc484852505fd0de611680970efe053c43e890306f1003e11688350926003c4e64493845a20b44ea4241848203aa22cc7a10f2e006a0f9c1f3120e11643bf448b89ee0c9a1cbc81f088a0f0c01085af0d2e20520d8c31d072e06c222ec6e50229105e36488168093111c224807f009240620f9c0970876053c284409783e6025c4e4434f8182025219fc173046e416429c4097812e266a06ac34f1381025e04b833f08ba035420b448388020c0c0f680bd0d2a047a06ac0050861008e546856914fd00162ec81990442080c4a480b904ca1d6c3b382bd00fe097c2d784fd0046006409f8073000a035220bcab70ad2156c56b8abf082e10b222ec45d067e33044ea445d867e025c4ea89d10ac6120c4e2417b884605ea218c9c10ad227421d1c9c111220d3e2ad89c4867f0d3c41685dd0ffe16dc0ca833f110e20a41d1897103aa26ca1d1c1b903e6040c47581e50cd24044524438187022af42b48aae8703158c2ad8ab486ff2a042ad8a7e818f031c0e14379887616cc282422d83e6272204bc99b045a07cc1d1837907022b2c55c81f30bb20a6c5428ac7012e20c4561409783e6176414d8a85080210ec291807108ba26141bf8a2d040600245588a4507ba1d2c53482d70a060e64483884d012d0e064cd83a306f210c41c08ad70bb20a6c546883509362b3a241c5d3053611741af4381905e20cc1d1837909060e04548448388620e8c4cd85d91292080c14d862d092a0d7a22ec94904061abc01384558dd20442228c4c50aad10c611683a306f22afc55e843110662a02218c99b0777176414d43a3933608b40f983a3077610b42188ab911222a12218c431150219a44148aba886322444148b25151110b655f889115210eee0f983bb15962afc20bcb25106a2b4a1ddc1f3077620b455c43bb905607cc4168b2515850e8e20083a303e6105c1dd8ab9153a148c2164417880218841d181f308a2115420b85b306fe0adc542441784062524316825f04061d2c21d84010c4211442818085124a04240f98ab90862105a22ac3a307762aec44f8a9c8777080c1dd894888a32a6c15b8a7e8863080c4a4862d09ce097c54081d5130d105e45a8a06874710040f9843b0872129c1d189490406188434f874b06fe0eec55c8aaf082e2aea216c8351575105e28184db10ba24121ddc62d04bd0e8e05c80bc870b1ba4181437f83e60dfc55885bb15410e063348ad286ff) (q (ReplayFast.packedGroup 6 0x6be41a882d167d008e01187b9093e06062808833106a20b46b440238bc206bc01181810a02174408681e4830306bc27885e10af622943ce82d30606153c1e583cf0cb21e3c0c0801b0e561a620c0c76d0d061fca011c1af106620d441681811ad20ffc2e8802310261adc01383718df204420c0c82d106a22941b8818109850dc64528371098506be25e84650d26122424f8501202218fc25d8333035e12cc63084c50971127e2f0849e835f20bc68e8ccb1866318c17081ae8a03140441788291a69140669888251a651226244807c898b17744424489897a119444188a50012042411583b90db212247cc4181905a20d441981811ad20cce19982031292044435b8054898740443ce82d306060f2c26181838f82060c11644c3988e33a46a98c7505ba06ba25ec4bd00f90dc6004901101720b4c1818bc3080a1bcc08f8ce91a0e31d416e88eb07b60dc225ec82d106a20cc2f081e7114a04246b444bba0ca03ac3d3807e897333244758c60896734c42b48d1e830319043ce8819103a060403f44b1a1ee419a256c0392171129e1408818874b0ffc2d184f710260e9440a436b833a0daa250c49d099a1b7c03f441787fe1d9c20b42c9872a1e32067c4dd09ce2faa015c02b15d5025e23185fd012e1262043c2c90332175c067849d010d127e45281e489270b741748b9e866717641fe81ad0df21a742188275091508ae1158333177108ae199849282630c2437690e502221e9c098822b0cfe1cca249cbc507362e92244c48919e634d43a98d208913348c67a874d19dd119627384dd1a350cde2ec87a104c90cce19b833285e70964179828e810f021c261418187960ed425c40c183020304858902a885b19e4340801a875b13dc3a44165802e059403943a58d921e021bccafd105e2bfa0b3c167168220bc59f41679052209459e40a182ce0282163c3050762117a050cbfd014208e64178bfe8143050c3e080a10031065e0df85950215016e09d805a82cf19a400c415782860eec00c40a18832061200cc1430472172c00c891d01421b0444f880f058e071437881968143006446182390032050c0e685cb0bd2252435786bb0406100448e89850dda439402e865d0cbe1d0432884d301420e9439e806300e623b428f824e80330de40ee81430472055c1bc849d0b96066c2d78221049203ac8328873021a1d1437c807f213213f43d981670dbe006486a437982ae050c11c8379093a06642e5820310e6252483885150d8e1ad400d858f074711943e943798442050a0fbc3ff0c41055e8088bfd17ce12240ab8aed085a2f3c0fb8831187e337c2ba8c6a83ef2f3c0a182390b9620c461f8cdf036a0434654415795da122426f8493179e0e8c0a18239108a2bb421684890b961554116831901ae0eb46cd837902ae308c65a8c7d04fa32ea0abc1f701c614b46138c1d02ae30b21bcc3791821124e0a1823915da10b42e5810d0632035c1d68ec08913050c11c8bcf07e620c45ff401f803e11aa0cbc49d20e2065a08ac6ed073a439405c811507861e5402b8091107d07e63e0805682ef22a41ed840904ae05dc1f141f787be0f6c613400f83ee07e4007443b88460a6221cc5d9045910de4178d2688631b2435b801a8473079411c81e6885f34944198d5c847304240a141b7836e1bbc21086890472206c3ca8130885b10b466282e919b910b616e82e11a4906be26e81ae877b137c085415784ae038c2048395059a055a024c5510091003e0e3800e875b0eb405980b118390eb664e80af186d0d1641480308287050c600407b90ca219c065887b077a01ea0a1c34515da050c1d68be7104e20ac5ff8bfd06cf0dbc1b343ad87c21ffc1d68b6d104e20ac5ff8bfd0aaa26145df8b9b05ba038c0f98b8504520f1e12b82cd114d0eb641580db17f90ad634487f4801f003c15a41c7801e071a1d1c40b081231520a1d011179e19a41a28bcf17fa050c4118bfe82872ff41d18aed173607645aa85c503a62db4071836f17b613940a1886b17090e8e5cd8aed05c207645aa85c517ce1a8426f838103a62db21c0c0b102150dfe49d821286f3315463481b5189508a616c825704510dbe2e483498b1217a2085c0e3023221944338fdb05de166c0854345868a2bb41a480db00610d964168bce868b0d941a2834901b60d7a1b2c349068a34a406d88351abd0d8e05284ac86bf20a44168d24868b0d145fd42bb85760eb21a4c1e5068a2bb43348030868b19a419fcc0110522ff217fc3eb05fd0cae18e829c835708047fb81ab09110bfe12b804c85f3194439c42a18d3e0e2214ec88711120834462829c84ff07d413f42998f82061640e8795030909063438596845b02e413241f3a1ca1bb43ca80b9026208ac33e873083e3033c10940978c5201fa011c4f10ba2203c40a877307860f241418699103d003e12082a1001e008c3768ace8047008c20c8241054207c404b800f045a0a6450885dd00fe182c30781f305060e0455e836314e204ec0c642998046106412082a103e2025c007822d056e03ac17e8aa90f0e0a6426d82f905d62af217cc22d0bb60bfa175c6f305050a8682d80228533003c218822c812f008c3008603012e07c40f9c3f50145025e11682a1012e15a441780230cd22aca04bc22d0542178c30186010046003c04b85b9087207c41fa80a3156a) (ReplayFast.packedGroup 6 0x1a7c3aa8c09035a145a142c891003a19a41414167883220743d6889102ce0a6c17e85d9050a19a41bc81b515e10a16004801d16262c1c5878af7105e06c458880971609059e334816681ab017412682851122035418bcbeb105e2fb2142c05d049a0c5c448829b0bb20a141c18459105e073c60b4459839e30521c1c28500ba093418b8891070620bc0da846304b61162231c891064a11621c1c1cf16e10a1602e824d053617644488317050a0bae5ac882f16b50a1602e8891062e09341c184d5050a0baa1c1c5dd0536176417e889108c6096c1c185e5124a21ec10b8283971620bc5c4425b883220743d687a70536169c185825b0862097414144638bba0a6c2ec82fd11220c941a283830bca249443d877f042e2de2192c419103a1eb43d382fd112210c43aa86330f010c5e126805d01ab0c5c82d83250d760354159c6270e75087e10f82b2849b0174448824c88bf085c05b866e849b10b41a7408d811a093222cc1cf189d10b6334805c88571a243fd44138d421a945c643b78eb6006a1b4c0f120490a1614d851308c60254094905b001223bc0928284843f0da410f43a589b613745784383868a15a45ad8c09036a2e2a1a2cb5317ea06d45c1410589e20e92021c1050206010a1a1c71d0a01025604a905a8093066c024427388260d0a0c0c18104e50d06380834482eb20140a140a1803a02820a9c39502e9013e1ee804e806f00dc0a9433787d223a2193c5b90bc909262e8824885eb10242058c52856320cc41a8d50851b20cc12fc0db1811089620388e2812f11741fd811f00aa168c40886bb01220a04193403f88c6160435f879d05ea08948f584f909e217f404b86f30c3a10b401f87f882fb18bc39d411f87f60154409405d823e0ac4419882d106a01746758b2519d101761588835023e05f42f0805d051a2e7a02ec2b1106a20cc08f817d0bc20174673411f82fa0ac408f8835105a20cc0c1cc0d164a302a08fc83510660cdc59282d307860c0c5f580b90306097c379811f171220441508b58866f178402e8c08856305f4158425f8ece097a158c2b117ae20944148bd5164a2f4a173c1290e710ac64048203129218b40b18bd3105e097c5ea428d870a02f40f0405d8dda117440c881f02220f0c02e81e084b718fc140417d82fa036c452818084770b5c5c4417d81b622940be821d906620d4604417d843a07240be8b4c843b042444141af96ee085c5a341ab87f61dd4408417d914a2f54417800901d641945e98bb90f5a1e9c372809100a62f340d88ba707f601544084163a1ca1e9c0d7414191360a5a087cd1b105e3472082c10519920b9c63c410585c20b64649408f87322e42033c6410ede006a021c2e9043a0b8c640402b82fa246200ed0110039008e00080430e7d007601186690bc2008c18283f102c6117c087802b003a077c0b38419103e1bcc40e82810f4e1eb41f8830505861ee4218828d1022189c11d402b80ce008c2f0830507e200ac0d5845f11fa0fc418282c30832207440f86f3020a077c34281410476096c3d1808e80cf019c011801d07e2106440e881f0f5a1bcc1a040678056008c1f88305058617841db82b108b210d41e784a3021e160419b86ab00cd00ae00e802b0f7212cc0b341ab860a0fc40d582c68057008c18283f10cda17842598023085600ac0ef8023003a0fc440e84eb0f5a0d0602e8166805717842708023076200742b581cb00560bf41a741638046007425983bb02cd00ae2c981630055064681d8191052100ae0158f22850b1a14142401da0220072192c6e5020900760118669096600743dc834e83570ec441e81aa85d72f7c4178be0803b008c00e905a807318b41ad401d89860074011803907e2106404a84350c5e0a3603183f10c36072c2564039803a008c1f884c3058623bc2658039050a1a1404a4285893215e41264039804619a4142864f00460fc4259868f0c4a189c01c4285803a008c1f884c3058623bc126820501290a0e1f882850869041620c8282803b008c334801c818309741c1409588320baa00ec0c10046146c2f083f1058e130c22f84b303be10ac04a801d020a189425d4105903a0c9401cc811069d007601c801d07e20b0c082828d0a1d00e600e87a30072129446b8092820b0fc4161845f020a077c11dc4bb00da0d02082c0390969030628e8104811f0fc411d808f051e0f3406081de820b008c28d85e107e2130c22f84b3020a10ac11d828f052609741a786c90505146e28d851d8cd2008a28dc4b30046106440e83f10df21bcc02e834e8a2f2ecc5ac8bc303622fd21a7c34f105e2094605434f981a20a460440438d3e010a0bec5d12085030604a817d069e1294060451388c615c2287c24d0cb64092256c23b095a0a4a25ac23b21710d06102824c821f0fc41db830508bd019e34687fb06821fec3fe84b50c6a019a01fc499007e043a284c7030a023efc3868fc68a031c1c38b8fc089d3067481744c591fe0a4a261c305004512f62db85b517dd12e62ee888511d512d62f7887088b316041db82b10a261a34033863508b112ce4488022852b0a54318828e893f2dc44148b74891313a400d41af88ba0a0425a801a8047008c06d807c8047008c0d78465165220bc5954465906620d459e41af804606bc0c1c2d307960c0c3ce8182835f06bc59488291659))))) (q (q (q (ReplayFast.packedGroup 6 0x208c0ed81d9007e074c2e08425202201ec0388099097e0ef456c4099836a0262038c1d903a62b7c0388b6081332b745af8b7709be0e0203dc1d9007e035c35087251da500fe01f80b301622d12033c1b516b500fe56c80b715b9008e032802317d6208c4358bec8047076401f806703b600fc578806516b217d443c88af1fb6212c1f687ff16b2064c57883f120b6106411190110db62e7c20880e3047e06ec5fe8009012a1e9c5e1821f04aa0c140118435052a0f5c3e2809880cf074c5b8403f80ca076c41181d9007e074c4358b72807f404420c806700e200fc4358b5a80e32d1c5d085f50aaa224443c8b9111462e6a033c86b15e501966058bef03b62bd40ec8b5d083240445d1803f03a62dd201fc0e305c202c403d80a880733e9401f806517962f4c350882300722b9426f806716ce07345a685f5016212bc43f406795ca137c5ea86a10b8240445c982e107022d342e683491792019c2158bce80cf1a842e084df05c20e045a6810b015a02940718bd50aaa2ee420781950ffe177c11b81730236221c445888905de22cc42488c5108e019c36d88190f0e0ab41538071179a09845d383e70f0501c62ae865480cf1c9c333856d0902237c255403980ca01c40328bd3179600e45be9011172606d40eb8b4c807301945e9882317aa15545dc840f03722f2c35085c103ae2d341f68067179e06242ef823702e620dc443814910f6258c0d386dd014a00e4392870f0e423d047a18f3f0de61f2201cc06517a62f2c18380391e622e9c26b87531792029e3268bcc80cf155422c40659056209c5f58c0900ce2dc40e68b5903a22bc4290887f115601945c48093845201de8088b9e80cb15540e68b5917d60744578852110f623742118bc3080e0f8407f849300da10a41c9839517660614105876f0d06125c12787fd00ca00ec2c4809280cf15545e18beb07c21ffc0338b890d4e01dc578901101660b8c5cf89b501c60f1a03bcb890aaa01dc54b8b9f0712107203bcbc317fa08dc443887b03ae0a12033c5551786101c5f585c107c21ffc03b8af12022124c5cf80e300ce2ff42ef823701a2221c5d9887b010a0fdc2908b590b9a0d245ef84d9037e029405382610292098c5fa4067817215545e1840706060d7c2bf879d0de605ac0dd81531fb62ecc46d806708520e4c3fb4077837215545e18beb0b820f843ff81d716b201dc5cf80d3046e2ff418182d30de60f0c1e8834717660b245fa40d3832a101c4438fdb10f6236c0d381a5014a0524069842900722ecc18e877f053a2fd40b5817301f62ff2069c39500722eca03bc1d716b215545e1842104b20bdc54b91970dea20745fe80570f0e08dc2d28887176621ec1fb820b0fca069a01fcfa517de302c5eb8831181a00fc5ba9065039a2d7403b8b8d036a1bfc5d140778aaa07345ae83df114a108c5e3840718162fbc0e88af509be0ba429080b10a5a21fc43d80dd067623743c5811d0852062c14f807707260e540698bb704020fdc179806d049e1a0c0c2403f97ae3e946058831181a15545e3840717de00fc5c6841305ca0ff457a84df016640445d1819781c6065a1fec1d720222d740da8ba2807f2f5c7d28c0b106230342aa8bc7080e2fbc01f8af509be0ba48088ba301c614b45ae85cd07fa0d245f1848d0286177c11b80d1037e221c5db80a5010a029c130814917f216ec131c4ef04c51236606842b8b9a15fc2f4403f981620c4606803f05be0b445d1403f83ae2d741ef8bef0b8606e42aa8bc7181610ac26b8be3007e300411b80d1110e2edc43d81a7034a02940a48038885706e42aa842b08b30d1c1af803f21ee113a215c1b9178e30040c48173060e3cc21e8c0b90aaa0d1c181835f0afe1e74169864100ce12c41e5807f0fe618ac1ad403987ee0c1c1008ff710c213141e88038883b075c5ac435f8afe1e742a9409b83a22dd2038c1d116cd016e4a486bb00e2176422e84010332107c1af805b01350f1633e801a8757346441a8d4682cb03ac0b287b286c70c4420e435f88ba047c03cc60100f106ae3d4813b012206aa03cc6e900f10016200862100090ca6084848c85db0f7420483c4825b21e4484812c85cf0d7c69442b388320d8c4504289a0ca1ba437280eb061e1b0c44e845900a61d04159878082cb4194372816f01d6108c0cd87410e8e22741eb81270512128a051d0e50dda134c7e780570cfa0b9a04dc0790dd20ca405180911e06026c0b2812682971e7c87182ed07561b94374814b0b1610aa15ac76b01d20eac35d86af01b20ad2246c1e5059710042ec86ed091a205487287410122194432e82cb0e71010e021854280b7117402d86bb10290d761ae826085770aec252c09f024e128e14f878a8563167415842c386220b0a231c3f70ed603a43e086b711a1116644e845d01d6419432b805486c70c2c0ef42b18ba60d8c053410f8562043a216cc93106632c21c1cb71105e2dca1bcc2d3069d0176808805c866f2f0c4178bc4864b18bc3198754862f2d145bd8b7903622e0a142cb89042e2d6212dc6250dad0356639883318c1017602e889101aa10b4126cb9f105e2e820b3c25b0649035602e80d50b6216d42db88910536355441786691aa5035602e889101aa19a418b40d580ba416c004889101aa059c126829b05fa1764142866905d60b6412b81b5066e) (ReplayFast.packedGroup 6 0x3f6c11b8be70dda43948708111004100460eb801100ca2f5c5c68ba316ea30345ae840b05ae06cc1cc83a1178d01960eb83a100ce2d9c5b98b5f16c22d9416b839900c9019e1d0845d0b96075c18a8067023e1ba417c881880cf2e9c5bc8b8f169208ac205846c80230cbc0eb83a104560c540088b6716be2d8416b806480230cbc1dc822b032a019c008840f00d62f545c5846d174101ae008840f065e1d7c0d8806b068e0c5c5cc846d179901ae5e78b8508da2e6a008cbb9081600445dc81b316f5019e5a68b45168e2d2c16b8e2100a901965b38b5f16860e345b0402b805601463348022805740440158be90046014460380db17a22e742c3806503e62e1a032c7ff16de06545e08055176200d457782d708121a9c12b83e10f6a2c9487280a317f601ac3c384570bbe08dc44388891152258c1068847136a09e410783210a7202d431184ef059d01562048395063a17ac1764051804604540154041861a2fca015c041004605bc0118be900560792020cbd1180a01045f4802300562bbc01a8bb117a20f6c5ce8409180a0e6c16e842911ba21ec0b08b570652008a015c985005618f4603402b80562e1c1448bd1180a00ac5c380410d860ffc42b402b97a230140158041904e301a015cb9d17a20b5c20483a1071e06cc1658b568047008c0158be9008201440188aef00aa2e7420a830100e101560188aef039e300c040854716ae06d41598b8680a300ac0ac8041039e00ac011804117d22dbc0288b57180a300c0498b8706160a6c2e880811082059c5f98bc1091e2fea028c1d5008300ac0ac802b00460144020843b08720782028c02b17d2300c5c380510392024c5ab4051804600ac020800503c101060158bd1180600fe4188c048057008c0128023005600fc5f58bd317120104422855517662f0c203839500a22d6414281b310f20b8c16b8fdb15e22e7c0e88a9716e208dc5fe4051808215545e1884517662e2420081cd12920e1c5b8860909062e7c5fe82d701a101065c48beb0b9630248088b9f05ae10240208b59071206cc34f839b102a0fec5d94041981240445cf8b8917d610044a4834b0d3e2f0c1cc82ed11ba22a44da80b303ae2bc201fd011007e2f2c5c98b7d05b606d43528b4d080204241288b67080a075c57284df0166065a01fd011007e2e045cb8041108a2eac2aa8bbd072a0bb446d88dd1fb621ec02a8b510efe01445f240558aaa2ef40e6894916d61824241823717cd010604c803fa0220104422803f16ee2de416f840907b60fcc5a2855516f60e5421488dd10f61dfc1a280518b0a21ca01fc0412022172c172805100ca0c6401f80d70692015476040658aaa0b9442281d110e615fc2c28065036a2d845cc8b8f17220b045cd406596922d2c5a180d116a9014602085cb0332330410189490eb6182415e84830b5e13f409f807303ae1e42020c04110622e2a020d0110082019441880668083172c0cc84010696080c4a4862d0da61a5434b88190b5e187c29e8872805f170c389402b811e008c1ff85cb005e2f4c0158845082e24e43b48bb3102a09943a58bf50d6e19ec020843916b101063bf810710fa2f0c48180d9075e1fec2ac857f0a0e13bc5fe402b973e2f4c5f5807b03ae2bc416e8c090812172c020820302122f0c5b8839901c600ac4458fdb1166236c0288429126a0f6c5fe8333176500ae0848b7101c60ffc40a86b70c5a066411f81bb17fa05ac1408333103200ac082845080f730245ac85c317a6172c08681dd07fe172c409874b00822f0c1cc810d16e209441e68b59060e02a4443823717fa0d1c03d851681530f7c43d88bf0e2602947fb828f176607d43e8402f804602a442289390ed200bc3a58be517962eac056843916a102b60838555177902a60178bcb013320c45f6408f80460ffc1c3405589ae137c57340399726023c5d0402f80460ffc2e5881500720b541458287013210e41ff85cb102601cc0a481d7102a1adc316874b04a21014086838700820ea40b48065005e08ac02a8bb916ce2f545d38ae50ebe137c0718bcf00560a0440c84c91de501564188bc5176a0f6c0a0402f80820ffc1c385cb021a204c0eb8065102a1adc02a8763005e02a44188b7315e6137c19981ad02ae20642ef865112962082054ceb917722d9c5ea8bcd091e0ccc5e7402f805e197c40c40998b96043418381dc8073008c01c843907fe0e1c0eb80990b9609441e68041015208ac1dc80ad066a2b92056c04104560ee4418833515e502a604c83ff102a1a7c409810d1d720d441478065014a02b44188b6715ca02a45e640ad96e62bcc5fb80a989be16ec085409981322e4c2498ade81330b7c1708ae48073172c11685cb021a07741ff88130e960e1c020806500f600e45ea8bc516e62d6c5da810717ee0b7c068834717fd00e64188bb916ce2d3401c8ba680f70ffc2e588150d6e09441e6881300aa3fdc100812b0cb6206432f8651058901965c98831174100e60d8875f179a0d1c5e740238046301c5f48c03007200c45778823180a01ec5c38065012706d48088b9c80f710640188aef061601c6450808080cb07545ab402380720194011807117d62e044118bed03b215544488b51177a2f9c0ed8ae9045e074c43c88a316d501c601c80230daa019403881db17122bc40ec828510fe22ac04940718d42)) (q (ReplayFast.packedGroup 6 0x107c2aa839d0301010674c850d08ea3a2a01fc03f00820fec055408b80d60fec83280730dd2059203cc6ed0115014e360845d0a46014c1e186e910361944398405b910e0cc41f1402999f20f0c014881c808300fc0548bb117a2029c03c805b007e00445ab8bc10baa1b040568c050fe2010440740ad9782004436081b117e6117407590650cae014a055c5230021016e01f805b01531f5c00840a780f20782048c16b01e501e601f80c70021016e01f831508ba016c03c81e101d61ea409d80910cfe1cea04dc3e912b500fe01f82b7002100fe5e8803f1805026643d83bf034616640bb40558baa127404b836b01e202fc0e286df0d6a015425340978baa127480c878506d613ac23480bf0dbe01fc14084f703fa16ba049c95321b5009e32585d5203213ac37c827500fe009c1e98550811f1ad4363813a807f0044110803e811743942d4813509a619741cb407b8dda058c33186bb102101ce22a809680d711740c687af0355019e12e826880cb019480581a880cb053c3a8829680ab1bcc0d6807f0502122a028c7c107fe02e414c822d079601447a283b7102101462d186b70862202c0fc8748805f0ae410b402d89de157c20d402b805608ec5e9402b85be0b6c5be402387f60942008c051004626140158023002200b40f98bcb123a01ac5f7402d8056008c008802d03e600bc01cc0db16cd00be0178b93082206e45ea8ae5123a2f5c2e086ed073a43941e1841f0f0e2ee418481310c3200640a38bc9047e15940b9875f03ba163c26c8887029a2e9c0ae82ef056100be18786ed073a18641e183cd032100b60158023002200bc0f9802d123a00e402a870103ba209c12f4055839a015201cc0db16e900b648e802d00ce2e8a016c02d00720b744138af2807300b41d08827178a2bcc0dc83090dda04c430c801903122f840b984d91e6100b648e8af505ba038c48e8af508160c243768131005a186400c80a517c6177c047402f8056008c00881f3007201940174039805e0c3c37680390c32091c39b4039861e0e748728131079a107c3c38ff7104e2ffc5e285a5176900be48e809b123a075c5ae8039014a00bc43c8fdb073a04c420f8c01046e2f1a032c1d100ab209c5b94039861e00b648e839d21ca04c41e6841f0f0e30047fb8bc70b4a2eda008c023130a00ac0118011005a2f2c5c08b9715d200e402a80db16d501563ff82d707ba095c0ca80e300aa236c176882717da15545de804d047e01ca02ac2cd0196107c5de403997962e044618bef05ae042402d849b16d62ef40ab806501a23f6c5d588db108a0bb41cc8bec805b00b401c8b9316ee2b7c35383390166209c5d085551722101c02a81af168e21fc0d9863b11560e4c1ca874b04f62e3c0fa8799073901560e68b61172615545c8840721ca1b34592893d0f0e15640ba84e3173100e601687ff00722df457283eb04ae0b6411488a701b60e745b3841f01c60b345dc40399186102401685cd039a00e44138b8b0aaa2dec5af86cd21ca2c9449e85590f0e05d42718b8280730f8435382d7104e00e42aa834900aa02cc11488a7115a3f6c1e08b2502ea08fc2888b6880ab25b456d8ae300aa08dc59280188073095c3ff8b7315e6038c11488a7073a0b3420f8bc4805b00b45be8b9311862b9416c80b317ae042402d840109362d9c5dc825102ae104407185df012606fc5ea84d9091e029c045402d805a2e8c5bb8adf0672230c56f810900b6126c5b08b9102ae102c11b80d11fb62e3c46d8845007205fa016c0db005a01ec04c8b8d017a077204cc02d08120b5c0ee809380f61ed438085cd069202f457a8b7517c602cc07184d9037e060c2ef815680f71ba4055402d805a2e345af8b8b15ba0b740ee805b09362dec0ab80d1091e2de475c8b82805b077403d85cd05ae0f7420485e9005a00242be849b15ea30345f18bc70166038c26c839909da046203dc2d707ba10245ba8adb16e6016c4a480b316ca1a7c1cc8245136900b60ab82d7081201942ef8fdb11b60bb4016864d00f62bd45f180b301c6023e26c81be80f7016c75c822a805b055c0328fdb11b60bb444380850b9a17a42ac802d181a2fe43e785bb09de140a032c237047e2b8c02d8af4802300ac011801103a201945e5807100d501ce5928be680e31bb418a88c880d7209c5f6406583ae01942aa806b16ee06bc5b08b4717221a9c43c80b71fb618ec11b874b17360c0c2bf82d30f3a0e1437283cb0fe60eb41e2406b83ae01ac5be8b4d07d2095c353845f05aa1bb4464406b8aaa075c0358b5f168a2dec0388b25170901c60ca83e1081220143ff85df046e05cc41b814900e20b5434486710e3e1b5c29a842706562de2038c0d116f21a2418a86710a6a1c7c36b406b8d4e0e244cb8b431696015411b8b2516a901563ff819500aa1a9c16b825707c21024443888d1152258c106804f0e1209e4107831f01ce039405a8623038e22640ff406580ca2e4c033c82717410196402806516fa2f545a683e904ae1a9c05b845f0c760b543a68bcd068e1bb41ce90e50e6e1ce420f861f04b501960328827171501963538389104e2d6a008c02b03a200ac0118011022a2f5c5c68ba317de075c5ae83890d3e008618a8670802300ac011801117de2f2c5c08b9705ea2dac1ee82d70b962fb45e5845d07422ef41cc842911b6) (q (ReplayFast.packedGroup 6 0x35e06d80d6814700a42fb405583aa028c02a8005018d028e165805580aa075405d405583aa034c02a80a2814f2e4c5d3813d16f9028e0ea80d303aa404400e81c901ae0464051882d08162edc5f780a717c61bb487182bf178e0b5406840a78bc2158426a846102e6029c5e340a381461a1c18a85a0814707540e48bcb20222e4c06b85270bc22f2426a80a70dda028c05c8189177201d4235817301e23d0c76d82ab1e59048e0568bb317862d641608bf4823f007401d8b62821b02ec7d24079821a01e2052c0a5002104765928366820b173c082411b81e2257a08cc4bd00210076197801c8223103414e410f863a2f0a086c6ed0386048c086407b873a0f0c03d410d8d821cda02acb2500a9042e1e48551088e01fa04dc911089a026a082c19d09ea4232077c69f000200f2073c50b007903661b28c0081af2dd44168b6681a7034c5ea882d1819034e419882517ad033e205840f177102f607788b6816302c419340b388e63eaa056c32f20220072052c3a5019e2ba2027cbff105e2ff200ec04f0cd200ec045804f003a02cc20c88a10622178405980bd093e155420c81df014a057406c40a58a4e02942ad80ac814b104405288291786039c5fa40a597f22bd405280d6817b02f432340b38cd2034c1f7834f07063ae40ea84110586149c1be85e10b1a0e0c0c48105105e2f14059817308c21c941888f32820b30245e1848f17e9034e33480d281af16cc25c40d38bc2077c1dd834e817b106418888a0815b17b44148bf4814b302c2738af480d703c407684490025013e00e808b0076178408280a5081220cc416806b092a2dd40568bc7046e05cc443887b017a1dc40278b8d06ba2d747e9814910e9013e3b885e1015a2f1c11b8fdb11b62224423888d02e6065420485db05da0e4c34487fd0fea15643c3814d0a6e167c22b804f01ba1bb426940bd8a4e17b405e8bf880d7149c5b98c0d00d63ae45e2837d01ae2fda052c105003a022c01d85e116ce10440858bd5021e2f5c056810d020e221c052835d03c1029645487710ffe2d9c20881950bc22df412b83eb041a0c6c0f083eb07f2034c130815d179602941ad86a704fd043e2b9856f0a8e0ad45e58b7d169a1cb4083410d979a149c2f085fb16ce02b406b8bb8821720945eb8eb900d62f342478bb8820b02ec01d85e1020a0782083cb67046e2ee2082c5d906e6031e10e8bd3105e2f5205dc0bb018d03ee5b38b7101e720ac5ba40d5979606d45be401d81aa19a400e40d58076007406a80f3014217840ea8bfd056608e2079c08b0076007406a8b6d01e62ff45c281fb036a2bb40ea8b5481e7007406a80f317fa050c1f78829105e35841d98419062210d2079c2b717cd035600e866900ba106415b837881970b6486d40b7856e017200ec08b003a032c06a8bcf016e03ec5aa80f307f61dac2b7881105422e1207dc54701e720b460040b7803a02dc06580d5179e12544168d4881ab032c06a883317fd03565e780cb80ba02de00e80b70196006402ac49d0be61bb487280b901e213343ca824100a9032e05b801d019620cc41685731ac1032e05b801d1a4e20942b98d28816f007437690e5073a0dc43d383cd00b2094c398867f0501015602c8730803b022c00e805517fa017444080b717a5015641a805505ce151c4408c31075606d40288c9080ab0174440883501950076045803b003a10bc41a8436803b007402e85e100aa060200ec5e103c603cc00e842d01aa17840c085d91292041407d8464820b17840c089490bb200742168b2901f707ec08786b506e2047a079c5e103023ae441a882f18c603cc02a805c81e734842d98b2b09ce0d3425c40e981920a4a073c17301cb100c32a40d98a6a061206bc173017b149432a408b971e00ec04580d716c202f43348b9e817b20a45d18759112215545cc80bd17362e4411184ef081e05cc47a40d781162e4c41a882d173e12545d140d391260792056c0090295022e01d824d16c22e844128ba31d7201ac0398b991722123c5cd403b815a022c01d81cf172500ee045803b171d02c64868cd4811702c40e7808b015a2e9a058c0b1011602b45d3886b176a19a44178bb28163022c57080ad011602c42f08ba716f22d2466a887f0cd222ac5d9809b06822eac15b8bb6816317840e58109163a33d406d834119e1022e056803b039e022c5ea80db105e2f4a045c1cf01b62f4c04580b10195022e0e780db17a6022c065c82917ad027e4148af4807700ec06581cb07de1784163403b8196036c01d83ef20ca03ac379809f074e034a04fc0cb01b600ec1f780eb20ca1bcc0e5809f01a7034c02e82b7069d027e83286f307de066c191827302be0d5c04f8127040e1e2c00b83550ef2419a01dc3ef084622442aa806d20ca061437984a50d0614d4103837b09d20bc401d817a81a7195c211819b0575032e05685e103ce042406d80c797ae20a45e940bd9732156c5cd408b811607241fd84230ed622942f886211022419415286950da603cc0c590670a69022e24a808a817720d405bc82d181502d608481e6815b02b441a828c816716e42d98c3c815b20d405640b18846118a056c82d01b62ecc5cf8c0b07f61dac074820308460a94231869f16b22fac1c48b8881570b7443140218d8a0082054c195081e1ffc11b888710f6083413380ba814f) (ReplayFast.packedGroup 6 0x40447f18b4f07be01cc21488dd00522ccc04cc0110f72326c43d809902f22ecc75c8d3a8053004401785230ae617dc029845d005100be008802f17bd028e8088b9480e701cc0388bde80e704b408f8be102220174212812b10e6075c2c78b4f00120f7c429842911ba21ec5ef845d00e6048c10b80e10146148a096c11f17be014c008412b881204aa093c12d17c104460888127023d04b64138d428257404402e840b03a2314208fc11f17c5049e8088b9517be0b5c0f98b7e82230444808812305ae2e52091c05d123a2dfa088d01119a60b5c0888c9a823f209c5f04119846e2eea088c7b90021043e06581c5017a4062085c3a90a2a080c0ee410582aa1bb41a9844521d5038667b877f1a6d02ce4a487550f7a02ca06fc2dd046102ee3ff82fe817320ac045407d817201ec00880bb113e01f205dc0110fae02ea05cc10500f502ce00281e6800f001c24e80b906d2133a04cc19307b602bc04c40418082037c05980e11d1904267c387051f110416002805a806b00d402d40e98d8e0cf2072c0e517ae208c5ea40e5906220ac60640e181be11c475040df808202cc23d846f1d1d02ce23f847d01650376242858e80830104286848108ee3e8206cc46908ce163a02ac055207503561b6801081a72ccc66982dd1a29032e3788212817b1eac10a40938822038c049823e8017067417d80bd01f20054005405f82aa0042005c00b00be031e1ea83c900021a7c148813681770684295406b820a01ac2f940b78c5205f205ac3430a121c443918fcc8163231c074403f81c61044667839101950016002803e8103001404040ad800a2dba054c005170d02960028b9c814300145e8409f800a2ec204dc00517f502460028bc081170014601407d800a2d5a03dc005180d01e60028c0480bb00145ee405b800a2bba02ac58311a5014628286910a0500460028010807720ac5e14035800a00d2018c2dd08120a8c11f4027800a00c200ec105003a01ac0859018803b04140358026801f0ce456f4005a0220154028801d001e00ec002405580aa007405d405180aa0074063402f8dda439405c86750f2a016200ec0ad005e404403d889100fa1d6403c801d0cd2003c01d8c5d18b2312462d84e700b60eec607401d803a00be03e805100f50076808807d07760074007808b11d6221c43d807d00f61d6433488910aaa00bc6438cd5184d00be02e84e718560884017405d811623ac7ed89230bba0244110805c81233064642855b064d01ee334800f01a9007603e8669001e0074590809b00f6003c00e882f164602440288b0481370eec03e4091803a003c4178b2315f206d41108b1e80fb19a400780a880f740440454079801e0074570405d85b2038c0fd85671849013e1ca804e80b7176c02e400f80f2003c02d801d0bc202d4002c01d0bc200140f14079801e178402a810c801f016c435901100b610640078325030901762ad80b0801f017483286db00b617c40e580550bc201e403d8341178e2e8c5ae800f171901ee5ac8b89173e003c5e14079803a027c578405d80b621ac03c83bb2022015424f805b00f2110c16a805d0bc201ec1a0905b0db62e345d188eb01c61044049407b80fa017402a8b7118162e7c5c487ff00f501f62aa805a80f723ac4438411032a043c1f1405d80f20174414801d07762bd202ec01d00aa2bc202dc05500b617840c0805d021200740f3405d8bc2016c00e81e480b7404403d805b056e0bf40e58055003a01f4050828300ba0bac5cd8be717fa026c5f8407d80f6016c15b82fd0396015400e852705d602941be85db00720c9c41789250f7e2fda007c40d063a0f940c98cd5015e095c16c887910fe1f7445788ab0b3e200440180cb055e09dc06e80df01c207ac108878b001e05ac09c407b80b60eec03cc01d0f8d016e1a780558cd2036c00e807c809f0f6c356401d80aa013c05b805b0039013e02d8079069d007603c801d009d01e602a84191122007402d8363067d016e334805580aa031c02d883300aa0074048807b17fd016e00e809100f2016a048c0d300ab0154048822100b9015600e805501b220d45fe40d9803a2f3a048c0550175016e02e8bce80ab045459280d9003b404400e4039981200b45fa401d8122007401c83f5058500e602a8039069d01562aa801d803a00e402d805501ab2ecc4178bb480ab016c048803900aa0d3c0e782eb07060cdc3af82c105fa2fda02dc01d00b62e9402d809101aa1d64045840d003a047c5d681730ab6039206ac05b003a00e4054cbb310522eda02dc0910072015406a805b172202a43ac8b4716c20b045cc40a9973e20a45d1405b812210641b1852701aa0624048803900aa21ac18887d502220f64206831d00b620a45ae819316ea2e340b9823705b6095c358405b863a0f642ed8b591712302c5b880a902e6016c0ad4111978620a45e340d5839e024601c80c700aa04440488835169a2e4c028822101a90246088803900aa049c5ac80c70aaa02440fb8809007608941258b9f178600ac5c4827d17d50246048812316e1024601d80eb08461e1c5fa80910231049e01c8bd2805f33f4676802f19150466096877e822300e405d405b88221ffc0c981bd00b620da01cc6690071035e11b8173032a0f6c0688395063a044201cc03900aa20e201cc0391066035c08a80db16e5)))) (q (q (ReplayFast.packedGroup 6 0x863149000801b05b40068036803319a403e8021003100b65788b4110622f5a012ce7d016a39e200ecea3017e3eb200dc0fd002204a4007801b060e17cc0168785012e007406e401b8022055407e40198142209c03c4009801219a402e4009801e404400481d303b6009482d80190cd21b6c00380310036208c5b98ba101262e2a00dcb751746024c5c640098022074c0ed81d900120c4c00d40318062003c57940319046009457a40078022127404580350b9200c41d48007103a20641e186f9102a038443640078022022c01a803100720ea401988730ab2007400787870a7a00ac00340398b920634047845b02bd00d604581d3011607645ac802518161714045905b0db6076c57881d916b22dc40048b89007e01da018cc0b17a6003c4138c08805717240cd849d0b5e4194075853d0cae1d143d9815f087e01242c740098022077420c905b04460fc432b800902aa160c2be8019005612742e485af12b21d1421f8145091100ae00881550afa160c2ac82230f0e0fc420c800f060a10d40118b59000e00e41d38bb28013077482d82230cae00442e480090d3e1ae4365849d044e0c14000402781ca3024605882717a5002600885c9001e009c00485e90b1e111c0af40278022009c0f881dc804f10641f88027060a10d2013c3b10866003c1f8905b002217242f48027052203041ea905b0446195c2e4849d211a089c29e82a8804f088c00885c9001e416c32b823d040a1eec24e8067012a089c00c802318122f0c5b8875f1765008e000871b0e323892007c06d00424044002400797862dc45fe88b117e90016008836f0aaa172404c800503b617a449e81d70ab2003c08e8221000e00b407d8189032a033c011802b004e12a401a87ff10562e245e18bfd17ea095c0b982370062195201ac195171a2f1c6008bf904ae05cc11b86551bc200c67958361110d00b62e4812f0252084c36f84eb0da1009e5e78bb9020e2f345a68bd7110e16fc27787ff010a029c46383b500a1008e5c98ba310562e7a007c005002224f41b78307019202ac35c86cb00ae20741e183cd118e0a3a002c01106de0014043886b03b9001600880050832076482d836f0b9202640c286df0dc602f2002c099003200442aa802316f62d7c5be800f01a22de40028b8d105604745c4402381320064008855500462d845c98adf17220dd45c78005174620ac08e8b9e8047026400c8555031200441b7802700860c6401a802d1032207c3cd83c3080a07b40188bb916ce2f4c0b980231e6100c612b83dd008200c401d882b16e100ee0b9803a80630f746ee882b17862dc411a80e3017600c2020cbc716ea05cc0ca85df01c600c46f0804d038100d65728af1021620ac57a402d8db6024c5b38b71021603ca013c11d002100860368099015a026c01080a920220294038805b014601ec1f58027014200d401880930a920102013c07100b2016a010c06d004206dc01682d1004300443dc807b0ffe026404d80ad014a00841e183cd0832107c050809101ae027c01a821b01710086008802700420172013c05b073a009a036c0db00ba004406380ff084617242aa836f030a074403681550d061b7c13580cd0c6e1a2c12740c7818e108c00881d106de172404c81cd030a18bc08740c781b60172061c155093a17241098815101e030c09083c90a2a0ddc3c2401b8b9217a41f886c523b21eec10986e70dd618a424880cd0036114c2a883cf1172031a085c221002104267538fc3017e3ec2038c07100b903f602e8011025217ca070d07101d1008e272802281bf11f401140d588f2008a069c477004502fe2398022816b11c401140b188de008a057c47f004502ae18380b081270b64049400f8156003a00ec0250039001642280048033006401281428133035404c40a3822a009a04ccb2500bb0174045408184b20fc420a83d680e702d428481090a121c2c38a8f8a800b001401a40658c5e420a02ec701004e016c002810d0e02009c02d800500f6208c02e870101021064450807880bb1c04013831100b50166334802680a71bdc02c404f90de013c75b826f1d9d013e13682711ead01060488395013d00be24c8041004500b6013805a803b12740aa801d0492042a011c0231792014c02e802d169e00bc573802517c608bc5bf804f10d62f82027c05d004a013c5f1405380ba00940298be317c2013e334804e80a721e47ed805d03a62da401788910aaa04640a1404f90462f7a017c1db00b900b602e81d900462f22014c49d0dfe0e7c04184d101fa05c2011c05d00460ea42e58029002221cc110801d211a163c29d84f709f2046c05f84a0805300a4011c02310562f8a014c05d10e60174011883117c221142aa8bbb0146086420480232022401c380842500222ea43dc804f072a0c7418c8b7f11ba387471083e2804700bc5f0882717be008c008889f17c5008e01180db00e6017401181050021008e011802f024d008e5a78011005e2f84039901100ba10943dc8029003200b4204805301a62ccc64d8099110e237411f817f18ce0e6c21180231765014e008805d005e0554029858e805b00440178be12022334c2b98053196600b4666402980221ee45a7802f17c201cc8088009177600a458c8cd318f615cc02980af19660194666402980221ee403980df005e2f840048bbb0732) (q (ReplayFast.packedGroup 5 0x12401f803500de0114012873d004e10f401184fc804b002c07c8081028a00ca006c8c7004a00341c58358801b003436c804d006e0222010c021005a206202ac00f09ee13cc2c740478082014400786ed21ca0e8422280470c3e0044013849d03de020a027c617009b042402680d5016a3a72026ce93015e3e9a023c3a1055100de00687d90f9e0422011c0510085001e3dd80330046001a006c00d006e3e3c0578f90806f035405f8f96804b009401b8f1f017e3c9201bc02500f202bc78e401f806e3f1475480bf1f650076285804d0b5e41f404e400d9d0e3a1405a8e88800701f40018bd90c2e011402f4003800601dc05f80d31f72142c02380748007000c03b801f1f46037c00e851900b6016400f8fb500fa01dc7d180df003a011c0428ecf022600347bd875704863e4a006cfa31d9e044c16a800d047a3e4c004808a801b0a4c0278adc800713fc03b801f00fa040c00d804102a2146402c80031e423ed47bd803f01163e4c006823d1ead000e03e80410a320544081804d09fe01dc02380bf1f9202140438003038a0152045c7cf084e2f52043c00d1e4d021602280850ec901de74d8011003e01f474880b1003a011c03b8045010b41f430b407d803e01f47488e9b016a3a9203ec07d015e02fc7d7407d9f7e03547d1407b95ca017457a40138012004a00fc0470022019c24e802721d6230402f8033008a114c3028601003e13f2012c0251cf500de01b8e95015e3ea203cc0d5016a39ea03bc05f002101d60198010805b193c2fc402b95e220ac016401980560062039c105003101c64788018806700cc00c406f8196006202ac055003101b61bf801880d30d1c00c406782aa006202fc21300310176104801880b715dc00c40598b0a006202bc583003101462be8018809b171c00c404b839a0062024c1d30031010e2f480188077179c00c402f8b960062013c5c9003100160038019002200140418027090a0552013c0190022001480c803b0036020c03788b700e6055400c8011093a172401c88c10096006c03a808c800b006400280110e02076c0618013801e009a002c0190022172400d869f0002010c36f8049026603b407884cb000a1104009908d09f61282002c0190022006c021869f0002172436f8049007604cc265802f01ea074401c8449000a00cc27b807e800b0064002858e8093012409287848093196403440438982004201dc7010076193c020800f098d010602f801880770064008815500760044380801901064064329832d0afe17e201fc1db003100ee0088487010500e6073893a806f02d406a8e9e806b076400cc01900b900c60cf819d0025) (ReplayFast.packedGroup 4 0x4a011c0010a990036119800c801f0004080400d8022019c00c800d0046003c87580028047109400d400f803e0004011800f001a2bc402b88311671008e00c84ff00460034212801b0007000400e849d004e00cc4608baf09ee00a4250853f00064302011c01909fe007c0008051001a109400d80332022077400784850f0a1cf427e8743040600aa006c0230012007c0008af10446003c3d3800c80470004572400b893a009c1b580f9001600cc46084f70106112c0f44019801e0062010c00f01b1007e023801f0002012c0398010803f000433488c2803b003c2c74003802a16ac007853d00a201b408b91570072007c02780030166201c3db8c0c803700040c7400583ba000600080470009000600880050082000400d8739016e1cec00e80ee80030084000806b0021000608b8bd900be0104010800f0b1e1ca40004021801e0082000c0690082006c01d87370d3e00045ec84b70cee014a00ec055030d00362128af3104601ec57a86c70189001e0ee8011098212740248035007e01bc022802500c2012401f803500de011401290c100c6132c00e83cf00ce003c8a9800709220e7401640078b56088c004800f00ba009c0348023000e10cc006401d8066007401b8745044500760228035007e01c4007801d0b1e14f411140378066))) (q (ReplayFast.packedGroup 2 0x24ec2608017002a000c317803d0a7a13dc00340038336003400d800b001d0006020803b0002007c008849d038a1e145d78045004200c2000c0410076007c8088003002212740e2836b008a03dc000400380a2066402580230006113a00fc0690022019c004801b21d5001e03f8818800300040034013803e) (q (ReplayFast.packedGroup 1 0x4003802f0086007400d80031292080c008802f093a41c41d180e8800700140018010800f000400940038032019a000c041003e0004008805100ca) (ReplayFast.packedGroup 0 0x8009003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36240 : (runProg 6 (evenMask 217) (s36240,get4 s36240 0) p36240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h98 h103 h104 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3124 29) 45),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z920 84),Z4211,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1536 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),Z6382,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3456,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1121,Z4531,Z1121,Z1121⟩,⟨Z1838,Z5427,Z1838,Z1838⟩,⟨Z2668,(R Z6821 u104 104),Z2668,Z2668⟩⟩,⟨⟨Z347,Z3708,Z347,Z347⟩,⟨Z1235,Z4774,Z1235,Z1235⟩,⟨Z2152,Z5643,Z2152,Z2152⟩,⟨Z2840,(R Z7146 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z556,Z4011,Z556,Z556⟩,⟨Z1403,(R (R Z4957 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2276,(R Z5998 u104 104),Z2276,Z2276⟩,⟨Z2996,(R Z7661 u104 104),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z969 84),Z4330,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5100,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2529 49),Z6451,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3503,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,Z4603,Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z5477,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z6863,Z2748,Z2748⟩⟩,⟨⟨(R u80 Z381 80),Z3756,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1267 29),Z4834,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u98 Z2180 98),Z5735,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u64 Z2858 64),Z7260,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z671,(R (R Z4062 u12 12) u76 76),Z671,Z671⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4976 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2312 45),(R Z6070 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3033,(R Z7770 u104 104),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1032 84),Z4399,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u98 Z1751 98),Z5183,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2579 49),Z6582,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3566,Z281,Z281⟩,⟨Z1187,Z4694,Z1187,Z1187⟩,⟨(R u98 Z1969 98),Z5529,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2774,(R Z6974 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z4901,Z1330,Z1330⟩,⟨Z2223,Z5783,Z2223,Z2223⟩,⟨(R u113 Z2921 113),(R Z7372 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,(R (R Z4095 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1483 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6154,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3058 64),(R Z7804 u104 104),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z4462,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1791 u39 39),Z5264,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),Z6666,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z306,Z3618,Z306,Z306⟩,⟨Z1211,(R (R Z4738 u12 12) u76 76),Z1211,Z1211⟩,⟨Z2047,Z5577,Z2047,Z2047⟩,⟨(R (R Z2811 u39 39) u63 63),Z7089,(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨(R Z507 u76 76),Z3873,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1362,(R (R Z4923 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2247,Z5860,Z2247,Z2247⟩,⟨Z2978,(R Z7543 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4143,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5018 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z6247,Z2435,Z2435⟩,Z3081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3183,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z925 84),Z4234,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1555 29),(R (R Z5051 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3463,Z174,Z174⟩,⟨Z1135,Z4539,Z1135,Z1135⟩,⟨(R u98 Z1848 98),Z5438,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u84 Z2672 84),Z6833,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z357,Z3716,Z357,Z357⟩,⟨(R u84 Z1240 84),Z4802,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2161 u34 34),Z5650,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u64 Z2845 64),(R Z7150 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4030,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1408,(R (R Z4962 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2285,Z6014,Z2285,Z2285⟩,⟨Z3009,Z7674,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u64 Z3278 64),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u84 Z1019 84),Z4347,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1627 u16 16),Z5122,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6470,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z255,Z3528,Z255,Z255⟩,⟨Z1165,Z4611,Z1165,Z1165⟩,⟨Z1940,Z5496,Z1940,Z1940⟩,⟨Z2755,Z6872,Z2755,Z2755⟩⟩,⟨⟨(R u80 Z387 80),Z3763,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1292 93),Z4855,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,Z5741,Z2197,Z2197⟩,⟨Z2867,(R Z7312 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z696,(R (R Z4070 u12 12) u76 76),Z696,Z696⟩,⟨(R u84 Z1441 84),(R (R Z4981 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2322 109),Z6086,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3038 127),(R Z7774 u104 104),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3335,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z1036 84),Z4407,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u98 Z1756 98),Z5209,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2589 49),(R Z6602 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z289,Z3581,Z289,Z289⟩,⟨Z1193,Z4702,Z1193,Z1193⟩,⟨(R u103 Z2019 103),Z5538,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,Z6979,Z2778,Z2778⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1346,(R (R Z4908 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2230,Z5805,Z2230,Z2230⟩,⟨(R Z2942 u125 125),Z7501,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4103 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1487 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6178,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3062,(R Z7809 u104 104),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,Z4495,Z1101,Z1101⟩,⟨(R u103 Z1809 103),Z5299,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2642,Z6690,Z2642,Z2642⟩⟩,⟨⟨Z321,Z3644,Z321,Z321⟩,⟨Z1221,(R (R Z4742 u12 12) u76 76),Z1221,Z1221⟩,⟨(R Z2052 u39 39),Z5582,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u127 Z2818 127),(R Z7110 u104 104),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z511 u76 76),Z3881,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1374,(R (R Z4927 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2254,Z5869,Z2254,Z2254⟩,⟨Z2984,Z7575,Z2984,Z2984⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4170,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2482 u104 104) u111 111) u128 128),Z6270,(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R (R Z2482 u104 104) u111 111) u128 128)⟩,Z3088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3206 u125 125) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,Z4243,Z954,Z954⟩,⟨(R u29 Z1567 29),Z5067,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6422,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3488,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1143,Z4547,Z1143,Z1143⟩,⟨(R u98 Z1858 98),Z5458,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2681,Z6851,Z2681,Z2681⟩⟩,⟨⟨Z365,Z3725,Z365,Z365⟩,⟨(R u84 Z1244 84),Z4809,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u98 Z2171 98),Z5698,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2850,Z7160,Z2850,Z2850⟩⟩,⟨⟨Z618,Z4039,Z618,Z618⟩,⟨Z1412,(R (R Z4967 u12 12) u76 76),Z1412,Z1412⟩,⟨(R Z2293 u76 76),Z6034,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3023,Z7699,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3282 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1023 84),Z4355,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u80 Z1646 80),Z5142,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2555 113),Z6486,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z3538,Z262,Z262⟩,⟨Z1172,Z4655,Z1172,Z1172⟩,⟨Z1948,Z5503,Z1948,Z1948⟩,⟨Z2763,Z6927,Z2763,Z2763⟩⟩,⟨⟨(R u80 Z396 80),Z3794,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1310,Z4862,Z1310,Z1310⟩,⟨Z2210,Z5747,Z2210,Z2210⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z7335 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4078 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u84 Z1450 84),(R (R Z4986 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2329,Z6114,Z2329,Z2329⟩,⟨(R u127 Z3044 127),Z7784,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1040 84),Z4423,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5225,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2603 113),(R Z6618 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z3589,Z294,Z294⟩,⟨Z1198,Z4714,Z1198,Z1198⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5546,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z2782,(R Z7009 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z480 u12 12),Z3852,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1353,(R (R Z4912 u12 12) u76 76),Z1353,Z1353⟩,⟨(R Z2237 u111 111),Z5811,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2962,Z7509,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4111 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1493 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R Z6202 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3066⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3420,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,Z4503,Z1111,Z1111⟩,⟨Z1824,Z5305,Z1824,Z1824⟩,⟨(R Z2652 u20 20),Z6719,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u103 Z333 103),Z3651,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1227 u20 20),(R (R Z4747 u12 12) u76 76),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2110 109),Z5604,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2823 103),Z7115,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z528,(R (R Z3975 u12 12) u76 76),Z528,Z528⟩,⟨Z1383,(R (R Z4933 u12 12) u76 76),Z1383,Z1383⟩,⟨(R Z2266 u12 12),Z5958,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2988,Z7638,Z2988,Z2988⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4179,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2493 49),Z6350,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z960 u20 20),Z4318,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5089,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2523 49),Z6438,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3495,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1147,Z4579,Z1147,Z1147⟩,⟨(R Z1869 u104 104),Z5468,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2719 113),(R Z6857 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3733,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1251,Z4816,Z1251,Z1251⟩,⟨(R u98 Z2176 98),Z5719,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u64 Z2854 64),Z7233,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4050 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1420,(R (R Z4972 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u45 Z2300 45),Z6054,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3029,(R Z7709 u104 104),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1028 84),Z4374,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5160,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6526,Z2575,Z2575⟩⟩,⟨⟨Z269,Z3546,Z269,Z269⟩,⟨Z1180,Z4675,Z1180,Z1180⟩,⟨(R u98 Z1957 98),Z5522,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2770,(R Z6951 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z429,Z3800,Z429,Z429⟩,⟨Z1322,Z4886,Z1322,Z1322⟩,⟨Z2215,Z5757,Z2215,Z2215⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7345 u104 104),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4083 u12 12) u76 76),Z724,Z724⟩,⟨(R Z1462 u76 76),(R (R Z4991 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2333 45),(R Z6138 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3054,(R Z7798 u104 104),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4454,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),Z5240,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),Z6646,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z3613,Z298,Z298⟩,⟨Z1204,(R (R Z4733 u12 12) u76 76),Z1204,Z1204⟩,⟨Z2043,Z5567,Z2043,Z2043⟩,⟨Z2786,Z7056,Z2786,Z2786⟩⟩,⟨⟨Z492,Z3857,Z492,Z492⟩,⟨Z1357,(R (R Z4917 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2242,Z5854,Z2242,Z2242⟩,⟨Z2970,(R Z7539 u104 104),Z2970,Z2970⟩⟩,⟨⟨(R u80 Z819 80),Z4130,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1500,(R (R Z5012 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2365 109),Z6238,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 Z3070 64)⟩⟩,⟨⟨⟨Z148,Z3451,Z148,Z148⟩,⟨Z1117,Z4515,Z1117,Z1117⟩,⟨Z1828,Z5420,Z1828,Z1828⟩,⟨Z2662,Z6755,Z2662,Z2662⟩⟩,⟨⟨(R u103 Z342 103),Z3675,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1231,Z4755,Z1231,Z1231⟩,⟨(R u109 Z2122 109),Z5613,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7123,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R Z536 u12 12),Z3997,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1396,(R (R Z4953 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2270,Z5978,Z2270,Z2270⟩,⟨Z2992,(R Z7652 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z901,Z4198,Z901,Z901⟩,⟨(R u93 Z1532 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),Z6366,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 (R u29 Z3125 29) 45),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z921 84),Z4219,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1552,(R (R Z5047 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u113 Z2507 113),Z6386,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3458,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1124,Z4534,Z1124,Z1124⟩,⟨(R Z1839 u34 34),Z5434,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u84 Z2669 84),Z6826,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z353,Z3710,Z353,Z353⟩,⟨Z1237,Z4799,Z1237,Z1237⟩,⟨(R Z2157 u34 34),Z5644,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2841,(R Z7147 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z557,Z4015,Z557,Z557⟩,⟨Z1404,(R (R Z4959 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2279,Z6002,Z2279,Z2279⟩,⟨Z2997,(R Z7662 u104 104),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3275 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z970 84),Z4331,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5109,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2531 49),Z6458,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3505,Z244,Z244⟩,⟨Z1158,Z4606,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5478,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2749,Z6864,Z2749,Z2749⟩⟩,⟨⟨Z382,Z3758,Z382,Z382⟩,⟨(R u93 Z1281 93),Z4835,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u98 Z2182 98),Z5736,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2859,(R Z7265 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4063 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z4977 u12 12) u76 76),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2314 109),Z6074,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3034,(R Z7771 u104 104),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3324,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1033 84),Z4402,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u98 Z1753 98),Z5184,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2586 49),Z6586,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z286,Z3572,Z286,Z286⟩,⟨Z1190,Z4695,Z1190,Z1190⟩,⟨(R Z1974 u104 104),Z5532,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2775,Z6975,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z447 65),Z3824,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,(R (R Z4904 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2224,Z5784,Z2224,Z2224⟩,⟨(R u113 Z2927 113),(R Z7373 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4098 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1484 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z6158,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3059 64),(R Z7805 u104 104),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,Z4471,Z1091,Z1091⟩,⟨(R u103 Z1796 103),Z5265,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2628,Z6674,Z2628,Z2628⟩⟩,⟨⟨Z308,Z3619,Z308,Z308⟩,⟨Z1215,(R (R Z4739 u12 12) u76 76),Z1215,Z1215⟩,⟨Z2048,Z5578,Z2048,Z2048⟩,⟨(R (R Z2812 u39 39) u63 63),(R Z7099 u104 104),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R Z508 u76 76),Z3874,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1368,(R (R Z4924 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2248,Z5863,Z2248,Z2248⟩,⟨Z2979,(R Z7544 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z827 80),Z4146,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1505 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2452 64),Z6250,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3201,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z927,Z4238,Z927,Z927⟩,⟨(R u29 Z1556 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z6406,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3464,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1137,Z4542,Z1137,Z1137⟩,⟨Z1852,Z5439,Z1852,Z1852⟩,⟨(R u84 Z2673 84),(R Z6848 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z359,Z3718,Z359,Z359⟩,⟨Z1241,Z4803,Z1241,Z1241⟩,⟨(R u98 Z2164 98),Z5669,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2846,Z7152,Z2846,Z2846⟩⟩,⟨⟨(R Z562 u76 76),Z4034,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1409,(R (R Z4963 u12 12) u76 76),Z1409,Z1409⟩,⟨(R Z2290 u76 76),Z6018,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3020 u63 63),Z7678,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3279 64),Z35,Z35⟩,⟨(R u84 Z1020 84),Z4350,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u80 Z1638 80),Z5123,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),Z6474,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z256,Z3531,Z256,Z256⟩,⟨Z1167,Z4614,Z1167,Z1167⟩,⟨(R Z1945 u34 34),Z5499,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2757,Z6889,Z2757,Z2757⟩⟩,⟨⟨(R u80 Z390 80),Z3765,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1293 93),Z4856,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,Z5743,Z2198,Z2198⟩,⟨Z2870,Z7320,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4071 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1443,(R (R Z4982 u12 12) u76 76),Z1443,Z1443⟩,⟨(R u109 Z2324 109),Z6090,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,Z7776,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3337,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z1037 84),Z4410,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 Z1757 98),Z5216,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2590 49),(R Z6606 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3582,Z290,Z290⟩,⟨Z1195,Z4703,Z1195,Z1195⟩,⟨(R u103 Z2022 103),Z5539,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2779,Z6985,Z2779,Z2779⟩⟩,⟨⟨Z465,Z3843,Z465,Z465⟩,⟨Z1347,(R (R Z4909 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2231,Z5807,Z2231,Z2231⟩,⟨Z2946,Z7503,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4106 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1489 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6182,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3063 64),Z7820,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3401,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,Z4498,Z1105,Z1105⟩,⟨(R Z1815 u97 97),Z5300,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2645,Z6694,Z2645,Z2645⟩⟩,⟨⟨(R Z323 u39 39),Z3645,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1222 u20 20),(R (R Z4744 u12 12) u76 76),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2053 u39 39),Z5584,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2819 103),Z7111,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z512,Z3892,Z512,Z512⟩,⟨Z1375,(R (R Z4928 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2259,Z5907,Z2259,Z2259⟩,⟨Z2985,Z7576,Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4174,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),(R (R Z5025 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6274,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u125 125) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z957 u20 20),Z4246,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1580 93),Z5068,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6426,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3489,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1144,Z4574,Z1144,Z1144⟩,⟨(R u98 Z1859 98),Z5460,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2682 49),Z6853,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,Z3729,Z366,Z366⟩,⟨(R u84 Z1245 84),Z4810,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u98 Z2173 98),Z5700,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u64 Z2851 64),(R Z7180 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4042,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1413,(R (R Z4968 u12 12) u76 76),Z1413,Z1413⟩,⟨(R Z2294 u76 76),Z6038,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3024 u63 63),Z7700,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3283 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1024 84),Z4358,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u80 Z1649 80),Z5145,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6502 u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z263,Z3540,Z263,Z263⟩,⟨Z1174,Z4659,Z1174,Z1174⟩,⟨(R Z1949 u34 34),Z5511,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2764,Z6947,Z2764,Z2764⟩⟩,⟨⟨(R Z402 u104 104),Z3795,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1315,Z4864,Z1315,Z1315⟩,⟨Z2211,Z5748,Z2211,Z2211⟩,⟨(R Z2888 u128 128),Z7336,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4079 u12 12) u76 76),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1452,(R (R Z4987 u12 12) u76 76),Z1452,Z1452⟩,⟨(R u45 Z2330 45),Z6118,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3049,Z7785,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1041 84),Z4435,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5226,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2604 113),Z6630,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z295,Z3591,Z295,Z295⟩,⟨Z1199,Z4715,Z1199,Z1199⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5547,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2783,(R Z7011 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R Z481 u12 12),Z3854,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1354,(R (R Z4914 u12 12) u76 76),Z1354,Z1354⟩,⟨(R Z2238 u111 111),Z5812,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2965,(R Z7514 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4114 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1494 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z6210,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3422,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1112,Z4506,Z1112,Z1112⟩,⟨Z1825,Z5307,Z1825,Z1825⟩,⟨(R Z2653 u20 20),(R Z6723 u104 104),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u103 Z335 103),Z3656,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u84 Z1228 84),(R (R Z4748 u12 12) u76 76),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2115 109),Z5605,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7120 u104 104),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z531,Z3990,Z531,Z531⟩,⟨Z1386,(R (R Z4934 u12 12) u76 76),Z1386,Z1386⟩,⟨(R Z2267 u12 12),Z5962,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2989,Z7639,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4182,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2494 49),Z6353,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z4319,Z962,Z962⟩,⟨(R u93 Z1590 93),Z5092,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6442,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,Z4595,Z1148,Z1148⟩,⟨Z1871,Z5469,Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R Z6858 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3735,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,Z4822,Z1254,Z1254⟩,⟨(R u98 Z2177 98),Z5721,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u64 Z2855 64),Z7235,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4051 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1426,(R (R Z4973 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u45 Z2303 45),Z6055,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 Z3030 127),(R Z7710 u104 104),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1029 84),Z4378,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5173,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6570 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z270,Z3547,Z270,Z270⟩,⟨Z1181,Z4679,Z1181,Z1181⟩,⟨Z1960,Z5526,Z1960,Z1960⟩,⟨Z2771,Z6956,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z4890,Z1323,Z1323⟩,⟨Z2217,Z5770,Z2217,Z2217⟩,⟨(R (R Z2892 u104 104) u128 128),Z7351,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4086 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),Z6142,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3055,(R Z7800 u104 104),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4455,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1787 u39 39),Z5241,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),Z6654,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z299,Z3614,Z299,Z299⟩,⟨Z1205,(R (R Z4734 u12 12) u76 76),Z1205,Z1205⟩,⟨Z2044,Z5572,Z2044,Z2044⟩,⟨Z2787,(R Z7060 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z502,Z3861,Z502,Z502⟩,⟨Z1358,(R (R Z4918 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2243,Z5855,Z2243,Z2243⟩,⟨Z2973,(R Z7540 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z823 80),Z4131,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1501 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6242,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3452,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1118,Z4518,Z1118,Z1118⟩,⟨Z1835,Z5421,Z1835,Z1835⟩,⟨(R u84 Z2663 84),(R Z6756 u104 104),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u103 Z344 103),Z3677,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1232 84),Z4758,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2128 109),Z5620,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z2831 127),Z7125,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z537 u12 12),Z4006,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1400,(R (R Z4954 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2271,Z5982,Z2271,Z2271⟩,⟨Z2993,Z7655,Z2993,Z2993⟩⟩,⟨⟨(R Z904 u20 20),Z4203,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1533 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2499 49),(R Z6370 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z922 84),Z4227,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1553,(R (R Z5048 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6390,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3460,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1133,Z4535,Z1133,Z1133⟩,⟨(R u98 Z1846 98),Z5436,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u84 Z2670 84),Z6830,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z354,Z3712,Z354,Z354⟩,⟨(R u84 Z1238 84),Z4800,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2158 u34 34),Z5645,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2843,(R Z7148 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z559 u76 76),Z4021,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1406,(R (R Z4960 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2280,Z6006,Z2280,Z2280⟩,⟨Z2998,(R Z7663 u104 104),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3276 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z988,Z4334,Z988,Z988⟩,⟨Z1606,Z5118,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R Z6462 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3506,Z247,Z247⟩,⟨Z1160,Z4607,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5479,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,Z6869,Z2750,Z2750⟩⟩,⟨⟨(R u80 Z384 80),Z3759,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1286 93),Z4839,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,Z5739,Z2185,Z2185⟩,⟨(R u64 Z2860 64),(R Z7266 u104 104),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4066 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z4979 u12 12) u76 76),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3035,(R Z7772 u104 104),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3325,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z1034 84),Z4403,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u98 Z1754 98),Z5185,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2587 49),Z6590,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z287,Z3575,Z287,Z287⟩,⟨Z1191,Z4698,Z1191,Z1191⟩,⟨(R u103 Z2015 103),Z5536,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2776,Z6976,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z452 65),Z3825,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1336,(R (R Z4906 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2225,Z5797,Z2225,Z2225⟩,⟨(R u113 Z2933 113),(R Z7374 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4099 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1485 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6162,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3060,(R Z7806 u104 104),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3392,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z4479,Z1095,Z1095⟩,⟨(R u103 Z1797 103),Z5272,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2636,Z6678,Z2636,Z2636⟩⟩,⟨⟨Z314,Z3620,Z314,Z314⟩,⟨Z1216,(R (R Z4740 u12 12) u76 76),Z1216,Z1216⟩,⟨Z2049,Z5579,Z2049,Z2049⟩,⟨(R u127 Z2815 127),Z7101,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z509 u76 76),Z3875,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1369,(R (R Z4925 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2250,Z5864,Z2250,Z2250⟩,⟨Z2982,Z7567,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4154,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2457 u16 16),Z6258,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3202,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z4239,Z934,Z934⟩,⟨(R u29 Z1564 29),(R (R Z5054 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6414,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3465,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1140,Z4543,Z1140,Z1140⟩,⟨Z1853,Z5441,Z1853,Z1853⟩,⟨(R u84 Z2674 84),Z6849,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z360,Z3719,Z360,Z360⟩,⟨Z1242,Z4804,Z1242,Z1242⟩,⟨Z2165,Z5693,Z2165,Z2165⟩,⟨Z2847,Z7155,Z2847,Z2847⟩⟩,⟨⟨(R Z563 u76 76),Z4035,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1410,(R (R Z4964 u12 12) u76 76),Z1410,Z1410⟩,⟨(R Z2291 u76 76),Z6022,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3021 u63 63),Z7679,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3280 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1021 84),Z4351,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1640 80),Z5132,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),Z6478,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z260,Z3533,Z260,Z260⟩,⟨Z1169,Z4615,Z1169,Z1169⟩,⟨(R Z1946 u34 34),Z5500,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2760,(R Z6893 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z391,Z3773,Z391,Z391⟩,⟨Z1304,Z4857,Z1304,Z1304⟩,⟨Z2199,Z5744,Z2199,Z2199⟩,⟨Z2873,(R Z7324 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4074 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u84 Z1444 84),(R (R Z4984 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2326 109),Z6094,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 Z3042 127),Z7777,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨(R u84 Z1038 84),Z4414,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5217,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2591 49),(R Z6610 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z3585,Z292,Z292⟩,⟨Z1196,Z4710,Z1196,Z1196⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5544,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2780,Z6986,Z2780,Z2780⟩⟩,⟨⟨Z466,Z3847,Z466,Z466⟩,⟨Z1348,(R (R Z4910 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2235,Z5808,Z2235,Z2235⟩,⟨Z2958,(R Z7504 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4107 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1490 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6186,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3064 64),Z7833,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,Z4499,Z1107,Z1107⟩,⟨Z1818,Z5303,Z1818,Z1818⟩,⟨(R Z2650 u20 20),Z6702,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u103 Z330 103),Z3647,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1224 u20 20),(R (R Z4745 u12 12) u76 76),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2056,Z5594,Z2056,Z2056⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7112,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z524,(R (R Z3973 u12 12) u76 76),Z524,Z524⟩,⟨Z1380,(R (R Z4931 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2263,Z5935,Z2263,Z2263⟩,⟨Z2986,(R Z7597 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4175,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5026 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2491 49),Z6278,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3208 u125 125) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z958 u20 20),Z4247,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1581 93),Z5069,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6430,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z194,Z3491,Z194,Z194⟩,⟨Z1145,Z4575,Z1145,Z1145⟩,⟨(R u98 Z1860 98),Z5464,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2708 113),Z6854,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z369,Z3730,Z369,Z369⟩,⟨(R u84 Z1246 84),Z4814,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2174,Z5713,Z2174,Z2174⟩,⟨Z2852,Z7203,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4043,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1414,(R (R Z4969 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6046,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3026 127),(R Z7705 u104 104),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3284 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),Z4359,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1654 u128 128),Z5152,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2557 113),Z6510,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z266,Z3542,Z266,Z266⟩,⟨Z1175,Z4663,Z1175,Z1175⟩,⟨(R Z1950 u34 34),Z5515,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2768,Z6948,Z2768,Z2768⟩⟩,⟨⟨Z406,Z3797,Z406,Z406⟩,⟨Z1316,Z4865,Z1316,Z1316⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨(R Z2889 u104 104),Z7340,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z715,(R (R Z4081 u12 12) u76 76),Z715,Z715⟩,⟨(R u84 Z1454 84),(R (R Z4988 u12 12) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2331 45),Z6122,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,Z7788,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,Z4443,Z1042,Z1042⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5229,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2605 113),Z6634,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z3594,Z296,Z296⟩,⟨Z1201,Z4722,Z1201,Z1201⟩,⟨Z2041,Z5548,Z2041,Z2041⟩,⟨Z2784,(R Z7045 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R Z483 u12 12),Z3855,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1355,(R (R Z4915 u12 12) u76 76),Z1355,Z1355⟩,⟨(R Z2240 u111 111),Z5814,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2967,(R Z7531 u104 104),Z2967,Z2967⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4115 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1496 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),Z6214,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3068⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3427,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z4507,Z1114,Z1114⟩,⟨Z1826,Z5308,Z1826,Z1826⟩,⟨(R Z2654 u20 20),Z6736,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u103 Z336 103),Z3672,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1229,(R (R Z4749 u12 12) u76 76),Z1229,Z1229⟩,⟨(R u109 Z2116 109),Z5606,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2828 127),Z7121,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z533 u12 12),Z3991,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1394,(R (R Z4935 u12 12) u76 76),Z1394,Z1394⟩,⟨(R Z2268 u12 12),Z5966,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2990,Z7640,Z2990,Z2990⟩⟩,⟨⟨Z883,Z4183,Z883,Z883⟩,⟨(R u93 Z1530 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2495 49),Z6354,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z967 84),Z4326,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1591 93),Z5096,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z6449,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3500,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1149,Z4599,Z1149,Z1149⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5475,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2731 u125 125),(R Z6860 u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z379 u16 16),Z3737,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1255 29),Z4827,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z5722,Z2178,Z2178⟩,⟨Z2856,(R Z7257 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4054 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4974 u12 12) u76 76),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2306 45),Z6058,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3031 127),Z7718,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1030 84),Z4379,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u98 Z1749 98),Z5175,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2577 49),Z6574,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z273,Z3550,Z273,Z273⟩,⟨Z1184,Z4683,Z1184,Z1184⟩,⟨(R u98 Z1967 98),Z5527,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2772,Z6971,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z4898,Z1327,Z1327⟩,⟨Z2218,Z5774,Z2218,Z2218⟩,⟨Z2893,(R Z7362 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4087 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),Z6146,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3056,(R Z7801 u104 104),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4458,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),Z5243,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),Z6658,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3615,Z300,Z300⟩,⟨Z1209,(R (R Z4736 u12 12) u76 76),Z1209,Z1209⟩,⟨Z2045,Z5573,Z2045,Z2045⟩,⟨(R (R Z2808 u39 39) u63 63),Z7062,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z504,Z3866,Z504,Z504⟩,⟨Z1359,(R (R Z4919 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2244,Z5857,Z2244,Z2244⟩,⟨Z2975,(R Z7541 u104 104),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4134,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6245,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3072⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3454,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1119,Z4519,Z1119,Z1119⟩,⟨Z1836,Z5425,Z1836,Z1836⟩,⟨Z2665,Z6758,Z2665,Z2665⟩⟩,⟨⟨(R u103 Z345 103),Z3679,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u84 Z1233 84),Z4764,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z2133 u97 97),Z5621,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u103 Z2832 103),(R Z7137 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z551,Z4007,Z551,Z551⟩,⟨Z1401,(R (R Z4955 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2273,Z5986,Z2273,Z2273⟩,⟨Z2994,Z7657,Z2994,Z2994⟩⟩,⟨⟨(R Z906 u20 20),Z4206,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1534 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2501 49),Z6374,(R u49 Z2501 49),(R u49 Z2501 49)⟩,(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3169 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z924 84),Z4231,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1554 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6394,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3462,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1134,Z4538,Z1134,Z1134⟩,⟨(R u98 Z1847 98),Z5437,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2671,(R Z6831 u104 104),Z2671,Z2671⟩⟩,⟨⟨Z356,Z3715,Z356,Z356⟩,⟨(R u84 Z1239 84),Z4801,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2159,Z5648,Z2159,Z2159⟩,⟨Z2844,(R Z7149 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R Z560 u76 76),Z4027,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1407,(R (R Z4961 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2282,Z6010,Z2282,Z2282⟩,⟨Z2999,Z7673,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3277 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1016 84),Z4343,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u64 Z1624 64),Z5121,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2550 113),Z6466,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z3527,Z249,Z249⟩,⟨Z1161,Z4610,Z1161,Z1161⟩,⟨Z1924,Z5494,Z1924,Z1924⟩,⟨Z2754,Z6871,Z2754,Z2754⟩⟩,⟨⟨Z385,Z3760,Z385,Z385⟩,⟨(R u93 Z1287 93),Z4849,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z5740,Z2189,Z2189⟩,⟨Z2863,(R Z7267 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4067 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1440,(R (R Z4980 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6082,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3037 127),(R Z7773 u104 104),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1035 84),Z4406,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 Z1755 98),Z5188,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2588 49),Z6594,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z288,Z3579,Z288,Z288⟩,⟨Z1192,Z4699,Z1192,Z1192⟩,⟨(R u103 Z2016 103),Z5537,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2777,Z6977,Z2777,Z2777⟩⟩,⟨⟨Z455,Z3829,Z455,Z455⟩,⟨Z1345,(R (R Z4907 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2229,Z5803,Z2229,Z2229⟩,⟨(R u113 Z2934 113),(R Z7493 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z776 u111 111),(R (R Z4102 u12 12) u76 76),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1486 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z6170,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3061,(R Z7808 u104 104),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3393,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1098,Z4487,Z1098,Z1098⟩,⟨(R u103 Z1798 103),Z5273,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2640,Z6682,Z2640,Z2640⟩⟩,⟨⟨Z317,Z3642,Z317,Z317⟩,⟨Z1217,(R (R Z4741 u12 12) u76 76),Z1217,Z1217⟩,⟨Z2050,Z5581,Z2050,Z2050⟩,⟨(R u103 Z2816 103),Z7107,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z510,Z3879,Z510,Z510⟩,⟨Z1370,(R (R Z4926 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2253,Z5866,Z2253,Z2253⟩,⟨Z2983,(R Z7570 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z4155,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2474 80),(R Z6262 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3205 u125 125) u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z936,Z4242,Z936,Z936⟩,⟨(R u29 Z1565 29),Z5060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R Z6418 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3467,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1142,Z4546,Z1142,Z1142⟩,⟨Z1854,Z5449,Z1854,Z1854⟩,⟨Z2675,Z6850,Z2675,Z2675⟩⟩,⟨⟨Z363,Z3724,Z363,Z363⟩,⟨Z1243,Z4806,Z1243,Z1243⟩,⟨(R u98 Z2170 98),Z5694,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u64 Z2849 64),Z7158,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z564,Z4038,Z564,Z564⟩,⟨Z1411,(R (R Z4966 u12 12) u76 76),Z1411,Z1411⟩,⟨(R Z2292 u76 76),Z6030,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R Z3022 u63 63),(R Z7697 u104 104),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3281 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1022 84),Z4354,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u80 Z1644 80),Z5133,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6482,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z261,Z3536,Z261,Z261⟩,⟨Z1170,Z4651,Z1170,Z1170⟩,⟨(R Z1947 u34 34),Z5501,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2762,Z6905,Z2762,Z2762⟩⟩,⟨⟨(R u80 Z393 80),Z3793,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1307,Z4859,Z1307,Z1307⟩,⟨Z2209,Z5745,Z2209,Z2209⟩,⟨Z2879,Z7332,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4075 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u84 Z1448 84),(R (R Z4985 u12 12) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6106,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨(R u127 Z3043 127),Z7782,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1039 84),Z4422,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5219,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2602 113),(R Z6614 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z3586,Z293,Z293⟩,⟨Z1197,Z4711,Z1197,Z1197⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5545,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2781,Z7004,Z2781,Z2781⟩⟩,⟨⟨Z478,Z3850,Z478,Z478⟩,⟨Z1349,(R (R Z4911 u12 12) u76 76),Z1349,Z1349⟩,⟨(R Z2236 u111 111),Z5809,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2959,Z7507,Z2959,Z2959⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4110 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1491 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z6198,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3065 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,Z4502,Z1108,Z1108⟩,⟨Z1823,Z5304,Z1823,Z1823⟩,⟨(R Z2651 u20 20),Z6713,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z332,Z3649,Z332,Z332⟩,⟨(R Z1226 u20 20),(R (R Z4746 u12 12) u76 76),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u45 Z2084 45),Z5601,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2822 127),Z7113,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z525,(R (R Z3974 u12 12) u76 76),Z525,Z525⟩,⟨Z1381,(R (R Z4932 u12 12) u76 76),Z1381,Z1381⟩,⟨(R Z2265 u12 12),Z5954,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2987,(R Z7635 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4178,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5027 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),Z6286,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3209 u125 125),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z959 u20 20),Z4314,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1582 93),Z5070,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6434,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3493,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,Z4578,Z1146,Z1146⟩,⟨Z1864,Z5466,Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R Z6856 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z372,Z3732,Z372,Z372⟩,⟨Z1247,Z4815,Z1247,Z1247⟩,⟨Z2175,Z5718,Z2175,Z2175⟩,⟨Z2853,(R Z7207 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4049 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1417,(R (R Z4970 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u45 Z2299 45),Z6050,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3028,(R Z7706 u104 104),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R Z3286 u63 63) 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1026 84),Z4362,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5159,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6514,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z267,Z3545,Z267,Z267⟩,⟨Z1177,Z4667,Z1177,Z1177⟩,⟨(R u98 Z1956 98),Z5516,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2769,Z6950,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z408 1),Z3799,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,Z4872,Z1321,Z1321⟩,⟨Z2214,Z5754,Z2214,Z2214⟩,⟨(R (R Z2890 u104 104) u128 128),Z7341,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z722,(R (R Z4082 u12 12) u76 76),Z722,Z722⟩,⟨(R u84 Z1457 84),(R (R Z4989 u12 12) u76 76),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2332 45),Z6134,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3053 64),(R Z7797 u104 104),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3357,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z4447,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5230,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6638,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z297,Z3595,Z297,Z297⟩,⟨Z1203,Z4723,Z1203,Z1203⟩,⟨Z2042,Z5554,Z2042,Z2042⟩,⟨Z2785,Z7047,Z2785,Z2785⟩⟩,⟨⟨Z491,Z3856,Z491,Z491⟩,⟨Z1356,(R (R Z4916 u12 12) u76 76),Z1356,Z1356⟩,⟨(R Z2241 u111 111),Z5845,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2968,Z7534,Z2968,Z2968⟩⟩,⟨⟨(R u80 Z818 80),Z4122,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5010 u12 12) u76 76),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2364 109),Z6218,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3069 64)⟩⟩,⟨⟨⟨Z141,Z3430,Z141,Z141⟩,⟨Z1116,Z4514,Z1116,Z1116⟩,⟨Z1827,Z5419,Z1827,Z1827⟩,⟨(R u84 Z2661 84),(R Z6740 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u103 Z341 103),Z3674,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1230,Z4753,Z1230,Z1230⟩,⟨(R u109 Z2121 109),Z5608,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),Z7122,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z534 u12 12),Z3994,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1395,(R (R Z4952 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2269,Z5974,Z2269,Z2269⟩,⟨Z2991,Z7641,Z2991,Z2991⟩⟩,⟨⟨Z900,Z4194,Z900,Z900⟩,⟨(R u93 Z1531 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),Z6355,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z968 84),Z4327,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5097,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2527 49),Z6450,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3501,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z4602,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5476,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z6861 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z380,Z3741,Z380,Z380⟩,⟨(R u29 Z1266 29),Z4829,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u98 Z2179 98),Z5734,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u64 Z2857 64),Z7259,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4055 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1435 u20 20),(R (R Z4975 u12 12) u76 76),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2307 45),Z6066,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u127 Z3032 127),(R Z7769 u104 104),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3320,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z1031 84),Z4382,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u98 Z1750 98),Z5180,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,Z3564,Z277,Z277⟩,⟨Z1186,Z4687,Z1186,Z1186⟩,⟨(R u98 Z1968 98),Z5528,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2773,Z6973,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z441 65),Z3818,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z4899,Z1329,Z1329⟩,⟨Z2219,Z5776,Z2219,Z2219⟩,⟨(R u49 Z2895 49),(R Z7371 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4094 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z6150,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3057 64),(R Z7803 u104 104),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3382,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z4459,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z5253,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6662,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z303,Z3617,Z303,Z303⟩,⟨Z1210,(R (R Z4737 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2046,Z5574,Z2046,Z2046⟩,⟨(R Z2810 u39 39),(R Z7087 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z506 u76 76),Z3868,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1360,(R (R Z4922 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2245,Z5858,Z2245,Z2245⟩,⟨Z2976,(R Z7542 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4135,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1503 29),(R (R Z5017 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z6246,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3080⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3455,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1120,Z4527,Z1120,Z1120⟩,⟨Z1837,Z5426,Z1837,Z1837⟩,⟨(R u84 Z2667 84),(R Z6798 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u103 Z346 103),Z3691,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1234 84),Z4765,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7145 u104 104),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z554,Z4010,Z554,Z554⟩,⟨Z1402,(R (R Z4956 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2274,Z5994,Z2274,Z2274⟩,⟨Z2995,(R Z7660 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R Z907 u20 20),Z4210,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1535 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6378,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36240 ok36240)
