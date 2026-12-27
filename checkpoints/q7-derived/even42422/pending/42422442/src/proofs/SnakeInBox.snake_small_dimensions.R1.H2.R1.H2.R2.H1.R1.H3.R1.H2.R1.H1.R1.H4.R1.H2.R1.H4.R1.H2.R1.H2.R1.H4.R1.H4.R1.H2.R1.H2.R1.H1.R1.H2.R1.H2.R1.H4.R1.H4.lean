import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s27810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 810727103535677456) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 7822338320538517733428) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 9076861015148939018260) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136398098436) (lf 783712101566103580) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12953460881) (lf 7822203199355556839452) (lf 12953460881) (lf 12953460881)) (node (lf 14027432081) (lf 1008916274136858696) (lf 14027432081) (lf 14027432081)) (node (lf 7852564533) (lf 1153022670817132582) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087519248516) (lf 864790095440904244) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 417835) (lf 8264952085320225423400) (lf 417835) (lf 417835)) (node (lf 14564368585) (lf 9002749773083725561864) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 8560262128882793775160) (lf 3219847) (lf 3219847))) (node (node (lf 95668787273890) (lf 123156241842254) (lf 95668787273890) (lf 95668787273890)) (node (lf 125908377247941) (lf 8265096202707324796972) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 6789149493632830849036) (lf 1925351) (lf 1925351)) (node (lf 3440955) (lf 9076861052532334362712) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 8265006115321614434320) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 954868679756480566) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 8707655926492527198244) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 954852741669879836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593337380) (lf 85767678771228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 1135023662652096590) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 1153051258119880742) (lf 2023543) (lf 2023543))) (node (node (lf 6241361941) (lf 123156241842230) (lf 6241361941) (lf 6241361941)) (node (lf 8389107765) (lf 8265042157312772997160) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 8560081958509419560968) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 7969930296323065118788) (lf 3375389) (lf 3375389))) (node (node (lf 31339370061861) (lf 1135030262339436640) (lf 31339370061861) (lf 31339370061861)) (node (lf 13423403202) (lf 95662746550318) (lf 13423403202) (lf 13423403202)) (node (lf 7852630117) (lf 1153018271025725452) (lf 7852630117) (lf 7852630117)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 16040452263) (lf 8265096187314162008080) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 5772001334) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040927409) (lf 7674737337554715590692) (lf 16040927409) (lf 16040927409))) (node (node (lf 5435957261) (lf 810740302842593320) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 918820091125661724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 747687706351681572) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693417238545760312) (lf 7674737344151785357360) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 319523) (lf 1008911876090232867) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 1153029265873731592) (lf 16980386013) (lf 16980386013)) (node (lf 3326247) (lf 1153055658179723332) (lf 3326247) (lf 3326247))) (node (node (lf 101716705222823) (lf 7084306408210998558736) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874309) (lf 918829987267182638) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1153030365653811212) (lf 1892455) (lf 1892455)) (lf 3457359))) (node (node (node (lf 13490266249) (lf 900799095143686160) (lf 13490266249) (lf 13490266249)) (node (lf 11215908654132547092496) (lf 6641602571436743295004) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412361) (lf 7822338327135587500096) (lf 53331750412361) (lf 53331750412361)) (node (lf 1071986469257216176) (lf 9076861023945032040484) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1220629) (lf 878307491996762156) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 7084324435803647606824) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856315822150) (lf 7305541231908302716936) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 17249001711) (lf 7969876246530466807864) (lf 17249001711) (lf 17249001711))) (node (node (lf 99517145063557) (lf 1135017070347386952) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 864785692227010604) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 1153052355618258952) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 1153051260267364422) (lf 3244337) (lf 3244337))) (node (node (lf 8560118005452542083208) (lf 8264916043329066860560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 98961281433652) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 6494001592850987663380) (lf 16577781959) (lf 16577781959)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 900799095143579664) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 954862082686828596) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429613) (lf 7674593222366639472676) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95118293049483) (lf 89620667088924) (lf 95118293049483) (lf 95118293049483)) (node (lf 7717953587) (lf 810733698457960476) (lf 7717953587) (lf 7717953587)) (node (lf 15101206673) (lf 1135017065582346312) (lf 15101206673) (lf 15101206673)) (node (lf 139104664576181) (lf 7674737338654227218470) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1515657) (lf 954862087988478004) (lf 1515657) (lf 1515657)) (node (lf 94905178124558540946620442) (lf 1134999473396039720) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 7305658325498614562824) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 1153049060304551992) (lf 3449251) (lf 3449251))) (node (node (lf 126455515504802) (lf 138551552344142) (lf 126455515504802) (lf 126455515504802)) (node (lf 8412634141899923931268) (lf 9298167914032467279916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 9002758782482003574796) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 9076861061328427384936) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 7822320286348798918672) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 918844280247222326) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958123) (lf 1153018272636338212) (lf 1958123) (lf 1958123))) (node (node (lf 7527046286980775231620) (lf 85767678877724) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 7527136358968959959068) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 1008922871206690900) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913369) (lf 7305739412282139934768) (lf 7986913369) (lf 7986913369))) (node (node (lf 120956816359564) (lf 918839888039215168) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953559221) (lf 9298077839840896450600) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 7305739390291907379208) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 9002947964452679057476) (lf 3490077) (lf 3490077))) (node (node (lf 57728185999397) (lf 6346382602065745772560) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 7527136368864564609070) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 8707691942095406694412) (lf 7852564517) (lf 7852564517)) (lf 3260743))) (node (node (node (lf 9740061023700435124228) (lf 123158389325859) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416622125) (lf 9298167898639304491024) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806791) (lf 1008922871206674486) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248919785) (lf 7969930278730879074340) (lf 17248919785) (lf 17248919785))) (node (node (lf 44533509398537) (lf 900827139132686376) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424767508519) (lf 9298077833243826683932) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 140749300523056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14020088513050675347548) (lf 7969930285327948841008) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 1135012670153392192) (lf 1400995) (lf 1400995)) (node (lf 4362575921) (lf 7822230229749414133804) (lf 4362575921) (lf 4362575921)) (node (lf 14832803997) (lf 9002902895471056437256) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 8781587036667273412678) (lf 3391789) (lf 3391789))) (node (node (lf 128105521160359) (lf 756683908007133200) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 95663283617838) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 8560262104693537964044) (lf 7449927751) (lf 7449927751)) (lf 3244369))) (node (node (node (lf 11476770955) (lf 79170072240144) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 7527046286976412385308) (lf 11879702697) (lf 11879702697)) (node (lf 44535388905489) (lf 954868679756595264) (lf 44535388905489) (lf 44535388905489)) (node (lf 111830139851395719213236274) (lf 7231916401692590342182) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46732801187861) (lf 94563235029036) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 8264916056523206393896) (lf 4362543145) (lf 4362543145)) (node (lf 48934106603593) (lf 9002641686692668473352) (lf 48934106603593) (lf 48934106603593)) (node (lf 2015470) (lf 1153029269094957112) (lf 2015470) (lf 2015470))) (node (node (lf 6641602578041397330052) (lf 954875276826345539) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 7822320301741961707564) (lf 1663171) (lf 1663171)) (node (lf 1153045214430691536) (lf 1153002877862707212) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391797) (lf 8781623070961850581072) (lf 3391797) (lf 3391797))) (node (node (lf 3154468875) (lf 7527055287578597376016) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035269) (lf 864790089736650804) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274537) (lf 6789194534027151147028) (lf 7047274537) (lf 7047274537)) (lf 3440987)))) (node (node (node (node (lf 106663500660868) (lf 3195245) (lf 106663500660868) (lf 106663500660868)) (node (lf 103915728511141) (lf 79170609004560) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 8265096207105371308084) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 9002758795676143108132) (lf 15906726093) (lf 15906726093))) (node (node (lf 112709673787525) (lf 864776894858919964) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579237) (lf 810733700605444124) (lf 31339638579237) (lf 31339638579237)) (node (lf 7718232147) (lf 1135019264605536332) (lf 7718232147) (lf 7718232147)) (node (lf 139104664330421) (lf 7969930279830390702118) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14563844233) (lf 1008905279020490804) (lf 14563844233) (lf 14563844233)) (node (lf 12617924778) (lf 7822284270745919422504) (lf 12617924778) (lf 12617924778)) (node (lf 778323) (lf 8707610875103090622472) (lf 778323) (lf 778323)) (node (lf 3178761) (lf 1153055657374416952) (lf 3178761) (lf 3178761))) (node (node (lf 22542605918217) (lf 1008922871206674499) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834058006599) (lf 810743595673223214) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 7231916387398939181068) (lf 1990819) (lf 1990819)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 11142112670088899674150) (lf 918813494055895056) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 121510062301325) (lf 1008916274136809526) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958063) (lf 8707691955289546227748) (lf 1958063) (lf 1958063))) (node (node (lf 1433745) (lf 1008913529384468508) (lf 1433745) (lf 1433745)) (node (lf 103916265447573) (lf 8265006121918684200988) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 747672307484549128) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986683961) (lf 9002839867066505691184) (lf 7986683961) (lf 7986683961))) (node (node (lf 4362313745) (lf 105558351306816) (lf 4362313745) (lf 4362313745)) (node (lf 12685058221) (lf 1008898681950879784) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 8707691939896383438856) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 8781623064364780814404) (lf 3195173) (lf 3195173))) (node (node (lf 57727649128457) (lf 7084252365015470014480) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 8265006131814288850990) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 7969876222341210996748) (lf 15638241477) (lf 15638241477)) (lf 3391821))) (node (node (node (lf 9740205152083120300038) (lf 774708755769425936) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 35737416622097) (lf 756690502929416220) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322848423588720623686) (lf 1135030259721961526) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 17248919729) (lf 9002947946860493013028) (lf 17248919729) (lf 17248919729))) (node (node (lf 14026940557) (lf 1008913530189774888) (lf 14026940557) (lf 14026940557)) (node (lf 11437512781245968695334) (lf 1134992876326469660) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9003002018649834291348) (lf 972891874627551259) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114852565098911132447113276) (lf 9002983982254581809200) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88253503491431971867082756) (lf 918844288233209928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695665) (lf 918828887084285996) (lf 141300197695665) (lf 141300197695665)) (node (lf 9298167940976408625308) (lf 1153035862943596552) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3359023) (lf 8707836089169320017990) (lf 3359023) (lf 3359023))) (node (node (lf 101716168319113) (lf 6641602564839673528336) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 8265096203806836424750) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1153040261258608652) (lf 6912794663) (lf 6912794663)) (lf 3424597))) (node (node (node (lf 1155085) (lf 1008895936393117712) (lf 1155085) (lf 1155085)) (node (lf 106114751766697) (lf 8264916049926136627228) (lf 106114751766697) (lf 106114751766697)) (node (lf 12396576851988690042896) (lf 954868679890862144) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880275) (lf 9002803832771928522790) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147990677) (lf 1008900885470511148) (lf 12147990677) (lf 12147990677)) (node (lf 12953526441) (lf 7527055300772736909352) (lf 12953526441) (lf 12953526441)) (node (lf 5973401673) (lf 8559955857719852957704) (lf 5973401673) (lf 5973401673)) (node (lf 2105569) (lf 9002902921859335503928) (lf 2105569) (lf 2105569))) (node (node (lf 8412526040113556504708) (lf 1008918477656555596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 7822338316140471222316) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589619408) (lf 7231862344203410636812) (lf 140752589619408) (lf 140752589619408)) (node (lf 3359031) (lf 9076843033735778336848) (lf 3359031) (lf 3359031))) (node (node (lf 11745452171) (lf 8264925050528321617936) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 9298023803242437673012) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 7231952420594004721684) (lf 128108608430249) (lf 128108608430249)) (lf 3375457)))) (node (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 7527136352371890192400) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 9298167918430513791028) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 7305703376888051138596) (lf 16980484301) (lf 16980484301))) (node (node (lf 95118293049477) (lf 918820090991370268) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 900805692213346332) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 1008918473160179788) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 1153040263003439142) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 237595) (lf 107215269134390) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 7527172394363048755240) (lf 4362575901) (lf 4362575901)) (node (lf 1007699) (lf 7231916385199915925512) (lf 1007699) (lf 1007699)) (node (lf 3326217) (lf 8560181070686570725444) (lf 3326217) (lf 3326217))) (node (node (lf 57727649128487) (lf 1135023662652096579) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217821735768226848834) (lf 9297969756748374245422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 8560081960708442816524) (lf 7315726437) (lf 7315726437)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 9298077826646756917264) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898132676) (lf 112155958018102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960209) (lf 7305793448880598712356) (lf 16040960209) (lf 16040960209))) (node (node (lf 1140957193) (lf 774711505823563816) (lf 1140957193) (lf 1140957193)) (node (lf 134702859460773) (lf 7822320292945868685340) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007239381) (lf 140746884603916) (lf 134705007239381) (lf 134705007239381)) (node (lf 7047159865) (lf 7674728336952530599984) (lf 7047159865) (lf 7047159865))) (node (node (lf 158333969596432) (lf 954870336271843392) (lf 158333969596432) (lf 158333969596432)) (node (lf 16980091053) (lf 7084333445201925619756) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 7674728314962298044424) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 8707908145663846449220) (lf 3326245) (lf 3326245))) (node (node (lf 89464347826477860678565896) (lf 7822122127965194256400) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57730333745223) (lf 8265042160611307880494) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 7674737324360576057356) (lf 15906676901) (lf 15906676901)) (lf 3539277))) (node (node (node (lf 13490004101) (lf 810727102260609040) (lf 13490004101) (lf 13490004101)) (node (lf 35737416572945) (lf 7822176177757792567324) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 900825484362317888) (lf 1712209) (lf 1712209)) (node (lf 15638077617) (lf 8707836070477622345764) (lf 15638077617) (lf 15638077617))) (node (node (lf 97316510998665) (lf 810742495423397932) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772813353) (lf 1008892084881113116) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151174) (lf 1108015258960576620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609204256988) (lf 1153049059767681072) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88255274414894044026257412) (lf 954873085252239432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441873584) (lf 7379562415175108132908) (lf 140750441873584) (lf 140750441873584)) (node (lf 1843297) (lf 8707908112678497615880) (lf 1843297) (lf 1843297)) (node (lf 3506479) (lf 8707908146763358076998) (lf 3506479) (lf 3506479))) (node (node (lf 128105521160329) (lf 7527046280379342618640) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 9298167915131978907694) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1153051256375050252) (lf 15638257831) (lf 15638257831)) (lf 3424599))) (node (node (node (lf 42333143965709) (lf 1134986279256612880) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 7084333436405832597532) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1135012667535835200) (lf 14027432137) (lf 14027432137)) (node (lf 8389566579) (lf 8560118003799113007142) (lf 8389566579) (lf 8389566579))) (node (node (lf 14295670933) (lf 864786796906020910) (lf 14295670933) (lf 14295670933)) (node (lf 1007677) (lf 9297942731852075089960) (lf 1007677) (lf 1007677)) (node (lf 6510288969) (lf 7674584199774221926408) (lf 6510288969) (lf 6510288969)) (node (lf 17249050817) (lf 8560226100085774745656) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628540203047) (lf 1135019269370642508) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 94563771990060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 8707601870102859120652) (lf 1925349) (lf 1925349)) (node (lf 3506487) (lf 1153055658985029712) (lf 3506487) (lf 3506487))) (node (node (lf 59926403964965) (lf 7379508356586416799760) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906121) (lf 900818887292551220) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 8560172037099036901396) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490145))))) (node (node (node (node (node (lf 155659) (lf 3309923) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 8264952072126085890064) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 918833285802065972) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 9076897043945958047764) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 810737553593761820) (lf 86321394720907) (lf 86321394720907)) (node (lf 7084346957107568115856) (lf 783712102841171996) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101206729) (lf 8265096218100487585864) (lf 15101206729) (lf 15101206729)) (node (lf 7852433461) (lf 7674728331454972461094) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220745) (lf 864790088998453300) (lf 1220745) (lf 1220745)) (node (lf 417819) (lf 9297969753449839362088) (lf 417819) (lf 417819)) (node (lf 15101272265) (lf 1153011673687425032) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 9076770962947600744504) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583082487970) (lf 123151745400899) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 117111747289221) (lf 9298113870836938735660) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 7305658327697637818380) (lf 1990887) (lf 1990887)) (node (lf 3473723) (lf 1153051261475323992) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 9298023783451228373008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 105558888153142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61029808201775) (lf 8781442902787499622436) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 7526974222789667537028) (lf 954848888547205148) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337364) (lf 1008892084880850972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 123151745466446) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 1153052357631524902) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663780156267462668) (lf 123158389325878) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 918826688195428392) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 9002803816279254106120) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 8560226106682844512324) (lf 3391773) (lf 3391773))) (node (node (lf 26940786647049) (lf 1135030259721961539) (lf 26940786647049) (lf 26940786647049)) (node (lf 126457260597442) (lf 95663283421230) (lf 126457260597442) (lf 126457260597442)) (node (lf 7315693637) (lf 7305739392490930634764) (lf 7315693637) (lf 7315693637)) (lf 3162439))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 1071953480082866342) (lf 9298113855443775946768) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8707854109071898083468) (lf 123151745400886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248936145) (lf 7969885242734605287460) (lf 17248936145) (lf 17248936145))) (node (node (lf 44533509398541) (lf 92369915920424) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002839869819446395028) (lf 7822338307344378200092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 792724802137096230) (lf 134705007206597) (lf 134705007206597)) (node (lf 1024123) (lf 7969885249331675054128) (lf 1024123) (lf 1024123))) (node (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 7084360466799689891884) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 7674737322161552801800) (lf 15101304989) (lf 15101304989)) (node (lf 3424553) (lf 7969930297422576746566) (lf 3424553) (lf 3424553))) (node (node (lf 97318121824393) (lf 7379454313390888255504) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120437257) (lf 8265060175009817395246) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 7969930265536739541004) (lf 7449944167) (lf 7449944167)) (lf 3490127))) (node (node (node (lf 900812294115631236) (lf 900827137522073616) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 106114751783085) (lf 774704901438930972) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523123217) (lf 918839882871832640) (lf 44535523123217) (lf 44535523123217)) (node (lf 1153052362061512880) (lf 1153051257985663012) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 29139004465171) (lf 900814494413422636) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542185) (lf 7379472340983537303592) (lf 35737953542185) (lf 35737953542185)) (node (lf 12618104422856248672326) (lf 7674476113383164837896) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17181884654) (lf 8560172056890246201400) (lf 17181884654) (lf 17181884654))) (node (node (lf 99517413499013) (lf 112161125417036) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 6051198665889813790732) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309873) (lf 1153052359779008582) (lf 3309873) (lf 3309873))) (node (node (lf 8560118009301034123400) (lf 9297933711458680799248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502125705) (lf 1008905279020384308) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 6789149498030877360148) (lf 16577781927) (lf 16577781927)) (lf 3342681)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 918813493921497104) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214667) (lf 1008905279020580916) (lf 5302214667) (lf 5302214667)) (node (lf 59930162339885) (lf 7969741127546529169444) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112710479093899) (lf 85766403702812) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 7084360458003596869660) (lf 16308936883) (lf 16308936883)) (node (lf 1008921229187940496) (lf 9298167929425630068808) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 134706483601589) (lf 7969885243834116915238) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1777801) (lf 954862082686738484) (lf 1777801) (lf 1777801)) (node (lf 1548467) (lf 7379562412976084877352) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 7674593206973476683784) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 9003074058645175894072) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 116554004594755) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 7084360467899201519662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 9076545758776975998988) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 9076870070726705397868) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994343) (lf 900799096083251216) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 109956397858870) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943791) (lf 7674674287159932289060) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980976582788) (lf 107212853395484) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025331) (lf 864776895597117468) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 1135023662652112980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913337) (lf 7674674293757002055728) (lf 7986913337) (lf 7986913337))) (node (node (lf 120958896808084) (lf 918839882200670272) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953559213) (lf 1008898681950814248) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 7674674271766769500168) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 1153035866970128452) (lf 3522845) (lf 3522845))) (node (node (lf 57727112224777) (lf 6420169578360718196752) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 864786791201767470) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 9076626823570268815372) (lf 6778560549) (lf 6778560549)) (lf 3293511))) (node (node (node (lf 9740205138888510980100) (lf 734172510832263184) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941189365777) (lf 6346436651858344083484) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028197556295) (lf 1135023662652096566) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906709713) (lf 8560226089090658467876) (lf 15906709713) (lf 15906709713))) (node (node (lf 5436219409) (lf 918826693899681832) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579666835947558) (lf 954848888547295260) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 8117540287063797563540) (lf 1107986671658254392) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347516) (lf 8707800048277673082928) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 1135012667535679552) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 8264952087519248678956) (lf 4362543153) (lf 4362543153)) (node (lf 16980353229) (lf 1153030365385375752) (lf 16980353229) (lf 16980353229)) (node (lf 3440941) (lf 9002947965552190685254) (lf 3440941) (lf 3440941))) (node (node (lf 128104447402121) (lf 8264898028930557345808) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333810761) (lf 1008901980485697582) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 8707836057283482812428) (lf 7449927719) (lf 7449927719)) (lf 3293521))) (node (node (node (lf 13624254603) (lf 107212048023568) (lf 13624254603) (lf 13624254603)) (node (lf 106114751783057) (lf 774704903049543708) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750395921) (lf 105558888267840) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 7674638259462424887334) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645083369476) (lf 954857684640227372) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288703145) (lf 9297933724652820332584) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973401685) (lf 1152998479547695112) (lf 5973401685) (lf 5973401685)) (node (lf 2105597) (lf 7674737348549831868472) (lf 2105597) (lf 2105597))) (node (node (lf 8412526040113757855906) (lf 954875284275494988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 900814489246040108) (lf 1728707) (lf 1728707)) (node (lf 123709823844560) (lf 6125057699778824273932) (lf 123709823844560) (lf 123709823844560)) (node (lf 3424565) (lf 9002983999846767853648) (lf 3424565) (lf 3424565))) (node (node (lf 7181033515) (lf 783705505234534416) (lf 7181033515) (lf 7181033515)) (node (lf 114912455598217) (lf 7822284277342989189172) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 7231916391796985692180) (lf 7047028777) (lf 7047028777)) (lf 3473755)))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 1008885487811084304) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 9298113875234985246772) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726061) (lf 1153012775078117412) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 878307490923020316) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638579221) (lf 8264952078723155656732) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151123) (lf 954875276960628812) (lf 5839151123) (lf 5839151123)) (node (lf 134705544077493) (lf 8560226090190170095654) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14564139157) (lf 1008913530995081268) (lf 14564139157) (lf 14564139157)) (node (lf 1548349) (lf 864783493203755048) (lf 1548349) (lf 1548349)) (node (lf 1007711) (lf 9002758780282980319240) (lf 1007711) (lf 1007711)) (node (lf 3211529) (lf 1153056756886061112) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435608825863) (lf 7822230230848925761582) (lf 43435608825863) (lf 43435608825863)) (node (lf 1597603) (lf 7305703363693911605260) (lf 1597603) (lf 1597603)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 7822338300747308433424) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 1135017065582231606) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 9002839860469435924516) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 1134996726765027356) (lf 1433739) (lf 1433739)) (node (lf 134702859493557) (lf 9298023790048298139676) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470319301) (lf 747674506507804684) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852597337) (lf 9076626843361478115376) (lf 7852597337) (lf 7852597337))) (node (node (lf 6509797393) (lf 107215269249088) (lf 6509797393) (lf 6509797393)) (node (lf 12685058205) (lf 1134999473396301864) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 9076626821371245559816) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 9002983993249698086980) (lf 3227941) (lf 3227941))) (node (node (lf 57728185999369) (lf 7379400270195359711248) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 9298023799943902789678) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 8560172032700990390284) (lf 15638241445) (lf 15638241445)) (lf 3440973))) (node (node (node (lf 9740205152083120300036) (lf 774698305241579536) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 35737416605737) (lf 7084306414808068325404) (lf 35737416605737) (lf 35737416605737)) (node (lf 12322920481182758551622) (lf 7527172407557188288576) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906513073) (lf 9076734923155465437220) (lf 15906513073) (lf 15906513073))) (node (node (lf 11879456905) (lf 1134999476013858856) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544570728486) (lf 954848888681562140) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 48934106587207) (lf 972891876976427088) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224719085) (lf 9076770958549554233392) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044227608610) (lf 109956397858883) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115490054320) (lf 954857684640120876) (lf 106115490054320) (lf 106115490054320)) (node (lf 6510338135) (lf 8560262102494514708488) (lf 6510338135) (lf 6510338135)) (node (lf 3408175) (lf 8781623065464292442182) (lf 3408175) (lf 3408175))) (node (node (lf 128104447385737) (lf 774698304369164304) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 9298113871936450363438) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 9003056020057410568204) (lf 16040927463) (lf 16040927463)) (lf 3539285))) (node (node (node (lf 24740152582155) (lf 1008885487811190800) (lf 24740152582155) (lf 24740152582155)) (node (lf 97318390276241) (lf 9297933718055750565916) (lf 97318390276241) (lf 97318390276241)) (node (lf 12396644407632502259728) (lf 8265096213702441074752) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577880243) (lf 1153018272770555942) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295474325) (lf 1008900880973979692) (lf 14295474325) (lf 14295474325)) (node (lf 105565532881064) (lf 7822203205952626606120) (lf 105565532881064) (lf 105565532881064)) (node (lf 53332287332425) (lf 6125057697579801018376) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105537) (lf 9076689898154307928120) (lf 2105537) (lf 2105537))) (node (node (lf 1368103) (lf 1008918473160097859) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 918828887755554860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 7674584201973245181964) (lf 843877) (lf 843877)) (node (lf 3408183) (lf 1153049061915164752) (lf 3408183) (lf 3408183))) (node (node (lf 15772016811) (lf 9297942718657935556624) (lf 15772016811) (lf 15772016811)) (node (lf 128107668971721) (lf 7527172400960118521908) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241481) (lf 7305739396888977145876) (lf 15638241481) (lf 15638241481)) (lf 3408225)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 864770298527350800) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 900825483422728246) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 7674638258362913259556) (lf 16980484269) (lf 16980484269))) (node (node (lf 112710479093893) (lf 918841536836894748) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 918820090991263772) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 1135019264605601868) (lf 46734814781461) (lf 46734814781461)) (node (lf 1103514964915290292) (lf 8707908129171172032550) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 221195) (lf 112163272884278) (lf 221195) (lf 221195)) (node (lf 8389140541) (lf 900812289685913640) (lf 8389140541) (lf 8389140541)) (node (lf 614427) (lf 7305703361494888349704) (lf 614427) (lf 614427)) (node (lf 3358987) (lf 8707755023276515573828) (lf 3358987) (lf 3358987))) (node (node (lf 31338833174537) (lf 123151745466435) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217785703672605851654) (lf 864786790262161454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 8707655913298387664908) (lf 7852597349) (lf 7852597349)) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040468655) (lf 1008885487811280912) (lf 16040468655) (lf 16040468655)) (node (lf 8117504253868195217548) (lf 1008918473160097846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960177) (lf 7674728330355460833316) (lf 16040960177) (lf 16040960177))) (node (node (lf 26939175837705) (lf 878296496611885096) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 900805693153017884) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237781) (lf 882786895388696596) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693418338862825528) (lf 7969876242132420296752) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 158336117080080) (lf 105564055715904) (lf 158336117080080) (lf 158336117080080)) (node (lf 16980091037) (lf 7527055302971760164908) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 7969876220142187741192) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 1153049061109858372) (lf 3162407) (lf 3162407))) (node (node (lf 101716168335525) (lf 702640712478588944) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964745) (lf 9298059828740921819182) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 7969885229540465754124) (lf 16443547845) (lf 16443547845)) (lf 3359055))) (node (node (node (lf 11342585993) (lf 864780748316999696) (lf 11342585993) (lf 11342585993)) (node (lf 11215908654132681343016) (lf 756690505076899868) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 44535523156041) (lf 8265042170506912530496) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248690353) (lf 1153040262869221412) (lf 17248690353) (lf 17248690353))) (node (node (lf 114908697043081) (lf 94568939175980) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655861) (lf 1134992876326535196) (lf 3825655861) (lf 3825655861)) (node (lf 12617996333166656897094) (lf 140753863925876) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1153060609204256956) (lf 9076861030542101807152) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 99517413531813) (lf 109956934729795) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 7527136367765052981292) (lf 1597507) (lf 1597507)) (node (lf 6510338137) (lf 1153049057083326472) (lf 6510338137) (lf 6510338137)) (node (lf 3522863) (lf 9003056051943247773766) (lf 3522863) (lf 3522863))) (node (node (lf 6789194545579406164104) (lf 774698305979777040) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119311039013063) (lf 864790088797044788) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577847527) (lf 1153055654421626892) (lf 16577847527) (lf 16577847527)) (lf 3473751))) (node (node (node (lf 42334217707533) (lf 756694358065217564) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751733905) (lf 7379481341585722294300) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912724066449) (lf 9298167925027583557696) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679221) (lf 8707691956389057855526) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339626117) (lf 1008901984982138926) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 7527082322370501181480) (lf 516147) (lf 516147)) (node (lf 12691792317210438565960) (lf 7969732104954111623176) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248821441) (lf 9002947957855609290808) (lf 17248821441) (lf 17248821441))) (node (node (lf 88859811084653856798556166) (lf 116561319460942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 1008900880974069804) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 9002749775282748817420) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 8707908156658962727000) (lf 3522871) (lf 3522871))) (node (node (lf 33538393350181) (lf 7527082309176361648144) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769540) (lf 8265042163909842763828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 7674737328758622568468) (lf 7449976939) (lf 7449976939)) (lf 3514795))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90671650296583557193433100) (lf 9297969740255699828752) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560262142083443753096) (lf 8265060178308352278580) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792478765) (lf 6494001601647080685604) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95117487743115) (lf 810733699330375708) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 9298113886230101524552) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329169461) (lf 7969876236634862157862) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1515669) (lf 918833285130903604) (lf 1515669) (lf 1515669)) (node (lf 1007667) (lf 864783491727278120) (lf 1007667) (lf 1007667)) (node (lf 123159866671304) (lf 6494001586253917896712) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326211) (lf 1153040264211398712) (lf 3326211) (lf 3326211))) (node (node (lf 1035923583082487970) (lf 123158389325902) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 8412670172896167502018) (lf 1008900880974135340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 7674593209172499939340) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 1153052360986968152) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 7527172381168909221904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 1008911876090232886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1648378493627318318) (lf 9002803831672416895012) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7527046280383705464964) (lf 954870333855924252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593222676) (lf 1134992876326273052) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 138546787303502) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577872102) (lf 1153055656166457382) (lf 16577872102) (lf 16577872102))) (node (node (lf 103914386137229) (lf 900825483422752832) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 7822338313941447966760) (lf 8389107757) (lf 8389107757)) (node (lf 14765670602) (lf 1153018270757289992) (lf 14765670602) (lf 14765670602)) (node (lf 3440925) (lf 8707800059272789360708) (lf 3440925) (lf 3440925))) (node (node (lf 57727649128485) (lf 1135030264486920288) (lf 57727649128485) (lf 57727649128485)) (node (lf 126457260597442) (lf 1008901980485500974) (lf 126457260597442) (lf 126457260597442)) (node (lf 7315693605) (lf 7674674273965792755724) (lf 7315693605) (lf 7315693605)) (lf 3211591))) (node (node (node (lf 22541129293831) (lf 3383707) (lf 22541129293831) (lf 22541129293831)) (node (lf 1450033) (lf 1008885487811346448) (lf 1450033) (lf 1450033)) (node (lf 44535523139655) (lf 138546787237942) (lf 44535523139655) (lf 44535523139655)) (node (lf 17248936113) (lf 8560181053094384680996) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288473609) (lf 864783498371137576) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 918820091662532636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1098975073886666779) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007731) (lf 8560181059691454447664) (lf 1007731) (lf 1007731))) (node (node (lf 1351843) (lf 1008911876090257472) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 7969885227341442498568) (lf 14832804045) (lf 14832804045)) (node (lf 3457321) (lf 8560226107782356140102) (lf 3457321) (lf 3457321))) (node (node (lf 128104984289447) (lf 7527028265980833103888) (lf 128104984289447) (lf 128104984289447)) (node (lf 57730333745221) (lf 9298077843139431333934) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 8707800028486463782924) (lf 7047274567) (lf 7047274567)) (lf 3539279))) (node (node (node (lf 9814001136677395988491) (lf 918813493921603600) (lf 9814001136677395988491) (lf 9814001136677395988491)) (node (lf 97318524526737) (lf 7084324429206577840156) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412305) (lf 8265060184905422045248) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153051262549885104) (lf 1153052357497307172) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 46731190509587) (lf 918828892922937388) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543157) (lf 7527046293573482151976) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 7969624018563054534664) (lf 1777753) (lf 1777753)) (node (lf 2097398) (lf 9002893914660080746552) (lf 2097398) (lf 2097398))) (node (node (lf 125906229502117) (lf 112155421147203) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 7527172396562072010796) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 7305577262904345001996) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326257) (lf 8560262142076933308496) (lf 3326257) (lf 3326257))) (node (node (lf 8560118009301034107016) (lf 6641611572038928285712) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 7379562419573154644020) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 7305658332095684329492) (lf 15503777959) (lf 15503777959)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 79170072133648) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 1135006070466002996) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 8560036937906308562980) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321394720901) (lf 107212853133340) (lf 86321394720901) (lf 86321394720901)) (node (lf 133052988022946) (lf 7527082315773431414812) (lf 133052988022946) (lf 133052988022946)) (node (lf 1728595) (lf 954875276826361932) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 8560181054193896308774) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1777849) (lf 98961818411060) (lf 1777849) (lf 1777849)) (node (lf 1548459) (lf 7527136365566029725736) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 7969741112153366380552) (lf 1007709) (lf 1007709)) (node (lf 3514795) (lf 9076861034940148318264) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663461) (lf 116561319477332) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 7379508373079091216430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 1153012773467504652) (lf 1925283) (lf 1925283)) (node (lf 3440961) (lf 9076897092324469669996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 8265042144118633463824) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 954873077803057206) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958119) (lf 7969822192339821985828) (lf 1958119) (lf 1958119))) (node (node (lf 1187979) (lf 1008895937198424092) (lf 1187979) (lf 1187979)) (node (lf 134702322573477) (lf 7822284264148849655836) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 9298167936022699835476) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986815065) (lf 8560118009296671146032) (lf 7986815065) (lf 7986815065))) (node (node (lf 120958896808076) (lf 918841539252813888) (lf 120958896808076) (lf 120958896808076)) (node (lf 12953559197) (lf 8265096200508301541416) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 7969822176946659196936) (lf 8389402717) (lf 8389402717)) (node (lf 3244321) (lf 8560262135479863541828) (lf 3244321) (lf 3244321))) (node (node (lf 31339370061833) (lf 6641530507245635469328) (lf 31339370061833) (lf 31339370061833)) (node (lf 48933166964805) (lf 7822284274044454305838) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 1153022669072302092) (lf 15906709733) (lf 15906709733)) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 702640711203520528) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416622121) (lf 6420223628153316507676) (lf 35737416622121) (lf 35737416622121)) (node (lf 61029271330887) (lf 123151745466422) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906709681) (lf 8707800041680603316260) (lf 15906709681) (lf 15906709681))) (node (node (lf 9731940489) (lf 954855490918711336) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 85767678967836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 972886379418288198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14020088513050675216444) (lf 8560262124484747264048) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 1135014321366990912) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 9297969755648862617644) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832738461) (lf 7969930263337716285448) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 1153035867104346182) (lf 3457325) (lf 3457325))) (node (node (lf 101716705222821) (lf 9297915697060171284496) (lf 101716705222821) (lf 101716705222821)) (node (lf 48933703852041) (lf 1135002771931119662) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 8781623033578455236620) (lf 7986798663) (lf 7986798663)) (lf 3375445))) (node (node (node (lf 1400971) (lf 954842291477438480) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 7822194192156302082076) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 1008911876090347584) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 7969786164642314584102) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645553156100) (lf 94568939438124) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953526453) (lf 7084333443002902364200) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 6789068426640514777096) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050849) (lf 7969885253729721565240) (lf 17249050849) (lf 17249050849))) (node (node (lf 8412490009117514285188) (lf 112155958018115) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 140752589652184) (lf 6493992581253686394892) (lf 140752589652184) (lf 140752589652184)) (node (lf 3473717) (lf 9076770976141740277840) (lf 3473717) (lf 3473717))) (node (node (lf 11745468587) (lf 7822203192758487072784) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 864790090273521716) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 7305703368091958116372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490139)))) (node (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 1134986279256506384) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 1008905279020646452) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676941) (lf 6789194542823244169252) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479126669) (lf 900805692213452828) (lf 112710479126669) (lf 112710479126669)) (node (lf 29140480991253) (lf 9297969746852769595420) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 8265096220299510841420) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513980628) (lf 1153035864956862502) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14564139145) (lf 1135006073083625524) (lf 14564139145) (lf 14564139145)) (node (lf 4362575925) (lf 8265006128515753967656) (lf 4362575925) (lf 4362575925)) (node (lf 778267) (lf 1153012773199069192) (lf 778267) (lf 778267)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913))) (node (node (lf 31339370061863) (lf 1135023662652096547) (lf 31339370061863) (lf 31339370061863)) (node (lf 56630687948871) (lf 810743596210094126) (lf 56630687948871) (lf 56630687948871)) (node (lf 8929278100447367282850) (lf 7674638245168773726220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567662002218) (lf 918813494592765968) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 121509793800333) (lf 112155421147190) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960233) (lf 9076626836764408348708) (lf 16040960233) (lf 16040960233))) (node (node (lf 11678122122) (lf 1134992876326379548) (lf 11678122122) (lf 11678122122)) (node (lf 134702591025317) (lf 7527172387765978988572) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 792710508485935116) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852597305) (lf 1153022671488221232) (lf 7852597305) (lf 7852597305))) (node (node (lf 6510092317) (lf 954868685058244672) (lf 6510092317) (lf 6510092317)) (node (lf 16980091061) (lf 9298167911833444024360) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1153022668803866632) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 9076770969544670511172) (lf 3260709) (lf 3260709))) (node (node (lf 89462576903014139050622984) (lf 7526974222785304559632) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729796874311) (lf 7822320302841473335342) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 8707745985290935238668) (lf 16443613413) (lf 16443613413)) (lf 3457357))) (node (node (node (lf 9731907717) (lf 783715955024183312) (lf 9731907717) (lf 9731907717)) (node (lf 26941055115281) (lf 7379454319987958022172) (lf 26941055115281) (lf 26941055115281)) (node (lf 12322920488879407095882) (lf 900825483825446976) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 17248886993) (lf 1153035864822644772) (lf 17248886993) (lf 17248886993))) (node (node (lf 14026940553) (lf 783720904101576748) (lf 14026940553) (lf 14026940553)) (node (lf 1515577) (lf 8265096193911231774748) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 140751984877656) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224653501) (lf 1153040263674527792) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88255274378863047984037892) (lf 109964249645128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441906360) (lf 94563771793452) (lf 140750441906360) (lf 140750441906360)) (node (lf 6510338127) (lf 9002983960264349253640) (lf 6510338127) (lf 6510338127)) (node (lf 3440943) (lf 9002983994349209714758) (lf 3440943) (lf 3440943))) (node (node (lf 101716705222793) (lf 7084324422609508073488) (lf 101716705222793) (lf 101716705222793)) (node (lf 119310502125765) (lf 1008901980485763118) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 1153049057351761932) (lf 16577798375) (lf 16577798375)) (lf 3359063))) (node (node (node (lf 24740152582149) (lf 1008913528579162128) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879686313) (lf 6641611578635998052380) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632368042000) (lf 9298113881832055013440) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16309182643) (lf 7674674288259443916838) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925125) (lf 1008913530458210348) (lf 12147925125) (lf 12147925125)) (node (lf 499763) (lf 783718699910938664) (lf 499763) (lf 499763)) (node (lf 6510288981) (lf 6493992579054663139336) (lf 6510288981) (lf 6510288981)) (node (lf 17248821441) (lf 1153030368606601272) (lf 17248821441) (lf 17248821441))) (node (node (lf 30239724216359) (lf 1008918479804039244) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 7969732107153134878732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 9076861048134287851600) (lf 3424567) (lf 3424567))) (node (node (lf 8633859947400709554314) (lf 810727101388193808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 900818886755680308) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241449) (lf 8560117993903508357140) (lf 15638241449) (lf 15638241449)) (lf 3440993)))) (node (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 7822284257551779889168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 918839882200645686) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 7969786163542802956324) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 85767142006812) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 85767141900316) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 9298167931624653324364) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 1153049059096592422) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286173) (lf 13086867510) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 7822320299542938452008) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 7674638242969750470664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 9002902928456405270596) (lf 3195149) (lf 3195149))) (node (node (lf 57728185999399) (lf 123158389325910) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 900815587817996334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 8781442889593360089100) (lf 7047258181) (lf 7047258181)) (lf 3260741))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 11745452199) (lf 1134986279256702992) (lf 11745452199) (lf 11745452199)) (node (lf 8707800064226900869260) (lf 1135019264605519926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936169) (lf 7969876235535350530084) (lf 17248936169) (lf 17248936169))) (node (node (lf 44531361882121) (lf 783718705078321192) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 8265042150715703230492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771141) (lf 140747421474836) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693418338862694456) (lf 8560172052492199690288) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1335331) (lf 105558888177728) (lf 1335331) (lf 1335331)) (node (lf 9298023808193998979228) (lf 783720898397323308) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305045) (lf 8560172030501967134728) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 9076861041537218084932) (lf 3211559) (lf 3211559))) (node (node (lf 92919941079177) (lf 8264843985735028801552) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 918829986730311726) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 8560181039900245147660) (lf 16443547813) (lf 16443547813)) (lf 3408207))) (node (node (node (lf 13490069641) (lf 864770297789153296) (lf 13490069641) (lf 13490069641)) (node (lf 11215841098488869093392) (lf 8264898035527627112476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412365) (lf 9298059838636526469184) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153052362330144976) (lf 8707908128071660404772) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 114910844559497) (lf 864785697394393132) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737953558569) (lf 9298167905236374257692) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104422856315822162) (lf 6493884492663606050824) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1153060609204125884) (lf 7305793459875714990136) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 95119098552453) (lf 1008916280780783688) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 864785691690139692) (lf 565315) (lf 565315)) (node (lf 6510321745) (lf 9076861008551869251592) (lf 6510321745) (lf 6510321745)) (node (lf 3178801) (lf 1153049061244076102) (lf 3178801) (lf 3178801))) (node (node (lf 8560118009301034123428) (lf 7822194185559232315408) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 900818886352879668) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 6493992585651732906004) (lf 16040911047) (lf 16040911047)) (lf 3490135))) (node (node (node (lf 42334217805837) (lf 774708756574732316) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460905) (lf 7527055294175667142684) (lf 12953460905) (lf 12953460905)) (node (lf 15101206733) (lf 918844280381472840) (lf 15101206733) (lf 15101206733)) (node (lf 8389566549) (lf 9002839861568947552294) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525670533) (lf 1008913530592428078) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 810740297138339880) (lf 516139) (lf 516139)) (node (lf 123709622493385) (lf 8560027915313891016712) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 9076734934150581715000) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 5772001347) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 1135001672419491884) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1153011673955860492) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 8781695132953935151192) (lf 3359035) (lf 3359035))) (node (node (lf 26941055082509) (lf 810727102998806544) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 9298059832039456702516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 8560181044298291658772) (lf 16040960235) (lf 16040960235)) (lf 3539297))))) (node (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 864770297587744784) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 9298077846437966217268) (lf 1663051) (lf 1663051)) (node (lf 59930564993069) (lf 6789149506826970382372) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112709673787531) (lf 878300893853155356) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 9297942725255005323292) (lf 3691421747) (lf 3691421747)) (node (lf 14027399313) (lf 1008916274136924232) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 1153029267886997542) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1777813) (lf 98961281540148) (lf 1777813) (lf 1777813)) (node (lf 352283) (lf 1008898681950617640) (lf 352283) (lf 352283)) (node (lf 778333) (lf 6789149491433807593480) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 8707908139066776682552) (lf 3350935) (lf 3350935))) (node (node (lf 126455112851618) (lf 138546787237955) (lf 126455112851618) (lf 126455112851618)) (node (lf 7822338331541218279556) (lf 1135001672419557420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 7969741114352389636108) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 9076897081329353392216) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 900799095546380304) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1135012667535654966) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503516619794991923246) (lf 9076590807967389319204) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980976582794) (lf 89620667351068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 7379562406379015110684) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 1135030259721961550) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913385) (lf 7231952435987167510576) (lf 7986913385) (lf 7986913385))) (node (node (lf 103364630315148) (lf 900827140743299136) (lf 103364630315148) (lf 103364630315148)) (node (lf 8389107741) (lf 8265060171711282511912) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 7231952413996934955016) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 8781587035567761784900) (lf 3473693) (lf 3473693))) (node (node (lf 31338833158153) (lf 6198808649475800924176) (lf 31338833158153) (lf 31338833158153)) (node (lf 15436669122) (lf 7379562416274619760686) (lf 15436669122) (lf 15436669122)) (node (lf 7852564549) (lf 8560117989505461846028) (lf 7852564549) (lf 7852564549)) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 94568939282476) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189365801) (lf 1134986279256768528) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232238784583) (lf 116554004594742) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040730801) (lf 1153030367264423972) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957257) (lf 878307491728326696) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 8265060165114212745244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1098975074356985904) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 1153030368069730352) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 4362592305) (lf 810742496161595436) (lf 4362592305) (lf 4362592305)) (node (lf 16980353237) (lf 8560181037701221892104) (lf 16980353237) (lf 16980353237)) (node (lf 3375405) (lf 8707800060372300988486) (lf 3375405) (lf 3375405))) (node (node (lf 101716168335497) (lf 756683907470262288) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166948361) (lf 954858784151945262) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 9002947933666353479692) (lf 7047274535) (lf 7047274535)) (lf 3178833))) (node (node (node (lf 1155211) (lf 918841536031588368) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 7379472334386467536924) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 9298077853035035983936) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 6789194543922755797030) (lf 1990771) (lf 1990771))) (node (node (lf 29139004465157) (lf 94568939372588) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825639465) (lf 774711500656181288) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348821) (lf 8559919828922833928200) (lf 53332287348821) (lf 53332287348821)) (node (lf 2097390) (lf 9076680890955053170744) (lf 2097390) (lf 2097390))) (node (node (lf 125906229436549) (lf 112163272900684) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 900814488709169196) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 9002677717688710758412) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375413) (lf 8707836094666878156880) (lf 3375413) (lf 3375413))) (node (node (lf 3154485291) (lf 7084333429808762830864) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013061) (lf 7527136372163099492404) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 9002758786880050085908) (lf 1908841) (lf 1908841)) (lf 3391835)))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 954842291477331984) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 954862082821095476) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429720636300764741676) (lf 8707610890496253411364) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743109) (lf 864780749122306076) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 810733700068573212) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1008918473160114252) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 1153030367398641702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416360585) (lf 1008905283517022260) (lf 12416360585) (lf 12416360585)) (node (lf 1466539) (lf 864783492666884136) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 8560036922513145774088) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 9076897063737167347768) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 1008922875703066708) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 7527082325669036064814) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 6789194529629104635916) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 1153056760375722092) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810471) (lf 9298059812248247402512) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 109956934729782) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 8560118002699601379364) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239179) (lf 1008892084880957468) (lf 11745239179) (lf 11745239179)) (node (lf 103916265447589) (lf 864776896133988380) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771155) (lf 1135030259721961558) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986815033) (lf 8707691961886615994416) (lf 7986815033) (lf 7986815033))) (node (node (lf 990895282651824268) (lf 105564055650368) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 16980123837) (lf 9298113868637915480104) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 8560117987306438590472) (lf 6510321693) (lf 6510321693)) (node (lf 3178789) (lf 8707836088069808390212) (lf 3178789) (lf 3178789))) (node (node (lf 57728186064937) (lf 702640710331105296) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 864786791738638382) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 7305793435686459179020) (lf 16443580645) (lf 16443580645)) (lf 3375437))) (node (node (node (lf 9740205152082650513412) (lf 756694357259911184) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189333009) (lf 6641584557038233780252) (lf 26941189333009) (lf 26941189333009)) (node (lf 100949364644900102929465414) (lf 138546787303478) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248919761) (lf 8781587017975575740452) (lf 17248919761) (lf 17248919761))) (node (node (lf 11879456909) (lf 1008898686447255592) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544570728498) (lf 1008892084881047580) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 9003002017000365523092) (lf 1098987168514752539) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050138345532) (lf 8707836077074692112432) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29140078370853) (lf 918844280247222339) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557171377) (lf 900814488306368556) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980353181) (lf 8560226073697495678984) (lf 16980353181) (lf 16980353181)) (node (lf 3506477) (lf 8560262136579375169606) (lf 3506477) (lf 3506477))) (node (node (lf 97318121808009) (lf 6420241635954756255760) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874249) (lf 954858784286212142) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 9002983962463372509196) (lf 7986798631) (lf 7986798631)) (lf 3391829))) (node (node (node (lf 1663115) (lf 79170609111056) (lf 1663115) (lf 1663115)) (node (lf 11879702673) (lf 774704903586414620) (lf 11879702673) (lf 11879702673)) (node (lf 101553310987325458780586000) (lf 1135012667535769664) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443662515) (lf 8560081975002093977638) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 94563771899948) (lf 10537312389) (lf 10537312389)) (node (lf 12416622761) (lf 7379481348182792060968) (lf 12416622761) (lf 12416622761)) (node (lf 6510288983) (lf 7305577260705321746440) (lf 6510288983) (lf 6510288983)) (node (lf 17249050817) (lf 8560181064089500958776) (lf 17249050817) (lf 17249050817))) (node (node (lf 8412526037914533249156) (lf 112163272966220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 918828887218683948) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589652176) (lf 6789140486433576091660) (lf 140752589652176) (lf 140752589652176)) (node (lf 3522869) (lf 1153040265822011472) (lf 3522869) (lf 3522869))) (node (node (lf 11611234443) (lf 783705505771405328) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 8265006135112823734324) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257833) (lf 9002803822876323872788) (lf 15638257833) (lf 15638257833)) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 7379562399781945344016) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 1135006070466068532) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 7231916400593078714404) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552868493) (lf 900827138327379996) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 864776894657511452) (lf 31339638464533) (lf 31339638464533)) (node (lf 133055135768770) (lf 9298113888429124780108) (lf 133055135768770) (lf 133055135768770)) (node (lf 1135041812513980596) (lf 8560262118987189125158) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118759605043336) (lf 105564055535670) (lf 118759605043336) (lf 118759605043336)) (node (lf 4362575917) (lf 9298023796645367906344) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 6789194527430081380360) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 7969885260326791331908) (lf 3293449) (lf 3293449))) (node (node (lf 26940786663433) (lf 1135023665269669972) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834057990151) (lf 8264952088618760306734) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 7969786150348663422988) (lf 1876069) (lf 1876069)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 8265060158517142978576) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 954875276826345526) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936173) (lf 1153022670682914852) (lf 17248936173) (lf 17248936173))) (node (node (lf 1187857) (lf 1135014318951071772) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 900805692616146972) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237829) (lf 1098955283147685900) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852466233) (lf 7305793455477668479024) (lf 7852466233) (lf 7852466233))) (node (node (lf 6510092305) (lf 954868679756505152) (lf 6510092305) (lf 6510092305)) (node (lf 12684992669) (lf 6641611587432091074604) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 7305793433487435923464) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 1153040265016705092) (lf 3309861) (lf 3309861))) (node (node (lf 89464347826477860678582308) (lf 702640711941718032) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 44535120453641) (lf 900815588757667886) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1153029266142167052) (lf 15906676933) (lf 15906676933)) (lf 3490125))) (node (node (node (lf 11342520453) (lf 810737552788455440) (lf 11342520453) (lf 11342520453)) (node (lf 35737416605713) (lf 7527028272577902870556) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920488879339946054) (lf 7822320312737077985344) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248886961) (lf 8560262117887677497380) (lf 17248886961) (lf 17248886961))) (node (node (lf 14027202705) (lf 810742501865848876) (lf 14027202705) (lf 14027202705)) (node (lf 35737953558581) (lf 9298113862040845713436) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 1108015258624950299) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664395965) (lf 9003056039848619868208) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274414891845003001860) (lf 954873077803057219) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441906352) (lf 1008900880973873196) (lf 140750441906352) (lf 140750441906352)) (node (lf 6376054863) (lf 1153040260990173192) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 1153040265150922822) (lf 3457327) (lf 3457327))) (node (node (lf 128104984289417) (lf 7379472327789397770256) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 1135002771931185198) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 9076861010750892507148) (lf 15638257863) (lf 15638257863)) (lf 3408215))) (node (node (node (lf 24740957921293) (lf 1134996725959720976) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953460909) (lf 783712100693688348) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 1008911876090413120) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 7969822193439333613606) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 1135001675037114412) (lf 14295408773) (lf 14295408773)) (node (lf 499739) (lf 8264925063722461151272) (lf 499739) (lf 499739)) (node (lf 5973385289) (lf 6789140484234552836104) (lf 5973385289) (lf 5973385289)) (node (lf 17249050849) (lf 7969930289725995352120) (lf 17249050849) (lf 17249050849))) (node (node (lf 30239724199943) (lf 1135019264605519939) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115941660810297348) (lf 9298077842039919706156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 8560027917512914272268) (lf 1892581) (lf 1892581)) (node (lf 3473719) (lf 9076897076931306881104) (lf 3473719) (lf 3473719))) (node (node (lf 1417261) (lf 7084360451406527102992) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 7822320306140008218676) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638012073) (lf 9076626827968315326484) (lf 15638012073) (lf 15638012073)) (lf 3473761)))) (node (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 864770299064221712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 105558351282230) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 8560081973902582349860) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552966797) (lf 107212853329948) (lf 112711552966797) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 954848888547098652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 1008922871206674510) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041811574325428) (lf 9076861025044543668262) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1946329101) (lf 116553870237750) (lf 1946329101) (lf 1946329101)) (node (lf 4094074909) (lf 900812290222784552) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 7969786148149640167432) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 1153030369411907652) (lf 3277077) (lf 3277077))) (node (node (lf 57727112241161) (lf 138546787303491) (lf 57727112241161) (lf 57727112241161)) (node (lf 126457260597442) (lf 918829986595913774) (lf 126457260597442) (lf 126457260597442)) (node (lf 7047258149) (lf 9002803818478277361676) (lf 7047258149) (lf 7047258149)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (node (lf 16040452267) (lf 954842291611795472) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898132620) (lf 116553870327862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040927441) (lf 1153029267752779812) (lf 16040927441) (lf 16040927441))) (node (node (lf 3288473613) (lf 810740295393411107) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 9298059818845317169180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 747687700647411739) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693418338057388088) (lf 1153029268558086192) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 303139) (lf 107215269314624) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 783720898934194220) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 9002893888271801679880) (lf 15101305037) (lf 15101305037)) (node (lf 3309863) (lf 1153051260133146692) (lf 3309863) (lf 3309863))) (node (node (lf 128104447402149) (lf 9297861653864642740240) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 7822338317239982850094) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 9002902897670079692812) (lf 15369543845) (lf 15369543845)) (lf 3440975))) (node (node (node (lf 110512261177481) (lf 878307490117713936) (lf 110512261177481) (lf 110512261177481)) (node (lf 11215908654132681310224) (lf 9297915703657241051164) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 44535523155985) (lf 918839882334961728) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153052362330144944) (lf 1153049058962374692) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 936845489248239752) (lf 864785690951942188) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362543159) (lf 6641602578033813061672) (lf 4362543159) (lf 4362543159)) (node (lf 12618104419557713788998) (lf 6789032397843495747592) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153060608667254972) (lf 7674728341350577111096) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 125905692598437) (lf 1135017065582231619) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 7822284272944942678060) (lf 581699) (lf 581699)) (node (lf 6510288977) (lf 1153051256106614792) (lf 6510288977) (lf 6510288977)) (node (lf 3211569) (lf 9076861042636729712710) (lf 3211569) (lf 3211569))) (node (node (lf 8560081976655523119240) (lf 774698306516647952) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 918833285130797108) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 7674584206371291693076) (lf 16040911015) (lf 16040911015)) (lf 3539287))) (node (node (node (lf 80999653353768227677749252) (lf 783715955829489692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879653521) (lf 783712102304301084) (lf 11879653521) (lf 11879653521)) (node (lf 123709085556881) (lf 8265060189303468556360) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566517) (lf 9076626837863919976486) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283269) (lf 98966985687092) (lf 117110136283269) (lf 117110136283269)) (node (lf 516123) (lf 7822230227550390878248) (lf 516123) (lf 516123)) (node (lf 15101272277) (lf 8707601867903835865096) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 1153035866164822072) (lf 3195139) (lf 3195139))) (node (node (lf 127005338443943) (lf 13086933070) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111478853765) (lf 954857684774584364) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 6494001588452941152268) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 1153049062452035672) (lf 3391803) (lf 3391803))) (node (node (lf 59926672416805) (lf 7822230214356251344912) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 918833285265195060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 9076770943156391444500) (lf 15906726091) (lf 15906726091)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p27810 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40868108e2a838b051c7f081c51c36175c80283d71c76006c02987170fde1d8c86350cb83e60c421d2c5d706ce0e9435283d70cd638ec85e8e50a1930f5c1d15057a0ae1e6285ec01b0b4d42d62eb836707c20e8a2e6ce4d1c9639042e690b4a15f0d2c12f4801806e42f20bec1410ba205f22e6c03f2182013438b87ef0ec61c643c3881f0e2620d4400871110661734821c10d1c5517368578e530b9a410c70481470bb2061c0e28e1b218f0d2c2ec8147030e071470d81898312089c12f50af86be17548628e090d4a05042e886670aea17ec85750c58bb2051c0c482271caa1b8472785fb0b921892860c0130036005c86050c38c7a1b92860cddf1c7612fc1b285b1217b0fb41c550b59c9a392485a8e2b217a382485fc5d9204142f672090b3007e42f470d80510baa17440a0835f0e2620d432088011c9e1a942fd86670ae942f62e88141007e014485dc7170fde1cfc0bd90b9845a42de727863d1ca942d635886b71ca639442ea900ca1673904724803f1ca642ac3d188330e220142858c5fb1c9d42be72790ad8dc23952855c35f0b9a13541ce50a9900e17b2853c04f214b1c643c3880d0bd9083610a820d0621428e3f7873ea12f40ec4034125816e005c6ef801b1c760d9484b8013018a386c0338011029605241888215024a41c2850c22d02f5169e1ae85a7093a0dda84fc6b71ca1427633585bb0b29426e24f8376a08f16ec25e90469f3b0d947ce50998b3a38ea84bc019002a35ca84ac7ef0e2d424e01380cd20dd42462d785f8a06704fc819508f8d2a0a2c34c42c782c203fc161c2c706160b0a846c53d0ad52d365a68bf1064a2d0a5a6c31b062a0c5c5a6469f828a00c40b446998d3e15ec34c508b8dee15ba844c6ed0dcd421e361853700f640c43069085840e420e41f874d90421d32840c67f0d0631d283fc1e7046941f62df8170896b12d42924839846a20e441d8752a0f719ac34b507980ce029429f856aa0ef1bc42b850758f0e20320aac13f003a080c0aa507380ce02d2838c067014141be03380a4a0db19ac34d506b8de60d5a834c1470bc60622833c6f50ae107be05a81ef00ce088a3bac82d0ee9419610e822503de028a831c067014541860a481ef0021414601f905085930b240be505f8ba241761af839a8e630064398505b8ffe1c4282cd059140a19f44ff50598cfe1a0c5214731827e0edc0c8803d02aa01343989057906a1c4a3b0c8250ec141562f6817b0ffe201a3e5c7ef0f95414e419875ca09b410c826804c8f8f40ec3e3505186be0e6c026904f8f4641364198710a097129c824c83d0fa320b43e8504786ca0fbc016838aa08b16543388524a0870d7c0a0873b0f4605f4351839ca0830d041a6503f8d4620ae41e86bd0e131c24415503d86ba0dd21ccc35f073140ee41987a2a07304fc0aa46cb8d861b2a81bc0b9018e03146ca46c98d861b2281ac35d0b3a0f041ba466d8cda1492819c2970b3e00840ab40ab8d221b72053c0a7000e02aa346c68d0d0e1652818c3250c1a1b3a817c7f90ff61e42816c6f50dca176c19785410dbe17f4813502b8dea1b9a814c54b0dbd409e36e86df0cd616d42ca4701806e0e1a37fc0050e021bfa7e2c601081d098e1318fc4a04b0d9c2f083a6a04716c41c25021828e07240c3501f8b3e055239cc3670e7112ce25984c30a4940760a385d9038a061280dc5e1201912de25684b70a4940662a2843e9ee33dc477b8ef90d5a3bf27b8d0191eca1ac47b850198d721abc7b6500b86ce402a80bc365028a00e400842b9855a0ae4188501587ae207240cc80710662062809c5bf00720e22808c7ef0f3d403e41a8730a01b19ac352500b87b60e82804c3dd103b175c802473987b60e92383c7070e711f8640e87e0a00f0d9c1d0500586ce0e8a7fec3671ff9400e0ae8010a00306242ef8fff8bc61ba27fec5e507453fee2f181869ff3051c0c4447788ee15aa7fbc5430e513fd619b8f929fe703f40084ff181ee00427c9c5491f253fbe2a284ca9fdb0d9c1d3427185e20cac13883529fd717941d34fe9865a0d5a7f3c6eb0de631ea7f2c54901e613423ddc8450f751c7e40e871e90272094409476f8cd61a52387c70f0edd3f8e41a87989fc317940c347d58fe21f0642287d48e171c2c3e0474990761d227efcf990fe53f763ea8845106d1f763fd87dc9fb71c243ec4fd98fba1fec3bc4fd78a9a3f56196812c9fa71e7c3f78736813f153404f4fd18ed620b43924fcd8a9e3f327e7c799106a20227e6c33b02593f2e33f83210d993f263b5882d10793f1e0f682429f8b0cac1a94fbb863e3eea7e1c2f106a53f061768f969f7f05240a583109f7b07b41104f9f8d863e7a7ddc6c30a7619fc3664fa1867e3e82391c83b0e453ee67d5834c9f6f056c198821a8ed320ec3b44fb586d20dac2924fb389d6123c2554fb1891e13727d7c1ed06620c427d6c6c305ca19fc1a686cb1f573e643c54fa989ba12342924fa7866603c40954fa58ce23e1a7d1c23506020b3a7d0c287059d3e7e29d86cc9f3b16ec1c547ff90661cea3c9c70f0f251d6e387875a8dfb1bf43ff85748eaf20843ab4751908a1d427cdc16103c13e6641d88388a17142c22a42eb85d63e5e19483529f2b0cc410e409f813e1ca619b812c8e1b1c343944f9381e604aa2c0c5890b021a927c8c061022d) (q (ReplayFast.packedGroup 6 0x179c72084030b8a00fc85684b11c12077c0a08b1f09aa394c0828ddf002e013c38c87170f0e1fbc406873f02f608b472785db100112c601f80530b8a0f440d881051bbe005c02784b10e3242ac3c38e53101a416a856c0530bfe428635c8e2aa13f17942ee8e091c9e41d60a090a08bff17fc6b990751c553f8601e8fe1028e382283ac10d1c9135ce6b986af00a5410e28e87d98fb220b43f44fe1807a3f847044d73a04a394a408c5c30bd917fe7248e4119f200fc02983bd0b8a20440d88d730e321c5c3c387ef101a1cfc2ff8e09208605040bd822d1c9e0b248568e528bff17fc821505b8bc6200680688008bff014c2e285ff0a022324725c6af1ca535ce02983bd036215ca464c0530bda1ad42cb85991ca2436c72a45ff828e091402985e711921ad43578e511ca6395433585e30dc2198437885b50a0a165425784b90bfe149240fc017009d204612280530bce04340f248019ca21d8e2cd85ec8ebb41d438c46d3802e429a258c053077a06c43d188330e2215ca1d1d05b00910e2e2eb83a920090366258852480a7392c02985d706ce03641d483a2831320d440840539c82036402981891c920eec0848cf8831306244008e4a831304540c4425f8ba6175437441c58402168c20e860e8313386c7258cf9007e43040c485c10bb2174c7048e4f0282065c116817b0e7620cc38880c50091062667c8e1b018a386c67c8e4b01b20ea41d88e3b0b6217e40e48e090ba205040c590c1007e42ec02440539c82392c12f88011c96036472483ad1c7616c41d48365077633e4016838b1c561b4c7158e491c96014c06c83a91c9639241d68e3b0b6217e471581891c120eec67c8365005a0e2c1c48e1b032a15142e8804100b60d2c3b180bf1ae6071472690b700ce17440208141045a17ec0bd87410e761e1c419881f0eba189c12d839103ee0284095832d127600423b1ce2b1c360d2c0ca90b902824382369c4c7213d097e7208e4b1002097a355c6270e821e1c40f43a58b621b4a12fc1890d5638247158e1b032a010406c83a91c96010c1d881db1c760d942d885f90ba617547278e53045a0b2439d88330eba42c41c5834b0066097c05d8d7283130e947248189007e1aae0858cf8874b036472583bb075a33e41588e3a8313392c4008e1b1c9638ac1d28e53031216bc35541899c96176406c83a90bf2072c67c83b1031238ea369c4bf0da506261b28e4b01b20ea42ec85f9039633e4860818b028e38ac858838b006635cc05d80490e2e1fbc3b1834b03111df6422877d061142c68588e2a874b392c2ec8147030e062c0e58cf92182031402487190f0e207c86283a4a16312f43554573818a01420c2c7410f0e207c31240d99c96061467c90c91c96061467c80d9021239042b983f907e201840818e491c76377c86c8e090ba2010424f80232166135485885d51ca542ce1af839d0f4a20d43cc90b306ed42c67158e4909aa435a2b9c0b70ae6018c0138d73017e42c22b9c10b1c9238ac0c581cb1c1215cc72985d50ae6435e72986b721a3403472840d9830a33e472580d921930d9c2eb83e5074513460a38fe0899b133428f84d08ae701042b9479f8de215ba06cce4b030a33e408480d88be30d941c540d981b217c43cf83f121911e7e8688e2a8be3018486f40d99c5603642f890d91c121e7c86b90b0a1c7152409450d79ae606540818ddf023e0d2c4d385cf13811e7e02e90d08d571aac72845f19c56075c3cf85f107f2392435b86b121ae394286dc5cd1c991e7e70d8d731c56016c0818ddf023e0d2c4d98a170b9f0cb409340538baa014a06cce2b1c820d7c01390db0316438c7048141008206542e88e1b01b2018c1fc83f11c9238ec0818ddf0046127c1bb879f0f2e1fbc41988030f4642ac72985d50d4a173c3268e4ca1c7390486d818b21b3051c86c50db9c56436c70481410082174472a86570c7a386c727834b045a43860bd825f20a7414c39d50d1821643447248e530d6e17548488e50a1bf075c70d8e2b0696016c50b90dd8de60d6286dc147039643662ec8186a1a3042c3588e48856317640e583f121a1061672582b1030907161b2803303890ac606290b085530ac415483108ae742ac2b982c982820b22307c5fb0c1d433e05b80b4a19b19cc18850a38cae19043735021805e004280ec23920391eae11380b48ae7428c3d541c5886e0e220c2ce4b038a15cc86685730bb2061481050c99c7642ce2d183a5874a3932826c03f215515ce1d28e4d0b4638ec1b285730bae43222b9c5731c8200fc86785d90baa382472990b321824132867c03f1c9a168c71d85a11ca2165c8678e4900a21c643c387ad2156435e8068e52a19f0d9402183ed097a1b4c1c590231bbe00cc6b985050a7e04a42b7811f0cae037c4d941c59c96433c0e250d5828e061a869c5d707ae43462d885f8a19f061471590bf219b38240cb90b19c36200632b8e548ccf019c06780b48b9f199c2ba8641216106160c5819b035a382470d81470bb208e40c242c98b9e0b22029c6b11ca50146028800100a5071672583a503891b4e1b288008b9b19ac3698694874b192472a41c59c96173485a8e49038a382401e83a51c56014438988350f3220741eb8e3b06ba006c1bb849f218f04146ef43a5a16a392401e80510e2620d43cc86b1074a394a0e2c5d7038a) (ReplayFast.packedGroup 6 0x35ce1d28f3c83ab19147c7401f81a607540c5801f1e7a42747c48109206a3c3200fd09903aa062c6b98e61003e3e2481ac19d20bd408e1058310803f07540c5802b20460ea41fc83f70b663e047ba816d02de084c1478dd7083240cc00f849f1f96427c3ce502383aa062c0698063005639840848f0d1ae706a40c78f89203a3a7a1b9d0091ebd07561b981d71f12075479e8d7307820f141d78f751f02402c7af4d7383aa3cf46b9837283ab0dcc0ea8f0d03ae3e24843902286e7042c0698f81206a380484d8f89213a3cf4011849f06e600ac0138e611bae16ac0848f0d052e055c39a909f8e3e047c076437381a6018c1d48372a13b00b41f88062a137408c84cc1091e1940d6069802900c60ea408783731e1a3cf41f887978d723e221b9c0d3206a3e2480e81d71d3e018c1f283f707f23d7c7c0909900ce1eac3cb90330046127c1b985cd082216ac84982131cc142667ba836d1bae10f420c80c1138940d681a90978212407a6b9c1d71f12070c0ea81cf1cc23a7c2e38f0d059220248078d732065421e823907d8d6a3e3282fce9f20b708e40c0505581e20ccc826c54d025540d60858f80a05b00942cf85ed10123f8c807903d207210440fb9092a0471ae47c047958b8e40b48118067019a018c1648809100e3f8c3d58f5f07c63e043ca903382063802818c23b0ccd40b601390238976375a80fc6b91e19404e3598f8ca0030ea41ea8ffb85923cf27f5c5c7033e05ea221c773059d10f621e852108850dde2e88041045a11241bb4fcb80463f2a3d5c5d100821ffc3d5817a9ca717141da905d0f4e40ec3e488071ca5211612085df1ff112ee422883481b312ec06c4fe78e9a1c6a0f9c1f30b293f8670a86af1c4d01a603481f49f9f1acc7124e558a9a39527e5c49f06e53f162ee8fec9f4314f42654125824a417241ac01f10693e7e25f85f09ca711c42f684111ca53e762ea85f89cab0cb40954e538b2e0e22728c1cb00c5393e50d8135136d393637c83569047208c7178e0703323852725c54d02513926291843a8f371f243cd4e41898e3e7271dc9c708c2272a71cc419207921167e782c890770b242ce802310123f8c2e64835883240d21bbc3771c11020e0418010905b1bd41ac48258a8604a21bbc7ad06ee05ea411c8231c3e06547064823833a06bc70248218bbe060a406c80d1c860eac71e480d877e0ecc71c44c59f6a131224dc5c70935201619290869007051c80047fb86ca20323fcc365213904fe09f901e8fdf1b0c81847eda05a40aa3f5c6f11fcd1b4636186d082a704fc0a94159827e05620a8c13f02a1055e09f815682470464091437186ba0dc21b9c35d06e50de61ae83788fd30b5c7d0439d86be0e720bdc14102f51e8e3618fca8d9b1b0c36646cf8d861b3a3cac3c50f451dee3ca877a8e571e5439547838ff61e0a3e1c7fb0ff11ede3fd87c28f0f1fec3db47058f0e1c123b2c7870ec91c663c38718800b1fbc00247b590421ed23a2c8210e891dae416876a8e8720b43a14669907619a23c0c83b0f011c0e41d87028f6320ec3d84785908a1e12032c84500c91dc642287708f9320943e4472d904a1cb238ec8350e3919a641186688aeb20142ba47e7900615d228ec7e90a391f963f5851c8f0b1f9428e47838fda14723c0c7e70a390c263c283088eff1e04184471b8f060c22381c77f0611019638d8064800b1c0c00247058e0a00120bec04102f938ae1dd904c9c37051483e41558b4a0552704c04120bd377e1b48fc49ae706a4819470186ca1c0267cc365204507d60a481f48307051c0c1440f86d2103a0b8c14502e105be0a2816e82d705140b5416d828a05b21c3c365070d0e361b2838c851b052c146449786d6125a0b4c14502d123261938f9e87130d941c4438586ca0e12419c3652025203621783888303051c0c0480181a6018a3ecc0ad002108960e384d0843f087c18682248963147418484b10fd919b61e2866c8f47008c336449b8332126a3ccc5dd20091d061f1839f86ce0e7a258c7fb0f09061e0a385df030d0dde3c3874080a7014c08483768937050424d44a380da02d224dc22d20a90e6e1d08147030e177c37443778962042c029437580460d7c4048807106a20cc3cc87a306ea0ddc1ce839b0946126c3e7c557081214743ec84dc874f001c05a4125a12e17b2029c05319f204940cf8e09028e062c1d38e1b047206021d0c1471ff5049667c8053024a0f2471d83bd1c820ea41b283a0873f17841cf473b90761f3a336c35d0b3a426a0e0c1c109a1049633681251c920e9c70d8cf900a61ab43598e531ca2395438b8e090b8e00f40828ddf103e1c643c3880d0bda16643288e4c8e2f178c806466d824a12c62588e48898b19b424b8524896b131425a4125821a04922ffc4a50b9b0d741bb41259c5635cc09242c98b3a17b2092ce41021a17347048e2b19f200fc09287170bfe1fbc729873f059104960928cf88bff014c2e287190f0e203402986b51ca223242f684bd2131173671580530b9a392a092c03f024917362f180530d6a43422dac5b50b9912c68508052874f014c67c85ff07a206c425890ad10023f842688e09074e1cec4198711103e431a1d3c0530b8e0d9c0d8909f074d2006258836700a609142f38feb03bd04960288125009d12c60298cf90bfe0f4427281b1048a))) (q (q (ReplayFast.packedGroup 6 0x1c4480787ff0b963a7c2ec8e391cc207f400e81510b520a5c7c68f8f1e19012600f8d5d1bae005402441bf9f1600047af85c9003e357401f90351db60f7c0df8f3d0b62112c74f822d06ee05ec7ba873f07d242541c5804d002a375a225c1bf1e7a3e2c0008f5f0b92007c6ae803f206a0f7c71c8e61089600643ca8f74889716c41f4838b1bae3b6c00f8d5d1cc200640268713201e087c0fe801d02a22b8c2d481c91f1a3c3414b8e0107c300dc720438b80661fea0dfcf8b00023d7c2e4801f1aba00fc81a8edb07be335c66c801b20a20134225844d08921c4c38887151fc6403c3ff903b0ec2172c1ce8e9f037e39842d5801d0b9a40f4298848f08461ed43f241bf8bb206fc0c18227217e42bc786400187be007c6ae90091eea0e2c000803d1d3e42d47c083cd00a21c4c80a8fe3201e3cf472890091eea007c6ae90b51f020f340a383670f420f846eb8fd31c010e2e1c58f8b07be40d476d801f1aba35cc700801700921c443ff85cb1d3e1c4c8078fe3202a3cf472883e1803e357400b85d70b56055c8198225053a3e047868f8d07c23e3e0e490909ae740247ba801f1aba35cc7c7801b202a3cf26b9c01f1aba0f341e18d731f013e3e81a8edb1f1640247ba836707be007c6ae804d0e261c447f187ff0b963a7c0a38f8f1bae3f4e03390209f1f20741eb8f3d0f4239467308e39837e43622e5c5cb20e92bbe14c85a902ad1e862d58e38817b005405e8795889241422eec01f1aba17741d880331e7912ee2d883ed0bf10f7e7c5801f1aba1e843ca8f891ca20f7c6eb803115dd0f7e3ca8f89003e357425d8edb032e06b41ef44bb8f2a3e24009801f1aba407474f81911cc200e401a8f3d1c023e3c7af865909763dd27c7c01f1aba175c7c780bd1eea0f748024f8f803e357401e8f8f00953f2e2eb83e10bf13e3e3898fe3201220747ba83e108323f2c7c045ff8bfe3e32728ce511cc216cc1d4818b003e35747c78edb032e3a7c2ec85f89f1f007c6ae8f8f0cb23d7c1db8f749ca3007c6ae83a90356068c7c48edb1ca2417a7c7c01f1aba434c32c8f3d07863dd2728c01f1aba0edc84347a1803e35743ca8f890f422bbe7308191034e0f7a3d0c18b003e35742d9816f02da0cc486c8e9f0336065c78687971db50a9e15383108f2b007c6ae818b0f291e5e15390228f2b067c0d88e9f20b63b6a25dc5c9007e005422480bd097641722eec01f1aba0ea41db83b1217112ee827804a86e719547c7401d803a07f481c42b18c7a3e3a112c023052e055a00fc10b05620dcc3d082b1003e0dcc3ca401f86e60ac41128e610056007c0b780ed8aee401200fc01f1db60ac43cb8f8906e60894730802b097603b472890050bca177474f8f8b0cc208b406d8aef1f7a15dc0b64fbd86623ef2728c1990f43134474f4797a1920ac225dc2b10752401a1b9c2251cc2074c7c48f8103a2407a158c2b106e63d7c1128e6101da3e0425d83ad07663cf47ba8481106512ee1128e6109763a7c0e9802b0b6605bc1b9801f1db63f040848f0d0696065458544bb83a643621ecd0131f010dce02e80ec8563426c7c4422581da3e0400f8edb044a03540668f751bae00740fe82b11ebe0ecc1b983f11f1206942cf813f0b8a427a1b9cf8101da03547ba8225019a007c0a6821f1db6375c0fe82b11ebe0ecc25d805b15c50ac600f83d90f32207433042259e7a03b411280cd1bad089600f8edb097600942d580ed03fa40e439b9011044a40f420c80d51ee908961b98f8081db3e0400f8edb044a3d7c3cb902d1cc203b4009802d0052009c79e8e011bae0eb424f81fd1fa503b67c082251ebe40b484b8f891cc2007c76d80ed07520ecc1d68f751e7a040c2d885f11c021fec6eb821f21c607f405f811f135103b67c082251ebe40b484b8f891cc21e5c00f8edb0562165c2d585a91e7a3e341f890b71c8239442f88e011d3e126401087a102a21cbc39a871f01da047c3d580671bad1e867c081f703fa375c3fd8f750196157c83c8a2c8563425c7c48e610f42425c7c48e610f2e007c76d828f0206380401081570e5e1cdc3ff90111f1e40cc79e82b10c7a3a7c7c580410ba241d2819c49f0b991e863cb90991e7a009481987a10e0e055c081810920cd426600f8edb07e216c485b89f9019602fc84c8f74a06700942e6849f206542de84e81d90206419e78682971c0140b67c0902d212e3e22816c02b0f2e3e0400f8edb03a6018c08483f71e1a3dd41a5855f0196272c83389c08f2f007c76d818b02123c340d78195216d12ee0d2818d03423e241efce9f217e3c32112cf81003e3b6c1128013005a00ac01480271e7a39847008dd7093e07f41ef81fd0f2e06941e28fd287bf007c76d83a907ca3f4c0d28f88844b3e0400f8edb044a062c031810907ca3c340d78f88844b0d9c1128e9f21760ea41ec83e507be3cf47c48f750b8e12ec6eb8067205a3984860c14500211e5e40e8f88844b179480282251e1a0f943cb50bb82123c3440e8796a1733dd479e85b10ff51e561d4801f1db60f641f283df1e7a3e247ba81990f293f4e2d590391fa617321b9c3bf078a0eb47ba83731f1142de7c490d91d3d42ce2df816ea16300b41f58062a15b16fc0b650ab842605b2850c02b02d1427e80788090bd942663fd8dd6a10f19647ba505f903a3d7a81ac6571f1d) (ReplayFast.packedGroup 6 0x38040fd822704763fac76d873d01763f8c8078dd7005e01220fdc0b7003e357405a80670172375a064c1fb04563d7c0648001030e3a7c2e883091eea0fcc2ee8f888613007c6ae80c703f708ac7af81fb019200040c38e9f0ba20ae400f8d5d0006398400c803d02a2335c66c9051009a1c4c3888fe3201e1ffc81d903902ae05f40bd839d063a0a1c1a181e70aae0c2411c8f8907e60fb47ba8f3d088a40f42e68415091e1e0a115cf5f03f600040c38e9f0ba20ae400f8d5d0006398400c803d02a2335c66c822b016e01343898711201e1ffc81c815702fa05ec18e82870686079c3bf877505b60b3a115cf5f0002061c74f801f1aba000c730803d02a208ac1b98f89047207ec00081871d3e174415c8151215200040c38e9f0ba2007c6ae803d02a21ffc0bd8227018a02e476d86671bad08ae7c08f5f03f600040c38e9f0ba20ae400f8d5d0006398400c803d02a2335c66c8f7506ea41440268731088e11143898711201e1ffc81d815702fa05ec1ce831d050e0d0c0f384d30abe0c244e587830a4e15aa0fdc0031cc2167c1c540c98006398400085731f12174c06485a921223e32064c0010ae63e243208edb030e3a7c2e8801f1aba00f40a882b90006398400c83731eea032402687110ffe05ec114822b02fa1c4c807863d19ae3364398815703f60924143877f16161dd41ac82d5059d15ce00081871d3e17440018e610b3e165c7ba85730bbb000c730859f0572007c6ae80190002061c74f803d02a2191c2f68edb1012201c80787ff2072092c7f545978006398400081871d3e007c6ae803d02a2031c11c45738572007c6ae80031cc2006400081871d3e00f40a889c3009a035c06887131db6375c807801c8573000400f82b91ab9000e000801f1aba000c15cc3a90f323d7c1de83b70bba3e22001c00100063f147af407f802e207c82b866c800700041bb82b9000638042b98f8d0d66044c7c04003857200040c38e9f0ba20d7c00f8d5d007a054400b804f0e261c4484a87ff2076202c0bd8e09073a089c00182b50ec63e32001c557003e357400b8fe30b2e00040c38e9f007a05443108cd719b205bc0038039006202d479e8dd7016e16742e6883500fe123c0018738857300040c38e9f003e357401e81511e1a1cfc7008017009e1c4c7f185970d6a3e34369859d1e7a0ae480b46d382a200040c38e9f0ba23c3400f8d5d007a1cfc3698e008573001c03682b902dd1cfe2b9907c8e733f8c01e81410036167437f85cd207a102c298866f88aa1c2c3f241518002062c0c38e9f0002007c6ae819f032e054476d45bf8efa1d1c1034435806610d41c440bd817a3b6a0e0c5bf038117fe7ec84dc8bbb18fc7ba45d98622169e337828c80ff3f8c00f8d5d002a165c38e816b02de07dc01c807f1e7a0d742ce85cd01d2039445f86fe8b2f165c2df85bd0bfe3cf22b9c0350b7a0aec0b744c78fae1362260c033070d11c61ea8f9e889b167c00e444b8b7e00e41c643df8bbe3fb21ecc06b1bbd0e2e000837785623e2211cc5c5077a00642cf81be83ab07d418841518c823e22092c01b009d02f60ea80019f160f7c0008f8902a202f4730823902a204946eb83df003e3574405909507b108e62cf8810817b0ddc7c0844b212a202c0a881251bae3e2c0008f890b860f7c00f8d5d059217b411c8f3d0b2e166c7ba80391f1a02f425e8f5f200217c21bbc44b212a202c38887ff02a23e2c0008f890b860f7c00f8d5d089a3a7c01e85cb1db60e2c79e85bf007217b42cd86b906ed11362259095101605447c580011f12170c1ef82c90bda3cf42cb859b0d7200e47c68f0d056a06ec0b7444b82a204946eb83df003e35741ecc0b900a10e2e3898fe302a2007c6ae81251bae00540008f890b3a40cc2d38e010d723e3401a82bb1e1a16f40e6816e86ef3c347c681cd056a05ba11cc1511f1600047c485c307be17b416485970b363cf47c683e7097a070601c85f0837f4294026415180023e2400f8d5d079e3dd41de8f5f07a20e2a092c0011f12007c6ae8125079e0ef41e883c91eea3d7c7c08f3d02a215dc39c41259f1600047c485c307be007c6ae81251ebe0ddc730859f037e00f474f823903823b6c2f6880b212a15ca11cc1251ebe007c6ae81bf007a3a7c0008377047207942684239803e35740df803d1d3e08e433341bf80023e241bb8e610b3e06fc7c585c307be007c8538d5c8717402c7c04377806205140928f5f06ce019c0084375803e031c6ae41bf803e357400d8f3d00323984033901682a30f4c1c541259f1600047c485c307be007c6ae838f007e06fc05b837520ba41443d380130032006c00b87c91cc23cf470081510b7e3dd409284711ca6166c20884031f1a13041c64375889203447ba41bf803e357401f8f8b00023e242e183df19ae33640df8033005e3cf4700859d0bda20ec24f8374837f007c6ae8067037e006400d8e61202e3cf20dfc067003e357401f8f8b00023e242e183df009e1c4484a880b0f563a7c0a3801106ca3fea0a8c0011f12007c6ae80190036005c7308f3d1c0216fc217838b071a0f9c26383d8824b170c22481248003007c6ae90351db6031400040498b5640f481c841103ee41ba000d0351db60f7c7c5801f1aba00047af803f037e0ea42ee83bb0762375c7c08f3d002a0e9470080490e26)) (q (ReplayFast.packedGroup 6 0x99c87c4fb18aa63ec2362c03f21d51a3e22e868e8cd3152c8624239835608e2011c0232065046e362866880cb046c03250db8b7a436a805c32f201542f61e390bc9ca70c947294081866e0202238c03708e13eb618d8fac8b730cb47c942198b720862856c0392159427e2a7909e9c3700e470d51038dce1b942ed86a49f033e04102510189fe15b287fc12b025a019c7f950fd8a7e11f42b44739866e1ce287dc093201143e60bf862f1f8d43de37986e6a1eb025485450f386663e4a7d8c4e71f610c2e187830b02b608723e2c31b06e512d601b84b50f891f962a6812c85a7070c0314219806208640b842d185a60bec16846258bf61892182c30506061f9217cc2f905ee1f92864c557091e432426d50f180c604540ee50ef804a16ac81c50ed8c3a028a828c44920a108962d58224a14b0ea485250e18b764382875c3b120b943a601780a0a07b036c013806287d71e6c81e425d859209721c4c5b7005a0fac1c450e780ba17e2872ca25136601f44eb43a3807a0e8c2e550e187ce4382828c5c920a1438625e8384809b006c0264239807e08e2226c1a508991d760b1821a871310b41c441bf807e16640d883bd0b8a06fa164d00f0ebd0136026875d0591437e02f85f707fd02ae2a383350155436e15a816a8c23184430a8594a1b31dd43c650d79f9a00bc82f468f8a56377a344c6890d1e16522c1c5830aee1a6a869c40507fa43462eb8feca1931144863c70b0fb5431630c8440a183223c099885aa1773c8c6a783b11e8942e61d583c31a51427e19d86dc87b30f6429240bb8a6e02ec7294e518a9e394282fc54f20bd397607882c29c1f0c5c124909e99ff33fc72e819f1c1d42de02d827f01bd38262a7833b1c1141d62a79074a15f117462a50a981e6438a804c33320111fbe29583f30fdd429e123909f83ce081a84dc619087142662478784a12f1bc4848c6310dcd422e07984ca8b670b942d950878c6241f635086e8a0f3150c7d3507581e2417a833c5412115417e19d812aa0b7150441d5057812a04a2642c67f0d063212827c6f5202d40d63a88230a063178c0c1502d80e2049a814c52d0f4539361978e4c900b079c1258804a04709f4416502185e23c3280fc2f104fa437280ec32f0dbd405e194901585da0d5266cccd91079404e3b582a0a0171bbc1aa42a5863a053c17382a4a01303c40934151846a054422a5001864608ac342872b1086394a2dfc1e70b7d3fee33884969fef20ac4644feb8a860cb4815906b0c8e1e7a7ecc6f50add3f4e2dc816a9f9305d41184f9f852a048a7c7cfc905413e361968f8b850241aa7c4c47d0a7e1e7a7c0c30105413dd614382db05413d7e3a7870d02453cf637c8f0d84fa0d6276dc52909ea158274fc619205139861368356895713d42554e538c1a14dc3684e5186761b7a720c5370fdd38e619d8f929c131bac36f4e01869a0bec1504ddf8812108a6ebc4eb0cfa1af26b9c48f09d613726aec543107533663e884aa99af1a8c1674ae3800a1f9a309c6170c26165245fc05501bd20ee244879e903f0b8c82048118cfe1cc2403c6f906b11fee13b8352810b023c04280108fa71c2c22a47c58b6e17c23d5c7710f431a8c3f447959f721b32387c70f0fa51e0e14387638d0a17323adc34d1f561b3a39fc5410e7d107e09c841e8e73150c39c473f8dda15b2336c3390cd91ce67fb812b005e02240084731850e1732396c1730599173619085cc8cdb1504336471d8dda15c238dc1911cdd1c5639587d28da70d343c988308cdb1bdc20a45dd891241da2eccf990d991736151876b107a1b322e3c32b04ee0d5a2d9c6830d7916a60ba82cc8b2f12242b8457388121152257c67d0cfe2fda1bac32b06e9111e3ab8776888b0cac13b906a882b186c36f43f390820f7e3e1856087a714cc3d1439d850e05d438d875704650e2e301822086ef3e643d143758dea0d5a1b9c5330cfa1b32184c67d11910aee3e884a684d709ac1ab42b9895e1492158c39109c108ee143877c84570c74298807d042303a409141fb89fe073629e856c82fb0bc413d8358827704ec09141518eb61f1209dc7b50e4d04e63c38840819316f40b540bd881e149205dc83f0f6a108a040c093025901fe01a8168809f16cc0b5404982d615dc0c1401f8a8604b200ac5ab0039000e015816c800300041588001003e3574001803d007e3a7c1ef8f5e8007000c05d8f5e8007007c6ae80030026006c00a8f3d1bae0124730806706ca4302001cf890b8a007c6ae83bd00923984027871120760e740a887ff017a3a7c7f587130e3a1c5439690951016032478681051c02000c0e68edb0102375c0339017021a3cf403f8f808103047c00f8d5d018a3e241de85c5009239840a88139027609242f682c90102166c79e84ef08223e347c084bd089503260a887ff1d3e05f400f8d5d1f120124730800300020b5435a81e31f1a40c42de8dd7017203247008035057605c410582110bb1032608f82df027102f64228000809f054400f804f1ab902ee7e280008093000400f814d000602f4122884503bd006611a87570e35000e15c801f1aba00040c38e9f007a05440018e6100320124026909510160ddc2e3859f0bd9012600080c90f320ae400f8d5d0006398400c81871d3e00f40a880b706ea3dd480483d307b63e2479e8f8100fe) (ReplayFast.packedGroup 6 0x19f47b5521b93d209244ec5219862e0c6c47b516784962eba780cfbf00210b3617782cc9cef05140a58e768fcb02543f24e778b2215fc8b34e2d9b2e080c70e4d2d9cee3c040c9819f1c5a00ac6964b1988d62c622d4c3430b51485e296852b0a52325a90ac4ef09f22c7a05dc60d064a02ea909c58f0b0a1a92908cfdd1f6102062a48080a41f163c2be869aa41b05d47524233848e08ca365c6cb0f4508ce0f38232a41742b47e992098d3e10f2903c0c91e2108361068fe8a36b19fc8da52058cd615de34b8577201947168f291c51831479633f91e4a4070cb41aa5201a3d60c428dbd1b7160e2c0416b8b14a3ff152426551fd813247ee0778126841b1b9419683550dce47ac188823f041a041409351f9a06e338c05f8d1c99bf47e406080c719bd47e66d280b91a5547de4568131128547d64588131128d47ce02391d8a08b3ed482251f1952604c45f751ef95ba04c463d51ed85de058402b81daa3d719cc146450d850e0c7c08c81e7068608d400c87530eaa143439187490eea048c1028297059d084618f8210a3d3053c58a42118a6a0842885c17505c2442c2d451e18a9a03bc8f04fab86360b5c1e982939f564102073c11901ce0a4c09151e7833e39ca220c07f0881479633e8c10a3c701c47e642a3862a0a8a8f0c09b0251477e86b912ca3bb0c6c36751db9f9a435c83751d99a3e34841dc8d1aa3af123c1b784a69e7b0bc479e51d583ce0c7438151d38a6e1e8a8e8c3210da1473e1788358a39b14047c8415f82be087a8e5c6a309d61af28e4c3431761471e11a81510ea6145438144298a8a149421484cea38b1a0c656423b868608ea382d1c50e0a2fba8e2c2e505b630928e1c287054147060ae91bf80ae07928dec40908be11527e8c0e91fa145360ae809d043d404e31882428eff404c3bf466986ca0da48d386688cf719ec34085749fcf03a434182a2880b17dc1bd8501080916ce27585b28e0b0b7c5f14293852e0a4c7f3820481cf0c740734295852a0812148c495051908fe11f914c81cf1c84393877d0e9a0c04148820481c7038c0738704a30b1bcc84850b3829e46123b1c53b01d21d8a01cc039216546ee392876b053d46e62d78696a36f46dc5f182e3184946de16c82dd17dd3f467e882a2a36b14ec2e651b386d60d9426451b18dd642428d7c26d1c9946b619a91ab8dd63a7a8d4c2ed2015081e18b8206857f0b0401a82be805300a40ed51a7801e002c050514b82c2452a220c5450882148c26751a5805a10f28d1d08300560af28d0c26d20d5467e13683528d97142426e41f983f21b2a8ced0ad0879466e1bd8feea33331b409c8c6490631dec418519784aa2c520b3c167058546560a48147048546267578e150406363a841c2bd231205b2104d0830411464e0178031058545ce2a78e5122e617f43735151866603ec8a8519192e225d4008518f9fb613728c6cf9906e5462e41b8372a3130af42de82c0a23b117c2348c808a2f1ec439d84210a2e129a571d11d15c62ec28c3c32506e5453e0f3917895c709441258b6282f303d48a7417782f205dc571518580ee460e0f38204a303155c3dd87c108aa145c26e517f8de6405a8bec6a50dd145ee2a28438a2f30c947299083218945de0b981daa06305d48185175835239ba8b8c1f5062133ce6838cf30352343a38dd1711c3e1c6c6905171a2e2067c0d58e04855b0c3c156821ca2e71b9437385db204d443e8878b15049e2ec28b8ccf5032634128b7c1ad0362065c73c516d875e350a8b5cd151a4a06646ad5169849e05d468250eda1da086a81fd03f1191459e34a82bea2cb05d41708e66a2bf457c68a51638ee21c8289ece811a2a069c709503185c244f2410c82120621b8a834d06903b9458624e8ee882cb185c0b2511f8c6218cc88f515f9a06064c6ad515d84620c041655149a29231427d1c6e70dca18843508fa2a2b70c6c366515989460c428abc319062e29c26d6cd8f1b5a196c6d2515581f20b0a8a9c61d043d409e7da9026a2a3058415e514f82c20b0a319c6331ffe090a8a6c62903e9452e07a82bca2932cd40ba8bd8a0fb188483e51478a3e148c2205145a012022404c8010a28718748315141877a3be289bc7710ea205d416e9136859b056c0ee41b9808e17ac0dc422f860208bc166513f82c603d416141399c8204e46ef513d8302399a396c2430ee21cb289dc77b108544e68399008a26f16a418082308447088c328821aa26b1544292513385d20b7c5834ddf8a6e18346ef5131881a02d2897c17505ba399a896c0b3002144ae15f82c1006a05b2894c5370a762b1a893c92305ba23427d7c3311f5e3efc1458594a24b19dc162512381f24412890c25904ae2ba288fd0d50485446e095911b025907ce7df81f3062144761288257168144661a09118a23700bc0525119867e2e9288bc28b062144562bd85770d49444e40987328f2f0cc43cb511180660e32887c25904a22bda886cfed07f5442e1808232a2130dec21c41f580da07d2883c163043d44161bd8501099943fe2a490fe9bbf01ec22f8ddea18b1834862508b8a02422a87cc74d1c1d0c2e13a815b06160af2855c031215543ae198815b04ea0c2c16250c580f6081a3c3c7870e9d18be199812a82cb0cc4133816503da0872315c62b0c5e16521d1c197074512ae29484aaa067)))) (q (q (q (ReplayFast.packedGroup 6 0xeac75d5113875216142be85f9222520361b38365101a014a889c00b07120ea4031836501aa3d9286fce5703fe3dea81cc1fd1b953d9681c8f21075e3d9281cc3b507563cb2807c3a90b0a15f42fc4fbd9ed20eac7984dc19eaa0ec47994d719d760ec4761438986ca0d9c6b883891b6a195489e4db5a46e0eec1e883c71e3135c61c48d710caa37041b383651b6a37561d683b91a7934ee17888d087130e2469d4dc186ce0d9491c4db7872226126dacd371af30f146a34d7186ce0d9489e4d3b86ce0d946b88d3b1a8a0eac6a64d7186ce0d946b883b707863c5a6b8c36706ca3c841d88f429ac716142c7917c8acb0da41b585650a491aae020822d0d56172a5b2c36706ca3c541e28f4509ca18f4782438987120d9c1b28b649a43444c3074b67879245b25b2cb651a6e0ecc69c4b65877e0eb46a14389878e0e22513c2671f7909ce139815b043d289602e83fc93af15148d9498d86ce0d9486f48338cfa48fa404c6f3128d1ee637982810b430ca41ab459f8cfa25aa1f5c4ef13190e261b38365079a0eec78a43718c96087a14bd1731a41079614b802102ae08942d28f1907123d620dfc4331eb106ee0ff81a1207104961e481248277168424e841706e1013620b85a307d611d2011c47d0912190c31f80a71baa0134244847d014e190c675848908fa029c0dd86390c86120c3cc813b1bb2029c0f281bf0b3237046c68db70b8a06642f688091fc6008c0858dd08047008c0818d6885930b2412d41bf805a0e1c0df81cc8277120c3cc848908fa029c0dd86390c860f840f28dc11afa17140538459034a167c2f68809201e04ec0ff8dd882772d945338b6702a640e487784090a720c7c010813b084107960f283b91b8107966e083af03ca3742395c1ff1ae90f8601581bd00c507960f2802d1b6d08e6164826083cb13fc1c38db6837f00b427f83868377191c3218da0809b122423e80a70c8e190c6d081bb091211f4053863f0c72191c321848308b2079411c83e1018a17140d8803f0086029c4eb8a27144a26cc4e184090646077c419804d0a7210846da87b9037e1cac00b812287c311f424486430c7e029c6ea4239877a37520f2c48908fa029c32184830f3237020ddc48908fa029c32184831ffa370423e84890c86191c0538da1090611f424486430c8e18e431f80a724ae375406283bd0472270c4eb8a2503ca06ec6bc81bf0c1a006c00b8a2f1ae2358c2a083e10db1079602181e5106637640df801b1b6d495e0c581868bbf405c08045d38ba6177c0ef4e498a8a3924267513da4ae49646a54d03a27a066c0c78d029e0b3c147a68f1f077e3d5a92dced51d8e0eb475f52599e3e0f1c7ab5257a4ae355c1d88f36a4af0eb41dd8d40a0a7010411685cb20a6096a782cf051e6e0eac7b74f05871e0ecc78252559186231416b88c0a4a7410c27152519dea0eb477451619dd60eb476f4f059e560eb47a64e8f9e7e0eb47b04e879e0a45847884d1b9d1e0eb47434d199a320eb468d45218a46148426452418a8a132214cc0531ef20a6477f4e3f9c8e0eb471f523f8a7615847ef88c88d9320ac8ad441389ea19f429b86c3091e154c76d87f10fe61cec7cc84a70d9a1b2417b84130f091a1e920923f24a214bc29489b924821a1c3759102a4a3149c9254e9f865e1be474f524f85ae0d32417c7dd105d492e30c86eb0db133661e9868519b145ce92583c9077a3ada894c33b22e54476235911ca1171524845417985de05e27c0c52d22510e761a1839c9a1f0c747c04cfb99f6343a888c3250d9938be0b18e2e9a3b34740c88e6a914b229433e88b6886f10dc888524d9a4e0ebc694524b9d7a0ec476252499dc60ec47775247a46e48e669d92391aa534866908d19075e346a685c18d0346342a91dc145247549162808402a48714b42958b28a48314b429789bea47f14bc29589b4a47b00cc2664d05835e34128fcc46d08ce47e2156c33102c644fc15682bca46f48dc79683b11e9d48ee0a4821ca4730ebc6a25237877a0f2478b5235a32641ba910c4f9156947e64da8135143137160ff81fd1b892c669108b19138545be90d8a18a06f14bc295852915850ab619882ac9cdb22e412b88c481f70ccc07d8033024d382e8fc90370182032c66e4d0f9c3a39b40c88d1e835f45bc6878199035e341a687d16f1a1e06546974cfb9c1634340c68cfa9c17068c0cb8e0aa39b0bbc07c91cca4530514914403b82c200ea42ad23510aa0924428523584ae094446a523389f23162048c091002148c6296852f0a562b22895c52d0a5628e225cc68b22550ae625c82b8a45f48bc50b8133154d48be09b81351365269e4d389c10266294a4d3c137026a269a916c52d0a5e14a456b522b89de2aea914c14703b5489e05480dea44b3d0c7b283bd1a99488e126871a8b6f16dc1c251118b6e4442717c0f50075383618c8317063629ca157c02b00c50a9e15782a699fb44543b74cf3940e04cc54b41a7834e383467e8193035633ca706c1a7036606746794cfd99ee067c70341a799fa38340c781a719e5383673c81911a5d33f67178e0d033633f2910c46d08ce271290fd21f2442064c0d58d0ca44333ec0cf8e0aa43f395c6a981911d2d39be187830d0589341690f8e671cde06cc682521fa43e34840ce8d16a43f067c0cd8eaca43b13bc27a8c709ed7) (ReplayFast.packedGroup 6 0x3fd449c41bf88623ed2012c3670016003c0df88e0803b0d9c02083c507120ea40ab8eef002a3a340058153027e06f41698ec50b56003c00e802503ee06fe0ff81bf014900961d4800b05a600942d5800f21de1cdc80883590aca076447a80a509e610441bc41d98b0a098c7fc401d86ce0e241d4800b05a63b140a98dbd03fa0074399876104c2075e1b3800b05a602fc76241bd8b0a0d9c06e80db00b63b146de88c7030607f413188ba82af01041e2813f07120ea41b3800b021e37f424f825d0712043c0a9804105e224e40c4815589f2251a00ac173004a16ac0a68041027e0e241d4800b05aa005439b901109ee0de40aa81dd04b90556208836700820f1409f83890752002c00780dd00c605547ac841d1b7a09d405241558ca604fa00ac2d502e600942d5836700820f1409f8389075243bc0f28aef02ae07dc6fe8f5b051e005476280dd037a36f40aa86531eb106f6005800f04b500560a68367048a00540ee903d1b7904fe0208367037a04fc1d683c5077e3d120dec04107120d9c0058365001e06f41d683bf201e062c0e981d903ae20348b08ec10b56009402d823921de089400a8aef02ae07dc6fd8db91e960a3c12dc0a101e6483a11cc3890082054c0de83ad077e403c0e9880d06ce075c760836503963a240c587330ec23c145b286491e923d1c11681ff04b506f61d485850afa17e41b38365037a3c540a98041071207640eb8eb70472157c065885f105a21d211cc05b071106f61b38365037a3c120e2c28106b106f61d485850afa17e41b2804107661924792863d1e4e0e2432b8eb902a6062c0e981cb101a3a0c0ff905282a7054c0208239076606f41c9813f06ca0d9c1d48389038a458432b834b1d710e4e0208239077206f40a983650866071c0bd865b072510ce32a815287270d2c75e425d81aa018a11cc365037a0d9c11c81c71db908e61b281bd06ce08e40a9865b06963ada11cc365037a0d9c1d4838902a6010409f86571d6e07141a58edc838b16142be81c4837b06f402083bf078a0eb40a983670cae196c7a241bd80820eb41e283bf07120ea41b3800b037a018c11c825d1e8a0764775425d871201040a98655021205ea11cc15300820eb41e283bf06ce08e20dec15300820eb41e283bf06ce06f411cc23906961954762423986963b020dec041077e0f141d68389075216142be8367037a3d1477581c583b217e20dec0d50711054e0e280410712002c1d48063038e054c0de41c782120e220e2c041071207140ec81c386ca070a0e2c04107120d9c1b281bd0696496c0eb81c383860eb41dc8f3a83870d9c1b28f1f078a3d720a9c15307120d9c1b280dd0696496a0dec36706ca49420ddc5430ad906261b2836b1f4105ee1b2817b075a0ee4771417b86ce0d9477783c51db9054e1b383651e0904fe1b38365027e3c641e58f14827f0ee41d98f2280830e241b383652226062c09f81531eca075c0e5913d00823a147828f211eca18f43248fbd1e5e11242fd81d0808304fc1d5815300823d9c1b28f6506ce19247824041827e054c1c4911306ca3d940e583ab1d22174402081d90312074c40681d7227a062c00781ff030a1cbc39987ff0ec205ec113834b219e09820c4cee107563bda0a9c18922260e240a981d31cb604fc0de80410376062488981530386062c1b28f371f06061439787ff0b9618fc7c241bd83120e24889815303963a620ddc18922260e240a981d71da9062632a8152830b07fc8774153871203540e1813f2226062c1b2800f0376104405a822704d206241d78ebb1e5e16640e28f31030a071c0de8ee11c7a07fc30788170e0e1d940a982e504b5061679885fb0b8a089c0c58e85008206140bd41c58c863cda0c4c00f0712035405a813f031217242e88f7d04823a5a0c4c1c32226003c1c480d5037602d413481890c863dfa0c4c3651e5a3dec2d18ecd044e104400583a9071204fc889818b0afa3df411c839304ba0f8474b8fc702f605c439e9055031241c40e28dc884bb3dec2d18e5721be348487742399ef617ec0c581d10c4e3a5c40d81bd0312437c30741bb87520e2406a81bb0aca122a0e8c5c90d55070e325864f03773dfc09f83af06ca3cda09fc36706ca3c5c1c4911303a23a2c0e58f4f07823d0c0de8e430b5600940e18ec3038e3bb40c5800b001e08e412e844d027e06ec6dd81f7086509761b38f5706ce0e241b28f172226074474581c71dda070c76181bd1c86072c7a783a903160f047a182390e66204c2d586430c9e15947a98f5103fe45b211cc0b701b636ec1a581fd047211320e8c367071207440848eec83a30d9c1b28f1703a2444c1c4825d1d86075c7a783c11e86196c7ab425d85aa0d9c721817306ca3c5c0c5824503ba09741a585ab004a032c7a1863f0c963d4c7a8822d03fe0b240dd425d86ce0d9478b85ab004a3d5c31e86491ea63d4411681ff04ba06ea219c0a508663d420e8c36706ca3c5c889838903a63d3c1e08f43039e07440c583a901aa15f4005875f02e20d9c7768ec306963d5c2b2848b20aa3e5c449885f0266251a3afc3671dda3b0c7a7834b06ca3c5c2ce81f71eae190c32785651ea63d44116825b0ebe06248b6c60f0822122a889c3a90b0a15f41b3911322da17e47a7516d86ce444c1b28f1700160e241d48063078203547a1513d9d92)) (q (ReplayFast.packedGroup 6 0x152c020427b802a03744ae422985a6492469741bf85a637d20c1c2290ef902561b483650a9a120404a843a82df19f44c9410f83060cac1ad827b037e04742be836700160d941528101021e044c1788015059205bc4ae89d701ba10041fe864b20c90a960c1827b230a23f40df8913014616144918ff905e20b2446882a502ea379a164c57d0b1e1a5c34d85470df2186c80e418386b609ec8c281bf05e2060a152c36506d619dc33f8683134a0b244c941838afa002c0b888f511fa244c2c288d10306053c12382a51c090d6e8c288fd037e244c08e85850afa002c13e828104ee23440b7818310ea469c47a814f00ee35ac152c175124509ee152824504f626948c288fd037e244c18f80a304fa0a0413b8e9f11a221d447a8975216601dc29c8f5e854b09ec40389a484f706fc489867f0a760c7c05187a3107a21043b5870d0246437413d827711e909ee0df891301460a9403b88d104f621d20dfc1bf11a2075e194827d1f8506fe0df899305da2674275816d1246484c17086a3020e3c0a0b6c0a302d906fe05182ed01f226740b6c92324261a8c1708df68243002c0078e9f0df2029430d8e5081cb05b416140a3837e0434051894701ca0b7c49140e581c206fc05181d706f222c40908119016e1394424858506ce0d6c2c783650216248c352899d0d46332c7798d331dce0ec401f801b00962574389850113262614072848f0aae1bfc26e840b20850de64a384e50afa163c82f82eb134a25d429b8923067e0b7c1c489130d2e19fc3d1883d0e121b040868378871326944ba85370b1615f42c790fb21e623d40de861f13261a5433e81cf1e16094c17788d086f3179c1b383651de23b941d7895d090e01741ff42eb8a9a415a169d24d077a0f2476e42c98a8e133a131c4871319075e0df810d03ad098616a8875128e244c17791f511a2248c82f90f30c5e096419f89a51326149c112c67d039d075e43a80a3128e06fc27280e10afa002c2c7800f03ae244c8fa905f21e618bc82a9009134a1a544c98527014a19f4161815b124644cc4ce86a30d91075e43a80a301c20a3c2c2858f23ea417c4ce89230d4a1a8c0eb40a3837e028c4d2857d0b1e45fc48986970cfe089412dc913124616142be800b04da09dc13e88fd1ff223d40b888d1029e05d4708423985c205d473f4225a1ba26942c2857d0016163c08a82ed05e2244c34b88d121aa05bc33f81e5029e111447a41e59c4a38440cb8d0083b3398490688fc814703842c2905f065e1be474f91af11fa3fe47c5892312ea22c42c2800b0b1e003c43a80a300f2076416d899d0d4a1a8c6c58dab02ea34ea0ecd0151225075e4d2857d0b1e244c34b867f05b63c3a0e7c31b0f29071e1908fb907a506fe0e381d9038e0dac00a895d01c215f42c78365039e422c0df8992838f03840e3899303ae244c074905f1161075e00a895d20ea075c0e741d9802a2574070836506d607644c9908b03af03740eb41d98afa163c24c81bf8d2a06fa0ebc87501c215f42c78365116247d417681d91225073e07081cf03ad07660748993099a071c34b41d7802a25748fa811700ba21d20e7c8b1002a257407085850016163c00781cf1f22267446889230d4a435435182e11cfe047c0ba8dab11fa098c05041cf80ba045a0e3c36506d6151c26541bf924616142c78365133a1a9427586a31f0e37fc2528f3481b303640df41c38a9e3ed206cc36906ca0dac2a380d9099106fe4c986eb12460d94083810520163a1c16f8946837b269430688f4831311743f7418591ea002c0078975015201f46b441578672186c36d41538c8e1b9a09fcf9907a5007600e8947002a249c09f88930a92153c2a6892d02ae121c0a9817b88ba24ca0abc13f1126153c4a6854d125a152449c801d128e217c2358155882624fa0a9c94d127200744a3857d0b1e1a5427a8f6a81bb0d9c1b280dc827f00744a38015124e0d9c1b2813310be03762438a2480830da41b2909a803b00742419076803b3ed483b857d002a14f44ac854112c219f42c786950a7e25442a188970016003c2b2848910c6028c03c8dda802b005400e813f008219640e3882c8083010409f80150aca070a00ac04109f226746db8014803b054c020815502a601041c48103031213dc49c4015871200541d4857d0b0a17e40e581d3031604fc31f864b0caa007432c815300820d9c1b28e3f24b63a3c7b18d1b03fe061411682c8803b04fc00a836706ca195478f401582a604fc1b28367002a007406e89470aca3c7a06ec4f90081007600a836706ca002c1d48389008204fc06a80631e320bc435c817a802b0d9c02083c5027e0e241d485850016055c77780150316018c06e8ec5032a4354746401586ce01041e2813f0712005472280d500820f140a98389075215f41b3800b00c6073c00e8171037a217c47081bf20aa469c44980771b7906fe470885f06ce002c007892d014a01ec6de41bd80160bac031401d86ce01041e28ec500160ea41c48063003a00961958fc2803b0d9c02083c502a6217c00e80bf1b7900760a9836700820f141c4836506d600740818dfd1fde127c49c401d82a6002c1b2836b001e24b4051836f127203cc8ff401586ce01041e281571dde04fc0a983890752002c00780151d1a06f41698ec5003a217c0eb8dbd004a06fc49680a306de) (ReplayFast.packedGroup 6 0x168c37345d18cfe0b9436445cb8baa19cc1bc45ab80b20042017c067005e004200fc33b003e435c03380108b47176c36f85fd204d167e27f873e8b2b10f470d805288ff14fc23f856e80d701ac207400b80163c022c9c00b23bd163e005912c8b17002c7d741f3801607ca2c2c00b228915f600590fe8acb002c39c44f38016184a264c00b0c5512be0058ff0894b002c308444d80161a22219c00b1fe5021600580848863002c3ec4415801641821f5c00b0d190e2600587ec86f3002c2ca4011801600421bbc78f06990dae2998cd886d300b41c34367990a12bc5fe421d8016088410e806720050246187830d0579021e00580870121020e005808d01050d966948d2f076a34aa1a9c35306ca370c20b8db086cb106c20e8f2086a73d9c6e584191e5d0b4e22d836f1e5109ee3e887b284371f0c27785608127024c10d426b8dde1b9a0d0d15f032206ac74e4015904600540d081a5031a39e200ac015031e45d2131c4ef247d09863d184ef07e5096e33f923e83b3080c0fe8eca838735440c88e94837f0ed41e78d36837b014c6858d1c83330dbc1c8845b1e29028e7038e15032e33da00ace6703263ab2005c00b002a1bc4051417b8c6202d20b7cef91dbe0ebc77541559cbe0664709412186de3d02087c255029e35b206cc4ef1edd0256196835280830ef469c401d8fe21582007c7b50fed002e2c9800f00161bac894400b801e05ec005800f003a25e47da854912d6167c3e2883d0e12246c020896e803b05bc005800f1f6a152404a845d0812007204ac98912f61f1433e883d0e1224744bf804185be472a00ec5490aaa358c31084550e161fdc2b08edb07d5003e0058365026a3ed400780a3113e223490986eb1ac622ac35182df116e190c27786c90cee19fc45288870a8a03e444d84cd08ba043477e400f8a4e14b408788b70082186433486eb06721b7a005c1211f6a003c0df8933001606f449c801d112602542a7892d02aa253200ec00b001e24cc0df81bd12723ed400e84e50aaa20cc06c894c837b3ed400e84e50aaa151449684090ac21fc43dd8501037a11420dfc52d0a562534020892c830b06142b041bd927e0e44493418586ee1fca007c00f016a18c46b1416f8a5a14ac4bc40dd85e24372005c00b02de1bcc007816c8017002c04a81211126037448c417b8a9a3ed20b7c93308ca217a0b6d0910169048637980a281bb24cc2308465124e217c06e804104c61394280894d118e24fc49c82e10cfa40fa005c45902421bcc0b6896708c211944a8800b10cd05b622c81210de6119c235845d10d62554005c2811fd2002c007805d0b8e489a090c17b1259043e297852b1135005600a8947021e22c40b7816d02423f320b6c585002a251c08788b1065a06147308ff9124616e44c989a5037a0d640b682f10cfa076446841bd82de00544a3810f1162002c0078277037a41540529008837b269400a8947021e22c42dc89930afa163c489869d0d0a096a0c2c015101105be00a89470de605bc4d28015128e043c45885b9065a16140be826b12463fe4468816d0f7247940ec416f802a251c08788b10b7241d490786f9213d05b62be858f0d2e43cc34a40e5865a41aa00ac01501b31bac051d2130dc9005600a8345134a028c45891f510ea09ec491899d09ca0b7c81f40a3934a0c6c7da8527002a1b3441e87d10386244c05190f313263ecc4ce4015868a00544d281c3122641d48fa8875008222c433b80a301ca055c06c818481cb005437589a4802b03941a586c70386244c00a836b02da0b4c0b780f101f215447da416f8cee0d94266816e82db19dc05185850afa25740b681bf058606f40e985f8837f16142be82ef0bf106f61b383651be237cc1d88cec82db03e40b740158696070c48980a306ce0d940b6895d002a06f40df8113045106fe05181bd06ce0d940df82ef11a217ac6fe8cf1076237e20dfc36706ca06fa0dec01506ce0d9408a81111be237d41d78df282db0d9c1b282d308020174030887504b22342072c1c312260d141b38365037a0394169840100ba018443a88d123ea03c44ce826102d90b4e280816e81cb06f433b895d06f20da44ba80e505a621d2072c0150386244c2be836700160d941c48297022a044402d80e486d319dc0de837911ea0c6c1b48e408713070c4899055116214ec18d80a307121b3c420870d024601c41b28481081710f41c9c6510c761b9a1c4c3650c061204137866708790de61c482d306f221d21c4c95d0386244c1a280a300160d94007919106f221d48fa90f3201203c44c9826106de39741098dea86f309e44ae801501460d9c1b28297022a044402d91271bd106f60de836b8cee070c489836506d619f44c9854501f2133a169c1c312260d1482a91f4837b070c4898345037a0b4c43a41bd8d8e002c007919106f206f430186770386244c2c2857d0cfa264c13d80f90a0243ac2fc43798016003c8c8853706361b3c1b4c8430f26248c19f82df06990b4e8fa90f302dd070e1b488b10386269405182e505a646d21b4c1c3051e15f42c7836506d60da407985490d2e133a1b4c99303862694342853301460b942e682d3850e248a0e1c1c305a50d6e29a86831f650b4e14780a300163ed449192130a8e264c90781010d06380c351899c85930ce420a42a5829e094c70a40418902))) (q (q (ReplayFast.packedGroup 6 0x410442a82d5077e0ccc0c8c0f1210504f60b6813d01a606440b680d30c9906460d58147028a06420d5c6571195064667f81ab1d3606446ac41ab8356064c688413d827a1bac101813d02da0a0413f8147028a1b9c32081a71f7e0cd4179420381a605b209ec8a10279070e1998fbe827b05b40a38145027a070c32080d30341070e0b680d3115504f60b680d30c0605b413f85870afe051c0a281a10cb2070c09e80cf114e080c2248e47200a3f2c1eb88b10ae210f42af8970840705140a381a10cb2070c0b6827f0b0e258c21e847f097626042af88b0827b05140a381a10cb2070c0b682790c1e04f410188e50836238a307c16d04fe161c2bf85f8827b10442d28145028e068432c81c311a20b541d482030bf605b4140827904de02dc122813d11ba239c47b884711aa183c90c90410c46203c40a878b0dfa1f2c7cc867910c611d2101c14702da080c471c0cf19d606446c648e186661f920e1c147028a070c02948db820e209246bc2f3034d0006000888e91a3340c7408e37032234d2465c147028a3a8473181911abd231e0c78e9c91773c2474081931c6d22de46e888f00fa24a2459c60d210a3902458c147028a3a6472d81911aad22b672088ca9157051c0a28ea31cca06446b048a780a635f420d8e628c9b051c0a286510c9a06860d0915f1c26067c72f416d914200340b643f38a5a0fcc1e948a585d20892450c6450b0e16448be489fa12e02d243fc6f1037521ee29e81fb09fe196c2b5486791062282052c33301e2029480447ff85ca073a051c147028a028c43387fe806b42b401a84cc83bb078c01581dc905714b433f882b0f4516b62d785ad0db115a629e85f909fa120c378856880a3031c0284039807210f2438d18d0fe507660ec8d948bfb0d0c2fe4867848a229a40bc545102d0d6e074835a90670eec6ea471387822d9a1dfc71324a904ee1df813a8f2b09e443d47078dd61b9a2e5c14b0b95007e383801e8ecb16bc83d417786863e8a073c32301cd05060a081768e6f062c81846ab8686442a2fec24d226d0ab607a82ac8b470c94862422f868608ba2bec2ef22950d1e19786ef0b4609aa175c52d0a5e297c2948b2f11a6490c1a389cd05d603f42184349a0e642a21a3c52d0a5e297c2948b2f11a604dc2be832d162d098e37685fc8307060c41982451f7e0cac19b889b10fe23e409a888311f5060e1228145029220cc355809310e21e542bf81470b22220c44f826300020d1c1a4824d023204d442a89a10e6e1b0c17788670d2e1d944908fbb1d4a0a1c0c1883684c70914419889f028a1aac43d87951106250c4948949028a0524049888f1f7e0cc4433892f127619fc2aa845d04c5227e19c88a490f7025c8a946ab844e1aaa438c87b113e0944455884b909604d44418870913f1e5443d889f11570cdc7df489f90b61bc4450487b848a05140a480930f2a3efc19c833110ce1bc443e8855049a21ec447487d8b0e051c2c8814500b6077c352863d0dd121ee49d89491f7620dc3b8891706860a1c16d8cd690ab231443d8135119d212616a873724a9024e19b80929067091439e88dd106622e412688aa834b48640d29075109120ce122873d11ba21f444f88550e6e0bbc46b8147028a016c0ef85e70bee238c46d85870b221a9447686a309e21afc4148f9910661b92455c89b11a921f639e834b11b9069618b831910f906360c681a51d39229e0a38145014606340d18d068b1b1c1c2c642a385ae0a1c15148a58c3648ea3afc33b235516363af858d114347dc05b81372181227e122889b828e052480947138e26240416e88fe912f051c0a28d6d1afe063c6c748939cda096412a88dc8b1b15042c68591001a1bdc2b6856f08fa103c29284ff092d222644189a090cf240443388838de2203234ec0770d3921de0a5814510ed21ae35087d98de21b92000c88905be224c2c385910d4a229c3518f130fb205140a5886b01f20af419886e910fa051471a8637000207fc3228eb28fb315fc2c8869711061f6478748939166222416f88a70d46223445085870b221a940a58145110e22b429684ef0ba21b24441867705de03e443d82c5066221f412986e90dca04343228ed2911b14cc33e84eb0d91221e37881fa90ef0af407c8e7690eb1bc487e486b9112229c45088b30b0e15fc2c886950d4a0b7c351867d1e1d219e4418135121d218e296915a90bf152c9254849862a0c5c46b48338dd61bc447b902911e1208e86186e8903718d4711481788f24422409cd9f023e37ba34ec147028a35fc66e81911ad91a3634e867f0d191cf6379880c83cb079439e8e710322348a406c5912205202608490dc83fb38c475781fd1b51201e05187ff9a2e064473347f78c96382a3f6c53f08fa3f623ecc67f11651e560a4814b06560c423b2c90f0cfe26823b0c8770cfe215a3afc32f1f7d1cf60d1818d1a251ce6195800902920514006827721da48ea103c83f10861d343c9820705fa0d3239bc05b24511cce0748d668e270b6417189168e0f0cec7df40a580120034050904d01491bfe460867f11a51b3e1a08fac8d57003405a469d922a1a0c4cb468d8cfa2422344c05702ba076a334c6310dd1199e3e187788ca7375469b462fa32a163a315c6c30a661e02313c2492081184e2d7876e8b47168c37246118dea1b922fec5410dca) (ReplayFast.packedGroup 6 0xd5c2ab845b12ee184436186a106f10d5e29f89650a86150400f868d08d222744c38869088a0a041ab88e906524004483469d92da116c4be45658232226422d8564803f007c34e894b20ce1164346893d09922494274835f06c24324498469d803e1a34264849906be1b1c34e8119112241e480389030d0a1a64667469d8d1a14cc361801f127a132449284e907b2155c498468d803e1a34498801f0d1a24dc29e869d1076217234ec01f09921a344928463127a155c1b1835f06c211443df8fdb09e2136a346c68d09b314f437a9100889f0d8c1af83610aae113c86384d886f30d8c1af83788d1b0044827890b13321a6433f898b0992255c278835f200e3d5448f810d05b63bc22c6c53707b109ee298842104f612a220bc35d06c6105a2bfc35d06c214dc20f8e408acb046444e43d986c60d7c2b2401f8b1a3e242bf83d9003e25da1ecc57f1f121a342c6869d12d21bc41ec81ba8d3b13dc20d457f9f12163444c857f026221922bfcf890b1a416c41d89770a7a15fc4b6468d899216347c4894e8c9b155c4a94623a18e115a307c14700120e0c26545ab8fca164c199890c8b1b16ac37890910b1a13243ec81bb0dce1a841cf85dd0c1e0d8c1af83610c4619344368869109a14c427485570232136466690428c9b0d7c09884691146220427482511e86191c761462390c204c444a460f90de04c445445ab8b1a073637881cc8b270d741b183d30d0a412a2c8c0230dcd163e2ab81508b1b13fc378841109920d741af87d9098e44541c28f1e898f0e7c3ec437986f2131a1ecc6f10a861324373862d200a163425f84ad07b2438a2c6c35d06be3c7a07ec0fd0145161e3ee8790825700bc095457f8afe25a22c2c251208115fe275841a8acb0de4291c7d709b514764b68e5311dd13ce41f87b508491326241850320ed12be39d84a8894b1bec2e3447786be0d8422f8450889b1e148c544338a7e11da218c40d028d106e1ae83630cfa14cc82587c4882f19f429984a685770aec28e420f841e0a9a1f5c68b001902a62a480a9099d0e261a18175049e08c21bcc36106c61e020eccdc503b10d1e2a083470dbe1b6419a85bb20da1b921a3c42d0b6d0cee12581e71bbe1e1c2d142639a4a066c73940db84ca3f1a052c0db004e02948314051879e0142000c001068d00be000802e843b00042d542038002098a0e1c0010439020e0008082810f000404341ab800241120c8c0010b25060e000858e82db00042c2414b800213ca0a4c0010991051e00084ae828b0004252413d80021132054c001086502160008084814b00042b240a3800210c2050c0010ff1024e00083ea802300041c4400d80020de2004c0110003024c05482e9001204f40a38093028a000400a818b0b0e15fc87380a2801302a420d813d028e024c0a28001002a062c0048591001a163405091b9014a028c758909d00c60fe408184cd0d19029605482e9012502867df80a1015100367df80a9001a028619880a4801b0034054841b027a051c0498145000200542c8885723720b8c3b08eb0801b3efc40680a908360004049813d0012051400686d506760cd419c8857014221441719188815302a409e81470126051400080150316161c2bf873d0bf2017405182e1122d02a609e814701260514000801503161644054873d10b616344a48149066e0ccc46e889302d9052605480010126062c004814b0292064409e81470126051400080150e7a216c2c68949029223740c588930b2205b648091b9029e080c7124149827a051c0498145000200540a4923a81530004054816d0e72216a0b6c00101521ce400080a90b1a05b4198887682db16344a48001015207dc0c1813d028e024c0a280150b2224048dc820305ce06ac71941498c922032054c093027a0024006873d11ba028442d888f04aa01dc44b4001901a024c0c5813d0b0e15fc0048149028a003439e852302da192432a85f91f2a070c00080a101520fc421e860f11ba216c45b892904aa36446cd84171b29183e406816d0c92148c0a2813d02923e5400080a48153070c2918145027a0524406816d0c923e54000873d014a002400680a1012604f446e885b111e095434e4001828a04f404985870afe148c0c5816d0bf201740e18149101a19247ca86550e7a002400680df0152183c37580008c1f03e428084ba80030004049813d0afe051c2c881450d2a079430781351106222433e898e8c1f252433e89348387070c291416d828a024c09e81470c1e106c31140a5814a05b2307c73d027a024c0a38145113623e4307862382121c6a307c093048e060a291c73d0126062c17944bb902e148c8cd441b8126094c0c143bf890615c20d5c093027a051c738818f1d61061627c855508c20612049c1ab0125080e33f8900835704f42c38591001a226c35286e510fa02d20d2c1fb09fe1954846416d90960d1443340939106233c09e8149028a1cf44628855026e213c0588093034a22f445c82491f7e0cec19988d3118221244618fab208223343c590f51f3222b209ec88302da09bc101862104fe0a0409e88c5117a0d0413c88b903ce091411a87570f1e06aa101c88302da09fc140813d04f222e446786e703561e2c7cc8fbf0dd6234c17591110dfe0ccc42a41ab827a05b413f8281118a09bc45e827911720c5c12280090296)) (q (ReplayFast.packedGroup 6 0x149c8548ff500e204ba1bcc01f011613dc457435d803e022c71c88ae85ff069c68282792159022e045800f09de22a2045c00f01160c0a15dd0a923c2060c839408b8116003c71c84ef133d022e00782bb011604dc1bc82ff09ea0d721bcc08b026e003c15d8499082e43d41bc408b801e0aec18185b9215224ac8f090f501150d762c6886c85ff25a4273896c85770bfc2af82bb06ba106c21280330112002220dc8eb09ce23ba1aecff50b72106c09b88de85ff156c2af84530a5a0aec36184e506ba0d8c1b082ff00e210843d787b50f0a0be436686771fca0d7423b80f1197612840b688ea88ef14b427a87a312150bfe2af82bb09ea42a44758337088a049c49b80ef026e028c17f44538a5a0d741b0883f0f6a10840388425a1520c0e277830288373fd4854808310a5105e4b4869d10c90de627b82fe8137026c257430389ea262a17fc86f09ce21b215dc60d0afd0a4e1408e4c825f13cc30688f2801f003c0978293005e267a149c01f133614b4149893d0b72262c20b867d0b261f44486883d20aa111428e4293803e266c296841b13160a4c43782bb010225f447781898aaa062217bd0731fad0aee4b6886f21ea16ac4c54293803e04dc4cd413f9c820924149412f9152003e00f836306be003c4578553025e04fc448888b09b60aec3eb87df05fe0bdc1818f990ef61a8c167837905aa402c45a43798d9a19fc8bf88848577003c09f8891025e007c457855307b21b0c45a827b8dde402c0868cd4827f007c00788af0aa60d8c1af8361027e213444e84db01461f6c02a870b08a2115c22c845d08c2188444c88950dd21b9c043837d204a037c32b83fe827f003c00f8137115d04be00f800f115e154c1b1835f09b61f6c385801f115e0d7c1b0889d0aba1142007c01f027e0aec1bc800f10e604bc71c84a6825f007c4b9812f0f76260c2ab8476825f153c1ae83610f5e1f3413d812f084a180c704427b803e0d741b180e101e612a44c8400f827e0aec1bc800f20be09ec2a9835d06c6038407984a712d212a439d87f30e721582007c13f057609ec2a9837906ba0d84235852b1f9a01c4007427b86f2219437f905f01c203cc43691e304f50de6326852708a6148c1bc85530d1a219437f835d06c215843f787f30aca214a346c5530a4e0d741b08137125611ac2b087ef0fe6237c2b2c7b1066e40b421043798a46114c3268527003e21cc4b9801f128a0de44c88549025e13cc3068ff511e513ce1ae836109e64772097c01f00e201ec097833711e5148e229864d0a4e007c1ae83610b9e01c4291887312e61a342b284208d1b007c2dc86d51321148e22985cf0b72193429385230d1a219420986ff88ba21a2346c5270d1a1bfc39cc46512c91bfe1af836121922592346c5530b9e01c41ae83610d19148e2a9807106ba0d8c1af836110da25a4235873888a7193422985228d1b11ac007456588be260a291c0f101e6007c29180f301e2159407085270d1a21b409b89368d1b154c1ae836309521cec3f985930ac211ac42c445381e203cc326868d08a615964b4856512091a3607880f30d1a21b2229c0f101e6007c22985238a462642229c55308d6041408384532406025432d8cd08c9b007c1ae836306be21e44bb89a30aa614ac32680e101e6266425486ff0f99193600f89a30e7a173c326473d803e268c295855308d60d741b1835f06c201c439cc4210f5e1bfe3e084da85770aec34ec0832151149e00f852d0a6e25ca15dc13f005e0aea253c01f0d3a264429889728577007c25385270a0e143c90b8fa70576268a253c4a701de028a291c5651221129e00f836306be129c4c8899912d2154c0418127066e23ac26d8fdd1c81129e00f8523134625cc041801f06ba0d8c804812712220cdc34288f3094e412472945238a4625dc1af8361130e117486445238aa60d8c1af80832012049c19b852306ba0d8c39d8f99094e1a144828e4111b11b563d987d1082d1a76294852b12d10aee00f89910576244209fc13f0b1b4784051413f8ebe04fc27bd1e1095e42a209fc13f0b1a13dc43690550d1b159442c44f7827e153434691e1026e13dc49b468d827e16342a6905523c204dc2b284f71205163643c858d0c9b04dc4a5458da3c2153427bc4af1fa904fe00f89a309ee007c82a91e1027e24422b2c5330b2504fe00f836306be060c83984db21521f5c09f899089ef007c2ab898285771b0c1ae836306c214cc34282ba8117022c0c180b4895f022c004400f8ac2003c21040018a8e0002229c6c30b19113e3dc90730b9d0de600f841b12890d5e0ba82d0805f3f34017905e803f007c22983571fd622a213dc35d06c60d8413d4357803e3fac00f902b0c420d5c1bc86110d42113c229889c86f3114c1bc868d0992139425784e903762252257c45306f206ec45444538d1a13242b2895b09ee1594326868d0a6a0d741b184af08a5193600f868d01d2413c48644538aca007c815862106ae1ef44be835f06c2114a2b2c68d09d6007c346835f06ae0d84864853506ba0d8c30886a109be1f5c39d84a901d2413c483415183ce05421bcc6f5003d0d5e00f845906ae149c7ec4357803e1bd4264835712b611642b884e5003e00443088fd912be1a842a186c3112a0464326837886af116400f8fd90a8614fc2b2854108b215c4272801f0d3a) (ReplayFast.packedGroup 6 0x4dc5c2450d98ee146c5b044af82da0914090832d095e094412c8b3f09522bd2257c12102da0cb41228baf16c2093c58984a9866e41cc05a8127100601b40e1810502061fdc0f1416d824205b42b28b870aba12bc7f58adb0a1a12a2257c16d18f215740b684ae8a1b01dc8278c170c221a8481586210a1a313a2aec16d024232bc154820d0ab91596222816d18f21594257c121212e1bc409884af15b51596222855d82da0bde6578121026e31e2165c54f030505b60b682cb0fda0bda219c50308650b2e0b682f70df6157408e81210b8e07ec80b80a709b60b2c34c8dda8abb05b484b816d05ee1fb40b682f702423fac5418ac5100a129453742f782da425c17b43638706133217bc2f706c604c4090436386c60bda293c4ff21190d8e0b686f10a4e2a0c1a081fb15420d8c56945278de212be0dd907311b50bde0b681210de23e2463182f7155e01e43ec81fb0dce41cc6358c7108be445433e876f1b3e191c6e342f79f12318c5d781210a8631ac19d8b6120e61ca2165c67f0cfa303a0b6c16d068a4614165416d895e0bdc0b681210262060c56c8ca30a9e47845c28139193112be29382f785ee05b62ae84af024204c456c8bd5068231340b68b85100a326482a84f705be30540e38ca882db31347fa816d19523eac60a455d8a4e12ba2adc37d0879153e19b91fc8a4f04dc09042f7824231dc0998aaf18d6119417b8b610a4704e4631851da3c2060a17bcc6b0aaa05b47fa852317d90b2e09084af05962f5417b8ad9088a2e1403b8c4d0de643dc80b86e50c423054350850c85ef16e46548bd5024211145c281e70cfa45e417b8c98859704842968133041a2a0c2228a6f03ce1bcc55090f7202e0d0c3108839059512be0908c77175e04cc557851d16c212bc631905517da31ac2aa846509ee148e638921d07e514760908c7702662abc28dc09f1fea318c638846b243a31ac2aa83f302da2fb2253c26d01c9001600284a689e70cac3fd44e38a36006226dc4db00f601e453744db96e601dc56244af867631aa254d09717ad0006000867a81c70004071414180020502253c0010fcd1286000857488ef000437e40058002001220dc37f0999059612581e70b45027630e833103da099c0b28a27222e027420d445783a61992229c3fb0bc24432227c4c10e022092212c1ed04ce19a431983110ce61a9220dc1490c5d105e2aa8acc87b30a1c2d4439d88d61fba1b0d1170d490cb612b916685971e8c54842a982662b6a135c26b167e095457a426b8496093c5734121824200bc4dd82cb148a09ac09a8a1e84d70aa40908191143e04d401789ba83230cbc13586ef220608fc86686e482430cb450f8121065a287c0c88a46865b0cb4154c27705510cb6523832d143e0d84090c12114890d8e16f853304490d860c88a1e86bf19fc3ff432d93be0aa413689ef03ce09f44e48a47064a1b0c12286f30dce083431089bb0232405c500839d142101a6034831085530cb450f8121148a0cb450f8135137606440178a46832328440c889ef026a26ec296831b06be277c0f38249055228047d582d7147e410485484f70f1601c451a87490c1a383a1afca1103220cdc7fa8a3f02da2804342828705ae17340709073024d0cb67268a47065a03944dd432d9f82280450882db063e0a1c22289df1f7619fc41e876b0542053c06e89c88553402482a8071116628d2106c32d0de6111487b9203041a398411f82a9089d0c0e0b480c90069048650882cb148e0b7c181889f0fb21bc443a8007222a15c40fd8a35071a120c51f876f145619f4090430389ca13fc51f867d0a6621ac36442cb802215043768a1f21121b940c885db0b02445405a806f035506460c891b1148d06460c8810d06c106460c88a11067e060c18183630d9a20dc41e87710ed6105c0e7835f048a0f64085841b14020a1c15082cb029a45da20dd1ed02f2211438b86e8882f0b7c508436386c219fc33e8a01147e43cc27f89bb026a29121b0ca1105be060c1b0835f0cee19fc33e8a01147e03d4161913f02f200d21afc19114220cfc0c183030d9a073c41e83d90ed6015c1af811686c3060c1818a1105be064419f80b3020a0d8c51f83730cfa20dc0e7877107b20bbc1b043d9848a272412989df06f307b488f436383060d8c33b867f099a280407d837886c7060c18186cd106e1dc41b190f306f326ec09a889f14890d8e50883619402421c3f4435f81c203d41518a0086070c0c52390d713761a1c29a8a450b3e28fa181c53b0a6e26ec8f08a3483230c6418d89bb0322291a13dc7710ea20cfc13d42c98dd60b2213dc24d02ea4572097c08323f5022e3758ada803f0df4869400f86fe434a000c01f001e04d40008931127a15541bc808b0dd6252a000c00f003e14bc08c836306c204bc4be855506be1ef43c086c3133e0004181827a86bf007c2aa835f06c2115c31090f6825f003c00f852f023213bc2a983d9011609ec4c386f306f1024e2a380930db1007e00f899b025e268c4c186eb06f3155c1b1835f06c21b9437386a10c42188c271435d8c521c1a097c01f1336007c4c185570117003c29d836106c61b0c08c8785106e0c9c04583d90d521b32045c00f0a761b0c08c836306be0d84929400f803e022c0978991001e13ac4cd412f8116007c45785b9128a0d744d1837912e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8c0738b748dc71f7443282a38dd61b94373862d0aca0a8a049c6190dd60d74049862d0dc6175432e47e79c3648223eec2930fb91c0e381877309751f763f38c110fba46c45cb47dd97de09245f1833f0dd61b943738c1518161a84310855720fe1f746b947e78e0a00bc3f38c7315623094143870f18ed1f9e382802f0dd60d7484886e50dce4454310862d001a19ac42f80e7192a2b1c5e18c9904921f9a433c43d01421b92432c61910c71bac1ae86e50dce176c0494861958e2b3c22d8abc84a7094c1248af6856313c415847e786b61c3c3e682fb0fcd21765e5817516551c3e1ad870f10b910fe21e843f07061034004404b8752012a428c2e510a1215e11580e92375039e8d880e68943053c58340e786ba1bac0738ba5168200bc37286e7150a07d435085db0aca0a8c5e884a1172e0cd41b044a18fd2458c11542a386ba151c88a81aa81cf0d7437580e705130cd40b6c6e50dce07d43ef40e78dd600bc8ab80e716962f8c124870502ed039e375802f22ae44641ae80e714e22d5c37286e70d42176c2b287e90ee61da488a81ab0546151c5c040e78492079c144853900fa05b43c58627236e039c13f8cc882db04641248723024605b466480cf19710a2655182d702ed038e16e827b10ad000607184a100020a24150485d863e3f9a42dc31f04221a0c7e8471584221c541ad485984f60b7412688578f124102151c0e90545215607a800885471a0c151485396c601f4558485185d22c02337c5570cdd1136247844c909f1a646e348478812211c41b484d8aae1f163e28fdd1ae5212630688491c812036247880d04691e1e13f87869097094c174834c909343e441f417782ee4102423c5572131211612280de90730b943134203866a080a415c6390dcd05de3c487510ee205da3f2c5eb008e339a315c62b0fc9205618681f12235203e2db8cf90cc9163e204845f0b1d203626e87dd8fba1d622dec6eb0b79194e9238db50ca519ce33986e4888f111c11947ffa1b21fa23fcc6a310550e5629691dc800b0e541cb80048fef119464647e78ea241fa3f2c7d709b916f6373862d0c521b9413c861b02ae04f4049866b0d3616bc2de866501a2087a0ead1eb03a919ce35286e70c524244372866b0ce6055c8b8475d848e460a132c1751b01068e0d18e5a8417082c048413d8dd6055c1ae86e50dce176c09e40af84ca07b419880af001702143ae800a8fbf176c1b047db861e0c3416047b38f662cfa3e5c301053d1ece7208bd68f5f1194648479190e23b6a3c7c77105a11e1e243805f01bd1dee4d7807b14c51d8670d81de817701f4204845d0cfe02ea119c34302ea08ca3afc4f90ac1136e0ba8d7e82cf11ac2bf40ff8d2603fc0b3426389b6098a13dc2dd04f502960529092835b09f40d6457388ba15ca36ac3150da91cde1138736840f0c5c1034757876e414239ec341067e2e7a39cc73918be1184629473988ce42ba399c52f0a5629f2196c32d1435189e18b86268e530b7c09f4701849a0d7a09fc31b027d1bbe3e28fdf08610cb66378c5f100a2d72131c32d1431078e70686d5169906b603085f703c5065e0d68eb51d02065c69a41ad84c606b437744afa3d612ba36fc1b1032e3a722b9c5550ae51b6e2fa800c8b071b7c36d85470b05078e17881e28dff11942368b1a8dfb2a1c3d18a74838710540e145d383be174c7fc41939ce63b640c98e28835322ec37e819d0352384a0c7c0530dfe06a40c78e928dff3be40c98e748dfb231c72f46ef832a345236ac321063e2aca346cf8f23a119ee232846d18a919b6345814a86170cc4185464d8bc2175420146458d4215d2317c33f06822e82311c46b158118062aa840908ba11422e6c9b308c226da2d5c9f908c227f22d4c52d0a5e2aca2d1c52f0a522ab2164c5470591054e32d81528383070410f459386fe10022c8c65b0caa34122bfca3d08ba28e22bac6e90c8a1b922b2c60100de103a291c6e90a461b922aec15b04ea3e52291c6450441146e8408bf10cfa2faa25ac6370dd110ee21d84b5087d010685d871300823c52286cee91a6a0ec477a409988da11942358c7c8113022404c44db88ca11ac62f44bb85c216a2257c415062110c62aa845d1db50dd62aa845d07e50cb622e8a1a85ef0aa437780248293052412142a9804a0aa42a0812105ee025437b856f08fa136c2c842f7855219b401242a9804a04841548c77005e148a154c025024204dc099802f155d0a5640b8431097509ae27a8b7e82db1d2418a834103ce0a548ea40998132002204ac02f004b04840b6824504d60bdc0128b8704aa2ccc178832d048a095459982f1012a0aa2012c26b05ee04840b69185048a2f5c127802516650cb64168cae85ef09ac0b6812118f209445eb909705ee09ae0b68121095e0dd4196909704d612a61789022865b425c196851a86eb12bc0b6824506ea12a484b84ae895304840b684a90a1a04c405f84af0aba091437887d903f6445405a90730ede31c4003806d1f6e040433e873317d912a6090816d0aba0914254455d8aba2c4c1288af48abb09641278bae8a1b2abc1288a82895f04840b684af0a1a461413582f1048a4372286c445095f0484257850d0a4704dc0988ad88a372cfc1288b608a1b2abc0998c76895f05b409084af0a1a095c2918c6a8a1b12bc16581210a1a) (q (ReplayFast.packedGroup 6 0x33c08682a7001e066c0ad400fa43a0e2c243800e8337200c0cd8cfa836307d411f85810dd1066e40185752146160490f81f5054d056e5298b1309de06c2067c0ad0012224402a885510fa045c272815b0362033c682819704be195431e80df0dd240348c940cf819e035c2ba8393214640940cd82ff07fe10f439c804116b231743068c5283632c4c5708b0f162e2c140c486a3161a156c24080871622037c1c1840a82b729945578aab152e2acc52981890aaa091c39b8aa90bd60e4c23d8aa6803b1a6c222815105521a6c89c8803082613bc0ad80f9027a154c198801d0a5e04cc5038a1b1446270435182e11fee19dc0d88561045a48bc882826283630b840ba83430fe21fd43a887710e1212ec35f8301050a08c416081b1021a0424686401d8aa626c45558a971566294c23286a30a5a08bc00e415b81f20bbc13a815b059a0c2c8aa825f0cd9104e89c813d055248742d685a30aa626c45568aab152e2acc247867d08ca1a8c209856115521fc43f9861d045e1cec52984ab05de0384185469ba2fe05441548553227202d403788510d361aac297813309de27545038a1b14461a8c0c48a190a8a149424684dd0fae3f6c7cc87f5119208b433b9123245d1aae2a989b114ca2aac54b8ab309de1194351852d0676158455487f10a8a1f047d4469b8552154c35585ad8d3604cc50385ad14451aae4d88a65155a2aac5598465064a1e4234dc133143916b6351855ba4220c2217ac2f50eb1155635182e106ae20c435f450b82662b2a1c5c4ef246508be3b88751049e0b84355822f07110bd63e187b70a161582116c55508c21d7a0a8c15105ea0e2c1168b8f172a2e4409a8a75005e126c0418b99166e42a40c484e7172508b617a838b068a07520a8c34105ea0e2c1a2813503aa156c2aa822d005e1bac2de8a8d0dce298422e84090c420542116c55b0aaa08b424d80832152485c2d684ef0d3611742b087f10f761f042b986210dd21a846b98c1303122d2234dcbdf180e300430cc2df10ed16b66018c170dde303a116c555068248c45488a89151a2a5427782df0d46117418d85610fe21ff43b891810f260b44116834c8ab72f845478bff05be00bc24d8c0d027e2d1a0eac58d015a00242d687dd072e021c2ad833d0b020752049c6eb012516b61cb80930b370cf43674233951208cc527449b8a9e028a1cbc481012e42dc01c415184920542049c6e70dca176c2a5848106ba217c049861910ce19ac067869b0b5a199217ac38b0e5221e409a887d0e6629f453b833f05be2a0c53f855309de1a8c22e85610fe21fd43fe87bb0ee21f048c087090f26180416882cf05621af435f839705ea166c24d834c90f304d433980ad10aa200c470822110f11ca61c5887d0ce6200c056800910aa0154415813510f248c444487290aaa22444478a6f14d2298c52584ef08ba1a8c2fe801c911f223c0c48a9b1102295a448c27f23d9223e27284ef022e2b14445c2d5027d1ca65608a9d0e5229aa444d2311c1a2b245688adb14e62a9422e855509de092416f8561110b40bc8204879815a002402a85590902021c85b80df072615d4851887908f610f4350838309ea141408b921f05aa296c52c888d14bd20ae13c8085105621c22adc4810dd215d431b91a501bd13d627784f515a511ee23d80a3010e156a415c0df0c9e20aa441c3170492460a110c0970662187413c82209103079c124834105ba05d431390350f1121f6041900890f3120485b919c87170e2c43c813713c921e609b838b227204d44d5438b90f20e2c09b802f026a26b2383c6210e0d21e61c58137140a04d44d689fd004a0e2c2aa907313ea42a435187c513fd21de351888c87170e2c09e8851866a0d74375816c8c4711943114817804e41c21c5d13907150e561d3906e871704dc1a08851063604d440b89a9066200942519073135e0c4416f86a3050a0b3c3b88789106e0d341ca82450715205e09a89b70aaa0d1418d86870682092401284ef031226d405a89af00de0b7c351884d0eb6189c4dc86030f12205c3e082b1245d214609a89be905306244f5477da0aa48d480440398902025c30e80390f29082629d86c3063a01f41048e41106e21043be870d1f3d110e143834323aa110a365c67f0d7a209c41487c11f321b2a0fcc287063a1e2c0fc87692385183e2a2860e8413183403e82091c8107e636187890f161df47cc81f88fcf1204905465f9fa6013c32f419d8502067413f88510fce2c02226c53308992146137827f033a09140738877166a2c5457b834110a20d7c0e3853b165a43d452e4877833a1f9e240827f04f2034c2ba839321460e843f388d6833b034c0ce435186a20d3e1a786cf8dca1b9c11f9200833b428c1c9857502a609bc13f828104f2091443c83a101ce1b3c43b83a101ce0bfc81283ff033a46dc11446cf83361b3a43cc27f05020bca43bcb3515d21834593419d96da322c3068c7e833721dc0cd819d036634420cdce9b0336356243bcf071a62067c73d48739a9e48941dc8d428d9f2ba45938b350c1a2cd458a8b010d9e2bda438c08f220d21be2ed800c8443087c1108163082921b6143870281cf16f407348698dd621a2073c0e70ce71bac19a86e70c5a19ca434c33506ba1b8e848816c81cf0a4c37180e70fbb186437588630dca217c88a906c81cf) (ReplayFast.packedGroup 6 0xa1c16d885a845700745b08c6b045640043908c790f761c1c2b9450b98c630e40c8828719360b6c3b144b981620074074855309ce123c1b584b9046a142c0c882d11889142e1688c1e8973007407484e7091e0dac25c819105a230f225cc01d05a23072080c0b1011700740499037052604045418aa1158a29bc566845d01162abc0c88adb09ea1fba045c31d04920b5c7d5808b02ed0406149801d09ce040425c823515562a740c8841715a112e65548a9b0322105c5644101803a0c54080823514d62a7453f82d7049204fc0bb86eb15a108d6273845d081215843f887bb0f82115483e8fb08203007418a8a7d14d22a6c12482d71f5605dc3758ac88127000c0808529245a024c34381910291024e049922c8203000c1d18235026604d4090810113fe28745078191148605ac20b4101874608d409981210aa604d408c800309ce123c262850b230a1bcc00e83a70dca03a408086a106d632f426e84b9142a27cc3eb828706864752285c9f7144603a41b542358746142c0cfc9b9153e2b4c0a4855309de29b48c290f715022b2c0cf862103ce092c11a450b874613d42628521004a46143798553003a1b943508fb10fae3f6c7cc87f507a6142c2b04521800612f415484bf082e11ea262c54b2362217c89884c48a172b4423289be897b26b409b8a8a88f72acc09b89be88730b6c8e5441785b61fe211ac3430469102e124835e874702c40018126871709247d542f585ae189a168c28705b61c3a15ac2870e1d0a4e2a98416846b0bd411a400380060a3c120c0b10039052609981371559000e23d828f0ab2000c199907521e603c48049055003a060c334815b0552160488a909301f600c4149838b0ede09040868e6f058a05241b085cb02a61934166840b161604dc4e1429385de09a48a88179087217d4847418f826e098a001c47b051e00748d8816b051e007484881830c621ba428582410b02445481280f5016646c42ac84bf00060434084818f05a20ad414942d19ff603fa0c7c9a7031e42b41be8f9d243d063e0c783fd245e3e7416642bf8ac21fc43b882d11ed23b241d18d4c831f195423c84bc81ff103c89a4003851e00740c186310dd2142c12089a7222a409407a85590716000c2a280ff02a60e4c851843f2156009c0d340ff8c621ba488a911f02920c348d180ff02a3097c6824003851e007484881830c621ba42858241134e409407a815102a6428c001826323f20b7491785011a59000e4d3818f215a000c1ff8041245d054612080b3223e052418691a3057e05421c5c6310dd244548d8876f0fb60b0c88f90ad0006428c1c581508a1709a40bc91ed02fe4032276c317109512fe6798135026e26ba25ec2cd245d12ee536813313b912e6539813313c512ae0c48c6888f70a3c19491a1003910e60b091be88372d7c2738b6084d713bc13542ff897a0bfa209c02703050fae52f813313990a4e88a90250526097c7ce900d08350a4e154840b0b26156414983eb09da0b34912838309150ad615a8034881713bc90f43eb93862c2c0988a5482a302cc0a8438ba22a14143b783ff0fb6054c88f43538266188a0cfc4650a15064e7388d23033e3b5a0c6c2ed233d05560c98155031a064a0a2c5452482148421c849502890bfe85684bf05850b3692386531b6a20cc6bc42c1876e3d3a0d1c1a31da90aae8b586df23ce3b620f9c693055607ca0d1c1a31aad0afe86582c1081e0ae2153c67b142d03fe88a84b90d49024615f80ff07d500a60b0802901210526187828b02910a4e2ac86ff1c76270a120c2411ffe4352119c24b20fd08be02a800883eb079c1238fc883ab27a441489ce82d713bc012415190aa045a037c52d0a522f4a00ec151003a01bc0b58b8b172a13bc5c88127088a0a4c5c78b3703122e620b5c7b902d602b40048055105505ae59c8b9b10fa29e44018baf175602b435184ef10aa0024434889117662bb42ad818905c22eb45d48ff7010e0e0c24086771c9101be0a8801d00de27940b5813314e905ae0a8801d00de08345c5406fa2fe279c89c813314f1007603780ad00120154401801d02a2156409381d5088a06447c686f321ee1b9488181c502fa18b43148565222a19ac086810502d606ac2a884cd06fe3e740d08adf15fa2bec581921503110756056800900aa2fb45ed8be917ce1a8c0ea86eb05461b9c5f586211f62431c2b941d589de1174295855317e21fbc2b08b430fe209e404287c101be0ac42438be4824f02b400480550902021c06f828103a901be00e815100de049c22289f6824f01bc222801d00de049c0a881f4824f054404f8ff50a9e0cdc04a9073082a12bc09383110dca1ba40828107051a15ec1c687fb0c8618dc277835317cd01be117801d02a227dc09089d1041a43dc0c886f3135a18a43168a050dca27f405a86a100de4454277855b035606244ff854513f508be00e8151045e07d43799021003a08bc0a881f5032200942a990f70c4204cc5308a8f046613bc23282f4845f00740a8802f041a02545f88b4317b620145f384f70a9a44c404d851b243a1a642928e4b0d46125c0838fa4845b19d4146418f8cb6195c0c741f582662a2a0cdc01521423412067c5ab08da11945fa401d82a200743dc80ce82b740947e286e8819f02b40048055105619cc40180ad001201540d8887d1122))) (q (q (ReplayFast.packedGroup 6 0x2426e91150706123483d84ce801b063c01a86870202154c002854500061b94374819b0c5a18a431b86430176022c08c84ef200a334c2b08f431eda1fcc26b8781080e14948bd8495070200320cdc6e90c421b9401a8687000a000c27285610cd21fc41d385750c6e190c3dd90712032165420381d908aa276a0c7c865000906262a28525081a183a097d1f9245d02ee3438553135a09844df408b8a020a5201ac00500061a7405880ad02b6007400480550116049c1518189006a31045aa8c390176313a01ac0050d3a02b400480550116000c05881270546007409781b1028e200c143834305b6063c19e86f321ee0714372817d0c5a04343509115201a00d426682cf06fe1dcc2fc8f99034240a4599418f815a002402a81470162200c0ad86cf062247ac2d386e90aea190c31e80df248a00cc01884cd0ba604340cd8229163d06265378ac515b62b340c484e509f22aec243837f07f904be59f8a8317822f2405d8bd6811702b4004805501620074002855307460a8c04584ef025e1bcc87b8281038a1b940be862d05aa0434350900d006a1b2c0d18b08825f001434e83a3000602c4056800900aa0a8c04581b1028e200c19e86cf062247ac2d386e90aea18f432180df006600c426685d3021a066c582813514a1022e002869d07460a8c91880b1015a002402a8553028e0074401828701161bcc87b8281038a1b940be862d05aa04343509115201a00d4266837f006617e406f81a108b204bc1a182cf04361de2045c3a3000a0a8c05880030d3a02b400480550362051c00e8803067a1b3c18891eb0b4e1ba42ba863d0c86037c0198031099a174c086819b025e063c04584b915d5063e25c8a5e825f12e457c408b82320d0c143855305b613bc3518443059e14642ff406f8f561e22032cb5b23aa2ea2007c3df0ef10016037808b001e0254017809b025e001403281d502d6067a032c02f038d0016037808b001e0254017809b025e060c009800503aa08d41069029106e1dc433486a10fd2063a002c553242e290c4ca8b831942325c625846b00f6102414384ef0d460b6c2b087f10fe61eec3b887c10f62180416784dd0d1e0bf424884930c0e182c0328004831f287420d818e846b12ec507406f801e04bc045809b005e000c21c400f825e022c04d802f0162028c041801d01de173c0078c7116fe2f3c6498cab188e0b5c09f400f8116028c07780830b9e0154058801d025e026c017806f038e07540cf84e504d6003c4458116833f105c0cf41d5897230da0e3d2170aaa325a037c553177e2f1c22e806e833f30fc0c48b52831f12ac5af412f8116026c0c7812f012a00bc106832d03a904be0c7801d0a52022c04d802f0146020c077812f0b9e0c4c0cf82f5038e0f4c42088430f861e4c11a843118d62de4317840a846b2dcc41c8c62838f31e464d8ca5170e0b9421882491109067e0c7808b0146020c02a801d0aa6139c0cf83d307e620dc22c87c101be19147d8419f811600bc04d818f0106028c02a80ef0b9e067c0978313003a071c5be8c4518de09241a1809305b61b4a0e3c08b005e026c0c780830146015407785cf033e139c2a9801d0a5208d40e38b7718ce30f422c8881216e2ca20cfc4e70aa60074294819f046a2f3420b8ba0865b00741c5839d026e0cb21cec4e70aa614a42328235038d0e2e273855307162ef459e839d17990e2e2738553003a14a4232823507e62f120eac4e70aa60074294850b03aa107c11a8a3d13b60e2c506441f9472282c90d8faa83ab07544f942f58a522e8c5e08baf17ae2f2459f82d70f061ecc204845d0c1a0dd424f841e838f14a42b083f30ffa2ddc6338c3d0f260bd20cfc4e70aa62e7c5d4873d178a0b5c1f981c708b221120c7c08b013600bc0588095033e083427385530a5219a43508fb11fb61fd40c78560833f139c0cf820d0a5219a428586a10b6620bc7d8409b8b1a153428e91310136056c2928e4b1ff6041c08186e50dd2190c31e8403087501be5e9806f04c111ae23587f6897730fc09c8b528837106c09c8c68887327fc5a48c09180204e460942098a3a476a0cfc00313a227f44fd81891409040615481910049024e34184388117024c080808b097613d400e819f023204cc09a8a33141e27b450e81e7068606441048a4289eb0404045819f026604d48c28a1c833f04040cf808b8202024c81b84f5003a022c099813501d204842a984e7091e0dac2858191147208d451e408b811613d60808093206e13d4099813502424614285c553143208d450d44f5820213d48c291b10a41096e3ea85608457098c2b04101812640dc058801d015a04041158119026a142c12d8c4716fe31c45e783430322079c1048caa84b70074285854b03221554277855304b6105c61f425b88ba096a2aac5531942312c5e9845d050e0d0c27782db0d46158433382ce8a97007418f811900062d7c5d68c2118d201f40f382870686082463a86eb06ba1b3c37386e5081e18843508ffb0ae614943de87bf0dae1c8c8ea87750246336c14d82ce8a1731846498c370322325c25cc4ef082d08ae08080b1003a024c5618a6d15022a7c565822b155a064456b84f5031108ae18e824905ae04fc0bb86eb15ad0406058801d012640dc08081350972142c11581910a9640045bc826b06e9152e5c38c4f00fa) (ReplayFast.packedGroup 6 0x166368003800a000c1988425001e0072002c00f0482003c1108013000a003c165801c802712f409a813313ed003e009809f001e088400282a90aa6052409b8135135e05ac16489b88293088404f82a90aa6003c0028cf302d60b240b38149137105ae3518d73105e024a0b3c13305a2287204fc02f001f08840098005001e0aa40b383371f260a3c190822b026e05ac04f84b9141e282c1ba8a0c8457027c19b8f9300260aa42a9852d243a146c36688410f8608aa0b3c2210026059c09b8135097226ba0b3c4b919e5003e002825b0442004c1548553026e04d423d809f142a059c895800e84b7088400982a9051e288c099847b03e2309c04f8ff50dca1ba4351816721021a643218f76846f066c29142359f7608ec41b4221888a001210dccb1214232fa0fac1e7047507c619b854f095d078622381c682af055c30d866b0b061a920ecc4e3238d07561338fc6838f0b641ec41678afe059c3d7407f8d3e01fc09441c58aca14920dcc007070d06b614381e7029e05d416c8cc10efd065e18e814f050e0b6442b4097a04a1b9201cc48104f2025c30e87950072115c06f40858bce164a009c00504f206b40588005088a004c09a800504f214bc2de824102ba0a3c0568181001200e4179808500aa1ce406f81b9038a16440cb41c5962612e458b41b99846309c2a982608027001424d800504f2004c0d6c48700ba063e04280de8027001400981ad156a187404b839704e6063a0d6c0050026057455b845d0a5600142228aa7245606b2009c00502ba004c0028445031e2b049108aa908c200142de92310359004e002801302bb016c13c80b1015a0024401808502ba42dc1b881de8027001422281b9155611142de8013048106e627c84670a5606b600285bd048202c414782930ac21fcc3fe8f990f2640a437e8a5f03530c54126881e831f1e54110818e834f08a41a58296801f1a8c277800f0fd100d60a78034824f02c409341a38a8a10fa0d0c5570561059e208816680d30c54034419f868607d20c7c0390fcd061600e8b9682ab1bb41a341458a0244148cd84950d2d04be70d90db1fa61a7c2204101829e0b9c71b40f38ef62a6a06cc0d91c5a080439540d99cb240e476740cf85ce053c12a8d0e81771a0c8eb4015863a053c00a40a98f96081204cc2a105f613b2034c33f249d00d612a82e70371005616c91c2802716a40c28ab2801b0b8c1524005801a00d40028003002616e40c88101002a007440183a70de61b9488a817100d20d4c37986e50d42154c2bf809905aa157c36540998de60d64851827d0352271c22e89c480d300d40098015074e000c37986e5000a44540b891030cd643dc401801d0202154c00685b9032248c42ac806901b2122c0a9863f035a055413083ea80d31404086848b053100568c28013806a00140098349000600d4006806901520cf4009812f08b2026440181a30dca1ba42ba862d0c7a3fb488684031c3604240308015134d02a601a806900060cf40098099074e200c0d186e50dd215d4321863d047e0c44146857b02e23dc408481df05e5004e04c80050006004c71c854901e6060c8548033099a132c24a85770cd1004e0068035002619a400280b3028e46c404c8003015204ba009c669000a02cc0a391b10006026400980a98152056c05980bb21a60dfc00440bba12219542c98008802719a400280b3028e46c40018099002602a60c19115005a41ec26640138ab200d4006848b020200140598147236248c404c811705aa154c33486a10c62003401a80a70006060c179801304d2382c27782bf097d02660068035000a02641ca90a9000a00342808035025e00d400680050a0201a404c810b0152000c19e81a08153156424586e50dd218f43cc8565245e12dc020409980d200d400281010aa60434280810b09ca0034001866901661a8404c90a90a92060c2c08031222a00cc207907b035602a412f85e3091a07840d384dd16320bac12d409980d2001433486a10a0213940068035000648c405d809904c6033c2e8857e817700340349231006a04042a984e50ac21fc43e0800d00d2000c19e8035014e156400286690d4204042a985010916042c27291eb09c20c4411b8e0b1c9e0e449174069801a0a8c002400d801a00140348189092a1bcc8814069800a151401a810700d244c48398525057212542568e492206193c8a34069a30a00360028035057600d40028003001a063c034845908da02ec917837b011618540cd845320f6097c0a2419b896a1b9205dc501245d01a60018005031e0cf405d819b03461b9437486430c5218dc034419b8176000c0c7833d001a00d408583a720e2068437286e90aea190c70540bb8006063c19e80050176067c33440bb8006063c00680350202154c00284e5016619a40a3819b01761fc20cdc561026e16a2006c003031e0cf40e2819b000600140c781c5067a067c0028035001a14042e68e4f026a118415341c5801a00d400286e50dd219a431b81c480d315140c4843f052201a20e2c4590a8a0e9c838843e833700d400181a0801b066c0068003031e0cf401a81a0834716048f59170834347ac8ac419b801a000c0c7833d000a066c0cfd1eb222a0c4483d81f1028e0d8c004419b800600d4080818f001a1a1c2a9800509ca158405987f1028e02ee3e086a10a8a)) (q (ReplayFast.packedGroup 6 0xa460018c7e851b000c516428b80062fea139c003177109c60018b6c84d7100c13583fe84b709c44d9825b136909c61388ab508c62b02138c46908be2ada135c4fd0895057e30b815e84b711a422d89b68333000c0cc883b18f5066663c800318f614fc6338003082231ec244852718ea177437886e5012e31bc281911518ba0e140cc42418482292c03d8a56848301dc03c8ae48337066c37390910c6a174c08490688387000c5d88131150905ce00181ff04e208d4130870504c609040b986030c36187411686d51f0219fc36888370ee2000c143819b0d42096a0b9c00302e607fc138823504ea09041308263050e1c1405b90730552070c10f86a306260ce40a6822d0cfe0a843b3877104b71fa48e482ce8483060c0b9c00304b607fc138823504c209d405b8705055208dc13186eb0d4608b41208f810f4607b43188243106e05cc3c7426380062a8c0988c2484c3000c8f8425b84ea18748a64241816e0e9a11bd091074d0806100814b84ea0cc417791c1055a15f42f7828b029508d60ff833105de02dc13a842510061a24100c415040108b600191ee84573ab475383af1d51080613a855d22863eda0ffc0b7013507f612281fd03fe08046b741a7800600340d38c76837735fc08f8de0834f02c40018c2501ce31ec0ce8bef1762069c382867f0d46200c0ae80ad00122c541798055047205d468287651cf9069e0018c2501ce31ec3618bef15620c7c08c8b6303ce08d201cc2490b7d0036001803903ee06ec073819d067a02c40d886cf024e200c0ad80ad00120c4402a828d045a47ac2d3857b0b121ba420780ff0c8618f4292814701be491421a8031099a077c08681a7001906ee01c81f70376416c19e41bb8de21b3a0d7c4d709a61b2a0d4ca6d0c32298a01cc241044206bc00181a9195e2e1c24486f104f2149c09a8039194a1a64655880f1912326c34182d28353000c0dd8ad9170a3eec4218793016205745ea81a9166106ee33f81bb0a761774272886b0ba106ee2ee86f11f12122427f8503158a1a6455d8acd08b63de20d7c003044206bc115819d171202c40ae8bd9166a0bcc11b8c50835f090411082610a763eec41e88430fa21c243c9835b04b6000c0d78b81016205745e881a9165906be001867f04c612040588803015a035488c814706be06bc0ae81ba835f000c33f82e505e6045c27285d10d821a8c2f381af160d098e001867f024e02b40048055031e06ee5ab86a303750986001825b14e2000c058812702ba2a1488c8f810e02297212dc67f05ca096c34c85dd0de20434788425b8912149a120c003045606745a580b102ba06145f18b0105e608de126873684570884051805509121bc42cd818f84f2063a110c00320b6039a104cdc11aa9032e77d80cb1d61081e0018b63233231ea0fcc00316c631ec6328805176107c60019120831b000c5b191e917dd04de09b816780062b8a0a4c00316c6465c510400d8006316c5b68bfb001a2c8209bc0031442278412489f081f703ec597867f15fd03ee33e8683160503c676880c51aa9026e04a806580ca0224009833303190226001806520f2004c04d83331f260224804905520de00c407d9093026e03c4334815b0d42160488a876f0efa0b1408685cb08020b3462d8c83109a3202044c00300ca026c1998f93026e41e41478089149231445c48ca7195a1a8c19f82df062e095c2ab8d730b0e0d3209bd07500c904d628183be80cb004c84b806480d30cfc034406580ca004c0018a03059614741048b4b180a302c09c8c1880cb004c25380130a3a0192034c321069a059c0e7406580d219fc0018069026a1c140a480130136000c33486a10376095c09b8065187506ee001832116ae2dd43f485370bb21dca0b3c50f03f105260018321002628dc00e8a130cfe14dc2a48287067e1a8c36681cf106e09147fa88150c621cb209bc2570c1a01ec1038e4081330b940a78098826b000c0348a2100260b2c5b181350a3a319209ac0030cfe394c41f87b51bbe31b2099c3210a6e18348bc83010d19026e165801280d3000c00982cb041231ec524866917121a8412b8c5100cb1ffc0344013820e004c0329139030900760018a21003a2902032c20d2272000c04d801314062f8c032870517de1a8c5a5888d100a304427b8c048137000c009802f22723062044c00318f641d45f7401d800618645094013820e000c00e820d17620a3c4f8801300ca2d040448bd1215213dc1ca40898006095c36184990d0a14cc04d8bc322f2394c5e58307108d019619b854f03e210540448236803b0194009813300060d141478705064216143c58f990692026c00e413380060d1414787050682284c14386a3059e22343ba8a410f1a3fd431389e080cb000c009828f041a30943828343050e1a8c16787730ee2209c0018f990d86375c3d18c730a1e14dc7fa84f700c9004e0838003002600bc5ec40138026041e43f889f020e019c4124013802604cc0018315068a0a3c0178c510e0a1a8c3f487750f1a1612099c003005e31ec62885b906860a1c16d86a3059e32b43b888270125004e1478133005e004a099c003005e2922007c003001d027e24784eb06d5007600187a307a614dc64a40138a863e24378879f037628e424184ff147a131c5178a43089e416434c839106de3c72007c4a116ad) (ReplayFast.packedGroup 6 0x110429d867f1f76174441e84e509e21c2414686bb043a021204fc3bf01360c4c20a809f08ea0014203845f0812155c205853b02321b0c01d8fbb106e1eec3c281af08a1027e04f840b01360c4c20a83bf007619fc1e580e1089e1a8c7fb866909e244540a283f28797102c33f853b0e62113a04fc41501360c4c1df840b013e10ea17ed0071a1109761d3825c8447102c23a809b06261054227803b0d4607f421d8545080e081c03c8173068e0bf433f83bf06620ddc14b84b902ea0e6c25190731b1a36046bf879704450dde198842485fb0d1c22788c9106e1dc41ab82970583099c1bc41fd8cfa13ac7fb41338812117c210409989ce0f2c16084ef1a8900ae0b4869f0056037a03dc1fd231100d605b809b04c2026405b809b0a32148409882d3029e095c18e841103ee029c03d868305d6147c01a82050e8a0bf41bb4099816e026c28c852102620b4c0a78257063a04cc23d85230e961d243b5878b0131148e05b809b0a4204c4169814f063a01ec3ae91b10545147e3a4878b0e961dac05b809b0a32148409882d3029e095c18e8e010e961d0c05b809b0a4204c412b841103ee029c03d8035816e026c169814f03ee00d433f830108f614042a383031ada35d428f86511af9148620881f7016e026c053851900f60d1c0c68149062614e405480e90876148418190a1009e14043f283f28a4302dc0fb84110136029c0c6807b0a320bcc6b7451f8cee1acc36c86571aed02a618e80a90245146605b803a8a2f143c236807d05c9143e03d807705f5119e0fb850f21ca01dc55a4419883220d43cd84668a2736ec7a8841d1e2d143e27d90e48a1b17bc36d450b9dbe3bac1d88d2a89fb0a2c33f829289f701e403d8154822f092c08b44f9897211d4253824d059113de20383df05ae115a27acd93023e37b2242c05d090a037a277c3cb076a354a1e5c4e705820f2c1d98d4685830f3c1e682c089cf21cc91283d107763d1225dc51f0ad506fe1a084ac81eb0edc8a0404181ea010438981be813f03a404f44ad8a66229207ac04101ea0f0c1d58d4681eb34f41db8f1881df02b400480f501de069a196c32d1a32347a196cd71078e0eec75b4289a3b20a2476183d11d890a261dd83bd1d9907062db81c0846703446ec41b1974e18645ce41a9883a37420aac32d02aa1bd40fd80ba82ab29941968a6305be06a453986ed0e7e419c0fd86e70a06043408581550f32143453341a9865a29bc44381a8817729b419686fb026a299c53784eb0fda29a480b8a630a62298435182db050e02ec3e687710f820b3c0d0909706862cf2045c26d01150646170839682f3083416940a98e4e1c943a6876b0151022e140820d0de6405c13b827d048a118425084a7054601dc0c282a10e2a10e41a9808b03221252045c28705ce12840a782a30646129c29d867f002a1a34099876d0c060a943a2808b006a09ca0b3d1af094d045e127834a80770b5425d84e7089e0b841a3803b030605e413486690e2e47b201dc44f0032200c01d805723da428c7cd403b88ea08d40b38375082a0224189807720e200140ad803b00c2042c1f984f1072236ea01dc415235a00ec7058d9308f20e441f9403b881615d40a98393222a068c21d876f0cfa33a40638dc6803311d411a803b030603d423a82350076060c02b811709ca006201dc47500761bac0fc403b88ea1b9c8488629051207e200cc475082a022418984070a7208d4053837500ee0c8c08c86a300760a5c0fc816703620d0c0f38805066a0c4414284ad0c4208cc00c87550a2614648c744ad895a1b9a01dc407082a08d40c181790076001410386770d220db42ab845f0876145c3eb8d7289cf0b7c255809b04c5002e198800a89c70d1c09882d2811f023c71744d785c2113a269c29702ea113a267c31b0eb5132e1f8802d0be101361e1804c8007000c43044c780062172129c00304a50676001819c81cf000c07344bf8006214a026c003009912f600191c48977000c38244b98006443a25bc003226512d60019148895f000c88c44ad80061faa255c0031425129e00189f08943000c5a0449580062f62237c00308dd12460018c9c88f7000c56e447580062882239c003191d11b60018a3688d7000c27d4467800611d2232c00308e511860018ba488bb000c551445b80062f8a22bc0031875114e0018c30889f000c612444b80063142223c003190511060018a40887f000c624443b800631ca21cc00317a110d60018cac8863000c5c2441f8006321a20dc00315b1105e0018c98882b000c63b440f800632ba206c0031281102e0018c7a880f000c63243f38006316a1f5c00316950f7e0018c0487b3000c50143d3800630521dfc00317dd0e8e0018c18873b000c4f0439780062d5a1cac00317110e2e0018b7a8703000c5ba437580062d8a1b8c00317010dae0018b3086c7000c580435380062bda1a5c00315d10d260018b06868f000c58a433780062cd2196c00314e10c4e0018ab08603000c55e42fb80062b1a17ac00315250bae0018ad485cb000c4de42e380062cb2169c00314b90b2e0018b268593000c4e542c580062c8215fc003194d0aee0018ace8573000c64f42b18006310a156c00314750a9e0018a48854b000c5e142a380062a12150c00317a90a660018bca852f000c5d842958006302a149c0031915)))) (q (q (q (ReplayFast.packedGroup 6 0x38c6ae8093001a080c05d86f101c602b41a2811d001a0c6411780a30176065c058809105be11fc0fd86e70dca02d42c091150bb6122444885f9031e187c332824502ed038e05d8091068a026c15480930262038c5178619110e28a2071c0910dda080c0fd89f905a228a205dc0bb051a04c40ff80928177039c149831b068a024416f80bb0162065c139800d015a002442c8891058902ee07382930b1a02c41488273027e126c13840b597762ed40d88bb681270c04378909714f61f6437381fb01223e2455d85650d42188455c8ab706862ad42ab8ffb091e14c420485250a822afc36180b50b2e024c4d9825b0f7a1c2c19d8781060a0be4533830703b212941288aa6816b2aec0fd8ab9091e139426e87d70f8a19f47cc8aa71ca6171c05d40938de2165c43a89b3237a2ad2048c091016a30cc0498c1b08a620ec3ec8c2b0a7a30bc350884d185902d62298541107602460488c1b0127114c1068a99002230cc37d84a50fda405c0fd8b4f18522f748008c2c81232824098809b1531021677a8ee907563bfa036c029052e19fc147806d003a456c41e8709010a1a741508461012610e2042c00d052d01b6014806d094d007629d801d054501b604d81c2805319fc147808b08c2059c1438445094200a425386f31fd20a8c03b885b0872200c3729103036e473c08681090cd60d4c18181e480533e34151853b088a12842308287051e059c33f83210de605f41a9814f0d1a183409382a4803b14cc29b843921ea0a9200cc4ab00320b940808475063200ec09086a30072007401481830012129c033806d055a0214048824509f23edc1ec87e922763eea048c2e50a76040423a833f06320d7c07183d904020b22042c4a70d4611d41ce81370c4e04fc071878908da0b243e080af03420a32014c1210072007423a803b000e05ec3748581222a052c05a839d000e05ec37480f70a7612ac09086a3067e0c640ad808507b200a4122839302a6073c3ad86770c1a464c0d1846c8053075c187830d047a00a48d1809102a20b220ebd11f0c664034163414b800e12ac09086a308ea052c0f682670c66056c2c5808507b1052e09084ab08ea129c401814b0f12075c13a868882971dc413d87a10592052c1ec40198202006417982c9095600ec23a82e503ae1e2409086a3020a042408687c10bfa129c0c182ad02b6155c0d08d73051a11041bf8593099a097c15981f083af0b2423a84ab067e0c641a684ed048a13e41bc839c803312ac080847505ca0bbc09083d90f421dcc7cc82ef07b23eec00c410183e60404279839c820307cc0eb82190de60f6433f8f0d03ee0f6416482e7240e040210cc1f320160a9a0f9c1d707b20b940f98e4d054e14ec3d1867f107a1dac10c844507390866255801505e20b220f9c1d704ee0d420ebd1850de6075c25382c90956200c170817505da3a020f8c68b03e506de0458358835f1bec09a415788ba05d4151413d86360c941ba4045808a0efc18c82f4808b0c5418f8312807300e40228019035e06dc09e83390dd6055c37241b7816e026c09e81b702c200d40cdc19b06e906de37c832f0d9d06d6102823b0e8d04f68bf813d20ea02dc053816b236202dc0a484e304c6070c141818109b506be01c817100890066022803902e200620cdc13102a905c605b8865098905ae05b81ae82cf118416d81848033011400c803882c3101c044c13105f5006679e80b7013605cc131801902620cfc0aa82fb0576095c05b86eb23621b9c15481c30c42079c2c7401980323cf405b828f0136098c14381730076101c18984bf10b610ec37588630dce1b9488a863b033608dc0b840199e7a02dc0b0907505de022400c826282c302dc04d8260811304c405b803b02e641d4177815505f6029c15d82570a1e117c6d64045807202dc0228088815f11e40308404808b407c01c80ab22fe00e405783a280030c7c14382e123860a7c0db81b50d0217a40228000815f112c0558337088a0e5437990910dce1b9424a86210d420782055c0b7011308b4044840e807300e422582a70156102c19f82df02c20cdc0b3887d08f602bc1ca84ed0f121d44058819f092902be18c833f015e1254126834d04f61e220b0c0390156112c1538161074607c423d840f0d3a10d415f855702d507c6205811d0019058613f805b05de05840cb81da82c3058405141978162200a0b3c039081e00e422580ab08160a9c00683a3050e0c540ce833f09361a742c68395086a1a6425e82bf092214c42478557081202c424a824903ce331466384b0815700e4153844b088a0e543dc83a3081e1bcc0be833701561dcc3b48015097a16e423d811902fa0cdc2258287088a0e5414080b1092a12d40c0834323aa091c66140ab866e112c35181c70162125201cc0390df2171c8d480e7073a3a7c236832f0df212ac1ec820d063a0b9428b8f3d0592053c0cb84410a8e407436e86030cee3dd43b6874d214e059a01cc6eb01ce026c01c83390dca04f40ab403981ce12ac0f8844101560f6414380e7073a11d4172831902320cfc8d8886510c6129c09b80a70a2e180c1c98cb5007107c607384ab06ba039c17282a903e20b441ec41f1866a1b8a0a4c1f1029106be27d85170701017e243805f0f0e17dc3318665016208642e94145844e09340c0912e81c308340aa408583fa) (ReplayFast.packedGroup 6 0x9480b85df100205a404a802915822dbc61a8c8d19222ffc08c832306861a140d64095814e33bc67082fd023e05d4079401380260252054c26d011602a47f58a7c815309b413b8b3b00ee022c37d827d15e2091443d8b9f177e405c29a8b8f029e03a416c80a881e300e4140826f04fe03c4122813d06a60a5c25784ac827b0a04137827f01e2126409e844f06920d04104413d833a09e4140813d04fe03c412281bf068e0dcc41b8751033d06fe1a1853304a608920cec279050209fc078824506ea06fc1a540f184fe03c4058843904f20dc4171828108760ba431387890ea2067c21f40f1833a09e406980d7214615d481280f10082043417f4253896e0d1c25b84d6848701f43068422847b19ac43741c58dce1b947fd81c484571f7c37342299d7a3b140b68ecc843b3aec0cd8eb684332eb450e824f16210826230843f049a12b2101c0b7013d08061d485ec83eb0ea423741f3875211aa0f8c3a908c907961d4905c83bb0ea41cc400d878e00320ecc3c90019075e1e2800c808f011c00641d588d200320e4c4630019071e1e1800c83830f3400641b789e200320d8c4e9001906ae1de800c83430eec006419b877200320ccc3b7001905fe1da800c82ef0ecc0064171876200320b7c3af001905b61d6800c82cf0eac006416587a200320afc3cf001901ee1f6807a82970f0420c414989820702026c01b009904e60668816820f02dc0834013844e004a080c27502bd03de0cc8a22819716c426540c382da1b3a059c3430e050276154801100490266006832d19f20a22036c06d0309024612984a1049a0d2a042c2f705524074012407b89fe33e202bc0b700ae018e09780650049015e8bf819b025e45fc1168161040e04e409882ba80530e44006401f8052125200ad1850162006402b8015001a11e401d818300b2007c0868cde80af015c812866880af060c00a800d08f202c41be802721a601042f9810d0a0210cc00c817100ae1a6425e91850162006400a800d08f200ec85180ca80af464c3b78822802b425c02b918500c60434084851d05e619a4318909100721b1c0588019002a02cc1d49007004a44542c0907b00f619540e4850d03aa19c4705809120e200cc25e84f1041101ee086810901320b34213842b035640cc0bf876080c719a48c280b10032015c00a83a9013a401c82a911502120bbc0868f9d029247cc27140578162015c84b91850075015e1d490070162425c00c80f700f6005402b8183005a009c061810080af03dc1d480b100ae018c84e80270109015e07b80b300ae0022042c07b087a192404240c382de030c6d383b51b4504067548eab07563a9a07bc07b002a0ea484b8101200e03da080c0b30162006470580f58066002203dd0910caa01ec1d48669200e08a4213842b0a4a060c1c18ffa80f7424432786550c86005420983a90162040c8c2847d00721b1c725814b00f6090c07a830f061a0abc15e810080f700641f0807b0335052e05881d507c2087a080c3a9200e02c400c833d062208f407a8149216208aa07ac1dd0305005684b851d04d209b413380b100760ea4803839302a6428c04c801506ca018c40b91a4802b03d400a8eea81330424086809881ef142c85c8d27076e3b72078c40301320032020c3ff00820032071c2cd0019033e1b7800c816b138428884de8033026c00c4093872e0d2c0e383ea802b0f3c1db8eee801b005400683f30de2003400a83f301ee024c0678c5d0a761b0c08c86e70c4202d443a856d0ae2314c29e845918ae31542048c59091e19ba05ac00d002a1b9435086e70c420fcc0678c5d01ee024c2728c5901c6314c29f856f18aa116427f9181016a315a071c015001a1b9462c84e50d420fcc0678c5d01ee024c08c80e30ade14f462b8c55091e10242ab862a81c7003400a83f30dce10442b286e518b2139435080f70126033c62e853b0d8604642b1852518aa12343e740cf801a00541f986ed0a82033c629856d0ade1b9c37284e50aca116431086a118aa149462c84090aae123422a90c709b9033e0068015029502468748428802b024406780150de6171c8278b448123033c00a86f301ee024c2e381fb16d602441688b68819f005437980f7012604640fb80cf050209b4071828f00221fb40fd802508ce029c0488c850d320b4416d86a3196e110c5da40e3819e09b41408245002a1bcc00887ed03f6405c5fe8bf306ce27e48a78b8c819f0054379882d05da033c5fc801103f604340848bf70d320d9c2cb84eb01e227e2067c015105a033c0a78015105a0bb417881f70de603dc00887ed03f61a641b3810d0b2e15c423380a70046197c6bd40cf81220bc400a86f301ee024c0fd8b1d05a22c7a00ac0f70126038c19186f30232405c145812f05261b0c067810102fa13f41628091002a02c43b381f504e5033e067812f8d8e00e2067c0e301ee024c03b86f3202e0a2c191811905261b0c067808b04fa079c162814f0eba1d1c11d8090819f1bcc80b828b052613f40678291083e03dc04980e300ee1c54223844506b2473c09782c5012209540a786a31c4e481471240cf81c603dc04980771ca620f441f876b0e9a033c0b282c50116473a0a8c27910e1052e7c483f281ef03dc08ecd5d020d03de006820d07e5038e222827081770e9c03140b5906e0c22006c0bb068a)) (q (ReplayFast.packedGroup 6 0x7cc7138e29093219ac34a86f70125030602e8027009a03841fd406b8b920384711405d804e387402683f700a2387a026c0271c3a013470c819b1c3e05dc0a1404da00a009c70e85d70bc2387c3568e268087009c02680271c3a06dc021806b07ee014c02e810900ca006470a80c1007635b422281388087009c70e81b70196009c70e804319ea042408183f107ee385425d85710d6e3e8471286f70c25032e0138e1d1c4e1354065406b80d633d400b80cba1a23862035c027009b387470f86ad1c4e387c0138e1d009a178470c801719ea014608480ca809b387c0138e1d0d6640347124043802e409470c4017804e38740d08043009a385c028801703160e8438d83e900a61324063801901be019c07a404b818e012a00bc04d1c2e005c1f4848300d5005e0138e1d002e041470a80cd0d6e389200bc05300a2377400b8e290dc2388c0638756819b014401380430c9a013470b8581014101ae0138e1d1c3e01ac065c6b91c2901ae70f80271c3a01440268e170086041403581df0e2e3f3a035ce1f0086009c70e83a10e361acc71285bb0126130c2c0837b032201ac2594093825e1dba028c04d1c2e00fc0138e1d1c4e135471587a90f5a1ac435486ad0fc21c6470a8e251c3e07cc1f4849900a6014404980c70031024e05b80e700961a6400b82b71bb901460268e171c4e009c70e86ad1c3e0fa402984d51c561ea43f081f309321aa471285af0f4e1f2471482f7016e1214019838d0c7a1044711844903e90136013838f00860db4200809307f9009e0268e1f0196009c1fa83db07ce33d470c8e170b8a00fc2ce8051214a0492028c0cb004e0fd467a804d1c3e06cc0868e14804f032c28180cd0196009c70c83e319ea013470f805301d2202c84a805081d303340138e19009a387c0748e170b3a032c7e28e230b860802066c0cb004e38641f1804d0316134438d402781d2385c029804d071e01040768d6d004e033408a81111c2a00ec22290931caa41c2076c04d1c3e03040a540e981960fbc67a83d51c3200fc0268e1f0b8a014c28080e90226377406380170032012c06f8711212a10dc81d880b1c4207942cc84490402388c0c581870e3503a670f8e150d5e1ad47148e271c4a1b842da86608197013470f80cb00a605fc0af80e8819703cc0ba8e17019610b4217821f1ada10ac0268e1f01da38640d58cf5022a04448238e151bba04a471282c302460a6c17a40ed82ea385c0bc80ed08e105e60ba8e17019610ac7fe804d02f2077c38d842f032337746b68129023e0b4a0bcc1751c2e032c7fe804d005a12048784175809a387c0ec816f01d333d470c811502e9032e0658cf5022a013470f80e91c2e05bc70c81758e823f82074c0cb19ea045470a804d1c3e411c35a8e248197013470f81ab03b2057c70c8e1700a64384712804d1c3e1a9c074404da16a38640268cf507f205d40bc805302ce385c27f80ca82f303cc0bac093009a33d4084804d19ea0fe485a8e1900a6059c70b90471c4a0e946ee8e1505860a6c1e980290529013602681438126014a091ce151bba3894161829b07d601dc240801881e7159c714404da16a38640cc83ed1c2e031c02680f31c42172440d40f38332013471086351c4611240f887c70d8903a61cf8e2681c318f471440938caa38a2045c08b01262762054c1fb0389024e09881ff02a9022e5a883810912419c2938b7716e218645b9400f8502003c00c80e900260a04007801904da09f481586110c8e3e247ec853d073e0e9c40083870081004e140800f035e0062007c0951f12000613b827d048a022c009828f001e02a4079814303ce07a40f580e10c8a0e5c04981750ee61ddc3b48745000103ce054800f00260a3c13b826d04fa08340c080f30232055c10d8cbf01721a7c65940f3815200e400983210d86022c13b80f3072e19141a1886c81e70834054803900261b0c04580f308ba0d0c14391d50ea6067a079c095050209b4007803900260c84361808b048a01dc10287470e9e08ec3868211087e054c1c99073034502a6007803900260c84361808b04ee09f4122834b03ce05e41a4811900ee06d2007c08b04fa09dc054834b03ce00e400983210d8605e400781190a7601dc11d8721106e048c14e91108153004c01c808b012a3a7c13b826d04fa0a0401280a90cfe0a3c1738181001e05d43518e7d240a08e2054c28f06a1004e0458281002609dc8bf82f507d601dc04a808b1d3e0a040a9826d226209f41b186f30aea1b9c1c9880320e6176c314886708b640640ba84bd1b110256054827700ae02a4106809504ee09b413e828101e61bcc27d80a7011609140c0834f01f60d2c1cb819104c903ee8a7833b0cfe0a52079c039015309dc04a820d09f60a04053827d0df600440a98fd90a7a02a409a81d5202e03ca054c6fb02a6025413b8281041a029c27d80fb0152338c09a81d481f709b413e828101f604f6241825c81f71bec085857081e703ec42740e98c8240aa054c6fb026a011a04ac20d015209dc04a838100ae0f7c18e827d0596053c0f3816b0eba1d1c3a8838908ad0256054827704fa0a040098095048209f45918a5704ee0a0405381af0df609b443d8011200e2c941d38025202e177c0148afb01d2359204ac28101521bec00981af04ee09b413e804710f600448038181074e) (ReplayFast.packedGroup 6 0x106c00d806f0699015e22e803900560c4c16f802b0626015c00c80b1054603c409f82fb0902021c45f80a280af00ac189831703ee0174169805f00ae00ac1898859002a0a8a02fc02b0626095c02e82d305ba0bd4015805906250176015831304ae07dc02e805f05ea0b5c02c405f802a015a02ec0b700560c4c12b833f062e0a8c0f3803b100a0d3404487890f161d443e087491f32461c17580af00b20bd4177805d099e073c30486050cee19e48aa814d110601d403982310576050420d84930d4606dc2ab84dc80bb141c284841b0d4606dc26e40598cfe01a2015c00f000711140aa80591f82461415186f3000605f417d8481005501668c282a300321114379815506b2092c17882d31042055c739403f80260062015c2f501e207dc169802b007d000e151841101ce11ec36180f10de60aec20487b90dce1b941ac82f50c421a8422e82d503c20d0c143844305a60b3c28a805f0eee000c3e9405383ae05b47ac404b8a6e0c4c00284090485010e6a881711e9900fe123803e806b08a410e816f03ae3b0a009c01b012a02dc22280a702d6004c2458d95223a07242394013816e007c00980611c15004e00c8013003e138c0b0804300ae0cc401a813100f2001422f842509a60e6c8398d84806b00642718313006a01740e14035806a0c4a021c01904c2010c18980350626006c0e1834100a600e2021c01902c200ec00d813100f20014025845f00720bcc3638eab1b4a080c10a8217042607ba009c013088a006400d816b014e1bcc6d0403f829e005a00fc059002600fc0218487090611e42228fc10032393401c806708e60e2c8c280fb003d019e01c8e4d088a006403582cb00ce0d2a035c4450de63fa4053801902d60d6401c8e4d00d6019c1ef810f046e05a2035c03902120fac373804d073619fc31f862d201a064a033c33b230a007a02cc4870906018c01f8043090e120c00c847909c6058402c831300f201ac02b8331084a019a035c01902c20c4c03c84e300721b1c101806789a6054c40190731afd016624184870032010c01f84e308f2019c035803f2122054c0c1865507360164682406b89c6070c0a9814504c5019e00c8131021200d400c81c309c6054c839818104c6055c6bf80b922d1017600c812f0156098c18d8858806b00640b080350582015a01ac131006a0b040aa40539f020d7a025c375006a101a01fc483090e11e40258051025e00fa028c057003100fe025805100a60cf401f865b0d9d00fe02584870906006423c805100ba07e401d805303c605ac05385f70316010c6cc8da10c86193c6ce8d9b007e16143c58f9904c208b48e9816080bb012c23c8483090e0064029816b014e17dc0c58043044e09a46cc8da10c86193c6ce803f1b35014e243848300c50146009804b0086121c241801908f21bcc10680a702d63682026c6e50c861ba2025c487090605cc00c4043890e120c00d8018807f170c2cc86251032080201ec03d1b9236f40b68db2807b00f46d8816f1b7500f60cd81d71b5d008e88a83848037010c0858043007e00f405b801b035e12a405d401b8086006c0309007017e012c021801b00c200fc39f8107007a02dc37887d90dce07ec2b890730212040c3148639004618fc080830b047a146c6e78dd3033636fa025c0430036018402684590262094405b803f0e7e009443a8107007a29f453f8a870a6e00a4204855704a202fc22887bd0f6204cc06781cd1501006e00d8043021200f401f8181016e1cfc0128875020e012c53c8ba915da01e40268483175640f480380291b4606546c1404da0ee00fa025c03f020e093c5298875161a1cfc58b8327023202dc0128043007a2c3c2ab8409027a1b0c05b803f0e7e009401e8527089a02dc10c825104b22bca021c04b007e1cfc05b80250992227c03380428097043401f8245105a02dc154803d0de213247c481fb038a41cc7058563008706dc06280bf19c900fe01e803f088a02dc0b984f8807f00f405b8245026e3f04726803f0496007e00f8184807f00f405b8137048a128406e8116807b461484b80b7048a0aa4032803d00720054363820703da05cc88f403d84ae04c400d817302a9009e01980408037094412c813100360b4c84b8a4c803702dc03282a8802f009c70e804d19ea005c0b281c10286387a00bc017009a33d40138e1d007a00fc7028e190036385485f806a8037013467a803d1c0a00fc70c85e5004e387435b86b11c4a4034713401780ba387c00b8e1907ae0f7470b8053009a33d400d80271c3a014471386b11c2a010c0828ddd093e012a00bc04d002e33d2028c05d1c3e17dc0268cf500a2017470f8043009a33d40138e1d07ae385c0498e25217a12743ce87e103e5024e02e8e1f07ba009c04980c10e3a184a060c5af0baa15a2049c05d1c3e16bc0268cf507ae385c00d83dd00a6010c0138e1d01261264025c1f30fc61c64025405d804e38743598e250d5a389c80d804d19ea014600b8e18809b013402e83f11c3e009c0288e1c80bb01340138e1d00ba0f94035ce1f0d661ab4712901b1c4d017670b804300ba014c02680271c3a38641fd806b0182388c22481dd0f4a3f8c0658e25027638a43248e2081973864013804d00ba0fec035804300a60304711844903ba1ea43f080cb02123852065c5af008601340138e1d0d62))) (q (q (ReplayFast.packedGroup 6 0x10402b803104be0014403401580aa00440474013800200640588353068e000c01c8253015a002402a818f00a60d2c09f82ca8023008c0168010801f000400c80030046018c37986e70dca18b41ac8005821a02b4011800902120414806923d01bd000600f80050002005400786f3009a004c8818359021a19c40c44015800a000400f8445016e008470580a7002a41ca010c0050002202200fc00500020392002c0b7007e00cc00f91cd05de43cc015813100420dd403b80510076105400a900720e600140148da2803f00cc05b803f21e600ac098802100a2098c00d84e3002a0a5c2698283030245940849169018e011c00f8e6a804300cc05b803f21e6098c0158131007604bc11683270d8605cc271804304ce0084198879704ce0e4c0f7402189a60a5c19881f7081a43cc015811901f20a3c24c820b0302378c08f8d81042e084c73d91551c0e0af42d2867700420564142872f0e6a1c7c20a80eb0d46124c1ab823901661dcc1b081eb0236170423b4043806600fc879817309c60cc4015813104c6006c02184250302459414b40438066042401f90f302e6138c198802b0262098c07c801b084a060414b84d3037645a410780c7008e007c0de403380860efc02581ff0056046405b803b0072113c36186c7050e027c0b98045067a0dd41a191d50ee600cc367404b80860d1c0ff80b7007600ac01c853b077e113c40886c705e6080c08f818120e6134c6c04043826207fc0154033816e335c17b401d80be010a00bc0190de2007450c8019002e282c51c809d03f61864519401d803200744ec809b136a282c04e832b0dea413c02781fb13f60b5415a8a32803b006404d89b51416027400e8a190dea413c0fd89fb05a228ca00ec01914160cfc1a281f7013a425c3ec86f1026a221c8b789e90d4228c43738a3303ce155c31081b11019005e37685410151004601980de8017048400889d50016274419480190dea40ac11f805c802300444f1801913a6186444389dc8023004433989d0802300444f18019013605544e982d10b3e2772008c019023a002c4ea81551f76274c3d588368017006403281550016278c7dd883d0fa20d6c26c89dc8017004400c4003891200e400184890016007c2408459072e0e041c584090862155c01486a3036e11443df8fdb0169000e2448003002e120422c8059000a101c20485370c1a390441f87b50096108c038801c80b302c4001801709121204011801f00d60924036847300b200ac8038417034e00a407c80d109e901660368457049243cc1ef84f700b101b6424807d0d3a00aa035c45905320a9420485370c1a390441f87b50846090c038802b003b03f4871400381621224005800300461bcc373880301aa0d6431f82ab05e20d2a001c48900720074011860d0de63e34001807d0dce18e4119401d9f1a02c424480230006046424080e709221b0c0058381054a1bcc22b87b9009a0f7c350835905aa110a00bc489007d002e0cb80d5004601b4035848901ce007c2228017092a0a5c00e803f08c20b7403780f9009a02b400582a080df039c022401789121114036806b02ba120400f8023002e00ac03782b108e60014263824d01a202b40dd814702920ae40678e6880df12240ae801700561114036806b00de134c00f848901de401c20a80d10052360c08f8de480df05742448017088a01b401180ad0012069c0a881630c96488a036c15d091211141a380e7066e12041658537003e008c01f808101de01340d3836b015a12dc005c6a10662002c0db80090d920c3c0b1912480d718c406d400d801a3cdc0358d5680cf195431f86e6807f018c00c800f03fe00e4015803b026200fa031c0e702b602b411780271ff6160488a8cfd00a603fc017887d010612f43c38505070a019a029c0230902021c06f4027815a08bc004815b00460134411802701bd00fe21d844f082a1a8c0fe400f801e1bcc01f85a100a500fe10682211d3e00fa029c053230a1bcc87b800f041a00640bd9073000e177c01584bd0d32006c4094053824e083437980130032039c2a881c4809f1bd41aa4049801e20b2017c11d002f018c00b805301620244011858d015a1a74004815b00aa023406f801f0a0a026200bc053041a0124017840b009e0ccc04f8283002d013e106802f044601b40964049841a02dc01180e7016203dc43e8017868e0dd414b8247077e063400b804f00fe032485080490a92064c342843a80db083401782230255014e24d809a806f01b4029803703363c6a036cf2f1ef605bc7a8404380863caa034cebf1d8e05b476a406780d2019a006c06d0342003478f406d9a9605b46a0406980d234fc0b68d4880d705c47ab40698342003478e40679e663d540b88d5480c3022c5ad405f80be059c0cc8d4080bf352c0e38f1e806f014c79c40238046035c078906701a602c414082791f121bc46ae90a30aea17741c9865d012e09ac02085db0c5200dc05080c3067a0434161402381a6035c07890070a4e3e2485185750046010201bc0370145017611586e480af024414b8375048e0d1a022c06d092900ae22e804501620a8c015831301ce11ec18d805702aa21640ae82d2808b006402280190056017402b8155046a1174189812f08f60c6c16988590545017602b815506ee011622e802b06260bd416b8045067e) (ReplayFast.packedGroup 4 0xa40e84013801e000440e8655001900160078001103a196432a80688003401c0078003000a0004154810900650006002800f002a004c0a9800106d200d2009c00f002a000c00d8017000a006437380010c7200b41b48037007a10740db8f36800b003c00a8003000a00ac00081b8801f001c009400b81b2002a003c02302160074012800f000e0082007c01f001d009600f9006803b007c40e802f02160064033801c8043042c00f80190041001e00f8006801f003c0204021804a00ec01081991ab500967b98f4d03563542010c17f0075001e00a8021000d00260128009010900ee7ae815f1a9500467b08f3f02da3e0a003c385070e15ec2bc8497000d003e008803a800f003c00380bc807700ec7ae8f1f03b2352a01dc03b02de06ac6a0403b9ab605c479d403981b2087c03040138032004a000c887000100ce024800080631324000402f80f60002016c0a5000100ae44f8000804f069400040239f120002010c4ff0001007e281800080331bc4000401588fa0002009c571000100462b38000801f158c00040098a820002002c40101c5000600280010032000c058802300c6200c056805b216e1a7400480311122076c17881a6800b003c01780010032000c05880230026018c401802702b602b400481a704a60154008801501be)) (q (ReplayFast.packedGroup 2 0xc00a8017001a3cdc008903d0351002e0078013036e000440e8655001a003c00a80030002196432581d3005a087c0054013a03e062c0db800f0002207432c863f0c96000c04d80150026074c0e5801d014e00e427d85131b2e372c6e680191b0d0076000801303a6003c32c864b002a00b410f40198bf6) (ReplayFast.packedGroup 1 0x62001c00780030002192c004800f00020054002802719f10016005801b0009002e00581b7001e000440e864b0caa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27810 : (runProg 6 (evenMask 217) (s27810,get4 s27810 0) p27810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h76 h79 h80 h103 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have good : Claims4 f s27810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,(R Z4832 u107 107),Z1111,Z1111⟩,⟨Z1868,Z5618,Z1868,Z1868⟩,⟨(R u113 Z2719 113),Z7285,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z273,Z4135,Z273,Z273⟩,⟨(R u120 Z1247 120),Z5108,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 Z2072 120),(R Z5763 u103 103),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u60 Z2961 60),(R Z7587 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z510 u73 73),Z4426,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u29 Z1477 29),Z5347,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u76 Z2283 76),Z6803,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3320,Z7712,Z3320,Z3320⟩⟩,⟨⟨(R (R Z983 u67 67) u91 91),(R Z4630 u103 103),(R (R Z983 u67 67) u91 91),(R (R Z983 u67 67) u91 91)⟩,⟨Z1755,Z5489,Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6960,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3593,Z7825,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1145,Z4854,Z1145,Z1145⟩,⟨Z1946,(R Z5656 u91 91),Z1946,Z1946⟩,⟨Z2787,Z7507,Z2787,Z2787⟩⟩,⟨⟨Z294,Z4162,Z294,Z294⟩,⟨Z1329,(R (R Z5132 u91 91) u107 107),Z1329,Z1329⟩,⟨Z2152,(R Z5821 u103 103),Z2152,Z2152⟩,⟨Z2999,(R Z7626 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z684 16),(R Z4494 u91 91),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1507 29),Z5377,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z6823,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,Z7741,Z3451,Z3451⟩⟩,⟨⟨Z1000,Z4702,Z1000,Z1000⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5524 u91 91) u103 103),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u49 Z2527 49),(R Z6981 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u71 Z1193 71),Z4884,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1975,(R (R (R Z5681 u91 91) u103 103) u107 107),Z1975,Z1975⟩,⟨(R u120 Z2873 120),Z7531,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u16 Z368 16),Z4262,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1356,(R Z5157 u103 103),Z1356,Z1356⟩,⟨Z2178,Z6351,Z2178,Z2178⟩,⟨(R (R u60 Z3078 60) u64 64),Z7652,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4533,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),(R Z6847 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3506,(R Z7767 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1020,Z4788,Z1020,Z1020⟩,⟨Z1830,(R Z5553 u107 107),Z1830,Z1830⟩,⟨Z2575,(R Z7008 u64 64),Z2575,Z2575⟩,Z3684⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4011,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1227 u56 56),Z5089,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2035,Z5718,Z2035,Z2035⟩,⟨(R u120 Z2889 120),Z7559,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z459,Z4328,Z459,Z459⟩,⟨(R u60 Z1422 60),Z5316,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2214 u11 11),Z6722,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u127 Z3242 127),Z7690,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z923,Z4584,Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5458 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2456 u64 64),(R Z6880 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3547,(R Z7790 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z1039,Z4808,Z1039,Z1039⟩,⟨Z1852,(R (R Z5590 u91 91) u103 103),Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z7215,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1120,(R Z4839 u91 91),Z1120,Z1120⟩,⟨(R u45 Z1873 45),(R Z5625 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2752,Z7493,Z2752,Z2752⟩⟩,⟨⟨Z281,(R Z4142 u91 91),Z281,Z281⟩,⟨(R u29 Z1261 29),(R Z5115 u91 91),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u120 Z2076 120),(R Z5777 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2979,Z7597,Z2979,Z2979⟩⟩,⟨⟨(R u76 (R u75 Z599 75) 76),Z4442,(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,⟨(R u29 Z1483 29),(R Z5361 u91 91),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),Z6809,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R Z7722 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R Z988 u67 67) u91 91),(R Z4644 u103 103),(R (R Z988 u67 67) u91 91),(R (R Z988 u67 67) u91 91)⟩,⟨Z1761,Z5501,Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6968,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,Z7835,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1149,Z4861,Z1149,Z1149⟩,⟨Z1957,(R Z5663 u91 91),Z1957,Z1957⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7511 u64 64),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z298,(R Z4167 u107 107),Z298,Z298⟩,⟨Z1336,Z5139,Z1336,Z1336⟩,⟨Z2158,(R Z5838 u107 107),Z2158,Z2158⟩,⟨(R u60 Z3055 60),Z7634,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4518,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),Z5388,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6830,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,Z7745,Z3456,Z3456⟩⟩,⟨⟨Z1004,Z4753,Z1004,Z1004⟩,⟨Z1818,Z5533,Z1818,Z1818⟩,⟨(R u49 Z2531 49),Z6987,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3647⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3954,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1203,Z4896,Z1203,Z1203⟩,⟨Z1983,(R Z5688 u91 91),Z1983,Z1983⟩,⟨(R u120 Z2877 120),Z7539,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z372,Z4276,Z372,Z372⟩,⟨Z1369,Z5163,Z1369,Z1369⟩,⟨Z2183,(R Z6491 u64 64),Z2183,Z2183⟩,⟨(R Z3179 u64 64),Z7660,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4546,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1620 16),Z5436,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u109 Z2362 109),Z6853,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3528,Z7772,Z3528,Z3528⟩⟩,⟨⟨Z1024,(R Z4793 u107 107),Z1024,Z1024⟩,⟨Z1834,(R (R Z5560 u103 103) u107 107),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z7016,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4019 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u120 Z1234 120),Z5093,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2043,(R Z5725 u103 103),Z2043,Z2043⟩,⟨Z2916,Z7568,Z2916,Z2916⟩⟩,⟨⟨Z478,(R Z4339 u103 103),Z478,Z478⟩,⟨(R u60 Z1431 60),Z5322,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2244,Z6728,Z2244,Z2244⟩,⟨(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R Z7696 u64 64),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨Z930,Z4595,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5466,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2482 u111 111),(R Z6916 u64 64),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3564,Z7799,Z3564,Z3564⟩⟩,⟨⟨(R u29 Z1056 29),Z4817,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1856,(R Z5600 u103 103),Z1856,Z1856⟩,⟨(R u60 Z2637 60),Z7227,(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3811,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1132,(R (R Z4843 u91 91) u107 107),Z1132,Z1132⟩,⟨Z1924,Z5633,Z1924,Z1924⟩,⟨(R u120 Z2763 120),Z7498,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z286,Z4147,Z286,Z286⟩,⟨Z1309,(R Z5121 u107 107),Z1309,Z1309⟩,⟨(R u45 Z2095 45),(R Z5794 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2991,Z7605,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z606 76),Z4451,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z5366,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u45 Z2302 45),Z6813,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3351,(R Z7731 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z992,Z4655,Z992,Z992⟩,⟨Z1770,(R Z5513 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2519 113),Z6972,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1169 u7 7),(R Z4868 u103 103),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1965,(R Z5667 u91 91),Z1965,Z1965⟩,⟨(R u127 (R u120 Z2822 120) 127),Z7517,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z4172,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨Z1345,Z5143,Z1345,Z1345⟩,⟨Z2166,Z5977,Z2166,Z2166⟩,⟨(R u60 Z3062 60),Z7640,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z791 16),(R Z4523 u103 103),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1531 93),(R Z5403 u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6834,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3489,Z7750,Z3489,Z3489⟩⟩,⟨⟨Z1008,Z4757,Z1008,Z1008⟩,⟨Z1822,Z5537,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z6994,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3990,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1209,(R Z5076 u91 91),Z1209,Z1209⟩,⟨(R Z1999 u7 7),(R Z5700 u91 91),(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨(R u120 Z2881 120),Z7543,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u71 Z383 71),Z4296,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R Z1384 u11 11),(R Z5170 u103 103),(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨Z2188,Z6601,Z2188,Z2188⟩,⟨Z3183,Z7670,Z3183,Z3183⟩⟩,⟨⟨Z904,Z4556,Z904,Z904⟩,⟨Z1650,(R Z5445 u91 91),Z1650,Z1650⟩,⟨Z2381,(R Z6862 u64 64),Z2381,Z2381⟩,⟨Z3536,Z7777,Z3536,Z3536⟩⟩,⟨⟨Z1029,Z4800,Z1029,Z1029⟩,⟨Z1838,Z5567,Z1838,Z1838⟩,⟨(R u49 Z2591 49),(R Z7021 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3710⟩⟩,⟨⟨⟨Z247,Z4030,Z247,Z247⟩,⟨Z1238,Z5097,Z1238,Z1238⟩,⟨(R Z2053 u56 56),(R Z5732 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u113 Z2933 113),Z7575,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4350,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1456 76),Z5331,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u60 Z2250 60),Z6758,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7702,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z934,Z4602,Z934,Z934⟩,⟨Z1733,Z5474,Z1733,Z1733⟩,⟨(R (R Z2486 u80 80) u111 111),Z6949,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3572,Z7806,Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1082 93),Z4821,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5606,Z1860,Z1860⟩,⟨Z2664,Z7238,Z2664,Z2664⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,Z4850,Z1140,Z1140⟩,⟨Z1937,Z5645,Z1937,Z1937⟩,⟨(R u120 Z2774 120),Z7503,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z290,Z4155,Z290,Z290⟩,⟨Z1322,(R Z5128 u91 91),Z1322,Z1322⟩,⟨Z2136,(R Z5802 u107 107),Z2136,Z2136⟩,⟨(R Z2995 u124 124),(R Z7617 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4472 u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z5373,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2307 45),Z6819,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3359,Z7735,Z3359,Z3359⟩⟩,⟨⟨Z996,Z4667,Z996,Z996⟩,⟨Z1786,Z5519,Z1786,Z1786⟩,⟨(R u49 Z2523 49),Z6976,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1180 71),Z4874,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1971,(R (R Z5674 u91 91) u107 107),Z1971,Z1971⟩,⟨(R u120 Z2869 120),Z7522,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 Z364 16),Z4254,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1351,Z5150,Z1351,Z1351⟩,⟨Z2174,(R Z6099 u64 64),Z2174,Z2174⟩,⟨(R u60 Z3072 60),Z7644,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z4528,(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u93 Z1535 93),Z5420,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2338 45),Z6840,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3496,Z7754,Z3496,Z3496⟩⟩,⟨⟨Z1015,Z4761,Z1015,Z1015⟩,⟨Z1826,Z5546,Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z7001,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3999,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1218,Z5081,Z1218,Z1218⟩,⟨Z2030,(R Z5711 u107 107),Z2030,Z2030⟩,⟨(R u120 Z2885 120),Z7547,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z391,Z4319,Z391,Z391⟩,⟨Z1415,(R Z5178 u107 107),Z1415,Z1415⟩,⟨Z2210,Z6683,Z2210,Z2210⟩,⟨(R Z3205 u125 125),(R Z7677 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z908,Z4564,Z908,Z908⟩,⟨(R (R Z1657 u80 80) u95 95),Z5454,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨Z2435,Z6869,Z2435,Z2435⟩,⟨Z3542,Z7782,Z3542,Z3542⟩⟩,⟨⟨Z1035,Z4804,Z1035,Z1035⟩,⟨Z1848,Z5579,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R Z7030 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3719⟩⟩,⟨⟨⟨Z262,Z4043,Z262,Z262⟩,⟨(R u120 Z1243 120),Z5104,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2068 120),(R Z5741 u107 107),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z2947 60),Z7582,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4378,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1472 29),Z5338,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2259 60),Z6798,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3305 120),Z7706,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z954,Z4616,Z954,Z954⟩,⟨Z1737,(R (R Z5482 u103 103) u107 107),Z1737,Z1737⟩,⟨(R u113 Z2507 113),Z6954,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3578,(R Z7816 u64 64),Z3578,Z3578⟩⟩,⟨⟨Z1102,Z4828,Z1102,Z1102⟩,⟨Z1864,(R Z5611 u107 107),Z1864,Z1864⟩,⟨(R Z2678 u124 124),Z7251,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,Z4833,Z1114,Z1114⟩,⟨Z1869,(R Z5619 u107 107),Z1869,Z1869⟩,⟨Z2734,Z7290,Z2734,Z2734⟩⟩,⟨⟨Z275,Z4138,Z275,Z275⟩,⟨Z1248,(R Z5109 u107 107),Z1248,Z1248⟩,⟨(R u120 Z2073 120),Z5769,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z2962 60),Z7589,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4427,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,⟨(R u29 Z1478 29),Z5350,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u76 Z2286 76),(R Z6805 u64 64),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3325,Z7716,Z3325,Z3325⟩⟩,⟨⟨(R Z984 u91 91),(R Z4631 u103 103),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1756,Z5492,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6962,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3594,(R Z7826 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,Z4857,Z1146,Z1146⟩,⟨Z1948,(R (R Z5657 u91 91) u107 107),Z1948,Z1948⟩,⟨Z2806,Z7508,Z2806,Z2806⟩⟩,⟨⟨Z295,Z4163,Z295,Z295⟩,⟨Z1330,(R Z5133 u91 91),Z1330,Z1330⟩,⟨Z2154,(R (R Z5823 u103 103) u107 107),Z2154,Z2154⟩,⟨(R u60 Z3009 60),(R Z7629 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z696,(R Z4496 u91 91),Z696,Z696⟩,⟨(R u29 Z1508 29),(R Z5382 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z6826,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,Z7742,Z3452,Z3452⟩⟩,⟨⟨Z1001,Z4703,Z1001,Z1001⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5526 u91 91) u107 107),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u49 Z2528 49),Z6983,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R Z1196 u95 95),Z4887,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1976,(R (R Z5682 u91 91) u103 103),Z1976,Z1976⟩,⟨(R u120 Z2874 120),Z7532,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z369,(R Z4266 u91 91),Z369,Z369⟩,⟨Z1357,Z5158,Z1357,Z1357⟩,⟨Z2179,Z6403,Z2179,Z2179⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7653,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4534,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z6848,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3510,Z7769,Z3510,Z3510⟩⟩,⟨⟨Z1021,Z4789,Z1021,Z1021⟩,⟨Z1831,Z5554,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z7009,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3686⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4012,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1229,(R Z5090 u91 91),Z1229,Z1229⟩,⟨Z2037,(R Z5719 u107 107),Z2037,Z2037⟩,⟨(R u120 Z2891 120),(R Z7560 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z465,Z4330,Z465,Z465⟩,⟨Z1424,Z5317,Z1424,Z1424⟩,⟨(R Z2215 u11 11),Z6723,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),Z7691,(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨Z926,(R Z4590 u103 103),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,Z6903,Z2472,Z2472⟩,⟨Z3550,(R Z7793 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z1040,Z4811,Z1040,Z1040⟩,⟨Z1853,(R Z5593 u91 91),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7216,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1122,(R Z4840 u91 91),Z1122,Z1122⟩,⟨(R u45 Z1886 45),(R Z5627 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2753,Z7494,Z2753,Z2753⟩⟩,⟨⟨Z282,(R Z4143 u91 91),Z282,Z282⟩,⟨(R u93 Z1287 93),Z5116,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2078 u103 103),Z5781,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2982,Z7598,Z2982,Z2982⟩⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z4443,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,⟨(R u93 Z1485 93),Z5363,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6810,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,Z7724,Z3335,Z3335⟩⟩,⟨⟨Z989,(R Z4651 u107 107),Z989,Z989⟩,⟨Z1762,Z5510,Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z6969,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,Z7844,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1153,(R Z4862 u107 107),Z1153,Z1153⟩,⟨Z1961,(R (R Z5664 u91 91) u103 103),Z1961,Z1961⟩,⟨(R u120 Z2817 120),Z7514,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z299,(R Z4168 u107 107),Z299,Z299⟩,⟨Z1337,(R Z5140 u103 103),Z1337,Z1337⟩,⟨Z2159,(R Z5841 u107 107),Z2159,Z2159⟩,⟨(R u60 Z3056 60),Z7635,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4519,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),(R Z5392 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6831,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,(R Z7747 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z1005,Z4754,Z1005,Z1005⟩,⟨Z1819,(R Z5534 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6990,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3649⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3978,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1204,Z5073,Z1204,Z1204⟩,⟨Z1989,(R Z5691 u91 91),Z1989,Z1989⟩,⟨(R u120 Z2878 120),Z7540,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4278,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1381 u11 11),(R Z5165 u103 103),(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2184,Z6527,Z2184,Z2184⟩,⟨(R Z3180 u64 64),Z7662,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4547,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1623 16),Z5438,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2363 109),(R Z6855 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3530,Z7773,Z3530,Z3530⟩⟩,⟨⟨Z1025,Z4794,Z1025,Z1025⟩,⟨Z1835,(R Z5561 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z7017,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4020 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R Z5094 u103 103),Z1235,Z1235⟩,⟨Z2045,(R (R Z5726 u103 103) u107 107),Z2045,Z2045⟩,⟨(R u113 Z2921 113),Z7570,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4343,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1450,Z5325,Z1450,Z1450⟩,⟨(R u60 Z2245 60),(R Z6730 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7697,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨Z931,Z4596,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5467 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6946,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3566,Z7800,Z3566,Z3566⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4818 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1857,Z5601,Z1857,Z1857⟩,⟨(R u60 Z2648 60),Z7228,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z1133,(R Z4844 u91 91),Z1133,Z1133⟩,⟨Z1930,Z5636,Z1930,Z1930⟩,⟨(R u120 Z2764 120),(R Z7500 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z287,Z4148,Z287,Z287⟩,⟨Z1310,Z5122,Z1310,Z1310⟩,⟨(R u45 Z2096 45),(R Z5796 u107 107),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2992,Z7606,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z607 76),Z4452,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1500,(R Z5367 u107 107),Z1500,Z1500⟩,⟨(R u45 Z2304 45),Z6815,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3352,(R Z7732 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z993,Z4656,Z993,Z993⟩,⟨Z1772,Z5514,Z1772,Z1772⟩,⟨(R u113 Z2520 113),Z6973,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1170,Z4869,Z1170,Z1170⟩,⟨Z1966,(R Z5670 u91 91),Z1966,Z1966⟩,⟨(R u127 Z2831 127),Z7519,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z4182,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨Z1346,Z5146,Z1346,Z1346⟩,⟨Z2170,Z6049,Z2170,Z2170⟩,⟨(R u60 Z3066 60),Z7641,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z792 16),(R Z4524 u103 103),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1532 93),(R Z5406 u107 107),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),Z6837,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3491,Z7751,Z3491,Z3491⟩⟩,⟨⟨Z1009,Z4758,Z1009,Z1009⟩,⟨Z1823,Z5540,Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z6995,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3674⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3991,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1212,Z5077,Z1212,Z1212⟩,⟨(R Z2000 u7 7),Z5708,(R Z2000 u7 7),(R Z2000 u7 7)⟩,⟨(R u120 Z2882 120),Z7544,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u71 Z385 71),Z4306,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R Z1385 u11 11),(R Z5172 u107 107),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2191,Z6603,Z2191,Z2191⟩,⟨Z3195,Z7671,Z3195,Z3195⟩⟩,⟨⟨Z905,(R Z4559 u103 103),Z905,Z905⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z5447 u91 91),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u45 Z2383 45),Z6863,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3538,Z7778,Z3538,Z3538⟩⟩,⟨⟨Z1031,(R Z4801 u91 91),Z1031,Z1031⟩,⟨Z1845,Z5570,Z1845,Z1845⟩,⟨(R u113 Z2602 113),Z7024,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3715⟩⟩,⟨⟨⟨Z250,Z4031,Z250,Z250⟩,⟨Z1239,Z5100,Z1239,Z1239⟩,⟨(R Z2055 u56 56),Z5733,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u113 Z2934 113),(R Z7577 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4351,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5333,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2253,Z6793,Z2253,Z2253⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7703,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨Z936,Z4603,Z936,Z936⟩,⟨Z1734,(R Z5475 u107 107),Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6951,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3574,(R Z7807 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u93 Z1083 93),Z4824,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1861,Z5608,Z1861,Z1861⟩,⟨(R u120 Z2666 120),Z7239,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,(R Z4851 u103 103),Z1142,Z1142⟩,⟨Z1940,(R Z5653 u91 91),Z1940,Z1940⟩,⟨(R u120 Z2775 120),Z7504,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z291,Z4156,Z291,Z291⟩,⟨Z1323,(R Z5129 u91 91),Z1323,Z1323⟩,⟨Z2145,(R Z5805 u107 107),Z2145,Z2145⟩,⟨(R Z2996 u124 124),Z7618,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4480 u91 91),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5374 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2310 45),Z6820,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3361,Z7736,Z3361,Z3361⟩⟩,⟨⟨Z997,(R Z4675 u107 107),Z997,Z997⟩,⟨Z1788,(R Z5521 u91 91),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z6977,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3635⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,⟨(R u71 Z1184 71),(R Z4878 u103 103),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z1972,(R Z5675 u91 91),Z1972,Z1972⟩,⟨(R u120 Z2870 120),Z7523,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z365,Z4256,Z365,Z365⟩,⟨Z1353,(R Z5151 u107 107),Z1353,Z1353⟩,⟨Z2175,Z6193,Z2175,Z2175⟩,⟨(R (R u60 Z3074 60) u64 64),Z7645,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 (R (R Z799 u12 12) u15 15) 16),(R Z4530 u107 107),(R u16 (R (R Z799 u12 12) u15 15) 16),(R u16 (R (R Z799 u12 12) u15 15) 16)⟩,⟨(R u93 Z1536 93),Z5422,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2339 45),Z6841,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3498,(R Z7758 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z1017,(R Z4762 u107 107),Z1017,Z1017⟩,⟨Z1827,Z5549,Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z7002,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4006,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1223 u56 56),(R Z5082 u107 107),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2031,Z5712,Z2031,Z2031⟩,⟨(R u120 Z2886 120),(R Z7551 u64 64),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z392,(R Z4322 u91 91),Z392,Z392⟩,⟨(R u60 Z1417 60),(R Z5181 u107 107),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2211 u11 11),(R Z6707 u64 64),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z3206 u125 125),Z7680,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z920,(R Z4567 u107 107),Z920,Z920⟩,⟨Z1659,Z5455,Z1659,Z1659⟩,⟨(R u16 Z2442 16),(R Z6873 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3543,Z7784,Z3543,Z3543⟩⟩,⟨⟨Z1036,(R Z4805 u103 103),Z1036,Z1036⟩,⟨Z1849,(R Z5587 u91 91),Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R Z7035 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3721⟩⟩,⟨⟨⟨Z263,Z4126,Z263,Z263⟩,⟨Z1244,Z5105,Z1244,Z1244⟩,⟨Z2069,Z5745,Z2069,Z2069⟩,⟨(R u60 Z2950 60),Z7583,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z502,Z4402,Z502,Z502⟩,⟨(R u29 Z1473 29),Z5343,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2264 u12 12),Z6799,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u120 Z3310 120),Z7709,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z959,(R Z4624 u103 103),Z959,Z959⟩,⟨Z1749,(R Z5483 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z6956,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3579,Z7818,Z3579,Z3579⟩⟩,⟨⟨Z1106,Z4829,Z1106,Z1106⟩,⟨Z1865,Z5612,Z1865,Z1865⟩,⟨(R u49 Z2682 49),Z7257,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,Z4836,Z1116,Z1116⟩,⟨Z1870,Z5620,Z1870,Z1870⟩,⟨Z2743,Z7489,Z2743,Z2743⟩⟩,⟨⟨Z276,Z4139,Z276,Z276⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨Z2074,Z5772,Z2074,Z2074⟩,⟨Z2965,Z7590,Z2965,Z2965⟩⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z4435,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,⟨(R u29 Z1479 29),(R Z5352 u91 91),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R (R Z2289 u107 107) u124 124),Z6806,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3327,(R Z7717 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z985 u67 67),(R Z4632 u103 103),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1759,(R Z5494 u107 107),Z1759,Z1759⟩,⟨(R u113 Z2513 113),Z6963,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3595,(R Z7829 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1147,Z4859,Z1147,Z1147⟩,⟨Z1949,(R Z5658 u91 91),Z1949,Z1949⟩,⟨(R (R Z2809 u56 56) u63 63),Z7509,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z296,Z4164,Z296,Z296⟩,⟨Z1333,(R Z5136 u91 91),Z1333,Z1333⟩,⟨Z2156,(R (R Z5826 u103 103) u107 107),Z2156,Z2156⟩,⟨(R (R (R Z3049 u91 91) u107 107) u124 124),(R Z7631 u64 64),(R (R (R Z3049 u91 91) u107 107) u124 124),(R (R (R Z3049 u91 91) u107 107) u124 124)⟩⟩,⟨⟨Z714,Z4515,Z714,Z714⟩,⟨(R u29 Z1509 29),Z5383,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z6828 u64 64),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,⟨Z3454,Z7743,Z3454,Z3454⟩⟩,⟨⟨Z1002,Z4704,Z1002,Z1002⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5527 u91 91),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u49 Z2529 49),Z6984,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3644⟩⟩,⟨⟨⟨Z147,Z3881,Z147,Z147⟩,⟨Z1201,(R Z4889 u107 107),Z1201,Z1201⟩,⟨Z1978,(R (R Z5685 u91 91) u103 103),Z1978,Z1978⟩,⟨(R u120 Z2875 120),Z7533,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u16 Z370 16),Z4270,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1358,(R Z5159 u107 107),Z1358,Z1358⟩,⟨Z2180,Z6481,Z2180,Z2180⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7654,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4535,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6849,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3512,Z7770,Z3512,Z3512⟩⟩,⟨⟨Z1022,Z4790,Z1022,Z1022⟩,⟨Z1832,Z5557,Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z7011,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3688⟩⟩,⟨⟨⟨(R Z218 u7 7),Z4015,(R Z218 u7 7),(R Z218 u7 7)⟩,⟨Z1230,Z5091,Z1230,Z1230⟩,⟨Z2039,Z5720,Z2039,Z2039⟩,⟨(R u120 Z2892 120),(R Z7563 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z466,Z4334,Z466,Z466⟩,⟨(R u60 Z1426 60),Z5318,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,Z6724,Z2242,Z2242⟩,⟨(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),Z7694,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨Z927,(R Z4591 u103 103),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5464,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2475,Z6908,Z2475,Z2475⟩,⟨Z3551,Z7797,Z3551,Z3551⟩⟩,⟨⟨Z1041,Z4813,Z1041,Z1041⟩,⟨Z1854,Z5598,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z7218,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,(R (R Z4841 u91 91) u103 103),Z1124,Z1124⟩,⟨(R u109 Z1906 109),(R Z5630 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z7495,Z2754,Z2754⟩⟩,⟨⟨Z284,(R Z4144 u91 91),Z284,Z284⟩,⟨(R (R Z1304 u73 73) u91 91),Z5118,(R (R Z1304 u73 73) u91 91),(R (R Z1304 u73 73) u91 91)⟩,⟨Z2083,(R Z5789 u103 103),Z2083,Z2083⟩,⟨Z2989,Z7599,Z2989,Z2989⟩⟩,⟨⟨(R u76 (R u75 Z601 75) 76),(R Z4447 u107 107),(R u76 (R u75 Z601 75) 76),(R u76 (R u75 Z601 75) 76)⟩,⟨(R u93 Z1486 93),Z5364,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),Z6811,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3337,Z7725,Z3337,Z3337⟩⟩,⟨⟨Z990,(R Z4652 u107 107),Z990,Z990⟩,⟨Z1763,Z5511,Z1763,Z1763⟩,⟨(R u113 Z2517 113),(R Z6970 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3616,Z7846,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,Z4863,Z1155,Z1155⟩,⟨Z1962,(R Z5665 u91 91),Z1962,Z1962⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7515,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z4170,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1342,Z5141,Z1342,Z1342⟩,⟨Z2164,Z5845,Z2164,Z2164⟩,⟨(R u60 Z3060 60),Z7637,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4520,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1529 93),Z5398,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),Z6832,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3471,Z7748,Z3471,Z3471⟩⟩,⟨⟨Z1006,Z4755,Z1006,Z1006⟩,⟨Z1820,Z5535,Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R Z6991 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3651⟩⟩,⟨⟨⟨Z164,Z3979,Z164,Z164⟩,⟨Z1206,Z5074,Z1206,Z1206⟩,⟨Z1994,(R (R Z5693 u91 91) u107 107),Z1994,Z1994⟩,⟨(R u120 Z2879 120),Z7541,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u71 Z380 71),Z4286,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1382,(R (R Z5166 u103 103) u107 107),Z1382,Z1382⟩,⟨Z2186,Z6575,Z2186,Z2186⟩,⟨(R Z3181 u64 64),Z7667,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,Z4548,Z883,Z883⟩,⟨(R Z1628 u64 64),Z5441,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2364 109),Z6856,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3531,(R Z7775 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z1026,Z4797,Z1026,Z1026⟩,⟨Z1836,(R Z5564 u103 103),Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z7018,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4023,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1236 120),Z5095,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2048,(R Z5727 u103 103),Z2048,Z2048⟩,⟨(R u113 Z2927 113),Z7571,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4346 u107 107),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1451 76),Z5329,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2247,Z6753,Z2247,Z2247⟩,⟨(R u127 Z3293 127),Z7698,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z932,(R Z4599 u107 107),Z932,Z932⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R (R Z2484 u80 80) u111 111),Z6947,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3568,Z7801,Z3568,Z3568⟩⟩,⟨⟨(R u93 Z1070 93),Z4819,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R Z5602 u107 107),Z1858,Z1858⟩,⟨(R Z2651 u56 56),Z7229,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,(R Z4847 u91 91),Z1135,Z1135⟩,⟨Z1935,(R Z5638 u107 107),Z1935,Z1935⟩,⟨(R u120 Z2772 120),Z7501,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z288,Z4151,Z288,Z288⟩,⟨Z1315,Z5125,Z1315,Z1315⟩,⟨(R u109 Z2115 109),Z5797,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2993 u124 124),(R Z7611 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z611 76),Z4462,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1501 29),Z5368,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2305 45),(R Z6817 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3353,Z7733,Z3353,Z3353⟩⟩,⟨⟨Z994,Z4665,Z994,Z994⟩,⟨Z1782,(R Z5515 u107 107),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6974,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1172 u7 7),(R Z4870 u107 107),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1968,(R (R Z5672 u91 91) u103 103),Z1968,Z1968⟩,⟨(R u120 Z2867 120),Z7520,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),Z4183,(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨Z1348,Z5148,Z1348,Z1348⟩,⟨Z2171,Z6055,Z2171,Z2171⟩,⟨(R u60 Z3067 60),(R Z7642 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z793 16),Z4526,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1533 93),Z5410,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),(R Z6838 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3493,Z7752,Z3493,Z3493⟩⟩,⟨⟨Z1010,Z4759,Z1010,Z1010⟩,⟨Z1824,Z5544,Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6996,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3994,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1213,Z5078,Z1213,Z1213⟩,⟨(R Z2001 u7 7),(R Z5709 u103 103),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u120 Z2883 120),(R Z7545 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u71 Z386 71),Z4314,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1413,Z5173,Z1413,Z1413⟩,⟨Z2197,(R Z6651 u64 64),Z2197,Z2197⟩,⟨Z3199,(R Z7672 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z906,(R Z4560 u103 103),Z906,Z906⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z5448 u91 91) u107 107),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u45 Z2384 45),Z6866,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3539,Z7779,Z3539,Z3539⟩⟩,⟨⟨Z1032,Z4802,Z1032,Z1032⟩,⟨Z1846,(R Z5572 u107 107),Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R Z7026 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩⟩,⟨⟨⟨Z259,Z4032,Z259,Z259⟩,⟨(R u120 Z1240 120),Z5102,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2056 u56 56),Z5736,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2939 113),Z7580,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4352,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1469 29),(R Z5334 u107 107),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2254 60),Z6794,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u127 Z3300 127),(R Z7704 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z941,Z4604,Z941,Z941⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z6952,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z7810,Z3575,Z3575⟩⟩,⟨⟨Z1091,(R Z4826 u91 91),Z1091,Z1091⟩,⟨Z1862,(R Z5609 u103 103),Z1862,Z1862⟩,⟨(R u120 Z2667 120),Z7242,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1143,Z4852,Z1143,Z1143⟩,⟨Z1943,(R Z5654 u91 91),Z1943,Z1943⟩,⟨(R u120 Z2776 120),Z7505,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z292,(R Z4159 u103 103),Z292,Z292⟩,⟨Z1327,(R (R Z5130 u91 91) u103 103),Z1327,Z1327⟩,⟨Z2150,Z5809,Z2150,Z2150⟩,⟨Z2997,(R Z7622 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z671,(R (R Z4484 u91 91) u103 103),Z671,Z671⟩,⟨(R u29 Z1505 29),Z5375,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),Z6821,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,Z7738,Z3373,Z3373⟩⟩,⟨⟨Z998,(R Z4676 u107 107),Z998,Z998⟩,⟨Z1789,(R Z5522 u91 91),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6978,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u71 Z1186 71),(R Z4881 u103 103),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1973,(R Z5678 u91 91),Z1973,Z1973⟩,⟨(R u120 Z2871 120),Z7524,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z366,Z4258,Z366,Z366⟩,⟨Z1354,Z5152,Z1354,Z1354⟩,⟨Z2176,(R Z6231 u64 64),Z2176,Z2176⟩,⟨(R (R u60 Z3075 60) u64 64),Z7646,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z830,(R Z4531 u107 107),Z830,Z830⟩,⟨Z1552,(R Z5423 u103 103),Z1552,Z1552⟩,⟨(R u109 Z2356 109),Z6842,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3500,Z7761,Z3500,Z3500⟩⟩,⟨⟨Z1018,Z4763,Z1018,Z1018⟩,⟨Z1828,(R Z5551 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z7003,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4007,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1224 u56 56),Z5083,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2032,Z5715,Z2032,Z2032⟩,⟨(R u120 Z2887 120),Z7552,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z398,Z4326,Z398,Z398⟩,⟨Z1418,Z5185,Z1418,Z1418⟩,⟨(R Z2212 u11 11),Z6719,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3207 u125 125),Z7688,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z921,Z4572,Z921,Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2450 16),Z6876,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3545,(R Z7786 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z1037,Z4806,Z1037,Z1037⟩,⟨Z1850,(R Z5588 u91 91),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7203,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3722⟩⟩,⟨⟨⟨Z267,Z4130,Z267,Z267⟩,⟨(R u120 Z1245 120),Z5106,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 Z2070 120),(R Z5753 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z2958 60),Z7585,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z503,Z4404,Z503,Z503⟩,⟨(R u29 Z1474 29),(R Z5344 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2279,Z6800,Z2279,Z2279⟩,⟨Z3318,Z7710,Z3318,Z3318⟩⟩,⟨⟨Z960,(R (R Z4627 u103 103) u107 107),Z960,Z960⟩,⟨Z1751,(R Z5486 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2509 113),(R Z6958 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,Z7819,Z3589,Z3589⟩⟩,⟨⟨Z1107,(R Z4830 u103 103),Z1107,Z1107⟩,⟨Z1866,Z5615,Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z7259,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,(R Z4838 u91 91),Z1119,Z1119⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨Z2744,Z7490,Z2744,Z2744⟩⟩,⟨⟨Z277,Z4140,Z277,Z277⟩,⟨(R u29 Z1255 29),Z5113,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2075 120),(R Z5774 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2978,(R Z7596 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u76 (R u75 Z595 75) 76),(R Z4439 u103 103),(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,⟨(R u29 Z1480 29),(R Z5358 u91 91),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2297 45),Z6807,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,Z7718,Z3328,Z3328⟩⟩,⟨⟨(R (R Z986 u67 67) u91 91),(R Z4643 u103 103),(R (R Z986 u67 67) u91 91),(R (R Z986 u67 67) u91 91)⟩,⟨Z1760,(R Z5497 u107 107),Z1760,Z1760⟩,⟨(R u113 Z2514 113),Z6964,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3613,Z7830,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R Z4860 u103 103),Z1148,Z1148⟩,⟨Z1951,(R Z5661 u91 91),Z1951,Z1951⟩,⟨(R Z2810 u56 56),Z7510,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z297,(R Z4166 u107 107),Z297,Z297⟩,⟨Z1335,Z5138,Z1335,Z1335⟩,⟨Z2157,(R Z5830 u103 103),Z2157,Z2157⟩,⟨(R u60 Z3054 60),Z7633,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4516,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1510 29),Z5385,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6829,Z2329,Z2329⟩,⟨Z3455,Z7744,Z3455,Z3455⟩⟩,⟨⟨Z1003,Z4752,Z1003,Z1003⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5532,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u49 Z2530 49),Z6986,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3645⟩⟩,⟨⟨⟨Z160,Z3915,Z160,Z160⟩,⟨Z1202,(R Z4892 u107 107),Z1202,Z1202⟩,⟨Z1982,(R (R Z5687 u91 91) u107 107),Z1982,Z1982⟩,⟨(R u120 Z2876 120),(R Z7538 u64 64),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u16 Z371 16),Z4272,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1359,Z5160,Z1359,Z1359⟩,⟨Z2182,Z6483,Z2182,Z2182⟩,⟨Z3158,(R Z7659 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4536,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1614 16),(R Z5435 u103 103),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u109 Z2361 109),Z6850,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3527,Z7771,Z3527,Z3527⟩⟩,⟨⟨Z1023,(R Z4791 u103 103),Z1023,Z1023⟩,⟨Z1833,(R Z5559 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7013,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4016,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1231 120),Z5092,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2041,Z5723,Z2041,Z2041⟩,⟨Z2893,Z7567,Z2893,Z2893⟩⟩,⟨⟨Z476,(R Z4338 u103 103),Z476,Z476⟩,⟨(R u60 Z1428 60),(R Z5321 u107 107),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2243,Z6725,Z2243,Z2243⟩,⟨(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),Z7695,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨Z929,(R Z4592 u103 103),Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5465 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2478,Z6914,Z2478,Z2478⟩,⟨Z3563,Z7798,Z3563,Z3563⟩⟩,⟨⟨(R u29 Z1044 29),Z4815,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1855,Z5599,Z1855,Z1855⟩,⟨Z2628,Z7224,Z2628,Z2628⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R Z4842 u91 91),Z1127,Z1127⟩,⟨(R Z1920 u103 103),(R Z5632 u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2757 u56 56),Z7496,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z285,Z4146,Z285,Z285⟩,⟨Z1307,(R Z5119 u103 103),Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R Z5791 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2990,(R Z7604 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z605 76),Z4450,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1493 93),(R Z5365 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z6812,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3339,Z7730,Z3339,Z3339⟩⟩,⟨⟨Z991,Z4654,Z991,Z991⟩,⟨Z1765,Z5512,Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6971,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3617,(R Z7848 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1161,Z4866,Z1161,Z1161⟩,⟨Z1963,(R (R Z5666 u91 91) u107 107),Z1963,Z1963⟩,⟨(R u120 Z2820 120),Z7516,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4171,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1344,(R Z5142 u107 107),Z1344,Z1344⟩,⟨Z2165,(R Z5855 u107 107),Z2165,Z2165⟩,⟨(R u60 Z3061 60),Z7638,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z722 u77 77),(R Z4522 u103 103),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1530 93),Z5401,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),Z6833,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3488,Z7749,Z3488,Z3488⟩⟩,⟨⟨Z1007,(R Z4756 u91 91),Z1007,Z1007⟩,⟨Z1821,(R Z5536 u107 107),Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z6992,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3986,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1207,Z5075,Z1207,Z1207⟩,⟨Z1998,(R (R Z5696 u91 91) u107 107),Z1998,Z1998⟩,⟨(R u120 Z2880 120),Z7542,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u71 Z382 71),Z4294,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R Z1383 u11 11),(R Z5167 u103 103),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2187,Z6589,Z2187,Z2187⟩,⟨(R Z3182 u64 64),Z7668,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z894,Z4555,Z894,Z894⟩,⟨Z1643,(R Z5444 u91 91),Z1643,Z1643⟩,⟨(R u109 Z2365 109),Z6857,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3533,Z7776,Z3533,Z3533⟩⟩,⟨⟨Z1027,Z4799,Z1027,Z1027⟩,⟨Z1837,(R Z5566 u107 107),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7019,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4027 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1237 120),(R Z5096 u107 107),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2052,(R Z5730 u103 103),Z2052,Z2052⟩,⟨(R u113 Z2928 113),Z7572,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4347 u107 107),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1453 76),Z5330,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u60 Z2248 60),Z6755,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u127 Z3294 127),Z7699,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z933,(R Z4600 u107 107),Z933,Z933⟩,⟨Z1723,(R Z5473 u103 103),Z1723,Z1723⟩,⟨(R (R Z2485 u80 80) u111 111),Z6948,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3570,(R Z7802 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4820 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z5603,Z1859,Z1859⟩,⟨(R u120 Z2661 120),Z7235,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1137,Z4849,Z1137,Z1137⟩,⟨Z1936,(R Z5641 u107 107),Z1936,Z1936⟩,⟨(R u120 Z2773 120),Z7502,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z289,Z4152,Z289,Z289⟩,⟨Z1321,(R Z5127 u91 91),Z1321,Z1321⟩,⟨(R (R Z2133 u73 73) u107 107),Z5800,(R (R Z2133 u73 73) u107 107),(R (R Z2133 u73 73) u107 107)⟩,⟨(R Z2994 u124 124),Z7612,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4470 u91 91),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1502 29),Z5371,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),Z6818,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,Z7734,Z3357,Z3357⟩⟩,⟨⟨Z995,Z4666,Z995,Z995⟩,⟨Z1783,Z5516,Z1783,Z1783⟩,⟨Z2522,Z6975,Z2522,Z2522⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1177 71),Z4871,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1969,(R Z5673 u91 91),Z1969,Z1969⟩,⟨(R u120 Z2868 120),(R Z7521 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z353,Z4184,Z353,Z353⟩,⟨Z1349,(R Z5149 u103 103),Z1349,Z1349⟩,⟨Z2173,Z6091,Z2173,Z2173⟩,⟨(R u60 Z3068 60),Z7643,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z797 16),Z4527,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1534 93),Z5418,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),Z6839,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3495,(R Z7753 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1011,(R Z4760 u103 103),Z1011,Z1011⟩,⟨Z1825,(R Z5545 u107 107),Z1825,Z1825⟩,⟨(R u113 Z2554 113),(R Z7000 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3998,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1215,Z5079,Z1215,Z1215⟩,⟨(R Z2003 u7 7),Z5710,(R Z2003 u7 7),(R Z2003 u7 7)⟩,⟨(R u120 Z2884 120),Z7546,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u71 Z389 71),Z4318,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1414,Z5176,Z1414,Z1414⟩,⟨Z2203,Z6681,Z2203,Z2203⟩,⟨Z3203,Z7675,Z3203,Z3203⟩⟩,⟨⟨Z907,Z4563,Z907,Z907⟩,⟨(R (R Z1656 u80 80) u95 95),(R Z5449 u91 91),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u45 Z2393 45),(R Z6868 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3540,(R Z7781 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z1034,Z4803,Z1034,Z1034⟩,⟨Z1847,(R Z5575 u107 107),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7029,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3718⟩⟩,⟨⟨⟨Z261,Z4042,Z261,Z261⟩,⟨(R u120 Z1242 120),(R Z5103 u91 91),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2067,(R Z5738 u107 107),Z2067,Z2067⟩,⟨Z2946,Z7581,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z500 76),Z4362,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1471 29),Z5335,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2256 60),Z6795,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u120 Z3304 120),Z7705,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z953,Z4615,Z953,Z953⟩,⟨Z1736,Z5479,Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z6953,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3577,Z7815,Z3577,Z3577⟩⟩,⟨⟨Z1095,Z4827,Z1095,Z1095⟩,⟨Z1863,Z5610,Z1863,Z1863⟩,⟨(R u120 Z2673 120),Z7246,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1144,(R Z4853 u107 107),Z1144,Z1144⟩,⟨Z1945,(R (R Z5655 u91 91) u103 103),Z1945,Z1945⟩,⟨Z2785,Z7506,Z2785,Z2785⟩⟩,⟨⟨Z293,(R Z4160 u103 103),Z293,Z293⟩,⟨Z1328,(R Z5131 u91 91),Z1328,Z1328⟩,⟨Z2151,(R Z5818 u103 103),Z2151,Z2151⟩,⟨(R Z2998 u124 124),Z7625,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4487 u91 91),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1506 29),(R Z5376 u107 107),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z6822,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,(R Z7740 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z999,(R Z4687 u107 107),Z999,Z999⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z5523 u91 91),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u49 Z2526 49),Z6979,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u71 Z1190 71),(R Z4883 u107 107),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z1974,(R (R Z5680 u91 91) u103 103),Z1974,Z1974⟩,⟨(R u120 Z2872 120),(R Z7530 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z367 16),Z4261,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1355,Z5155,Z1355,Z1355⟩,⟨Z2177,Z6349,Z2177,Z2177⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7651 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4532 u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5425 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6845,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3505,(R Z7762 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1019,Z4766,Z1019,Z1019⟩,⟨Z1829,Z5552,Z1829,Z1829⟩,⟨(R u113 Z2558 113),Z7006,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3683⟩⟩,⟨⟨⟨Z186,Z4008,Z186,Z186⟩,⟨(R Z1226 u56 56),Z5086,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2034,(R Z5717 u103 103),Z2034,Z2034⟩,⟨(R u120 Z2888 120),(R Z7556 u64 64),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4327,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u60 Z1420 60),Z5314,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2213 u11 11),Z6720,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z3208 u125 125),Z7689,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z922,Z4583,Z922,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5457,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2453 16),(R Z6877 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3546,Z7789,Z3546,Z3546⟩⟩,⟨⟨Z1038,(R Z4807 u107 107),Z1038,Z1038⟩,⟨Z1851,(R Z5589 u91 91),Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z7207,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3724⟩⟩,⟨⟨⟨Z268,Z4134,Z268,Z268⟩,⟨(R u120 Z1246 120),(R Z5107 u103 103),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2071,Z5756,Z2071,Z2071⟩,⟨(R u60 Z2959 60),Z7586,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z505,(R Z4422 u91 91),Z505,Z505⟩,⟨(R u29 Z1475 29),Z5345,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u76 Z2281 76),Z6801,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3319,(R Z7711 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z969,(R (R Z4628 u103 103) u107 107),Z969,Z969⟩,⟨Z1753,(R Z5488 u107 107),Z1753,Z1753⟩,⟨(R u113 Z2510 113),Z6959,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R Z7822 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z1108,Z4831,Z1108,Z1108⟩,⟨Z1867,(R Z5617 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z7276,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27810 ok27810)
