import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s35661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 936857584546742342) (lf 57349)) (node (lf 16174669969) (lf 1135039058432458864) (lf 9076861025044543668262) (lf 16174669969)) (node (lf 1745097) (lf 9371765736944066543656) (lf 1745097) (lf 1745097)) (node (lf 132507057856721) (lf 9372062982216054931510) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476787339) (lf 756694358199435294) (lf 127550328324104) (lf 11476787339)) (node (lf 1548467) (lf 7527091316375616405520) (lf 1153055658985029712) (lf 1548467)) (node (lf 15101305041) (lf 9150395803058917769260) (lf 15101305041) (lf 15101305041)) (node (lf 136905775440055) (lf 131955086458956) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10256777044238822162438) (lf 1116987276527599660) (lf 6125057699778824273932) (lf 10256777044238822162438)) (node (lf 8486466154191170060422) (lf 6715389548831227346974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 7379517380278345973806) (lf 6912794663) (lf 6912794663)) (node (lf 141304358969585) (lf 16844488712) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8486322024707362447522) (lf 1080971125838446656) (lf 936839987327189014) (lf 8486322024707362447522)) (node (lf 62128917192781) (lf 116558836432926) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630630988) (lf 7896107282434980642868) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3211559) (lf 17181925396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3162487) (lf 1130537660848177232) (lf 1204363)) (node (lf 1080969475229286544) (lf 8855148803294062952464) (lf 1107999865461932088) (lf 1080969475229286544)) (node (lf 1810587) (lf 9298059825442386935848) (lf 1810587) (lf 1810587)) (node (lf 16577880243) (lf 116561118134336) (lf 16577880243) (lf 16577880243))) (node (node (lf 918813498284261508) (lf 1080953531370700830) (lf 114354578456584) (lf 918813498284261508)) (node (lf 16980091053) (lf 7527172381168909221904) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 7896071249239915102252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440393785) (lf 9372062994310682837068) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1581201) (lf 1008913530592428078) (lf 8560226075896518934540) (lf 1581201)) (node (lf 13490512069) (lf 7822203200455068467230) (lf 13490512069) (lf 13490512069)) (node (lf 57731139051561) (lf 7896107279136445759534) (lf 57731139051561) (lf 57731139051561)) (node (lf 9482770506746634698944) (lf 129752774836232) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 10920940896786378424328) (lf 954875284275494988) (lf 1107994367903711254) (lf 10920940896786378424328)) (node (lf 1008921229187940496) (lf 9371909846634584522782) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104127590605) (lf 8855446060660679245876) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408193) (lf 1044925283906158628) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 1130538762238869612) (lf 4630814725)) (node (lf 134702859460773) (lf 6641602564839673528336) (lf 8707800059272789360708) (lf 134702859460773)) (node (lf 8389369941) (lf 139649252048936) (lf 8389369941) (lf 8389369941)) (node (lf 139104933028069) (lf 9298167925027583557696) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 783713206245908618) (lf 918826688060915747) (lf 140750776483848) (lf 783713206245908618)) (node (lf 565315) (lf 131951059927056) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 9298077842039919706156) (lf 1876069) (lf 1876069)) (node (lf 16712114409) (lf 136355548954736) (lf 16712114409) (lf 16712114409))) (node (node (lf 88255274414894044026257412) (lf 1116991671687872547) (lf 747675607227482126) (lf 88255274414894044026257412)) (node (lf 44535388872717) (lf 9297969747952281223198) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 8855392014166615818286) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178761) (lf 1130517865075179532) (lf 3178761) (lf 3178761))) (node (node (lf 1351139264859242508) (lf 15033172003) (lf 1062939679261130788) (lf 1351139264859242508)) (node (lf 12544200348022960848916) (lf 94569274638376) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140203907735787) (lf 7896107283534492270646) (lf 140203907735787) (lf 140203907735787)) (node (lf 3293511) (lf 1130537658029604902) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 900827137522073616) (lf 1062926485121237000) (lf 13355835527)) (node (lf 16510279846) (lf 9150368766067990708240) (lf 9003056051943247773766) (lf 16510279846)) (node (lf 15101321431) (lf 6715398563727063498796) (lf 15101321431) (lf 15101321431)) (node (lf 69827109511283) (lf 136352864600136) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1187981) (lf 878300894926897196) (lf 140753863868424) (lf 1187981)) (node (lf 112713432342661) (lf 6346436652957855711262) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 9150593961442522431532) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513899808129212) (lf 8855446079352376918102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 30239724216359) (lf 1080971125167358006) (lf 1153049057485979662) (lf 30239724216359)) (node (lf 114912724033677) (lf 9150449838557864919070) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 100067638165556) (lf 16040960235) (lf 16040960235)) (node (lf 3211543) (lf 140747891392526) (lf 3211543) (lf 3211543))) (node (node (lf 11745419407) (lf 1008922875703066708) (lf 1153055656032239652) (lf 11745419407)) (node (lf 16577650887) (lf 7379508369780556333096) (lf 16577650887) (lf 16577650887)) (node (lf 62129856913489) (lf 139650191573046) (lf 62129856913489) (lf 62129856913489)) (node (lf 3408225) (lf 17181139000) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286727) (lf 3211631) (lf 1062958374113345606) (lf 286727)) (node (lf 12953428113) (lf 1144050657881211000) (lf 891820483057057848) (lf 12953428113)) (node (lf 2040009) (lf 7822284270745919422504) (lf 2040009) (lf 2040009)) (node (lf 16175177937) (lf 7822320312737077985344) (lf 16175177937) (lf 16175177937))) (node (node (lf 1140957195) (lf 878297595452440606) (lf 936838887815544840) (lf 1140957195)) (node (lf 1466539) (lf 9150404794865009737744) (lf 1153056760107286632) (lf 1466539)) (node (lf 17248821457) (lf 7379517379178834346028) (lf 17248821457) (lf 17248821457)) (node (lf 140204310323415) (lf 8855392030659290234956) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269899) (lf 1144008874291871788) (lf 1153011673955860492) (lf 1269899)) (node (lf 57729259987013) (lf 7822194193255813709854) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 7896026214343152943150) (lf 15638257831) (lf 15638257831)) (node (lf 141304358904001) (lf 91269867290632) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1384489) (lf 918844288233209928) (lf 140748628738070) (lf 1384489)) (node (lf 53331750363153) (lf 136350046027806) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091627) (lf 9371846808334429126708) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326247) (lf 138001997414422) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1062977065811017832) (lf 1597587)) (node (lf 12282388627) (lf 6346436645261274316816) (lf 1099008059235991608) (lf 12282388627)) (node (lf 1826971) (lf 7896125290236420390952) (lf 1826971) (lf 1826971)) (node (lf 66528306159669) (lf 136352327729216) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 918828891648401540) (lf 1135014319085289502) (lf 17180327944) (lf 918828891648401540)) (node (lf 532511) (lf 9298059812248247402512) (lf 532511) (lf 532511)) (node (lf 1876163) (lf 9298023798844391161900) (lf 1876163) (lf 1876163)) (node (lf 13872496543863466164280) (lf 136353669906516) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 123158188507280) (lf 1144021519413788718) (lf 1153049057351761932) (lf 123158188507280)) (node (lf 15638012103) (lf 9150368773764572102686) (lf 15638012103) (lf 15638012103)) (node (lf 66527500509225) (lf 8265060175009817395246) (lf 66527500509225) (lf 66527500509225)) (node (lf 3187075) (lf 138005084798984) (lf 3187075) (lf 3187075))) (node (node (lf 15637749925) (lf 1080976071694614604) (lf 1107999865461932054) (lf 15637749925)) (node (lf 8855446076609772716176) (lf 9371954882630858309662) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9298240007368016167116) (lf 9150666023434607001652) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522881) (lf 140748495478820) (lf 3522881) (lf 3522881)))) (node (node (node (lf 107763146522757) (lf 756694357259911184) (lf 1130538762373087342) (lf 107763146522757)) (node (lf 134152566751396) (lf 7527046280379342618640) (lf 8707908145663846449220) (lf 134152566751396)) (node (lf 1024093) (lf 9298113868637915480104) (lf 1024093) (lf 1024093)) (node (lf 136905641074869) (lf 9298276011418640646208) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9346855575561) (lf 13087604776) (lf 1098992666072973320) (lf 9346855575561)) (node (lf 1614019) (lf 8265096187314162008080) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 123156845821996) (lf 7047258149) (lf 7047258149)) (node (lf 2089211) (lf 139654620758136) (lf 2089211) (lf 2089211))) (node (node (lf 125906229469349) (lf 1144021519816441908) (lf 882783596854050830) (lf 125906229469349)) (node (lf 100344237589254090412032012) (lf 7527091324072197799966) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 8265105211006091182126) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326217) (lf 1130533258238197772) (lf 3326217) (lf 3326217))) (node (node (lf 11611185293) (lf 16107462768) (lf 1153030367264423972) (lf 11611185293)) (node (lf 14832804037) (lf 9150359772062875484200) (lf 14832804037) (lf 14832804037)) (node (lf 140203907735727) (lf 9371846809433940754486) (lf 140203907735727) (lf 140203907735727)) (node (lf 3440973) (lf 107762541953080) (lf 3440973) (lf 3440973)))) (node (node (node (lf 40133315338247) (lf 13087408144) (lf 936826793187459080) (lf 40133315338247)) (node (lf 66524279136309) (lf 7084360451406527102992) (lf 1153051260267364422) (lf 66524279136309)) (node (lf 14967038111) (lf 8264925065921484406828) (lf 14967038111) (lf 14967038111)) (node (lf 66528440148023) (lf 8855392028460266979400) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1204243) (lf 878307491996762156) (lf 6124958620587021942796) (lf 1204243)) (node (lf 8412670172896167502018) (lf 7379454321087469649950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 9372026947921477763116) (lf 15369543845) (lf 15369543845)) (node (lf 141304358953199) (lf 9150666047623862812768) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811120682653817520134) (lf 1144014371850010678) (lf 114354578456596) (lf 88859811120682653817520134)) (node (lf 121509793800333) (lf 109961766567966) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 8855256909476329340980) (lf 15772246187) (lf 15772246187)) (node (lf 3391773) (lf 137999849668628) (lf 3391773) (lf 3391773))) (node (node (lf 131403384971407) (lf 1135023667417153620) (lf 140748628885542) (lf 131403384971407)) (node (lf 16711868629) (lf 8855247895680004816936) (lf 16711868629) (lf 16711868629)) (node (lf 1657386792662138960) (lf 9298113876334496874550) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3514795) (lf 936856485035114564) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1130538759688732742) (lf 1138821)) (node (lf 16174817449) (lf 6346391609265000529936) (lf 936857579513495608) (lf 16174817449)) (node (lf 778323) (lf 9371810772940340330536) (lf 778323) (lf 778323)) (node (lf 17248952529) (lf 9371846814931498893376) (lf 17248952529) (lf 17248952529))) (node (node (lf 5167521805) (lf 864780749256523806) (lf 91263223513096) (lf 5167521805)) (node (lf 2056363) (lf 7527136352371890192400) (lf 1153056760375722092) (lf 2056363)) (node (lf 843877) (lf 7896026213243641315372) (lf 843877) (lf 843877)) (node (lf 9372063017957968363734) (lf 8855401037858544992332) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1302559) (lf 878301994572759086) (lf 882782497342423052) (lf 1302559)) (node (lf 57729259986953) (lf 9150359766565317345310) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 9297978763947629002798) (lf 16577781959) (lf 16577781959)) (node (lf 141304224751809) (lf 107762541953032) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 31338833174537) (lf 1008916278633300040) (lf 891820483057057814) (lf 31338833174537)) (node (lf 132505178579145) (lf 8265096195010743402526) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127639725) (lf 123157382692916) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506477) (lf 138004682096662) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1130537662458789992) (lf 1409359877)) (node (lf 31339638464533) (lf 7379454313390888255504) (lf 140753863868472) (lf 31339638464533)) (node (lf 2056395) (lf 9298077839840896450600) (lf 2056395) (lf 2056395)) (node (lf 66528306044981) (lf 8855392024062220468288) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9961376916589078724614) (lf 878296496611885096) (lf 1062957271447273480) (lf 9961376916589078724614)) (node (lf 1040439) (lf 8265060158517142978576) (lf 1040439) (lf 1040439)) (node (lf 1892547) (lf 8855337969871575646252) (lf 1892547) (lf 1892547)) (node (lf 141303956300021) (lf 131955757547606) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1368227) (lf 918833290969448500) (lf 78069083848718) (lf 1368227)) (node (lf 15638077641) (lf 7084360459103108497438) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 116559910174766) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3285391) (lf 698136016963354636) (lf 3285391) (lf 3285391))) (node (node (lf 15772000427) (lf 1135019269370642508) (lf 140753863868438) (lf 15772000427)) (node (lf 14295916691) (lf 9298275992726942973982) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 7527136373262611120182) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3227973) (lf 1130511269750145062) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 783715955024183312) (lf 140754334695542) (lf 2617319431)) (node (lf 31339772698647) (lf 8855211853688846254096) (lf 1153052359644790852) (lf 31339772698647)) (node (lf 14832804045) (lf 9150593959243499175976) (lf 14832804045) (lf 14832804045)) (node (lf 134705544077493) (lf 8855355999663247949896) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1224988445433233416) (lf 1080956280485314600) (lf 1099005860212703240) (lf 1224988445433233416)) (node (lf 1613893) (lf 9371900831738748370960) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8265096202707324796972) (lf 7852564549) (lf 7852564549)) (node (lf 1711436585663037532) (lf 8855446078252865290324) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 125905692565637) (lf 12215148598) (lf 1107963581578018830) (lf 125905692565637)) (node (lf 114912724082885) (lf 8855256897381701435422) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 9150593962542034059310) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244303) (lf 140754333827084) (lf 3244303) (lf 3244303))) (node (node (lf 130303739076749) (lf 16644595832) (lf 9002947946860493013028) (lf 130303739076749)) (node (lf 1761367) (lf 7379481348182792060968) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017710) (lf 8855355989767643299894) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3391829) (lf 138002668585016) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740061023700435124228) (lf 1116982327450206224) (lf 140747017928712) (lf 9740061023700435124228)) (node (lf 35737953542185) (lf 7822230214356251344912) (lf 9003056057440805912656) (lf 35737953542185)) (node (lf 1585320401457348688) (lf 7084360466799689891884) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 113038991888536552793096246) (lf 9150593976835685220424) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5704425491) (lf 11544059948) (lf 8559928838321111941132) (lf 5704425491)) (node (lf 8412670172895966150788) (lf 7895963155152276619294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 7527082325669036064814) (lf 7986815079) (lf 7986815079)) (node (lf 1153061709118619886) (lf 9372063005305799114848) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 127005338443943) (lf 918841539252813888) (lf 1098992666072973332) (lf 127005338443943)) (node (lf 8707800064226900869260) (lf 9298059819944828796958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722712109) (lf 7379562419573154644020) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522845) (lf 138002668584980) (lf 3522845) (lf 3522845))) (node (node (lf 12953444525) (lf 1135024764781297750) (lf 8560226090190170095654) (lf 12953444525)) (node (lf 1843415) (lf 7527091329569755938856) (lf 1843415) (lf 1843415)) (node (lf 16175194349) (lf 8855446061760190873654) (lf 16175194349) (lf 16175194349)) (node (lf 3309923) (lf 1062957274601717828) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1130531063778312272) (lf 1138823)) (node (lf 1080969475363537064) (lf 7379409277394614468624) (lf 1044949469739221048) (lf 1080969475363537064)) (node (lf 1827037) (lf 7896107275837910876200) (lf 1827037) (lf 1827037)) (node (lf 16577896691) (lf 8855355995265201438784) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000834017446539126980612) (lf 10603749406) (lf 1062940778772611080) (lf 81000834017446539126980612)) (node (lf 12953559213) (lf 8855301925681393827856) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 7379562415175108132908) (lf 843843) (lf 843843)) (node (lf 9372063017957162926262) (lf 9371954907919625748556) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1581215) (lf 13087653934) (lf 140746884055052) (lf 1581215)) (node (lf 57729796874249) (lf 7084333437505344225310) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 8265006131814288850990) (lf 1908841) (lf 1908841)) (node (lf 141303956250817) (lf 114359611817992) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 57728185999397) (lf 1144024269602144328) (lf 1044943972181000214) (lf 57728185999397)) (node (lf 132505178579089) (lf 8265105202209998159902) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057823917) (lf 8265096207105371308084) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211577) (lf 747687708499165220) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 1071986464089030764) (lf 2483134469)) (node (lf 1387172460663054372) (lf 8855193839290336739344) (lf 9002902928456405270596) (lf 1387172460663054372)) (node (lf 6510321749) (lf 123156577386536) (lf 6510321749) (lf 6510321749)) (node (lf 139104933028083) (lf 8855401031261475225664) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 96217938911367) (lf 819747502097350696) (lf 936857579513495560) (lf 96217938911367)) (node (lf 1581121) (lf 9371864802941729341456) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 112161729380396) (lf 1925283) (lf 1925283)) (node (lf 17249018103) (lf 131956428636256) (lf 17249018103) (lf 17249018103))) (node (node (lf 29140078370853) (lf 1008905283517022260) (lf 140747017994254) (lf 29140078370853)) (node (lf 13758980235) (lf 7896017198347805163550) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 136351119769646) (lf 132506789404873) (lf 132506789404873)) (node (lf 3449251) (lf 882790748511567884) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 14227767363) (lf 8707610890496253411364) (lf 1417261)) (node (lf 8929188018558074372242) (lf 6715389554328785485864) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 8855301946572114755638) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162439) (lf 1130531060959739942) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 819734301515366416) (lf 76969572139016) (lf 2617434119)) (node (lf 135801968418983) (lf 6641611572038928285712) (lf 8781587036667273412678) (lf 135801968418983)) (node (lf 1826911) (lf 9372026945722454507560) (lf 1826911) (lf 1826911)) (node (lf 9150688575524852891828) (lf 116561655005256) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9731956877) (lf 1144006675268616232) (lf 1099008059235991560) (lf 9731956877)) (node (lf 97926681115941660810297348) (lf 9372026932528314974224) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 8265105209906579554348) (lf 16443580645) (lf 16443580645)) (node (lf 141304224719085) (lf 9150666041026793046100) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412490009117514285188) (lf 954870335600754742) (lf 8707800029585975410702) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 105563719991326) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 9372026949020989390894) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195157) (lf 1044920335231418382) (lf 3195157) (lf 3195157))) (node (node (lf 61026049777679) (lf 17046986878) (lf 1153049058962374692) (lf 61026049777679)) (node (lf 12618104422856248672326) (lf 9150368779262130241576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1144045712696983726) (lf 123157516910646) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3359067) (lf 138004547862584) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205152083120300038) (lf 1135014318145765392) (lf 91262015422472) (lf 9740205152083120300038)) (node (lf 11511056563710617616424) (lf 9297969740255699828752) (lf 9076861048134287851600) (lf 11511056563710617616424)) (node (lf 193520556818512) (lf 7822230229749414133804) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204444672231) (lf 9372081006510169096264) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 47830836371475) (lf 1008900885470511148) (lf 738667307118788620) (lf 47830836371475)) (node (lf 98531217821732469624815622) (lf 9297915704756752678942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 9150395804158429397038) (lf 7449927751) (lf 7449927751)) (node (lf 141304359002361) (lf 85221546491912) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 100617059360903) (lf 13087801408) (lf 891802890870751254) (lf 100617059360903)) (node (lf 1712209) (lf 8265060166213724373022) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 9150449850652492824628) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260709) (lf 138004547862548) (lf 3260709) (lf 3260709))) (node (node (lf 11745435793) (lf 1117015865977405536) (lf 9076734924254977064998) (lf 11745435793)) (node (lf 15101239497) (lf 8264961092519480180776) (lf 15101239497) (lf 15101239497)) (node (lf 141303419363537) (lf 9150666024534118629430) (lf 141303419363537) (lf 141303419363537)) (node (lf 3228009) (lf 1130537660042870852) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 1130517868967493702) (lf 90117)) (node (lf 12953428137) (lf 1135039060579942512) (lf 1153051258119880742) (lf 12953428137)) (node (lf 2040021) (lf 7379562412976084877352) (lf 2040021) (lf 2040021)) (node (lf 16175177961) (lf 9372080996614564446262) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624270987) (lf 878294296917508126) (lf 129749620015112) (lf 13624270987)) (node (lf 1548459) (lf 100065222246416) (lf 1153056758496673872) (lf 1548459)) (node (lf 17248821469) (lf 9297969755648862617644) (lf 17248821469) (lf 17248821469)) (node (lf 136905775308983) (lf 136353133035596) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256777044239291965446) (lf 1116999921515298860) (lf 7674584201973245181964) (lf 10256777044239291965446)) (node (lf 1035945575395639430) (lf 7379472335485979164702) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 7527091332868290822190) (lf 16040927463) (lf 16040927463)) (node (lf 141304358969569) (lf 16844505096) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8486285992611741450374) (lf 1135014321366990912) (lf 1044926379994693654) (lf 8486285992611741450374)) (node (lf 53331750395921) (lf 117658348077086) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016382146554406048989228) (lf 8265042163909842763828) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3227943) (lf 137999849668630) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3252619) (lf 1130538760359821392) (lf 1335435)) (node (lf 12282405043) (lf 9150296708473952649232) (lf 140751447654456) (lf 12282405043)) (node (lf 1827027) (lf 9371846801737359360040) (lf 1827027) (lf 1827027)) (node (lf 16309182643) (lf 117660629778496) (lf 16309182643) (lf 16309182643))) (node (node (lf 7527046280383705464964) (lf 1080971123556745246) (lf 127550328602632) (lf 7527046280383705464964)) (node (lf 1135012671898681516) (lf 109960827043856) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 8265006130714777223212) (lf 1892581) (lf 1892581)) (node (lf 66528440295481) (lf 117661971955796) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1843345) (lf 1080971124630487086) (lf 8707800028486463782924) (lf 1843345)) (node (lf 128106595147973) (lf 7895990176750040891422) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 9150485876150976970798) (lf 66528037642313) (lf 66528037642313)) (node (lf 9482770504547611443392) (lf 138004547862536) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 11342766245) (lf 963882483530252364) (lf 140750776483862) (lf 11342766245)) (node (lf 1080978823225868432) (lf 8855446048566051340318) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 139104127590573) (lf 9150593965840568942644) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440961) (lf 1130531060825522212) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 140753327317100) (lf 11074117765)) (node (lf 103366241173668) (lf 6715389541134645952528) (lf 9002947964452679057476) (lf 103366241173668)) (node (lf 761941) (lf 8265096200508301541416) (lf 761941) (lf 761941)) (node (lf 139104933028053) (lf 9371954901322555981888) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 783713206245908614) (lf 918826693899681832) (lf 1044949469739221000) (lf 783713206245908614)) (node (lf 581699) (lf 136349106503696) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 9371864818334892130348) (lf 7315726437) (lf 7315726437)) (node (lf 17249018089) (lf 138554572243056) (lf 17249018089) (lf 17249018089))) (node (node (lf 99517413531813) (lf 1116991674574110772) (lf 7674593210272011567118) (lf 99517413531813)) (node (lf 59928820162573) (lf 9371756724247253647390) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803301) (lf 9150539919346505515054) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211529) (lf 1044920335097200652) (lf 3211529) (lf 3211529))) (node (node (lf 11611234469) (lf 15033720928) (lf 140748494667812) (lf 11611234469)) (node (lf 12544308438262509879316) (lf 7822194198753371848744) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192090799) (lf 8855337975369133785142) (lf 132507192090799) (lf 132507192090799)) (node (lf 3342663) (lf 1130538757541249062) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 918841536031588368) (lf 140746883694600) (lf 13356032135)) (node (lf 135252212596902) (lf 9297942718657935556624) (lf 9076843028238220197958) (lf 135252212596902)) (node (lf 17114603743) (lf 7379481350381815316524) (lf 17114603743) (lf 17114603743)) (node (lf 66528440377431) (lf 138551887888456) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 14026940557) (lf 819749701120606252) (lf 140753998102536) (lf 14026940557)) (node (lf 125908377215173) (lf 6641584558137745408030) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 9298167914032467279916) (lf 15906676901) (lf 15906676901)) (node (lf 9335178535360133824700) (lf 9150593984532266614870) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88858040197222780681601030) (lf 1116992774085738550) (lf 9076861011850404134926) (lf 88858040197222780681601030)) (node (lf 130306960662733) (lf 9298023791147809767454) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 7822239241346715402292) (lf 15906726091) (lf 15906726091)) (node (lf 3277079) (lf 140754333843470) (lf 3277079) (lf 3277079))) (node (node (lf 16040452263) (lf 1008922877850550356) (lf 936839987327336486) (lf 16040452263)) (node (lf 1108007568553951430) (lf 7527082322370501181480) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129722695761) (lf 8265096208204882935862) (lf 62129722695761) (lf 62129722695761)) (node (lf 3440993) (lf 17181925432) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 1130533262130511942) (lf 548871)) (node (lf 16174817453) (lf 1144052854756982908) (lf 936856480001851448) (lf 16174817453)) (node (lf 1117015867253227720) (lf 8265006128515753967656) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141303419314385) (lf 8265042170506912530496) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3020005387) (lf 810737553727979550) (lf 1044925280483049480) (lf 3020005387)) (node (lf 1466523) (lf 9297978747454954586128) (lf 9076870070726705397868) (lf 1466523)) (node (lf 1843409) (lf 7527091331768779194412) (lf 1843409) (lf 1843409)) (node (lf 140204310323383) (lf 9150539935839179931724) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 19059671060) (lf 1144021519279570988) (lf 747674507715854348) (lf 19059671060)) (node (lf 40136939708425) (lf 7895981169550786134046) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 8264961095818015064110) (lf 16577847527) (lf 16577847527)) (node (lf 141304358772929) (lf 137999849668616) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31338833174565) (lf 13423108168) (lf 108856349229078) (lf 31338833174565)) (node (lf 62127843385361) (lf 138549069316126) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057873101) (lf 8855355988668131672116) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457321) (lf 138004279394326) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 1130533264412213352) (lf 7158066364012550996100)) (node (lf 16308953267) (lf 6641584550441164013584) (lf 1108015258624950328) (lf 16308953267)) (node (lf 1728715) (lf 8265060171711282511912) (lf 1728715) (lf 1728715)) (node (lf 68727329415221) (lf 138551351017536) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 891820483057057800) (lf 1171471)) (node (lf 1040449) (lf 9371846788543219826704) (lf 1040449) (lf 1040449)) (node (lf 1876131) (lf 9371810775139363586092) (lf 1876131) (lf 1876131)) (node (lf 1693419988264583224) (lf 138552693194836) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 303139) (lf 819754099167117364) (lf 9076861010750892507148) (lf 303139)) (node (lf 14027399365) (lf 9297942726354516951070) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205487820872) (lf 8855355985369596788782) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195139) (lf 138005219033096) (lf 3195139) (lf 3195139))) (node (node (lf 127554691580068) (lf 1080976073842098252) (lf 140751447654422) (lf 127554691580068)) (node (lf 5839167571) (lf 9150666011339979096094) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 9298276004821570879540) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3547567) (lf 140754334023716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 878294295977984016) (lf 140754334629998) (lf 1105927)) (node (lf 1098981675319574692) (lf 94567664025616) (lf 9076843027138708570180) (lf 1098981675319574692)) (node (lf 15101305045) (lf 9371900844932887904296) (lf 15101305045) (lf 15101305045)) (node (lf 139104664461525) (lf 9372062987713613070400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361898509) (lf 954870334661230632) (lf 1107999865461932040) (lf 44531361898509)) (node (lf 1630403) (lf 8855391997673941401616) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 131952938975276) (lf 7852630117) (lf 7852630117)) (node (lf 2056435) (lf 139654889193596) (lf 2056435) (lf 2056435))) (node (node (lf 125905424130181) (lf 864791194952532022) (lf 936826793187803150) (lf 125905424130181)) (node (lf 100344827885064449117683724) (lf 100066161770526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 9150548926545760272430) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195149) (lf 1130534357749841932) (lf 3195149) (lf 3195149))) (node (node (lf 15906218149) (lf 16107044931) (lf 8560226089090658467876) (lf 15906218149)) (node (lf 16443482325) (lf 9297933724652820332584) (lf 16443482325) (lf 16443482325)) (node (lf 140203773485231) (lf 112162400469046) (lf 140203773485231) (lf 140203773485231)) (node (lf 3457357) (lf 138001863180344) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134925950983) (lf 1008895936393117712) (lf 1044913185854963720) (lf 40134925950983)) (node (lf 35737953558569) (lf 7379508356586416799760) (lf 1153056757825585222) (lf 35737953558569)) (node (lf 17114587295) (lf 8855220876281263800364) (lf 17114587295) (lf 17114587295)) (node (lf 69826975260759) (lf 9371900862525073948744) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675923) (lf 900827139401121836) (lf 639588116658765836) (lf 1543675923)) (node (lf 7822338331541218279556) (lf 7527028273677414498334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 9372062976718496792620) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358887647) (lf 9298240000213807661152) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88859811120685952352403462) (lf 1144021519950659638) (lf 891820483057057812) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 7822320294045380313118) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 9150404814656219037748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440925) (lf 16844783636) (lf 3440925) (lf 3440925))) (node (node (lf 131403384938639) (lf 1144030866671910996) (lf 7674728331454972461094) (lf 131403384938639)) (node (lf 1761493) (lf 9297969753449839362088) (lf 1761493) (lf 1761493)) (node (lf 1657386792527921232) (lf 9371900852629469298742) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3539297) (lf 1130517868833275972) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 140750777180230) (lf 1204357)) (node (lf 16174620817) (lf 6420178585559972954128) (lf 1044943972181000248) (lf 16174620817)) (node (lf 778315) (lf 7527172394363048755240) (lf 778315) (lf 778315)) (node (lf 9445818464107210014928) (lf 112163071557696) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 42334217707533) (lf 900827138461597726) (lf 891803990382395400) (lf 42334217707533)) (node (lf 2056347) (lf 105562780467216) (lf 1153056760912593012) (lf 2056347)) (node (lf 876645) (lf 8264961094718503436332) (lf 876645) (lf 876645)) (node (lf 9372063017957968363702) (lf 9371909871923351961676) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14966579343) (lf 864786796906020910) (lf 891789696731381772) (lf 14966579343)) (node (lf 57729796874309) (lf 9297933719155262193694) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 9371765740242601426990) (lf 16577781927) (lf 16577781927)) (node (lf 141304224686305) (lf 138001863180296) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 57728185999399) (lf 1080973874818842696) (lf 936856480001851414) (lf 57728185999399)) (node (lf 114912724066449) (lf 8855392005370522796062) (lf 114912724066449) (lf 114912724066449)) (node (lf 130307900154029) (lf 131953475846196) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391797) (lf 138005084798998) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 1130538761970434152) (lf 2483101701)) (node (lf 64325255864357) (lf 7527028265980833103888) (lf 140753998102584) (lf 64325255864357)) (node (lf 1663131) (lf 9371864816135868874792) (lf 1663131) (lf 1663131)) (node (lf 66528305913909) (lf 9150539929242110165056) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961448974183116652550) (lf 783718705078321192) (lf 1098986069003108360) (lf 9961448974183116652550)) (node (lf 385055) (lf 8855355968876922372112) (lf 385055) (lf 385055)) (node (lf 1892515) (lf 9150485875051465343020) (lf 1892515) (lf 1892515)) (node (lf 136905775554793) (lf 136353804124246) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1400995) (lf 918841538447507508) (lf 891790796242731022) (lf 1400995)) (node (lf 1044949476249747652) (lf 7379508364282998194206) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751488355205487591464) (lf 117659421818926) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326211) (lf 137998104690700) (lf 3326211) (lf 3326211))) (node (node (lf 11745452171) (lf 1144026466477916236) (lf 747687701855387684) (lf 11745452171)) (node (lf 16309215443) (lf 9372062969021915398174) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 105565330604086) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3260741) (lf 1130512369261789222) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 878297594512916496) (lf 639588113840177160) (lf 4764803079)) (node (lf 65424767508519) (lf 9150359758868735950864) (lf 1153055658179723332) (lf 65424767508519)) (node (lf 16980353237) (lf 9298167911833444024360) (lf 16980353237) (lf 16980353237)) (node (lf 9298276040563618513108) (lf 9150503904843137646664) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1225023080250851340) (lf 1080971124227833896) (lf 1108013059601661960) (lf 1225023080250851340)) (node (lf 46734412161093) (lf 9150593946049359642640) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 8855392013067104190508) (lf 7852564517) (lf 7852564517)) (node (lf 208915598835804) (lf 9150593983432754987092) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 125906229436549) (lf 12214362166) (lf 140747018272782) (lf 125906229436549)) (node (lf 130306155323595) (lf 9150404802561591132190) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579048063176) (lf 9298167915131978907694) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408145) (lf 85221681070094) (lf 3408145) (lf 3408145))) (node (node (lf 8707709974640019669132) (lf 16912769148) (lf 9076734923155465437220) (lf 8707709974640019669132)) (node (lf 65426781003799) (lf 95668786282536) (lf 65426781003799) (lf 65426781003799)) (node (lf 1080995317913796782) (lf 9150503894947532996662) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3424597) (lf 127553751547960) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205138888510980100) (lf 1116999919636250640) (lf 107756703088648) (lf 9740205138888510980100)) (node (lf 66524816023605) (lf 8264952072126085890064) (lf 9076843033735778336848) (lf 66524816023605)) (node (lf 1585320401457348688) (lf 7379508371979579588652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 113039213249465437307715638) (lf 9371954905720602493000) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 3556941829) (lf 11543273516) (lf 9002650696090946486284) (lf 3556941829)) (node (lf 1630279) (lf 8264898036627138740254) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 98967723868206) (lf 7047274567) (lf 7047274567)) (node (lf 1153061709118619870) (lf 9372081019704308629600) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 100616656707719) (lf 12885426211) (lf 140751447654420) (lf 100616656707719)) (node (lf 8707854109071898132620) (lf 9371846796239801221150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 105565196386356) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178789) (lf 127553751547924) (lf 3178789) (lf 3178789))) (node (node (lf 11745468561) (lf 1135024766928781398) (lf 8707800042780114944038) (lf 11745468561)) (node (lf 16711868617) (lf 100066832859176) (lf 16711868617) (lf 16711868617)) (node (lf 141303419363561) (lf 9150593966940080570422) (lf 141303419363561) (lf 141303419363561)) (node (lf 3342691) (lf 1130533261996294212) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1062963871671484496) (lf 1204359)) (node (lf 1080959579624636560) (lf 7526983229984559317008) (lf 1062963868517138488) (lf 1080959579624636560)) (node (lf 1810643) (lf 8265042157312772997160) (lf 1810643) (lf 1810643)) (node (lf 16443662547) (lf 9150503900445091135552) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835723) (lf 13087522846) (lf 140748628738056) (lf 112711552835723)) (node (lf 16980123837) (lf 9150449830861283524624) (lf 16980123837) (lf 16980123837)) (node (lf 843811) (lf 7527136367765052981292) (lf 843811) (lf 843811)) (node (lf 9372058511608756486326) (lf 9150666036628746534988) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1843359) (lf 954858784151683107) (lf 7674728317161321299980) (lf 1843359)) (node (lf 12101532530700077023300) (lf 7379481342685233922078) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129454243881) (lf 9150449847353957941294) (lf 62129454243881) (lf 62129454243881)) (node (lf 9482770506747171700960) (lf 138002668584968) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 57727112224777) (lf 13690830883) (lf 1062958370958917654) (lf 57727112224777)) (node (lf 132505178546321) (lf 8855401012569777553438) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104396091597) (lf 9371900851529957670964) (lf 139104396091597) (lf 139104396091597)) (node (lf 3277113) (lf 1130494776941264932) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 1130534364192292972) (lf 4630618117)) (node (lf 1387172460663054356) (lf 9150341744470226436112) (lf 9076689904751377694788) (lf 1387172460663054356)) (node (lf 6510321741) (lf 131952670539816) (lf 6510321741) (lf 6510321741)) (node (lf 136905641320629) (lf 9150548936441364922432) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6420178585566483398790) (lf 864783498371137576) (lf 1044943972181000200) (lf 6420178585566483398790)) (node (lf 21475369016) (lf 116557896908816) (lf 21475369016) (lf 21475369016)) (node (lf 1990851) (lf 7896125292435443646508) (lf 1990851) (lf 1990851)) (node (lf 16712130793) (lf 136354475212896) (lf 16712130793) (lf 16712130793))) (node (node (lf 88253503491431971867082756) (lf 1008913530995081268) (lf 738668407972724750) (lf 88253503491431971867082756)) (node (lf 1053954476615417994) (lf 8264952079822667284510) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404841) (lf 138550143057966) (lf 132506789404841) (lf 132506789404841)) (node (lf 3482023) (lf 1130511268005314572) (lf 3482023) (lf 3482023))) (node (node (lf 59926403915789) (lf 14228676692) (lf 1153012775078117412) (lf 59926403915789)) (node (lf 1744981) (lf 7084324435803647606824) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567834670) (lf 9150449851752004452406) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3211591) (lf 1062940781927301158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 878301992559493136) (lf 882782497342062600) (lf 4764917767)) (node (lf 12282380454) (lf 6715398548333900709904) (lf 9002947965552190685254) (lf 12282380454)) (node (lf 6510338135) (lf 9298275998224501112872) (lf 6510338135) (lf 6510338135)) (node (lf 9298262528114529304756) (lf 117661166649416) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9731956877) (lf 1144006672785104936) (lf 1108015258624950280) (lf 9731956877)) (node (lf 97926681115943859833552900) (lf 9298275985030361579536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 9150548925446248644652) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345131228) (lf 9372026969911710318676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526037914533249156) (lf 1008906383028650038) (lf 8781587005880947834894) (lf 8412526037914533249156)) (node (lf 130305886871693) (lf 7822284265248361283614) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579047833768) (lf 9372062977818008420398) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277077) (lf 1130531059349127182) (lf 3277077) (lf 3277077))) (node (node (lf 11745452199) (lf 17046683715) (lf 9076861023945032040484) (lf 11745452199)) (node (lf 14430134471) (lf 9297942731852075089960) (lf 14430134471) (lf 14430134471)) (node (lf 1974385) (lf 131953610063926) (lf 1974385) (lf 1974385)) (node (lf 3391835) (lf 138004682096696) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152083120300036) (lf 1143993478645309456) (lf 107756703105032) (lf 9740205152083120300036)) (node (lf 11511308765289750364200) (lf 9371756716550672252944) (lf 1153051260938453072) (lf 11511308765289750364200)) (node (lf 193520556802128) (lf 7896017206044386557996) (lf 193520556802128) (lf 193520556802128)) (node (lf 140204444672215) (lf 116561923440716) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256632915856606773254) (lf 1008913530458210348) (lf 76969572204556) (lf 10256632915856606773254)) (node (lf 1035945575462789314) (lf 9371702681051725103134) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 9297969756748374245422) (lf 7449927719) (lf 7449927719)) (node (lf 141304359002353) (lf 137998104625160) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 127005875364007) (lf 1008911880586788928) (lf 936838887815544854) (lf 127005875364007)) (node (lf 53331750395977) (lf 8855355976573503766558) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930605) (lf 9298023803242437673012) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309861) (lf 138004682096660) (lf 3309861) (lf 3309861))) (node (node (lf 16174669993) (lf 1135030262339436640) (lf 1153035864956862502) (lf 16174669993)) (node (lf 16711950549) (lf 8855256902879259574312) (lf 16711950549) (lf 16711950549)) (node (lf 17248952559) (lf 9298239977124063477814) (lf 17248952559) (lf 17248952559)) (node (lf 3260777) (lf 1130538759554515012) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 1044943975603830854) (lf 155653)) (node (lf 11611218065) (lf 1144046257687216240) (lf 1153052357631524902) (lf 11611218065)) (node (lf 1843401) (lf 7527136365566029725736) (lf 1843401) (lf 1843401)) (node (lf 141303419347153) (lf 7527172407557188288576) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7453250302387237781643) (lf 878296495940796446) (lf 747687700647411720) (lf 7453250302387237781643)) (node (lf 1548443) (lf 7822239221555506102288) (lf 9076861061328427384936) (lf 1548443)) (node (lf 1843421) (lf 9371756731943835041836) (lf 1843421) (lf 1843421)) (node (lf 140204310421719) (lf 139651667968076) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302683) (lf 1135001675037114412) (lf 8560027917512914272268) (lf 1302683)) (node (lf 1646665) (lf 7527046288075924013086) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 100067235512366) (lf 16577798375) (lf 16577798375)) (node (lf 141304358969537) (lf 90170355646472) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8486322021408760414342) (lf 1144019869408149568) (lf 1098969576328445974) (lf 8486322021408760414342)) (node (lf 62127843418129) (lf 123155906297886) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623630434348) (lf 8855337974269622157364) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3260711) (lf 16844783638) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3277175) (lf 140751448268880) (lf 1597579)) (node (lf 12148170899) (lf 9297870661063897497616) (lf 1062977062656868408) (lf 12148170899)) (node (lf 1827019) (lf 112161460944936) (lf 1827019) (lf 1827019)) (node (lf 9224480056519836713138) (lf 123158187999296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891648401546) (lf 1116982328389730334) (lf 129749620293640) (lf 918828891648401546)) (node (lf 532535) (lf 8855337954478412857360) (lf 532535) (lf 532535)) (node (lf 1925349) (lf 8855301941074556616748) (lf 1925349) (lf 1925349)) (node (lf 66528306077753) (lf 123159530176596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1843393) (lf 1135014320159031342) (lf 9002947933666353479692) (lf 1843393)) (node (lf 14027399367) (lf 8264925058224903012382) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642281) (lf 9371846805035894243374) (lf 66528037642281) (lf 66528037642281)) (node (lf 9482761497348356702400) (lf 130852286480392) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 128104447402149) (lf 1008918477656555596) (lf 1044949469739221014) (lf 128104447402149)) (node (lf 1080987069898653840) (lf 9150593953745941037086) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 130307497500845) (lf 9298167918430513791028) (lf 130307497500845) (lf 130307497500845)) (node (lf 3473729) (lf 1062939682415673380) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 734173610343907344) (lf 140754334613612) (lf 13221601413)) (node (lf 1098981675319574692) (lf 7084324422609508073488) (lf 9076734940747651481668) (lf 1098981675319574692)) (node (lf 8389369933) (lf 8855392010868080934952) (lf 8389369933) (lf 8389369933)) (node (lf 139104933028021) (lf 9150666030031676768320) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 783713206178758790) (lf 918841537642201128) (lf 1062963868517138440) (lf 783713206178758790)) (node (lf 614467) (lf 138548129792016) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 116559775957036) (lf 7852597349) (lf 7852597349)) (node (lf 1153058410315284712) (lf 139654083887216) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 125905692598437) (lf 1135006073083625524) (lf 9076545759876487626766) (lf 125905692598437)) (node (lf 59928551661581) (lf 7084369466302363254814) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388457) (lf 9298113871936450363438) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260681) (lf 1130531059214909452) (lf 3260681) (lf 3260681))) (node (node (lf 11611234445) (lf 15033172035) (lf 7674728330355460833316) (lf 11611234445)) (node (lf 14295916741) (lf 7895981175048344272936) (lf 14295916741) (lf 14295916741)) (node (lf 140203907735783) (lf 9150485880549023481910) (lf 140203907735783) (lf 140203907735783)) (node (lf 3457353) (lf 140748629696550) (lf 3457353) (lf 3457353)))) (node (node (node (lf 108862792384647) (lf 10939924496) (lf 738668406630367240) (lf 108862792384647)) (node (lf 35737953558581) (lf 9371729694952907980816) (lf 1153049061244076102) (lf 35737953558581)) (node (lf 15101321375) (lf 95669054717996) (lf 15101321375) (lf 15101321375)) (node (lf 69827109511255) (lf 139651399532616) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14026940557) (lf 878301994438541356) (lf 639588114377064460) (lf 14026940557)) (node (lf 125908377247941) (lf 6715371534432717832222) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 9371954890327439704108) (lf 16443547845) (lf 16443547845)) (node (lf 2089087) (lf 9150666042126304673878) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952419553314) (lf 1135007172595253302) (lf 936838887815544852) (lf 88859811120685952419553314)) (node (lf 130306155323533) (lf 9371810767442782191646) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 7896026217641687826484) (lf 16040943819) (lf 16040943819)) (node (lf 3293463) (lf 16844505108) (lf 3293463) (lf 3293463))) (node (node (lf 16040452239) (lf 1080980471888609364) (lf 1044926379994841126) (lf 16040452239)) (node (lf 15101255893) (lf 7822230227550390878248) (lf 15101255893) (lf 15101255893)) (node (lf 13577312605488510992464) (lf 8855392018564662329398) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3473761) (lf 891820488761327684) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 1130534361642156102) (lf 77978150488493595035746308)) (node (lf 16174653585) (lf 1144052856904466556) (lf 1044942872669356088) (lf 16174653585)) (node (lf 778333) (lf 9150449844055423057960) (lf 778333) (lf 778333)) (node (lf 17248952553) (lf 9150485886046581620800) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140957189) (lf 819744752982736926) (lf 1062939679260966920) (lf 1140957189)) (node (lf 2056371) (lf 9371765723749927010320) (lf 9076897092324469669996) (lf 2056371)) (node (lf 2105569) (lf 100067101294636) (lf 2105569) (lf 2105569)) (node (lf 140204310192311) (lf 9371900864724097204300) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 19059671052) (lf 810743594935025710) (lf 7674593209172499939340) (lf 19059671052)) (node (lf 57729796874311) (lf 8264916051025648255006) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 8855256906177794457646) (lf 16040911047) (lf 16040911047)) (node (lf 141304224751857) (lf 10402332680) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 22542605918217) (lf 13423370312) (lf 114354578456598) (lf 22542605918217)) (node (lf 62128917192721) (lf 139648580960286) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057873069) (lf 116560312827956) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391789) (lf 129752774836246) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1071984265065775208) (lf 1089541)) (node (lf 8929043885775664726162) (lf 6715371526736136437776) (lf 140753326932024) (lf 8929043885775664726162)) (node (lf 2056403) (lf 8855355982071061905448) (lf 2056403) (lf 2056403)) (node (lf 68727597867093) (lf 139650862661696) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 25840603766799) (lf 774711497837576227) (lf 936856480001851400) (lf 25840603766799)) (node (lf 450607) (lf 112159850332176) (lf 450607) (lf 450607)) (node (lf 1925351) (lf 7527172396562072010796) (lf 1925351) (lf 1925351)) (node (lf 1693419988264484920) (lf 139652204838996) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 319523) (lf 878301994975412276) (lf 1153051256375050252) (lf 319523)) (node (lf 128107132035269) (lf 9371729702649489375262) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820840) (lf 9150503890549486485550) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3219847) (lf 17181138952) (lf 3219847) (lf 3219847))) (node (node (lf 11745468587) (lf 1117004870861127756) (lf 140753058463766) (lf 11745468587)) (node (lf 14430150867) (lf 9298239963929923944478) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 9372080995515052818484) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3178821) (lf 91269867438118) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 774708755769425936) (lf 1130538762775740532) (lf 1006706695)) (node (lf 134153036538020) (lf 7822194185559232315408) (lf 1153049061109858372) (lf 134153036538020)) (node (lf 15101305037) (lf 9150548923247225389096) (lf 15101305037) (lf 15101305037)) (node (lf 139104664461493) (lf 9372081002112122585152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361898505) (lf 1008898686447255592) (lf 140751447654408) (lf 44531361898505)) (node (lf 1663171) (lf 9150539902853831098384) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 138550008840236) (lf 7315693637) (lf 7315693637)) (node (lf 2056427) (lf 8265105231896812109908) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 878307492667850806) (lf 1044913185855307790) (lf 99517413499013)) (node (lf 100344827939109294114947084) (lf 7896026205547059920926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 9371909855430677545006) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162383) (lf 1130537656284774412) (lf 3162383) (lf 3162383))) (node (node (lf 12684992653) (lf 16107724912) (lf 8707800041680603316260) (lf 12684992653)) (node (lf 16443416773) (lf 9371720700947792756776) (lf 16443416773) (lf 16443416773)) (node (lf 140203773452463) (lf 7822338321638029361206) (lf 140203773452463) (lf 140203773452463)) (node (lf 3490125) (lf 138001997414456) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133315338245) (lf 1008913528579162128) (lf 1062927584632881160) (lf 40133315338245)) (node (lf 66524816023607) (lf 7527082309176361648144) (lf 8707908152260916215888) (lf 66524816023607)) (node (lf 1144037465621446814) (lf 9371729710346070769708) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 69826975260727) (lf 8265105225299742343240) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 115460667555987) (lf 918828892922937388) (lf 7305550241306580729868) (lf 115460667555987)) (node (lf 8412634141899923931268) (lf 92369580261406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 9372080991117006307372) (lf 1892455) (lf 1892455)) (node (lf 140204310388959) (lf 9372026976508780085344) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 100617059377319) (lf 900827140743299136) (lf 936856480001851412) (lf 100617059377319)) (node (lf 8707854109071898132676) (lf 7896107270340352737310) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 9297978767246163886132) (lf 1941613) (lf 1941613)) (node (lf 3473693) (lf 138001863180308) (lf 3473693) (lf 3473693))) (node (node (lf 1071952929991475342) (lf 1008923977362178134) (lf 7674737338654227218470) (lf 1071952929991475342)) (node (lf 15101255881) (lf 7084369471799921393704) (lf 15101255881) (lf 15101255881)) (node (lf 132507192107241) (lf 8855401025763917086774) (lf 132507192107241) (lf 132507192107241)) (node (lf 3162467) (lf 1044942876092203076) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 140754334302278) (lf 1335429)) (node (lf 16174817425) (lf 6641539514444890226704) (lf 1107994367903711288) (lf 16174817425)) (node (lf 680011) (lf 109962437656616) (lf 680011) (lf 680011)) (node (lf 1990771) (lf 7822338327135587500096) (lf 1990771) (lf 1990771))) (node (node (lf 3020005381) (lf 918841536971112478) (lf 936839987327189000) (lf 3020005381)) (node (lf 1126003272882405530) (lf 7822284257551779889168) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 942181) (lf 9297978762848117375020) (lf 942181) (lf 942181)) (node (lf 9372063017957968232630) (lf 8855446073854818779212) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 122056462254222) (lf 11678277678) (lf 936825693676175372) (lf 122056462254222)) (node (lf 44535120437257) (lf 9371720695450234617886) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 105564793733166) (lf 15503777959) (lf 15503777959)) (node (lf 141304224686273) (lf 108862053597192) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 57727112241161) (lf 1117002671837872200) (lf 1044942872669356054) (lf 57727112241161)) (node (lf 132506252353741) (lf 9150539910550412492830) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091621) (lf 136351522422836) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424565) (lf 138005219033110) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 140753058881640) (lf 4630585349)) (node (lf 64325255864341) (lf 92368640737296) (lf 7674737355146901635140) (lf 64325255864341)) (node (lf 9224371956932425629850) (lf 116559507521576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 68727329169461) (lf 9298113881832055013440) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938927759) (lf 878297596123529256) (lf 1107993268392067080) (lf 96217938927759)) (node (lf 1040431) (lf 9150503874056812068880) (lf 1040431) (lf 1040431)) (node (lf 1990891) (lf 9298059827641410191404) (lf 1990891) (lf 1990891)) (node (lf 16712130805) (lf 138552827412566) (lf 16712130805) (lf 16712130805))) (node (node (lf 1466531) (lf 12080930868) (lf 936826793187524622) (lf 1466531)) (node (lf 1663051) (lf 7527082316872943042590) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 123156980039726) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3350935) (lf 85221546852364) (lf 3350935) (lf 3350935))) (node (node (lf 15772016811) (lf 1144026468625399884) (lf 7674593222366639472676) (lf 15772016811)) (node (lf 14430134419) (lf 9372080983420424912926) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 7822284278442500816950) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 1130517866820010022) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 810727102260609040) (lf 76967156219912) (lf 2617368583)) (node (lf 65424767508503) (lf 9297933711458680799248) (lf 8560226107782356140102) (lf 65424767508503)) (node (lf 16980353229) (lf 9371954888128416448552) (lf 16980353229) (lf 16980353229)) (node (lf 9298276040563618513076) (lf 9298077857433082495048) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1225023080250851336) (lf 1116999921246863400) (lf 140753058463752) (lf 1225023080250851336)) (node (lf 97926090784102505085681668) (lf 9298167898639304491024) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 9150539918246993887276) (lf 6778560549) (lf 6778560549)) (node (lf 208915598770268) (lf 9298167936022699835476) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 6641602578041397330052) (lf 13087719478) (lf 1153029266276384782) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 9371765731446508404766) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 9371954891426951331886) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457297) (lf 1130511268139532302) (lf 3457297) (lf 3457297))) (node (node (lf 1433647) (lf 16912449603) (lf 1153035864822644772) (lf 1433647)) (node (lf 65427317907479) (lf 7822203205952626606120) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144046262788374702) (lf 9371864823832450269238) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3539285) (lf 138004279394360) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760605864921497911300) (lf 1134986279256350736) (lf 108856348934152) (lf 79791760605864921497911300)) (node (lf 66524279119913) (lf 8855247882485865283600) (lf 1153049061915164752) (lf 66524279119913)) (node (lf 193520556818524) (lf 7527082324569524437036) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204444672243) (lf 9372026963314640552008) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5704687637) (lf 13087637548) (lf 9076437672385918910476) (lf 5704687637)) (node (lf 12027664485213765386246) (lf 8855193846986918133790) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 7896017207143898185774) (lf 7047274535) (lf 7047274535)) (node (lf 1153061709118554334) (lf 9372063014101892137072) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 127005875314855) (lf 12886237248) (lf 1108015258624950292) (lf 127005875314855)) (node (lf 8707854107422429315212) (lf 112160789856286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478765) (lf 7822284277342989189172) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195173) (lf 138004279394324) (lf 3195173) (lf 3195173))) (node (node (lf 16174669997) (lf 1144031966183538774) (lf 8781587019075087368230) (lf 16174669997)) (node (lf 1761481) (lf 7822239234749645635624) (lf 1761481) (lf 1761481)) (node (lf 132507192074449) (lf 9298167919530025418806) (lf 132507192074449) (lf 132507192074449)) (node (lf 3178857) (lf 1130534361507938372) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3228021) (lf 1130533262801600592) (lf 1335431)) (node (lf 1080969475363537040) (lf 86871082516496) (lf 1071971067906097208) (lf 1080969475363537040)) (node (lf 1810635) (lf 8855337967672552390696) (lf 1810635) (lf 1810635)) (node (lf 16443662515) (lf 9298077853035035983936) (lf 16443662515) (lf 16443662515))) (node (node (lf 112711552835717) (lf 963877533244899358) (lf 107756703383560) (lf 112711552835717)) (node (lf 12685058221) (lf 9298023783451228373008) (lf 12685058221) (lf 12685058221)) (node (lf 876611) (lf 105564659515436) (lf 876611) (lf 876611)) (node (lf 2039929) (lf 9298239989218691383372) (lf 2039929) (lf 2039929))) (node (node (lf 12953313425) (lf 963865983540813870) (lf 1153029266142167052) (lf 12953313425)) (node (lf 12101532530700077006856) (lf 7527055295275178770462) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129454227529) (lf 9298023799943902789678) (lf 62129454227529) (lf 62129454227529)) (node (lf 9482770506747171700928) (lf 127553751547912) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 57728185999369) (lf 13690830915) (lf 1071965570347876374) (lf 57728185999369)) (node (lf 132506252353681) (lf 9150548917749667250206) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104396091565) (lf 8265105214304626065460) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309881) (lf 90170355810340) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 1130537662727225452) (lf 2483200005)) (node (lf 11363716797751741415444) (lf 9297915697060171284496) (lf 1153030369411907652) (lf 11363716797751741415444)) (node (lf 8389402717) (lf 136350717116456) (lf 8389402717) (lf 8389402717)) (node (lf 139104664576213) (lf 8855446067257749012544) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 711647915559436422) (lf 900812289282998307) (lf 1098987168514752520) (lf 711647915559436422)) (node (lf 1581245) (lf 117657408552976) (lf 1581245) (lf 1581245)) (node (lf 1990819) (lf 8265060173910305767468) (lf 1990819) (lf 1990819)) (node (lf 141303956283625) (lf 138553498501216) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88255274378863047984037892) (lf 1080962877555081268) (lf 7674584203072756809742) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 8855247890182446678046) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 139649654702126) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 1130512367516958732) (lf 3514795) (lf 3514795))) (node (node (lf 164929764360204) (lf 14362001475) (lf 936838887815708708) (lf 164929764360204)) (node (lf 64327135043605) (lf 7379472340983537303592) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503521126143666995246) (lf 9298023804341949300790) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3227975) (lf 1130533259983028262) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 936825693675814920) (lf 4765048839)) (node (lf 135252212596902) (lf 95667175669776) (lf 9076734941847163109446) (lf 135252212596902)) (node (lf 8523620447) (lf 9372062974519473537064) (lf 8523620447) (lf 8523620447)) (node (lf 9298276040562678857908) (lf 123158724870216) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1187983) (lf 878297596391964716) (lf 140753326931976) (lf 1187983)) (node (lf 117111747322053) (lf 9372062961325334003728) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 9371909854331165917228) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345131196) (lf 9298276022413756923988) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412526040113556504708) (lf 1008913531129298998) (lf 9002947934765865107470) (lf 8412526040113556504708)) (node (lf 121510062301381) (lf 7896071241543333707806) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052578913616040) (lf 9372080992216517935150) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326229) (lf 1062934733740933134) (lf 3326229) (lf 3326229))) (node (node (lf 11745452175) (lf 17047249022) (lf 1153051257985663012) (lf 11745452175)) (node (lf 16577650899) (lf 9371729708147047514152) (lf 16577650899) (lf 16577650899)) (node (lf 62129856946281) (lf 136351656640566) (lf 62129856946281) (lf 62129856946281)) (node (lf 3318163) (lf 138005084799032) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 1144003925214478352) (lf 108856348950536) (lf 1006739467)) (node (lf 11511308769138242404392) (lf 7084369458605781860368) (lf 9076870055333542608976) (lf 11511308769138242404392)) (node (lf 1843423) (lf 8264952087519248678956) (lf 1843423) (lf 1843423)) (node (lf 140204444672183) (lf 117661435084876) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10256777031044682629126) (lf 1080958479508570156) (lf 936825693675880460) (lf 10256777031044682629126)) (node (lf 963880284776317062) (lf 6420241643651337650206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 9371756733043346669614) (lf 7986798663) (lf 7986798663)) (node (lf 141304359002337) (lf 85221680726024) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 127005875298439) (lf 1008913531800387648) (lf 91263223513110) (lf 127005875298439)) (node (lf 62127843418185) (lf 9150503881753393463326) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722466349) (lf 9371810779537410097204) (lf 62129722466349) (lf 62129722466349)) (node (lf 3326245) (lf 138005084798996) (lf 3326245) (lf 3326245))) (node (node (lf 12953444497) (lf 1117024659922944112) (lf 8707908129171172032550) (lf 12953444497)) (node (lf 1843413) (lf 9150404808059149271080) (lf 1843413) (lf 1843413)) (node (lf 16175194321) (lf 9372026953419035902006) (lf 16175194321) (lf 16175194321)) (node (lf 3309929) (lf 140750642962500) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155655) (lf 3162479) (lf 1130531063107223622) (lf 155655)) (node (lf 16174653609) (lf 1135043458626453624) (lf 1153056755678101542) (lf 16174653609)) (node (lf 2040033) (lf 105564391079976) (lf 2040033) (lf 2040033)) (node (lf 17248952557) (lf 109964048269376) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 783715955963707422) (lf 90163711868936) (lf 1155085)) (node (lf 2056381) (lf 8855256889685120040976) (lf 1153055660595642472) (lf 2056381)) (node (lf 15101305041) (lf 7084369473998944649260) (lf 15101305041) (lf 15101305041)) (node (lf 140204310421687) (lf 8265096220299510841420) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 1135014320024813612) (lf 9002749775282748817420) (lf 1269907)) (node (lf 44535120453701) (lf 94568603549726) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 7822239238048180518958) (lf 15638257863) (lf 15638257863)) (node (lf 141304358904033) (lf 137999715434504) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8486322024707295297670) (lf 918844286085726280) (lf 1107976775717404694) (lf 8486322024707295297670)) (node (lf 62128917192777) (lf 131951999451166) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016824881924623227781164) (lf 9150485879449511854132) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3309863) (lf 138001863180310) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3342711) (lf 140754334384208) (lf 1335443)) (node (lf 16308936883) (lf 9371657637358869921808) (lf 140753058463800) (lf 16308936883)) (node (lf 2056415) (lf 7822338313941447966760) (lf 2056415) (lf 2056415)) (node (lf 2007157) (lf 131954281152576) (lf 2007157) (lf 2007157))) (node (node (lf 918828891447050372) (lf 1116999920575774750) (lf 135247849521160) (lf 918828891447050372)) (node (lf 532527) (lf 9150485859658302554128) (lf 532527) (lf 532527)) (node (lf 1990885) (lf 9150449846254446313516) (lf 1990885) (lf 1990885)) (node (lf 1693419988264583272) (lf 131955623329876) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15101075601) (lf 1144009973803499566) (lf 1153035863212032012) (lf 15101075601)) (node (lf 128107132035271) (lf 8855220868584682405918) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 112161863598126) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162371) (lf 138004682096648) (lf 3162371) (lf 3162371))) (node (node (lf 15637749927) (lf 1008918479804039244) (lf 1098992666072973334) (lf 15637749927)) (node (lf 1080987069898621072) (lf 9298167906335885885470) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 139104127393965) (lf 9371954894725486215220) (lf 139104127393965) (lf 139104127393965)) (node (lf 3506497) (lf 1130537657895387172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 878288798419763216) (lf 1130537662861443182) (lf 13221798021)) (node (lf 134153036538034) (lf 7379472327789397770256) (lf 1153035866970128452) (lf 134153036538034)) (node (lf 761933) (lf 9150539916047970631720) (lf 761933) (lf 761933)) (node (lf 136905641205941) (lf 9372026958916594040896) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 11275624488) (lf 1071971067906097160) (lf 1187857)) (node (lf 680003) (lf 139647641436176) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 117659287601196) (lf 7047258181) (lf 7047258181)) (node (lf 2072827) (lf 138555109113976) (lf 2072827) (lf 2072827))) (node (node (lf 99517145063557) (lf 1135014320561684532) (lf 1153012773601722382) (lf 99517145063557)) (node (lf 100344827939109294114947140) (lf 7379517371482252951582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 9371900848231422787630) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293449) (lf 1062934733606715404) (lf 3293449) (lf 3293449))) (node (node (lf 12684992677) (lf 15033983072) (lf 7674737337554715590692) (lf 12684992677)) (node (lf 16443416787) (lf 8264916056523206393896) (lf 16443416787) (lf 16443416787)) (node (lf 132507192058031) (lf 9298059833138968330294) (lf 132507192058031) (lf 132507192058031)) (node (lf 3391821) (lf 140754334040102) (lf 3391821) (lf 3391821)))) (node (node (node (lf 22541129293831) (lf 9664225296) (lf 78069083783176) (lf 22541129293831)) (node (lf 31339772813353) (lf 6715425569931664982032) (lf 9076861042636729712710) (lf 31339772813353)) (node (lf 17114587351) (lf 7895990184446622285868) (lf 17114587351) (lf 17114587351)) (node (lf 69827109511223) (lf 8265096218100487585864) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1712273) (lf 864785697394393132) (lf 6051171644292049518604) (lf 1712273)) (node (lf 117111747289221) (lf 7084306415907579953182) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 9150666019036560490540) (lf 16443547813) (lf 16443547813)) (node (lf 1720444884563640414) (lf 9372026971011221946454) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88859811084653856798556166) (lf 1135014320695902262) (lf 140748494503956) (lf 88859811084653856798556166)) (node (lf 130306960629957) (lf 7527172388865490616350) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 8264961099116549947444) (lf 16040943787) (lf 16040943787)) (node (lf 3326231) (lf 137999715434516) (lf 3326231) (lf 3326231))) (node (node (lf 96218744414351) (lf 1135023665269669972) (lf 1062940778772758566) (lf 96218744414351)) (node (lf 14430150857) (lf 8264952085320225423400) (lf 14430150857) (lf 14430150857)) (node (lf 1657386792662171728) (lf 9150539923744552026166) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3490145) (lf 1130512371275055172) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1130537660177088582) (lf 1106053)) (node (lf 12953395345) (lf 6198817656675055681552) (lf 140750642249784) (lf 12953395345)) (node (lf 761931) (lf 9298023796645367906344) (lf 761931) (lf 761931)) (node (lf 16175145169) (lf 9298059838636526469184) (lf 16175145169) (lf 16175145169))) (node (node (lf 3020038157) (lf 878301993499017246) (lf 140748494503944) (lf 3020038157)) (node (lf 1400987) (lf 7379562399781945344016) (lf 1153055660864077932) (lf 1400987)) (node (lf 17248821457) (lf 7822239236948668891180) (lf 17248821457) (lf 17248821457)) (node (lf 135805189939383) (lf 8265105227498765598796) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 156136825323532) (lf 819750794189783086) (lf 1153012773467504652) (lf 156136825323532)) (node (lf 44535120453641) (lf 8855211861385427648542) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 9150404811357684154414) (lf 16040911015) (lf 16040911015)) (node (lf 141304224751841) (lf 16844783624) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 57727112241189) (lf 963880284506996808) (lf 17180327958) (lf 57727112241189)) (node (lf 12396716465226405969936) (lf 7896161313535881281566) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 139104127639757) (lf 117659824472116) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457325) (lf 138004547862550) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3506553) (lf 1130534363923857512) (lf 872488965)) (node (lf 1482805) (lf 7084306408210998558736) (lf 140753461166136) (lf 1482805)) (node (lf 1728667) (lf 9150503887250951602216) (lf 1728667) (lf 1728667)) (node (lf 68727597867061) (lf 8265096213702441074752) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 25840603750411) (lf 774711505823563816) (lf 1044942872669356040) (lf 25840603750411)) (node (lf 450591) (lf 7822338300747308433424) (lf 450591) (lf 450591)) (node (lf 1990887) (lf 109962706092076) (lf 1990887) (lf 1990887)) (node (lf 1693419988130267192) (lf 123159664394326) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1351843) (lf 864790095440904244) (lf 747675606019391502) (lf 1351843)) (node (lf 15638012101) (lf 6715425577628246376478) (lf 15638012101) (lf 15638012101)) (node (lf 108807456308923179341512744) (lf 9371864819434403758126) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260675) (lf 17181925384) (lf 3260675) (lf 3260675))) (node (node (lf 11611234443) (lf 1135019267223158860) (lf 1108015258624950294) (lf 11611234443)) (node (lf 16309199059) (lf 9372026940224896368670) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368015970476) (lf 7379562420672666271798) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195205) (lf 137999849816102) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 878296495001272336) (lf 140754334679156) (lf 1543577607)) (node (lf 1499191) (lf 8264916043329066860560) (lf 9076861041537218084932) (lf 1499191)) (node (lf 16980386013) (lf 8855446054063609479208) (lf 16980386013) (lf 16980386013)) (node (lf 139104664330421) (lf 112163608428616) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361882121) (lf 1008913530189774888) (lf 1062977062656868360) (lf 44531361882121)) (node (lf 1728707) (lf 9298113855443775946768) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 139649520484396) (lf 7315693605) (lf 7315693605)) (node (lf 2072701) (lf 9371909876321398472788) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 900827140072210486) (lf 1098956382189060110) (lf 125906229502117)) (node (lf 100344827939109294114897932) (lf 8264961087021922041886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 8855446057362144362542) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211535) (lf 140747891376140) (lf 3211535) (lf 3211535))) (node (node (lf 15906218125) (lf 16643981379) (lf 8781587017975575740452) (lf 15906218125)) (node (lf 1098999269653364932) (lf 6715398561528040243240) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144046262788374758) (lf 8265060179407863906358) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3244369) (lf 114359611818040) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40134926016521) (lf 1080971122617221136) (lf 1098956382188716040) (lf 40134926016521)) (node (lf 66524279136297) (lf 98965710602256) (lf 8781695128555888640080) (lf 66524279136297)) (node (lf 1843297) (lf 6715425585324827770924) (lf 1843297) (lf 1843297)) (node (lf 69826975031351) (lf 8855446071655795523656) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3556941843) (lf 918841537910636588) (lf 7674485122781442850828) (lf 3556941843)) (node (lf 8412670170696942895236) (lf 7822176178857304195102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 6715425586424339398702) (lf 7449944167) (lf 7449944167)) (node (lf 9445881521099734106334) (lf 9298276029010826690656) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 96218610196615) (lf 918839888039215168) (lf 936857579513495572) (lf 96218610196615)) (node (lf 8117504253868195217548) (lf 8855337962174994251806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930667) (lf 9371765743541136310324) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490077) (lf 138001997414420) (lf 3490077) (lf 3490077))) (node (node (lf 11745468585) (lf 1080981571400237142) (lf 1153030367398641702) (lf 11745468585)) (node (lf 16711950551) (lf 7379517376979811090472) (lf 16711950551) (lf 16711950551)) (node (lf 132507192107217) (lf 9298122883533751631926) (lf 132507192107217) (lf 132507192107217)) (node (lf 3195235) (lf 1130531062973005892) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1044949473161969744) (lf 1597573)) (node (lf 864786797510852752) (lf 7084261372214724771856) (lf 140750776483896) (lf 864786797510852752)) (node (lf 1558297154291384394) (lf 7822320299542938452008) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 7986913395) (lf 8265060184905422045248) (lf 7986913395) (lf 7986913395))) (node (node (lf 5167751181) (lf 10940039198) (lf 1044926379994693640) (lf 5167751181)) (node (lf 12953559221) (lf 8265006115321614434320) (lf 12953559221) (lf 12953559221)) (node (lf 827427) (lf 9371765739143089799212) (lf 827427) (lf 827427)) (node (lf 9150697582724241866934) (lf 9150593979034708475980) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1302673) (lf 11677491246) (lf 1044912086343680012) (lf 1302673)) (node (lf 57729259970569) (lf 6715398556030482104350) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 7822284274044454305838) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224555201) (lf 138001997414408) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 31338833158153) (lf 1135017070347386952) (lf 936857579513495574) (lf 31338833158153)) (node (lf 123709085556881) (lf 9371900839435329765406) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057823949) (lf 139650057355316) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178809) (lf 17181925398) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 140754334580840) (lf 1409392645)) (node (lf 64324987297813) (lf 7822176171160722800656) (lf 8560181070686570725444) (lf 64324987297813)) (node (lf 1810525) (lf 117659019165736) (lf 1810525) (lf 1810525)) (node (lf 112434528969722038816768052) (lf 9371900858127027437632) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 96217938911371) (lf 810740302842593320) (lf 140750642249736) (lf 96217938911371)) (node (lf 1040415) (lf 9298077826646756917264) (lf 1040415) (lf 1040415)) (node (lf 1925315) (lf 9371846803936382615596) (lf 1925315) (lf 1925315)) (node (lf 141303956300009) (lf 139652339056726) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351717) (lf 13087703092) (lf 1107963581577740302) (lf 1351717)) (node (lf 15772262603) (lf 98966650126366) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 131953073193006) (lf 136905372803303) (lf 136905372803303)) (node (lf 3416479) (lf 137998104985612) (lf 3416479) (lf 3416479))) (node (node (lf 8633859947400709554314) (lf 14228414548) (lf 8560036937906308562980) (lf 8633859947400709554314)) (node (lf 16309182611) (lf 6641602578033813061672) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574827) (lf 8265006136212335362102) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342661) (lf 1044926383417786406) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 819744752043212816) (lf 747674506507681800) (lf 4764852231)) (node (lf 65424633159703) (lf 9371720687753653223440) (lf 8707800060372300988486) (lf 65424633159703)) (node (lf 1135030266232471756) (lf 9150666016837537234984) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9298276040563618382004) (lf 9371864833728054919240) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1225023080250834952) (lf 1135014319756378152) (lf 1071986461069115400) (lf 1225023080250834952)) (node (lf 97926681079912863791333380) (lf 9298239956233342550032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 9298113870836938735660) (lf 15906709733) (lf 15906709733)) (node (lf 1711436585663037532) (lf 9371954912317672259668) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8412526040113757855906) (lf 954863187500105782) (lf 1153030365788028942) (lf 8412526040113757855906)) (node (lf 130305886871749) (lf 7527136360068471586846) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855486620552901755048) (lf 9150666020136072118318) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522833) (lf 936833944174329870) (lf 3522833) (lf 3522833))) (node (node (lf 3154436111) (lf 16913031292) (lf 8707908128071660404772) (lf 3154436111)) (node (lf 65426780905495) (lf 8264925063722461151272) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144046262788341934) (lf 117659958689846) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3359063) (lf 129752774836280) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205152082650513412) (lf 1134996725959720976) (lf 114354578161672) (lf 9740205152082650513412)) (node (lf 66524816023593) (lf 9150395787665754980368) (lf 9003074071839315427408) (lf 66524816023593)) (node (lf 1585320401457348688) (lf 98967589650476) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775538359) (lf 9298276015816687157320) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10182981059645083369476) (lf 954870334929666092) (lf 1152999579327774732) (lf 10182981059645083369476)) (node (lf 12027736542807803314182) (lf 9150341752166807830558) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 8264952088618760306734) (lf 7986864231) (lf 7986864231)) (node (lf 1148555360443678942) (lf 9372081032898448162936) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 127004935774343) (lf 12885450816) (lf 140753863868436) (lf 127004935774343)) (node (lf 8707854109071898083468) (lf 7896125284738862252062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930661) (lf 8265006135112823734324) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227941) (lf 129752774836244) (lf 3227941) (lf 3227941))) (node (node (lf 12953444521) (lf 1117015863829921888) (lf 9002947947960004640806) (lf 12953444521)) (node (lf 2040023) (lf 7896026211044618059816) (lf 2040023) (lf 2040023)) (node (lf 16175194345) (lf 9371954895824997842998) (lf 16175194345) (lf 16175194345)) (node (lf 3211625) (lf 1098986071620747332) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3342709) (lf 1130534362313244752) (lf 1597575)) (node (lf 1080969475363504272) (lf 7822131135164449013776) (lf 1098992666072973368) (lf 1080969475363504272)) (node (lf 2056413) (lf 9150485872852442087464) (lf 2056413) (lf 2056413)) (node (lf 16577880275) (lf 9371864829330008408128) (lf 16577880275) (lf 16577880275))) (node (node (lf 774698310208405636) (lf 1008913529518686238) (lf 108856349229064) (lf 774698310208405636)) (node (lf 16980091061) (lf 9371810759746200797200) (lf 16980091061) (lf 16980091061)) (node (lf 942147) (lf 7822284272944942678060) (lf 942147) (lf 942147)) (node (lf 66528440393833) (lf 9372026965513663807564) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15100797073) (lf 1008901984982138926) (lf 1153030365653811212) (lf 15100797073)) (node (lf 114912455614661) (lf 95668115193886) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738633) (lf 9371810776238875213870) (lf 66527500738633) (lf 66527500738633)) (node (lf 9482770506747171569856) (lf 138004279394312) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10920940896786378440740) (lf 13691805772) (lf 1098987168514752534) (lf 10920940896786378440740)) (node (lf 1080987069898653896) (lf 9298122870339612098590) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057627309) (lf 9371909858729212428340) (lf 132507057627309) (lf 132507057627309)) (node (lf 3350935) (lf 137999715598372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 1108015261108060268) (lf 4630683653)) (node (lf 134702322573477) (lf 9371702673355143708688) (lf 8560226106682844512324) (lf 134702322573477)) (node (lf 794717) (lf 138549740404776) (lf 794717) (lf 794717)) (node (lf 139104664576181) (lf 9150593972437638709312) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 783705509597364358) (lf 900827139132686376) (lf 1107994367903711240) (lf 783705509597364358)) (node (lf 2105537) (lf 123154966773776) (lf 2105537) (lf 2105537)) (node (lf 8929278100447367282850) (lf 9150503889449974857772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018101) (lf 139653010145376) (lf 17249018101) (lf 17249018101))) (node (node (lf 88255274414891845003001860) (lf 1080971125033140276) (lf 8560027918612425900046) (lf 88255274414891845003001860)) (node (lf 59928820162629) (lf 9150395795362336374814) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915945) (lf 8265096203806836424750) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 936833944040112140) (lf 3547567) (lf 3547567))) (node (node (lf 164933992292364) (lf 14362894422) (lf 1044925280483213348) (lf 164933992292364)) (node (lf 12544308438262509879364) (lf 7527046293573482151976) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13503584176538450182190) (lf 9371810780636921724982) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3260743) (lf 1130534359494672422) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 878307490117713936) (lf 1044912086343319560) (lf 11208351879)) (node (lf 16510279858) (lf 7822203192758487072784) (lf 1153035867104346182) (lf 16510279858)) (node (lf 6510338079) (lf 6641611587432091074604) (lf 6510338079) (lf 6510338079)) (node (lf 2023543) (lf 131954818023496) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 810742501865848876) (lf 140753461166088) (lf 14026940559)) (node (lf 125907840344261) (lf 9372080975723843518480) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 8855446056262632734764) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513900345000124) (lf 9372062998708729348180) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 1080963977066709046) (lf 1153035863346249742) (lf 1368103)) (node (lf 130306155323589) (lf 8855301933377975222302) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 7379517383576880857140) (lf 7449976939) (lf 7449976939)) (node (lf 3162391) (lf 1130533258372415502) (lf 3162391) (lf 3162391))) (node (node (lf 16040452267) (lf 963886881576763476) (lf 1153052357497307172) (lf 16040452267)) (node (lf 14967038151) (lf 6715425583125804515368) (lf 14967038151) (lf 14967038151)) (node (lf 62129856946257) (lf 138550679928886) (lf 62129856946257) (lf 62129856946257)) (node (lf 3375457) (lf 138005219033144) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597722763) (lf 1144021517400522768) (lf 114354578178056) (lf 9597722763)) (node (lf 11511308769138242388008) (lf 7379517363785671557136) (lf 1153052360450097232) (lf 11511308769138242388008)) (node (lf 15101321425) (lf 8855247897879028072492) (lf 15101321425) (lf 15101321425)) (node (lf 136905775440087) (lf 123158993305676) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10256777044239291965458) (lf 1080971124496269356) (lf 1044912086343385100) (lf 10256777044239291965458)) (node (lf 1035937878814244998) (lf 6641602572536254922782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 7084369475098456277038) (lf 7986798631) (lf 7986798631)) (node (lf 141304359002305) (lf 137998238859272) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6715398561535624495238) (lf 1080969474624847936) (lf 891803990382395414) (lf 6715398561535624495238)) (node (lf 44535388905489) (lf 9371864810638310735902) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792233005) (lf 109963242962996) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162407) (lf 138005219033108) (lf 3162407) (lf 3162407))) (node (node (lf 16174817455) (lf 1117024662070427760) (lf 1153049059096592422) (lf 16174817455)) (node (lf 16711852233) (lf 9297978760649094119464) (lf 16711852233) (lf 16711852233)) (node (lf 141303419347177) (lf 9298276005921082507318) (lf 141303419347177) (lf 141303419347177)) (node (lf 3342697) (lf 140754334285892) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p35661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff403b939b8fba1d1a9ccc4d90d8215628cdc12b23354e5e32982270b654e36096938ca72b04b4129819302d24d1c29953938f064e464118750a71f04b40c88167269a01da9c6c4f500b205a29c5c2cb05f54e2609680eb04a205a40808785270f202c3b1538580c20bfa126c147049309341408248a5bf018c96f538387c20bea9c0c32d09b6154a9bfc41f08321bca32ec67d0de1195e097804302a916ce32e84a70cad16be2d984a50b5d4df614386fd0de94dee2228093081e15fc0df883b0f1f20543c753798c5e18cc71a537789e614c29bac7b926ad4dce274815ca6e301fc04f536f8c321952891c09322454db61c683851cfd4dae3cf87fe827b04ac01c81bb02794da603f80a2a6cf1b24363871e8d33186432c46958d2a12bc34c5365817e06bc03f81d2a6c701fc0505361875e18929afc07f01794d7609981af00554d160299344a6b7094c0b45359803a12fa9abc50126ab0b0c17b53538586017417c535184460a529a7c1310a1e12fa9a6c5d70e812b3e5678a790c5a29c2567c62f0c662b3a9a5c0750eeb1dd49a4c8330e854d1e2eb87f4a68b0b0c17b807526871ee44188740a6830c641868f16a67f0e3451a533d9fba08c47be533b877e20e43e9c82d0fa54ce625f86cb0c3e10d299bc32f0aa54cd62818554906b0fe43924737906a1cdc415c7e108e91aae41c86ab0e731ce441546d1887a1b42987c2c105ad4c3641887b8a5e71084219836ea5bb04ac09e51a38a06154a8cec6cb2339468618b8a30a33f0b04263831305ad467630d8434a33708c4264803d027d1e5e13d877f10621e5a8ccc64f0dbd462e2348114a30f11ac37a40a5814a0044054518588a20b741b751838d92119c34686f28f4f192c31e84be881f15fc36a434f8fce1fa43d3434b8696103c1a7517d8d8e114c32186e28dc3115437051798d8e1b7c370861909be12fa396c00d0e5a1caa899c6c90cea1bcc21186248f37136c174473189ba06942ab4009819e013c0288053009a012c8be9197226645fc0f0932b23321cc48ce933723160024351879a8013013c8be8053009601448bf804d22660784995919902621cc48ce850f0306033c8cb9337001213c43cdd1a10dd2468a398c04f22fa014c067919700d2031c398918b0f36468c245933c8f371a740278053009601448bf804d2266078499591990d4a467c8d1848b06560afc308872523221b3c36c919b068a157c2ee92dc8e63013c8be8053009601448bf804d22660784995919909de033c8cb80c70012468c15f8611043d0026027917d00a6012c028917f009a44cc0f0932b2332033c8cb92f300ce01a406380090002068c8bc918b099214c43fb87fb0e5a1cc43ba879b027a09f40dc81bb05720874304919aa2fb033c027805100960b2c8be91810a2a0c0c1fa9306a2fb4ce499a869d00a2013c025930d230645f499d86a50d4646148c383e10a224c3a99ec611074d4ce699a93392677012c16582610a220f84181533980964bcc03482cb064a0bf41fb8dc4a66f17f4061533580964cce28a8325260d4cc630783270ab54cbe1f08300a65b11bc094532b826214240d381828e531e5c3cd87290e6220843fd84958ce212542985329878a0f2421a532788a20dca992c22304b91e669888798a64706e410e46f78d921bda990c2b902514c7e405879aa63b0b24097804700554c6e0ff8128890f121c1ae83a0a63313841b382e8a62f20cc3ac48079062201a98ac29702514c4e274804705d91ed63ee87b4a62320cc3ba530f8c321a5a986c3270efb141c98347358e6a1df2042c10901094c2e0ed8294a6130b2c17e530785960bfa982c0c702514bf616592fca60708fc273861d0cb54c062b085cea5ff07840d541878d92061c28785130ded4bf628a82fea5f704c40c352f98c5a1cdc41a92a0a5e70a9415692f31a2a4bcc0478067054a301c0f78c9ca5e7019c04782af055a046458f82af25e54bde1658302a5eb4b6423b52f383e207dc57052f18596145418152ef826214540c352ed8b4e4b5a3adc75b01ed4b4626392d0a5d703dc974c7b325cf202c3ad52dd8016000426682d725ba1602402c82310094b9630c86529dd74b94775859f19c54b962cd85a719bd4b8e36386e0a5c320cc3d752df8a2a061296ec80510461ec23ebc8410fad4b6e95a87e08f1b20dc3c652d98ede1f8296bc45506e94b562b685eaa5a71e54416876aa5a313342f547698fc21cdc3b4810a8de31b2437852cf8f5e20cc3fb52cd820a042405e52cb8f2a20b441c52c98a0a154a2aec4a30d25156e2ad84a30ab94b1e25184a50b9d4b1639e883ca587142c3494811906a15ec39b88110bd5204e2f3873b8e76204a960c263051207b295fc133026a0a5295ec6c70542169c37152bb88924ae631786d2a56f1e8495ac8370ed11e4e41b8792a5670b341678434a56302740a681d2a55f11242bd86d4a55b088c955c1ad053a0a52954c44902154a9e3b787a0a54b050c10f52a3854e0a9468052a188921b4a94fc4e505dd1ea63b985d790621dfa2eac08701a5030e2ea84ad0bad0306060801901851cfe39f87a88fdb1ca43f684a0a53b051c0d5476f906e20d239ec73d0edd4a6e047810d2533034c3b488370ea54a5e94b8cbf0122294a94bc08f012e2ad223dc43f021511e623d840d08f14a562b5828f0869) (ReplayFast.packedGroup 6 0x12c0e68d8126b746d40c88077269a4e8a6c0d1bd0a124e648e89165049208d49ad86bb07ee474c1eb8d80a7a706248bd9089237a012c0e680770e8e1f743c393a3034e46d29d1c25127cd02a60549088a5bf04c496f537580f2185c3dec67127f61e223afc2c905dd132e05993910f79125e25285d285af20c43af40a9a3960b5c8de93e5099602a424b819126e9125e8bd80a909964f4c02780770e8e1f743c3849726eb46d428384c1034e4fc49fb93f4892f125c248880d84a205a2265c80d238e02a426081cd0d8247448de84cb09a247348e2832f2802440c9d191b503224dd2a00c2c9008a50129fad40323992036a00880d27e9500e26691c4901b471ca008053101950068e3940323794dd602980770e921d043cf88310f8650049ba91b4a807073402980a9092e124403b940f0e92500c8da540f80a601dc3a387dd0f0e503c0b440a9a7ca02a2a08c603044101e609680788f731ee4418874100a6501aa07c25122f54f7e2af8582a76b022400640a981524fd4054806703122034194935a901b4f448e78509026206240c181d5238e4ed4a0084f9101a47329edc04f22f54f4e28382cb27a54e8e0648615227902a605493df238d18560f0932a8153031c30a93db005a00d49d191c506d6073c054540b896212cc015461580a618548e991cd281646d4a06917aa7b7185402993db00ed5036161825727424f9c9e1d3c30f814f6e02982c327b6474aa05c61523a613f4029932b27a20754a0091cf101b1f042af87dd101a16fc2de86e50bb6475415f848d0e45502602980768c2b5024282861509ae4fc48da8051281607340288076a8171d243cf87c326ad50161b582eca7d7013c03b46158c2a50221b4c36906b210d29eec4db27b94f4e01a93ea8c2b0734a0291b500a2473403b87470c2a1f7412793d2a80b5014a04d1c7265f0b2c2828329265d50160299405280f073403b540580a61d24a01c79f0f8650069e893e1a39e1d4627c935485af472c16b93e527c24fd49f08189098214242ac91bd06521d429ffc675097d4f869ef93e0a7e3069c301855484b3096414a48358db2195441a822f057209e29f0d1c709224f829edc7490f3e1f0c9ed42d7a3964fc416b53fd8646155a9fdc79f104d1fbe41987ef094120d636c88350ca54ed626b8189276906160988184904320c441053f98e8601ca9fbc5070646136c2ac5349a69201ca9f8d3df27e14fd68da819123794fc63a891bca6b74d6c2ad53e380fe036c05f535b8c1a47523a8d1c700a60b0c0c48191236a04c4284818327a207840ea91cf227a13e417b87b90f7a20c441187410ea202cc001807285af472c9ef82d680f704b4028807989fe4d6a000c079000201ea9eec3230aa51ebe160803505b10b5e16b87af23694f662b085d2a7a71e1c9f347afa37a471c280805327aa45ea16bd1cb27ca46f48e5850902624f6416b824f27a50b5e8e38053039a01d43a387dd0f3a1d243cf87c30e8620cc3d782d705864f740e684d704f608bc9f191d1046a45929f1c61927c50b5e8e382d723794ed69f8855485af014c0e680750e921e7c3e182d726ae46d216bc053039a01d43a188330f5e14240e6869d0586135c9f89337238a0b6416b83bb067a4fd48e986a123a2475436c93b50b514fd628493f1039a0b0c26b869d266e471416c83bb23aa4fcc8e883bd22c94fce30c86d90ca54fc62ff91d4a7b3472c9ef93d8a79f13fc9e791d2a7df04b40b4816309f607548e785f30dd2030a9f6c1b505294fae8e2832305fd4d269a487aea7d304b427f825702d14f7e28382cb06520bfa9ecd1cd238e472c02981cd00ea1d1c3ee878727be093c9f391b50a124f6434e87490f3e1f0c161917b2742474c9f084f9239e475437485f3018605b49638554a7c719641dd83cd27c54f9e096850102d14f7e9ec869d00a6073403a87490f3e1f0c161917b2742474c9ef861523694f9636191d4a7c70b648e253d9a7b2474c02981cd00ea1d243cf87c305864f6a9ecd3d9236a014c0e680750e8e1f743ce86bb27be093c8de827d05724f8427c91cf23aa123437485f30e454f860e69344a7bf142409893d2a7b3014c0e680750e921e7c3e182c327b24f768e993dba74245ea9ecc501025a014c35d80790e8e18543ee824f0f0e05a29eac12d04a205a49ec877e8c2b1414280812d05861d0c3a4874727aa20cc3cf87dd0bee1fbc3e18787239e4f6c2af861509414f6e161812d0a0205a417c824f07a21a5a9eac501025a0b0c3a187490e8e20cc3cf87dd0fde1f0c3c382f902ce0f440ea93d50d2d4f66418874100f14f5e3e093c302cd4f5625a86150ba612842af91cea7a7069c0c253d183c64caa9e7c6b723a94f36117827aa79706748de53a7a74e1e229e4c2510d4a08d43cb938ca78f003c00f84e5079a0bba9e2c74100ed07360189164838b07340e28294a7871f743c353bd8f824ef429553c1884a0db29dfc4c30a614ef63ee87fca77714c49dcd355276f4c343fa53b5896a194a9d9c23501ed4ec634985cb097d4ebe278819d0ce209ec30a93ad845e196297ec06325f94eae30c84e5097d1efe9d087bf02014a7e164929e800b013c080800500ed4ea612b938ca74f1e7c3ff852ca74b0c141908531098e47129d1c033005e440a3dfd3870f7d4e8627e83d705f14e7e9bb8053273b)) (q (ReplayFast.packedGroup 6 0x1f6e40588248f9f208c3e7474b90661d2a393c8310e4d12863f984a08fb31fc425044178fb2105a397c7db082d0036397800c8e4f1c9c00647338e660032978c50d27151d4602b8750a5df01749f352bd85964e128eac12f26e5474e3659360827b133c09e51d180ba4d5a8e7c46326f9462e082918a8dc31b1c370519b8332466a8e6c2c926311e6e164879a8e63142439840ed820e03b2312c6cb0c4906de09981b68ddf1b2437746f38d921bca37ac6c90de9060e0988182830304c40c0433b859a0cea0aec12f02b9056e097815a82af04bc0ab4159825e05620bfc13102fd0bae16482ea85e30b24178456b8d9a15aa36fc6c70dbd1b7636386dc8db71b1c36d430185960c02116c13504590ee616783b882ab04bc0aa4115820a0452371c6c70dc50bb616482ec85d30b24174461580be18528c3c6c9230d471e03192eea38b0b2498951bd88aa4af28dac36105d945ee01584b103051ca639186430e4105a627a812d0e5205a28b2c5dd0a550bf616583d105f9440e2869306a1131384a0047898f3e1e22406c193101920d69a3852e904f119c37b480f8a16158425f476783264f223adc1930d4601e4394d3470a610f5627982550d460f5c394827c82034edc29740a9815242249e5908927b604021e9c51127050bde0319306820346f4844916500620bdc18280a9062e471418891c7106a45ec07583d307a20f848e984f104aa1d6c08087670eca1e7c3ee88270f3a19c430b91d109ca475435f93ae87a70bdc18280a921120c448e391bd22ca0c5c8e2917b101e0b2428c830109da144428a91d304c246d40d582550e9a4e2488183d307aa101c2018bf917ea10e42398c4d877e30663f087d1906e1f4241ac2c901521a9435191d123a64f1c1f085110601125601a80768607044409442f7a11202a417b830307a20f848e9917b237a1a8c12a92f109e212523ffc12d03b2059a16cc2c105b10c0e18193db21110c0e8de8303280e4222181d08927b60c0a3a3c12d02d10c0e3a387dd0f0e1d243cf87ff05ee0b2c054917b106a20348da80630a2a0c0c18091d309e24e92406c12d09ea2032181c30305ed20d63a387dd0f3a1e1c3a4879f0ffe0b2c054869d0d4a1a8c8e891d323aa144430c93b527c2093c8e7938d09de46d4031830106424714263852f0bb617748e684df10691ee6096875103b24f5a17bd1c7237a1ee48da917b2112014c05484f305864e8c3c4879f0f860bda3dcd08900a602a427982c30f7245ec9ba91bd01524f348e986a307ae31342048c18a79b46f48448053279a1e7c3a49406a79b144c05484f30f861ffc9e68751239e4f849df8533239a176c9ec53e181521a7435291d123aa18643748690a6eb422402980a909e60b0c9ba87b987a21ee417c53cf819201d29bad08900a64dd4a0353cd83c64f829dac0a90d3a1a9434b861923a14dd684491bd22f602a428c81ab00a60b0c3a487470f3e1f743e187ff0f3a4e848e9851326ea4ddc26084c5098e47448e286b50c320f3434b8659049e4f329bac0a90a3206ac8448053058645ec3a4879f0f864e848e98513237a1a7435291d123aa186434886e926ea473a9d9c4df27e54dd684480530e921e7c3e18750a6d7037406044958ffe209c24a52f18f3e1d243b38004a39700c403b43038a220b2c181513da5fa0982881d1bd059602a48bd880f0602144428a91d304c21a8c12a8bfc901f02a403193c7236a4f248e8430380c60c0a401c06325e11e5e96793768ec71d249b5852e8eb34dac3a445bda69a01c20e6c2cb03990bfe02c93888153472c9f280a8839b0c1417f40a98eb246d48de908900a2472c2de84d923a202a48e9874d22c902a605491cb039a141c1658305270516f68de9089039a1d8c8bd8759236a0944030913d0322014409691cb0a0e02a418285530bb617dc30191cf239a13ec0ec855f02d21e243cf880f0b791dfe0c8805109fe1a849ba4763839a02a4182877d23951d668e581cd0a0e0b2c054830500c60bfa3a6c2350d420bea395c833100507360e693e523950bee0c882530f2e01e2177c8310e99073684491c70ec646d48bd91cb01520c2c8e284db059246f40c881cd00ba04b4161830527461e043bf883310621cac3ac874105f601c4177804522ca440c07593b4903f1e2431b879f103d1d8e8e5850901520c140d3855909b6471418590888ebb1d8c40587448eb709541e682fb23a21d7430b86a10f3e209c33842fb87760f348b291d101d64eca054d1cb01521d6c03191b500c244f4844917b0096003c00f8019237a4fbc9e78251032204b428381690efe1e14418880b0e821d8c03b8005006a0f448e2832305f54fbe8da91bd032245ec12893f509fe13ec8e991cf0bee4f748e2803500ee1d1c3ee878727de47529eec50727b94fd60c88251025a141c9ea8169018e03243bf910310621d0403b8035238a136c9fb83230aa6081c04f475b81521d6c8e553d383be0a529adc4ad0aa9360630c86908997132c3a847bf846a0ef407b47b3896a174a3add089238e45ec6c091bd00960734197840907ea10048e2935b039a46f4161804b0a124594075875b23a60f5c12a87be8eb745948de93f527a61ecc8e8880b046a0ef43ad53f5a2ca4f4c8e884d1077a0b629e9c4d90c321964329869704460a7c1214d81a2f642248e393d3237a) (ReplayFast.packedGroup 6 0x50e486d87310e82175c0b381d503b2458c998927906e2033ca1bc34101ba28ca998c60f0efb037c10d4731a1b600bc03b8071060a0c2c06492670efa458a001d0db28a6000c0168033286e476a001c00328a6183c072877928724a2c86d8731240213ec998874100ee0c14a1092670a0e4af42ab916309ba07648ed944702cd4cc694584fb245650e4a2b4731a456000ca29860f0ef250e494590db0a1218548b1945500ee1d043a2930d263e1d44933832726624b7c39885570d3a093c8ed84d904f608cc94654558a120c14a10855b0e62155c933869d23b6130426c92df251a093c119813f0f331e6413d4779a1b6014402692010c2a458a07bc77901ed514e94581a7240213ec86d80510352476c91580030c1e0394a1c9455288f436c01987872736511603b830525cd508686d94210616011492752e789160e9a001d4392516436c93c80030352069c8ed922b240200cc27d9445060a0c54927804509b61d7c8ba83bb235e03ac118942f01ee4b9c3c25445a516000c9c8c1a7240213ec86d80510352476c019922b28725162991d32302751e0e0ea8832800749e486d8003240218548b180cd0f06436c30a9163009a1424a1c928b2722493c01a80750e824c343a8926706524e929c8c04509b60cbc3af84030ab11e0e86d8305062a0c3c9279267008a136c3af93f700c65112001d4392516436c02884fb288e458c06681d902ce1e0c3c39391273602cc0018070a88f4a2c27d90db00a248aca1c944728a2514c9338323249e00d4a2cc0770e82515e2eb9455a85e46baa29d43926fa46ba9a3c1d5268d1df6030877ca8a3057c91591af04c2512e1288beea88f436c1828315061e493c933804509b61d7ca238061288b0fa494a544189b6493aa1ec4fb00a20334a1dc1d900ea4d340b353a5a74a4a42a1cd0db287250ec9429445288244ac021943ca88b003c009801121b6512c9278315288a183c93c544ba1b64c74a1e5445860a062486d830b24ce141c2ab922b09ba065c8ed5441a8764a14016800f21b6511486d86152656458c0ea804d00fa0324039874105de02caa1dd44b21b550e694590db287244aca20944d2876476c182818921b6410481f922b03224804a0f873100c6183c933830f24f150eea1d90daa88f436c9fb9331249e0c5493c5441a1b600bca209267288e458c02680c900e61d0c3a0874b05de513486d80c900fa0134a2891db031a4804031932b03aa02caa28c50721b600bc0c484dd02b206e404c833d289e493c1a09279064e183c2ab544f86460bb2a23d0db289e511c942544f80c2062486d819524020784a24c5150305510686d944122c65124a26d285289706749155449a1b6511e30a9445a402510e0c8922aa88300bca1fc0c9268550e686d9439287b476ca1dc1972455508686d8305061e0c2ca105343809a4d0aa1cd22b0312436c0ce9285286f0724a1253438ea24d0c039543585ae1dca080c10126a950ce98792cf0a5d50c601f8231027d50be02c82510e8d50b6273815aa8571b0c94854298446097aa13c4a3260d509626e8158a847131c927427f8462466c3cc827ea84349e492784db1045507e28484dd030a060c0ad92ad02b15076274815aa83713a40ac541983920562a0bc2bf252150562fd9290a8270bfc8d74779a5ce1de2a07c361075150360f280bea80f07949f15405860a0c84192924f24f217849c2437789ea06540b3437186e210741bb4797898e1e5c9ba52fb83d6143c97d531983d64c629c7d38f26e90ede1db862101d94ee627993b8a8074c349aa540181d603ea9fdc2bf02514fd631c84bea7e711d439787e0a7e3088c12153ef8a26060a9f3c6710fb61fea9f2c22b23a54f860da84bea77b4ef49aa53bb89e6131c9dd45ed8a06135c2f68554a7b70cfc8cf4535a33e14d41c753d789b214143598554a7ab113c36d53cd8986178c29553cb8a1a4bda9e4c059101903e607c872ca78711341b653b5898a1a94298537580764dd29d9c4d105b14e9636193a4a6fb09449be53b18a0a1acc6c053af94de2b0c1398a92a75710ac1b745358f9e1ec2299c535092214ca41bc6a3106d4e96306855aa7471a449d0c46b02290ce619c8084a73f0d04987539589224d529c9c6c1079d4e3e9679384a71b4e14263803f0fee4b8416c538989e64d529c2c4c70a5d4e0e2868300a6fb47449e192eea6eb0d048cf5347a68e47429b9c5470d761b049b0c625097d468e96391a2a6af02cc9c98166a68f1f0c3c48166a66f078c98cc50f03054c4e28a8300a52b141c18051b5815e1cb28ccc43f08e9210628593b0906f13d49ca483380a24e3a418c311273d20b60c893d48eb713d43ad47b989f21ee217dc05105f5061e0988186904b1b3494a4823859246d23bfc2530efd1d36028874c902b135c9f8480b85924eaa3f9c05d28191fc616193a08fd301749d147e78d8e46623eec4db266d05060958140827704ac09d413f825604fa16ac2c105a90b6e16082da82d704b40b54163825a058a17cc2c305f1059e096816682cb04b40b242f585860bd23d5c6b127651dc63d587708eaf1eac3ab47cd8fd21f9a3cfc7e90f991cce3cf87328e931e7c3a447c18fba1f023b2c7dd0ec91f2e40a87ca8f8b20543e2478b902a1e2a3aac8150ea91e5641687948e5f20dc39747c7906e1f1a20bc841082d))) (q (q (ReplayFast.packedGroup 6 0x9448d75391843e08740d481b925ba476a948d0db22ea00c407c9201245606448b1804d019a01c49cd87fd0e82175c3a1931109ea466c18c83770e8e476c29881d5043e0874134826d028629a2820c32b281d1d8e2748762a07f17d493c449b8c3a08b217bc32d25210bc6274804705e108662f9929081f3000c86d821901f217dca2642f58ace06da07cc00303c6143c24b800303c6143c0c48183001e06040c490db208240fc915819723b605640ad81c703864d42058d35505ea02c424d80f88433000c0f1850f22c60bdc94293d1034e17dc00780630302499c99993910e861d043a29311261a4c7c9d293350d3a48ac12790db009a097c13e82230572056c10c91db037200cc9ca92dca74b000c2fb8496a667436c182830b2882155a17bc0030a1e458c86d933327220c1418882f724cd4e4686d804d01ee44ac9c891db006601da9c8d0db03460724021815909d2125492753338006078c28790db22c601343a0930d2666476c0d1818300c6499c1889388a6671d0c988928ba4561df68cd917487bf12d425286588007000c8d7436183c21df207bc02f009a4f3a06cc0dd057e087a004c0090001000e1b090db01b244ac0179439009e01dc07b91db21b6013c1b080d922564a2c001928509de50e43a1939b25c21ff41ef927928a6121c9ba926709821314927928d008e50141e6875e87bf4e6c3fe80f723b64ccc2ed83dea6670d849458003250a13bca1c852f270a1304262924f251a0cac3bcc3cd0ec7011c3af43df8e824c342eb90db009e0d8406c912b28724a2c3b191630ea24e94933920107be4cca3b1c74325c2037c2458003250a0e9c3b1832b28451d8e1b090db01b244ac017939081ef436c027836101b244ac017928b00064a1427794390992121c93c80f724ce1d8c29785db25221de43a1874125c24c343a8916301be12249c8c3a5074e0cf4195930f249d1de6a1c836121b60364895804f005e01da3b1c04f005e4e72243c02f09de033c2f0876300e903de001928509920d8486d80d9225600bc94584ef28720c9424380c701ee493c24583a70742176c19e9432890f0c9400192850992436c027836101b244ac017928b09de50e403a87412736175c3fe83df0a5e176c948848906c2036489594392516436c98383a70a2a037c90093a522c50d860019285235e0d848ed84c9090d0d8686d91af009e0364895830500064a1418c92790622499c18b924f01ee00bca1c9041207e47141a8835d06c201c498487410bae0f7a243c0d922560c14001928521b60c6493c831124ce0c5c92780f7005e50e4027807121b6000c9428317249e0c44933831924f20c1406c912b005e50e4820903f0e861d0498885d7027e0f7c243877906c20d4498384a3095a0bb4008833a8ef30d741e482e909ca45d411b928c87bf000c942928b21b6018c03083de890f436c00192850622499c182930887bf4804a28916286c30f7c1ed843481ef436c820903f018e03248b1806109164c2424383a107be0f6c1a8843481b3000c942943921b60364182831906220c5c93c9267249e01141b08779238a0bac26084e523b60eec946803322ea46bc11b80eb01ee04fa06cd0db01b201348b180512402012c074c1e127c50366001928501b2476c26494132872436c03b8743262204fc915823122e90366a09943921b603648b1804d00ee0364a0f916281b3010c09794132722499c1658003250a50e486d807f00c200ac07480d926be0444a2a80770e82175c16b944707a203f48d75455a1b6013c8d7544780c2436c05f92f703aa1454a23541fa1b601340218003250a4a2c3a0939b0bae1ff4a0f920128a307641bb4779863e1de29c8d28b00064a14277943921b64e44063940326894e469c880450086493c8ed91752872436c02994512736472aa28c003250a131ca1c877b286248aaa23c37724014e4686d8053251650e49c891630ea21f0c3a4941300ed507e9458003250a13bca1c81c90346056426084e7245614c4352928ca827436ca01c03122e94e4686d93910066476c0e49370820313bc2f08100a723000c94290db00a64a2c277943900ee500c3a04823a1b644ac01780708ef3011441146bda73e493a2dec1a5283d134e11984d2865b136435e8552800750e494590db0ef2000c895802f065a069c915920109f64e44a099163019207642de8166a8270c14a23926700c24a541e8941322e9511e18290db061e49e430780df25cd4e469459391065950ee26a930ea74b13ec01780c92875134e269813e865b0cb49d247318c1e039c973432d865a476c398830521b6000c895802f0ef250e494580cf00ea1d0c970939f28b6493a9cfc4d5273d0cb686d8003225650e4a23832d09da141c933945324f20cc49d2432d89ba0cb493c860f0aae0cb4398c33124f10cb6196924f288e1cc426e90db000644ac017877928720de4067834106e201d45198743041a4b842aa930f09a24a4435e928c865b511c39884dd000644aca1c928b21b651441969279019e5154a2dc32324ce516627c9452a8ab155c1068a30865b183c1968556a8a3511c001912b2872436c27685070a12499c900945324f20cb4a285453805e033c9a25447860a4e92998c3370ad51cc626e815902ae003c39892010a1250a40c2473189ba0564023928b09f6493c001912b0ef2) (ReplayFast.packedGroup 6 0x10fca20d42b28734b6c23b543388f2034ca18c7570fd550ae047810ca847117422f8b64a8430e9c1b850c3a47e430c1859254a83f0c1c18a909ea82f0c5418990d4a82b491c85b83192499504e84691d7032a46e2a07c4e702b919ee33d84670de5501e2cd836ca80b05b413054038e0e37162e486f49b0f1a3412f4d5f9b8a361c1368d5e9b8b09cc1328dc48e2f113c38b54018a2606029fec13904ea14948df53e385364b8a9e8c05f02fd4f3e3ca8238a78b138c0ac47178e2e4b8a9d9c4450da94eb630f83b8a74b1aac950539589c6055a9c8c67d0de50d361a6841308e14e2632f86aca703055c27384e30dc54cce2bf84450dad103e222840e904718d441152fb8e02172432e52cb8c8a1b7a2ccc17904b516362cc858d097d4a3631392a0a51718d4369482f88e21f34417517f854245fa942d16304c149e60a18242a4cf088c123524f884a0dca3a5c4e10ebd0d1e3a58346a4571494356482390461b4a8bfc44f22fd48062878180a3b708a41d8c3b101d946be3b887d4a2ff1c4c83c51758a4a17aa895c56d0da9436e0a18244a127189c12350798b3a4b8a820c7cd08e140fe288938a9dcb199c3378ee490474b2c11d480d88220efa3ccc62d25410f1e1e384348eeb1dd41a447798e7220e23bac7cb0ed91d2e3cf883c8beb139c0ab455190721ce43574377812e2c3a193c4dd02ad0bde0ab81550946003c0c141cd839a0bdc02e805b20f10bde0e6909300b241f20e6c04f00a2014c8bf40d989b64ff204cc4d304661e62000d4310eea0002001d22b01320364a098003064e51540e685032082436c03b87432622134c946874b05ed026606c94130006026419391b524ce51540e685032082436ca10830b061e493c93c85f527021b04915928d09a61dec9cd8779104503660018099064e46d493381cd0a06436c06c830b061e493c93c85f528564e0206cc1cd01b2476c915800301320c9c8da9267034a4804a09945520820ddc3a085d70aa10c9e0e6832f064d1af628081668aa31fa48d74327839a03642a785510a920c1400185032082026486d924f006a07940d4922b23b613542e984b5064e1d0c970931105b2134c09f83bb275a4a32193d45506ed073606c90db064e476c0e68051207d073619391db0d7a499c94280030a1a026403081cd21b645d401883770e82175c06c81a32456203490046bda1b6500c35e503f834648023bec05f25f51af686d928506220ddc3a0930d27110dde820807721b50c9e94290410132436c019832724ce014c188837700be480403b82198e82175c10c4377a50a0c9c93383772256436c8208311006648ac004874326221df21bbc099280e000a193c099000601849c880030a1a026403081cd21b600cc82083270ef64e6c0044327a5164a12004c00900ed086627a805106ed036682080990006436c8b1920100a208648ed8033207e036403a87410bae0c9c94284f506ef0ddc1568746864f000c04c9333272a01849f1912b207e436c8b1920100a2410410c91db0066036403a874325c246d419383230d7a49e29cac00303ca026206cc00301320794001809926664e5493c93a5018e018428692f70182030c23480d90de54e5604c80610006436c0679391a80e44aa999d03f21b608648ed8033000602648b1920100a241049e29267000602648b192010a024104a2b922aa647118c379503f8132000c86d8305236a499c188903f250946d60309102a07f000c28190db061e40fc99942198006436c10c91b5060a440c9338311061e4a1493c850309ba17d42ab51b58432000c8da92670a1a440c98cc3f525ed4a461de93b284330264030926721b608649428311236b000c04c9163240246bc820937d24550866001809922c648040309267235e003c82084dd02b608bc91587e904a21e1498f827b0d3a086499a50418132000c0c49163208248028b1c05f26314106a2190da8f67094413c4779818e4b9a07cc4af0f65026607c920121b6458c0269175006248ac0c88099018e01c40eb91ae8923010c0ac41d78e820b5c2eb8743025a50bc12880eb0932058c8da94008133505c8ba90db245603e490081910062458c02690410922075c93c80cd00e21d0c3a093110bae059c0ea874b043a06e404c813b23b51d2ea0a80028133436c8ba803101f24804915819122c6013406680710e824c343a1874b03720724895807d01320cf41a0924f238a0c148e8832124cd075e820849122ea436c91580f9240200c48b1877903ae20ca09dc23102751de68ba93a52082130486d922b01f248040c8803122c6000c1828779250a140c9e785570e861d040d493110bae476c9ca823103aa4c8a3bcc3050982131c26484c5249e476c3bc928ca08345d486d922b01f248040c8803122c601349489279274a4e4494293d100e201dc06483172256493c2459040a7a303e49009391250a436c9159163009a1d042eb880d901a46ba9c8d29124f245d49d290db245603e490081910062458c9e787430e824c442eb939103aa4e529e7d0db009a51129cac0f92402436c0c89163009a4e529d2c5fd00054a468ba90db245603e490081910062458c0268003019a01c49cd87fd2522176c2fb928509ea0c642975291a5224a1486d9175006203e4900922b0322458c02680cd00e21d042eb874326224e440ea939582c6)) (q (ReplayFast.packedGroup 6 0x1b049ad4487890e3c7478481931e190136219832308420fa40c480b3008e010c1b7802d001e04dc99b85af0a6a01347e7819d202d01360268f59033a3d4a026cefd086610841b7804d0c2a3d0c7f68f7300fa0d04160831513364fe230acefd033a3cd47e48341098e4d2229acefd005a3c64a328ef91e4a0d0478e85e128fa14d22d7c1cb09c6180ca4085ae87d306243d483e91e1a10bc78e84d70c06142478a855487d306243d483e90c2a135c30185090aaa1b0c7f043e983121ea40cb83e909ae180c28485550d863ea23d4c7a91e0a3c240c58f0c8433042410c40e181c20dba412c68d04c5126628781e327b10c8e0738323020a122c09482bf1e590d8620483a6864718240c4832309c602cc0e58043001e055c0c4821b03aa0884142828b048e20942438361266e126415f8fe0893306747a18f59205a122c064807d009a0e9c182832509964012243c4870931209619886c10ab50c8e0c4874f06620c8c3d4c7a9032e06447cc47a99f5a06347ce474f87d218567e9819b1f390fa60ce83e889333f4c0ca8fac890f06740c88fb6885f06640ce8f0487d33c740cb8fa082bf057c80b43238c061424a4942ef821204140f080ba8433073c04f41d789c607440ac415fa912401207bc60309ae16b206ec285084216bc2d684df0dbd036628585d28167072c9e240018002406c08280e7091604a415f90428163038c04f40af86164d52000cfd700020b240598f47008a02bc07b8fbb1e42057c06c8f5d009a033406e8fa500663e347bb81d700e102be7eb8f2120120c3c06c8f5d019a03747d28033020a065c9a284f309f2140481490391f76069c0f18aed17a602bc05840f7820e042409880630055000606e8fa51fe2135407b80c71e420c540af8f7700023f5a0afc0dd04323e9207bc3791fe203647ae80dd1f4a02cc7a380f703723c840668315009a057c10cc1971fad057e26a804126964b7206cc0dd1f4a02cc7a383790212041406d80f70372057c03080d901763fc40ea81e503c2010426a90391f7613ec790818d00a21ea496e415f81663d1c06d80dd1f4a4b34790805f1f760634804850100ba02cc7a380db1e420c3c0829347018103660598f47008a0b241bc80db01ee03747d281070212041403080bb0056502c0f281e103ea07bc81c8fbb01b240a40c785e111a103de21984210212029404f804506d903760598f47008604240e480e1013d02ce0598f5d01ba03dc0628fba81bb03747908379086610840438373060a0c548e28ff081ef3c849a680dd1e42033c0598f5d06f210cc210808706e6041c08480f72052057c98e81a9286e3fc20afc05102be018441640f79e42033c017805100ea1d0c97080dd06f210cc210808706e64dd47f891c501e3100417840dd9e4200bc0678fa501ba40a418c819b01e23eec028821900e903c60598f5d018b078406240dd9f4a03c47f880f7051e021c14281d301b903de26d82c91e420de42198421010e0dcc214828b085e0c1418783e905da1e6c8048825001e0054283932f079a4d8206ecf21019e02cc7ae8379086610840438373065e0374a4340f19e4200bc06780b31eba0c549cf87b70c2a1d247dd8051031a01d2059cf21093200bc02680cb00fa0de42198421010e0dcc7eb80f720720bbc05984870e9e067481483231fe20b041a08315133603c47bb4323a38a0c14191934320111d3e1bc84330842021c1b98107021230941a08ff1238a4c74182806328b24022243c087051e0a140e98fa5032e309404b8bc085df068c0d38fa5090e40a207bcfd7093200bc065807d010e0fa405881890346069c07b8fa520521d0c988919b1eed02c60f1804d1eae40247c682c300e61d0c3a0930d05de02c2059c7bb0e9e013405981d51eae4024187875089333eec24c934d83223f5a24ccfbb009a032c03e808726ae40e41f480f7269a12621f4c379086610841b98305061e0c6418a900920523fc426d944f0f36003c9c185f707d24f7224cc07d009a3eec7c6812d005e03dc3a1949d0e8e126439680eb1eed52761288fd6a6af076427d9356a93710141f8938aa6930c549a4930ea933130c0ca852e818b0424082805f018951260c780a89eaf018ca244487863213240cd84869e63112436a4efd9dfa3cc406480cb1e313cc677c80cd1e7d3bf677e8f31019e3d5aa4bc105025152561879458905b3eec7c690091fae406c280830f1059524e26b8556a923140417f548f861a0c4c7f2548d8d06097aa45c6f90dbd52261838feca90f2a8404b8a46a7f34fe4078d2e10e5a03c416a54858c721892a41c36f0b595206142828b0a1206942aa83270c8a091a3d4c7a902cd51fe28185ce9e2b1b0c7964f119e2a0c24788547da8fa0c5c18c8fe8a8fb3c641898f10a8f71d0c0385479896a16c2004c02f001151de2b0934ea8eb158437a547389c20cac1af82eca8e3065c03b540b820e0424a05546f83b2349aa36c4d70c020cc42a94bdf84a62f7aa35c053019e01caa34c4d90d82154aa33c345062e4c3aa32cf11008e3c12a31c3e104bd51862a783329e7351841a1833f1e71518679f83451fd11f9e229829f0fcd517e04b810c8b2f162c2cb84bea8bb0b24166836ca8b716542c484bea8af18fc32684bea8ab12bc2518658a8a7166c1ba544d887e50aaa23c43f2856511696d8474a887) (q (ReplayFast.packedGroup 6 0x409a895cf8d04d61e843d293bb0ede44aaa7ec6d5258a3d62a6ed4f7018e1b3ca7594ab054a1b3ca3b895b12ba5374a7dc1e52741493e20c924ea9f33dcc2e681e523161a5aa7bc1f529d553d6a4b92aca9e7189ca5c54f1854e0aac6aa54ef8d9a06c414a54bf853a053c3238244a97b52f415394bea98b53146a754a3829e528aa76c5fb1ee553ae1538d34a9d31c0432e54e7a51631a2a72d28b1925538e3d092b529c34a2c66454df99464a1471e4107820e089495554dd820a1b24955822508d6461c9b087250d62536c08a94b5817252d2a6dc14d049153668fd91ab04a2488aa52c1290d92041412d8295274206bc9c7c05f017d3f4e96292a085bf36447e9938f294a0b7ca2754d78f1e1db2a6acebb04da3762a69c0ab27415326a6994c918a1534e13b826b1be553467a38dce85c73d1c69442df8252088c12d825f0d164e8402f8183040e1a1c098846b020a361c05f92f700420094040808300fe0b7c171937b29a60e442cb837126625342a69c2a71a510b8e1538c6885bf153c36485c1269e05242f885fd05c60ccc1dc82df08ae10d2a68c2df26b1533e1538d50a99b194c12354cb817e4e82a52d4a508124e3c0fa945929960a9494592b50f4207ec15d827717f1532e1528df2a99309b45fc54a59fa63644a528128a98f1e8415d54ad85ba0dc2a52c22304b607849d0540b8b92502a9c7cd911fa652942048725271e461c15382a916494e3ea2794ad0d9208741119497053a4e3c14a54c5815a2e8a0c3c18700be4e82a61c143049153062518496a97f4a1463454bd854e353aa5dc2231fc952e69528248a96f3ba49428ce082cb175c0b2428f85120a0c14793e0a96b02dc01554b3817205bc0f654b185120a0c12354afa6c204a2a52d4a51fa552b639294ac8c4b089c31254ad9ee604a247dc8f911f612faa55cfad025152a6113863b22650cae1ba832b06e5529e14e86c929023cd4145812f04895296a47940b0e4a502ca508128a947191c12454a18d724d82a4fd2a71f195276112802aa9331364124548f83ca52269d08128a90f191c3625481853a4aac95f8227097d51f6222857f0daa20f439e8fe88497189c12553598d164d629f0d2bf27c20a52a3bc2a9054a2d3aa32c0432849517e0219370a89f0a9ca275459854a324aa29c05f0309514695b82baa89f0a9468544eb844e0a52171c2e30ca213aa743cf471d0d51266a880ad174950ee25384a30d2d50de849824a8eef20143bb541b852a4afc0d884bea8334ffc69a540ba30e04a29ffc0ad17094fe6a2491f2a7bb187c25f53bb8eaa1e2c06b81a1010e04dc0e953b3810206da9cfcf7301b2461a9c7c50b0362174a9b0c46b0ded4d6e2e684bea6b31a1c25f535783624cc29a6c67d1eee19f4a0253498f424d0e95a8f46a59b172c9984fd39c863bcc6d38fd308123bc49a192b50ede1e6476b84512599475615382a51aaa4ab46fb4fd39de6390c2048ef11fa647549a1c7a1269147562b691d49fa7390c77893431fa64d229a5c04328314d2615d82a704ee09b46aa8c55265e37da9a3c22304b53f4e3d092b50ede1e6476b92a11e8e189c74c839105ba3f4a9a1cef1268618b42008ed6a6873bb472192852542339441f873f05760a9c13b8d5503de3152997c22302d94c4e2bc93b2a59b3d1c74c529199ca4a2e224942aa50b4abc22492c5285547563b78f30a38f0a9c6aa5165897e171c86dc17b04b9424e14481d2a087074c0d6821ea07304dc0e045c78cee1a0425f45c38b86171c25f4ef98d7e3be2080c30d020140b627a94988f6706443d944cb80ae132a3cbc30d0f2d40a6189938e9e2b0c249dd499b89de3c523a7c4c51335057e3a7815e815f014c0574f1188aa514a5e0cbc11e2104ee14e90da807b00f409d40df81be503280dc05128a13d7614f8f5c81d3017c07441cf81ca073a35ec0412875017602e86bca02f11049455009807e4a421e9c2cb07a5205628488148fe3016c3f841d189c60742802c04728351c5e14d8716a003018c9894ff1808e4752407c6f5101e1bca7f6c43b070211da7f4c44728bd123e24783a89fcb1dbc84992a09faf0a7c327824682db05b412d4fd386da3f3e21583ce9f93110ca154f47888e3d1a7ddc45d08e93ede38486f49f5b088c12d93a104be07ac33e8fa58e4a461a7d0c45b23313e762e48f998e02461a7c6c26b05753dde23586f7250a4e827b9c46b0de53d7632286dc9eb311240864f538b4e1b827a3c09102193d0e2e486f09e6b19e49ff4f2588d6461c37985c527fd0d9e9b3902683a3010c0e8815c86af0d5c1b384349e43018c19083e126253c7626f94769e3300cc26488309e2b130c8b24f0d8a260612217c505085d3c262b08f058a1a173a77cc6d9184b122438d47ab88521bd43d586f697830c4418b8fe4933713c434f8530820301740804835906a059a45ac25102d120b632186de8f73097c8e3474fa91e40041848fe88c2b01743dc45af820e042445988b5005514d600f93588933131c98744878d1a0f8a1afc31f06bd10ce97a86d486bf0d7c8e2442f8d7615620ebc04303ad0fa602380b2809b013400042ef80be0bba191c5f10931073e0e78365014903163a78f0d085e3c72026c18908660a14210828b06460fa427180b30396010c023815706de091c29a8487018a013229ac60301ee) (ReplayFast.packedGroup 6 0x2446a88525038b4d1c0e28509295507168949035038953ae2848554964b0abc1568b24a25f19147ae81cb0491424e8a08255225d0b7e8498af2818b0b7c0628e24902715b440940c583e20312a62c309217152be22494fc8daf20fc36b54ab8aaa0a74a5754a7a66a15548c4c5050ded424e15b8c54a0d7424c84d40c5a94e52941059189026253fc1118c3929d60afc12f85130306007c02f80c4a0cb4194833819920d50316111829d018a52ac2aa94af829e136412254ab818a088c14e94af0d6653bc12281c92893543c7b040c584460a7406294ef295e5434a558295298a51240e1852521aa489c0cb91d8a95f088ca5740c5818a0724a55950f9e5a03247a7550d9fc640dc0ce8f2eaa17144c02f8182a9ff529c8c4818127a21424a758bd729fe53dea0c94aba0e245840ce9152a3134d1c8c4540b82c247a28c4d4f7231253aca52820b294e3af4a7f8dd92a0e502c6a78d5104de14948f492270ab6542426c9231080218b4a5555098aaa4cd428286f0a817058406391e904de5124a055507855a355415b8b24aa0b141434954ff857e5292a7ad4f51a1553e61dc8434a31353aca5282bf29ee34d4063920723122d3c056940aa40f05846ec5189a31247a412a92072136067435d91fea9ef529c61c54f585662d3a5ebcbd7055a2fe2a75c119294953569ec9364a99347a484d8197237552bea5f85c6a94f080ca52c2df1c495206111867d04b951d690094010de1502e060914685bf0ae416f53bb8cfa3dca948c44506861b52849d08f031e4352125c24b25413a6634686f697232c347e48b908b0f19142c2c29f24cd124e2c384930b090b7e15582de8b17162c99842f1853a424c12142df85e20b7c74c9291053e191415292671bed4a4614f86450df23d7436f841908aa1bd42e48fd70c8a0a7c37c86df08321bd437985cb0b9a3d742d189c7294d45262e685cb29010b7e17882df289e088c8a491d58c8a471e14f8246a29f1be433e937f0dbd452677990398cfa097a7ebc24909c651d42d64f258c8e052412444978a16125a776d1870b823c9274cc2df1d793a3e1c28e8e8acf148c35742f185be53dca0582f10446159c75e829f1fae4524a7a903919ca3bb476b808f1f921db43c781bf0ada15f43708e98a073088c14f80c720714526178822305be502c2b38ebd053e53dc0638723207304a4775c10504b60a540f393a08acf0bc4a0582df29ee53ac8e380c71dd6088c14f8129020a461c7b982950ace0362775c0c70e4604a4111829f018e041412d8295274202049c746a9a56645e2178c2df29ee502ca2782f10d523bac81c82a51bed40e6354829f260a461c7b985cd03ca462c34b82270c7e091a775c0c71de63b460948e97a9f6461a74ac1e502291aa6a6a86a89887144c9b046a98e4a0aec3d092b51d2a0a7c39180c704421aa462186d9048d3a5695a94ff1e8e1e3414f93bb197a193c047903898870aec3d092b529fe0a7c0639497257e1aa436c858f0b42092411282270512525c0a381a3025211ac95984bf296a17340f646a9a9fe0a7c06394970d520a540ee94888d530a7c3719497051208fc9668129053e4afc23592b328ae17340b893610a0a06aa178c2df29ee502ca2782f1018e525c8ea80c7292e4aac113812929f2461a178c723020e1c940d6829d05be031c0f794c905761e8495a8f47292e4aac95f8e9505e2193c22994db049202cc37142f185761e8495a81ad053a0bc474b8ed3237a169c221823f021a021c0e942f185761e8495a8f470f461ce43d2878b035a031c3548c2b134e3a1c2928443021a042c0438c4305e204a2621c29d29490bc609b814d047e0bc40d094b50192453c1de91488d5306b414e91bd0b4e189c11f92cd03a6021c08684431886278c29294570d52173432f94ae9d2b0a740dc8e951dd646f4327823f1da24a440e9550399263f246f1550199be3f2476854ff88aa114c9dd50398dc609242b69038a95734fc0b08de2830f11ac0c3529981224a62a52c1d30db20922a05c2df29ee031ca74822329565294a058ef3053e04a4082930b04b553de36486c71de55296a5594e904465294a7586c7053e471c0638129020a461c14a93a10b824ecaa75c2df29d55296a5594e90446031c14e94a50d8e167436e82070c7e1934a7b54a5853a0b7ca748223018e529477954aba9d2088c16f9367295653fca7a8ebd1fae1bec6728ed71f924ad43d082bb04ee05b462a54f5818e53d2a7fc2df29d61bec8e354f78252041412d829504be144c0d88535030553ae1538d52a9d30a946ec540b818e502aa55cef10df63bba9ddce871e8e3f2465e53338b361b82948c0870886043274bcf471d2d0b7e15582de9f5b52ac58642df8d9e4eec16f929129d64ccc15494ab1f5a538e9428eeca9574a145d15333818e52ac6724df1a50a37c241dc83b26654a461559290a9c3106c2158374a52353ac948932f2775537611283b0a7770b7ca70876d0ee21e3c41f82a519264a840478627037a4ade09b8248a5230b7ca7592911d7e1724a748c3929c24ad43d082bb04ee3aea948d3bb18aa37dc94892b71f194eee06381291f3a5324a7182baa25704d4a4e4e738b92461a16fc2ab29d653dca6e8eed018e1b3c11782df1ce60e2c39081ad053a11249dd8df703de3154293806f22554eeea4b92ad074e))))) (q (q (q (ReplayFast.packedGroup 6 0x354e047950f251523ee6ec88fb1d0e058447d80c5174647a45d1818102fe1424251800f02b6470c8548ce38336489a668c04728392e962018cd091f723ec08c94f4969f378c2018df2964b4ad43b792a9046a4a8247dc119164a34d40b091e903024f4447d4b25818a4b4a36bc627169e54dc5a780c50dae359c6498df51aa6539236bc0c5169e17d459280c719c604a436b82a51c811b5e0628ba30c4e1b5c88a8ca3293e4a8236bc0c5174a39cc36b4ce38c4e07fc36b826729c6338c09c91c2a22b04e49b6928a8daf03146d28da118fa023c2bd86d6964b2d3c0638bd7042e4d6c592947502324dac69a9419240e4502592d35b02322c926a9c13929f92ea60628d90964b2d3c0629115164a4d7c9e78ba91aa54f3e313940b18d2539c09c936da79e1daa9afc0c5175233da9adc0c51bb24b4e1338d90a22b53fc6854b4f818e2d3c094911525a6302c1528bf8a5a703145d181ad020a3f8c14a861d0936004c00d918f285a470c9ad91e925a637629add2df03c206142899217231648cc1eb8eaea5a7095c0c79233244e1acc95bc4d90ca944565a78f4f9e9e513c6db4fd7810e0dc27a7c2ad1d0f513c68c4ba59b4e0aac6bb4b25830212bc2518b2497472e8c6b382711b6d2e8e133826b1aed2d3e0f88119169d2e46969823a969f30e45a794751a6a37649b581611722099c9ff9140972305840628b3b015a451a5a7d50729e92c9632a84030cb523ee28494f68daf112436b8f58903310941b748158df639ca3d5c08f19451d5e88a90a10192452a1b5c5cb26b50b7e28785ce818b0314a5240d1a6da3ae2062d5252a960a7c36380d10dfe1f9c0fb80c504461d5c9f186df0c9a0b7c2b68429009a1eac37988cd119e172c9ac40c5aa960a7c06886ff023255640628815026a0a2411388fb06d61b7c20c84551fad0daea92954b0dfe23ec0fb80c5018e1914326950906d620641578dd886d7191405285ed0b1e515c2e6954306d523eea92954b0dfe0a7c7ae86dd27c6193420c86f50de6271c4204815aa4a552c14f80d10dfe1b1c3ab86df018a552c363829f2a4a034437f81f70eae4f8c2b6849102325564322864d2a12090c09b881510332d3c5798ba51746544c1378525222d205606288151032023c0e04819aa961f9c06287910e7a0abca814815855e324a3abc41908424f4c37a40d1aa4a07dc06845ed804a005c04f40d1818a5494aa5829f01a21d5c11195590bda091c31f864d0db220642c788fb011e205247dd5252a960a7c0628223048e1b6436387571e9e0b7a40cd5350b5a3d3c9f6481591f605ec9a34757844612422f6d54b01a2549415f829f04461b1c9f1842105bf4c2c9a340d1857e03420e7c29f0c9e114c37140d19d7e0314a8a808f2a96046495b829f2ab203442f686e10eae4464a9281cf03ae488c8e180cd22a6553c16f4757aa96046495b829f2ab203442f686e10eae20640ce819122522054887481985622fe23abd2b72a96046414f955901a217b437085a103ae30e40ce8191032e5324a7591d88bdb031406380a52a6a17b462a8b25223117b606280c7014a54d488c80c52a6a031c052954b0fce2e442f680ab2ab6034a2f6c0c7074a449c06690f681a33afc0629515011e03421b5c1ed2a464d7a068d063018a0464aac954b0fce4adc06880ab1d0e0a7c370856d0b4254940e7836b09220a24aae81ed0b6a3c242f683332aaa035c3a98757256a20642f39500aabb4b7ca7583332aaa4332068c0d117231d4c95a82b7172154561588c929d0f031406380a52a6a44640629559256e031c05295352a2a552c3f38e870eda1d5406b955b9d764db46ec826f189d54566498bc719c209bc88c52b7818a552c388829f0c8a1b7c22a9535086e3d742b69515256e07043c8873d285555660ff9524aaaf11447e78374aaab3ae41c58e5caaa74a1462755518326426aaa7c18d03c247a2aa6d50929331374a4c554ba94a3af4062952529c707fca9d8cc899cb538c6725549896a12b434b554789be16aaaa2c1530491550e37a86f108ce55062898696a25f14dc897553f848654b40ac553d89c616aa9f6c6cd27d954ee9428eb889d71b2c275553980860922a9bcbc71fa6314aa45c29f0c8a522aa9ac08f012232f217ac08105e91aa622a86e10b1e1aa2a99d2b5285554c630c855d0ca54676123952d233a194aa97c9a5134e00aa248d52d0922090aa96c24309ce091aa95c0930afe0702a94c4550b361b8aa93d4d7037d5496a8d94a4aa47003c9b85521867e1af2a8fc45106d9547629185eaaa37046469a951985662e12a8bc56d0dc13a1e7e48e86aa2b031466453b38446361a7e9cfd32515425ea6b81bc9be337c464946d78ee21b5a7d6cfad174d2ea615982b5175142469d98294a10b42448428199212d544e0478b0caa231714378458b8b82162aa87c76d0f1e0702833c0cf20cd53fe15a8df6a9fb1db4047878f037952ae23592b2a313140c8c4512f8a261b12061c0c30a2d353e0c6910c8ff320143fc46a98d8e3dcc8c3846b0a161aa2062d4a5040603125bcc4b1096e173a062c1f101892c96778826f1bed031608c80c4838b0a7432685a30db9031615f8c39164a031414e8f5304161b1c8978d4f174a2e8c5a78b790122149411181c49a9f2c9410582b3018a0a747a986c71a16353c694912f0446) (ReplayFast.packedGroup 6 0x1b2436b914329ee03440e581c302b64f8c36e8013084218e4834c22d0529034634080ff03121b5c0f881191872031ca7a941926d60e9406880a9032e41a2a7ad36b29e953de2d186410db953d60639419074a03448a5514398722ea40f880c70cfa19749bf93e328324dac1d280d10646072c8a580a90316450a9b6d4b501b11aa608286c9257e1aa299cc29b2a12136426b86dca5a709d48df51e18c4208b28b3c45325c53b5609c8c0a9b3319241234ba99d7e0aac712868103e20ad469a46818d022ea2416c62d1b311a063408ed5018e088476a8cc901fe031409c86d705363d4c9b691c28d033b54063822119923b5407f80c502721b5c14d882d1ea61a048e182671bc603d48b3468181fe04e4062829b1ea6031c10d808f0d013d4e2fa93950db91a0614d86c71f52442495f80a50bda0a6c34093f502f609827a7c29b10593b560c480fe9d0f144499c4c3985423d4a07fc0ff18711eae15086390dbd125e150829481ff1eac0f780ff1871020e0418d5081ff3b5406380ff02510b8e96992a881ff03146c887ab040e03fc1718ed5092e1eac15087251e9e513c3928e871c813d3e1409038892f3b5406291e11e9e1eac17182a1092d354622883751aa20dcaa78c27329ab18bc9d2543589c616a2171ced5018e0b8c0944b9197222f5a71ec023003a02ea171c0c51b2203fc71e87ab29e20b8ca2753ff81060cea490d43501f90b8e06382a712424ffc15d87a1256a2f5c17194d51a7d126e24d80218042006c05f54f19daa3892a6ad3a1237a169c7a986c9020a4afc32594d504c205cc0d19364a9ab1ba49ab93589c7b3b540638e3d02514d7e33e86f69c7b38f47a7ced51e9d38f676a80c51c7a478667b82a71aed38f607f87ab040e3b5424b87250cfa4d8406393a104c205cc0ba81a329a9125e07f87ab040e3b548c38f7327761a1c24b8ebc9aa30b741d34497818a4b146a8862f257620f439e92a9092e48c413982311c7a38bc8f084010352382c2919286892f125c32a4d519aa20a9c71f4ed58f56080c61c435988a210d41ac83ce9be318cc76a46238c460ed411640ff987203fc0f787aa820718746f840ff98724d7c3d580c7040604a2003c103000e03faa74c6432379539e95a8bd69d0f3a1c962cbd7258a405aa72c40907411fe63fc8582a6bf04649af8d55054e390a9afc11926be0aac68c482d88a620b25c8c0f51721538e05f8114a99f148c35647ab8f563322a05c59b0db51eae61c87ab29d2538a6fbc2a5055637da9e7c76d0eaa4f3a3d5d4cf018e04a4a0581fb0f56538ca7293d3011e03146c88ebb04e60aec3d087a5256a1d547e48ea5274202ac06984012aa953961558ebea9c7533c71254dfa96e3cd2a68c2c9059a17b478854b788aa52da340c68127e9533ea0581f7187152f62b693e2a96f1684a56c6410db54fd622a86e10dbe163c2d093f4a94b05d4130540ba81634d2314c6290c62128211dc0f50c6608eaa4fc507097d502ea8c940b1a695166140825ea83b190c36d540b82320a9c712535f82324d7a9ffc27304ca354468593d38df24eea9e8c00f017d4d7e15382b51c8545060df8fada9ae3fa26f8c4530cb11eae3d58ebc99cb19f438286f28f5733243d58ce51b43031c9904ce5987254ec1088e248f573af408c8c390f5633925d2c70127751eae06287ab1aee0a9c0fd8cf68f572e943d5935f04e607eca674ba58f562e946519141298d2e9694592b50f420aec9af47ab818a36446d087ab1f3a3d3a3d5cda10f562e94649826519452e969458771107e405c74382ab04ca37da3d5cda1174a1e843d58f590ee220fc80b82bb1d0d1eae3d5808f28b136866f887011b413dde114816c9be34eec6d0c1fb29e238925d2d2b525162e92672c11919ca30e26a9c1e5043933966d0844919ca4d7ca5b827325724a9c15d94de99cb3394a6f82a51be10bd614a81e983d20bd2672cce50cfa5014a5e94de99cb339415594de8e6703bc079873299c319f47bb46d79872046436b4cdf808613740ad46d7857e3af49ff951b0dae03140f88fad19be368409c8d5299bf337c63e940b27a64f44670540b8cfa19740f182609f5b502c7d64d539aa615ec75c540b856e33929ffc1ff2a354f4e63e827519c14f4631785252462489c26c95089b43031463e92851b414db613a8eba974b2f5c5d2513f872252b25a7c197227d1b5e61c8ebd018a1b5c5d1936d1ace36dc5a782baa6db1b5c1528e24969f1e8495a876f17ae4aec5a7535ba552470c969c237254137ce2fb91868daf0af461c86d71d792f5e22188fb81ea042a36bc0c511f62e8c5eb86d71ace36dc22482bb0f424ad43b794e529a23d6480b92a10daa06b40438de30c4e15b46f946d791f6031c5eb86d726da0884969935b0e020a949af5141a56a1dbc8a0535b85624d6a9b6c1f526da1c929e7d4d301a54db60628ba325a60a947438823889203d4411535f9946445471f535b854a390a766c4031d994b4e06282a51aed481e7a392c52625450694592bb19c144563178fd298a718b47e94bd79e9e23ee15f86d7818a23ec5f38bf918a62f5c88a8c0b04ca1b5a88ac1ff03e2554c5e34bd791f62f5a6f9d55703a60b9c172815a91f73af406288fb17461b5e36b80c51b2248c431a862f1be63aea743c4031c5d37ce2018ea491f73af447d81f129c5)) (q (ReplayFast.packedGroup 6 0x3ecc7e1831100621d049cd930d0ffa0be49da83d11f821ad434a4031862201dc0188f6884fb07340d4818904fa142c8198f2b1f2a404418893c90f0e4e6c33fc07700623dfa13ec4ed039a06a4146825b03121b2428b827d04a23c0c7c58f89062219fc34a93b91bb519fe7c48311094613b436586c707a219fc17c87bb0f824b843fe93b51f26194c1e683bb1f0e131c3d7427d89da06a40c487470f0e1f0413e83d12b7a3e2417f8f6eab7b062417c95b306223e2c17f8f74ab67062478182ff1e0109f60c484ed0e8e175c3fa8785263e128c0d486cd0d8e1b2434a869d2b6609f40ea81ef03f616acade95c11e3e3c9c79195bf8986177429655bd89da0624ade8f1f277e3c8aadec4a309da20ccade827a84fb1b2434a869d031213b43a385d70fea1e1c9cd8785263e128c0d4827d0bb6081cadf95c11e3e4ddc186852d1e263c6c261804728e63c8aae0c189062209ecad5822f1fe156fe0c485331e3e09ec03b95bd845e00b40ae4ddb9e063e2c18893b51f2e1ac47c9427d8d921a5420486c90d2a1a74adf8ddb1e4e40bc188827d055637226edc6c90d2a376cade8dc89bb716e46ed55bf8d921a5468095bd8d7240dc1888f2eab774054adccfff06163cbaadbcf2b20220c2c7fd4f659e163ecc1858fb08fe73ebc7c28fcd0fe63f7a6f7c6cb0d92141435d86929acb3dfc3b3904c903f56b440f8f831f663da47e0825507ae08d46b2481f8d46094c6f78f931eca3e2426282350c2e207c9774def8d464f243c287db1bde0f5c80787671edd37be12986c705fe37bc6b286710c563df2adacfe30d464142ad9c6b9202956c635c9036ab5f1b34365812f059213a425f55ad89e613d47d955aba00e3fbc1858f1eab53131c2628ff8ab4f0e042bc84329567569c56b857f1565569e2be857b156d4dde263830926ed569627a8530ab47177c2af81bb0b054eae22893ab079d20d627a8834ab4315ec21951498d924522acfc45f08654e7601a819d09e64e749c252ab853a4aaca7785d2ab3b093c97754c9a99206440c5908e917322e445d8265116d566e0e49464a6a714049a9414180820502accc45106e948b6800825aa3cf062c84a4aa5a3ce2a941bd8ab2a3cf0e241c18e50a37346e484690a5031642628dcd1e7032e06448dc51e7a38206348f34aa1870e0e34550520381524a041199222a3bb48b48ee818b2405565e14d86dca86f0a740a19436ab2b112423892d925411aae35586d2ab27191482055918bce1cec3f2558f8b365612a6fc6f928323dcc2c794deab1b166c37d86daab170a6c38a93329e9f1c447a7558984e65592ac3c507271556163869418ab07163c99855818b42192c371513b88b611d25a7cb4f227555fe39f82ba9df3181477c4f1983363c62a7bc2a129ed4b360da92ccaafb00cc05453738a7e4dca219c43d086533fe1588cfeaaf70abc15b8d12aaf31f847d0557785560a9c1528d12aaeb117422f8afaa2f704c48bd555d89b65572ab9c45d08be116c5d05571879a091aab7c45d08be289aab6c3cb142555aea7e825eaad30064007809eaacf145425f509fa13a0c2484f5213a41a0c2c9095513aa260baa820c29f0dc5210e8208842aacb11e4ab1c34f0575553eab1954f2a31558e55582b114fd55860829350aabf10fc94d555d808a1d7aaadc0870219556627185b0aa332ae41bd8aaa9e2b014c78a539789ca4e5a1dac3b52a311d763ae80fcaaab2b9415d5553a38a0ba42728248aa9f0dec1588a80aa97136426e8244956b2ad4553553b89b61d7a71dc6670cde38eaa9bce1f01222a7aa89c0472a2554d614f94570dc54676a7c919caa4b11541b654f9844a53e2a3cc4a728f153e6146822729f1548e0978131035554765088fe914352ad61bd8ab4aa37051c0245519844a03b2a8acfe914650f2e1578a5a8177004400780ba878f0f2c1e3541b853a506a8dfce1b1fd2329a8dbd2b51fd13ce679c800096a7137c3294ae789c20ba2572cae716a62bdc1368ae4a367023c845514da6b21bda845c0971435421e3649350a10b422c8a69087031e066c842514da11606740c99084a10f421c0ca91b2a117422c8a6818b032e4212845d1bf236e06448455513853a0114a1b550f80be4d1a70ec43d08763872a4ed2bf293a0a52953d2a70575541e25784a30ca5540e29486aeaa031dbc2074b5384ee09ac5a94ae795ce2d841378b44a9ff0a9468754fd848e1864a66d52d299953d63e68478a97b0a9454243d988b60f62607c4bb09621a5a606cc0d18121e64607437d86fa5472a0ec4bb09521962a0cc4532839450604b857d22814f7621094bd00994f4622987a70dbd37c63198b909b4b135c26f86c48cab139c32a482d905a37c46d2482d8c5e20b2832ce3d20ca12fa8f2c4bf002e05725f3c4e302b92e8e5d18bf917ce0994605514380424782768d223046245ca5d4d42d02b6138c36e46d780224f4234cc011001e02f2340c4dd2a11071e23386f481ff4acc9ee843481a3450c07f81890d022ea406380d1038e072c76880ff0312031436b93e30dba106422984e70d321bca068c0c728320344094514da3ca063485150658a6a009405d4b4fa0ca06745a7513ba27645340cd9064a83303fc0c48ba9018e046474b821ea2872ea406380ff0312450c768ced1043d450e08c868105322ea407f8189018a) (q (ReplayFast.packedGroup 6 0x96c018416b825a185c12b84a10f1205aa17dc2fd05f63c7a17ec12f09ba0bf2706c611206d2fd636686c90a1a17f42e742fb860a08167ea80050d961b1c364828d1f16370c7dc825b032209446008031206613fc10282fb0d3a1a84332903117ee139c1f5865285f70644363800517fe2ff417d8403045e2fd4a168635206100c636586c90061370e96f9463200135962fc90149abf013c24a4837806a4f6a40fc6cd0d960b2cab347f38b9e17e47974005834600123e0c6cb0d92144c34847af8a220f84348477f898e0c5c3d747678986131481e902106be403a33fd2cf2b4919562f887c0863f357c6d78d7104d2383217ec6cd0d960b2ca4f427b8086072406dc0db26d109e630487c082031b342188293084e107c7fd8fe705963a1a061c6a3274e01ea023d5af0bb61f040238fb32016014426185dd201a142c808875b060a1d8c1e68f6f0e9a403a023d5af09d20b2436684310526109c20f812f1d0e143402390490bba000a023d5af0a1a011c81d8fbf098601443ad83050ec60f347bd874d208d011e16885dd0bc21fec80e831f0ec60f347bc874d207900be36386c90d3a3092004c6c916f100160c4828d04b606a40028f0f1f5e3f5402884f500123f7c06180471f96040426386cb0d924e1429885db0d3a1f04961802f1fb104063fe939b0929011e78781a91faa030c02886cd08620a4c213841f025e0b242748e871f9a4ee4ad7850b1fb6109c09782c9083e1b34218829309d23a1c7e680471e1e06a47ea80c309ea062436586c702023f7413c8143039619547ec869d277d040627a84c5020214bc7e885dd28e63f6213ccff1050e1b1c14686b5079a53f2061c31706223f2c7e685112b5d00260028f0f1f5e01447c281a91faa0624143828d27521e1c9cd800901860c1418b8fcb1fe20516ab887628187472c7b54009835200147ea8faf03123e149d485d70fea1e0497084f51e1e081c0e581c91fb23cdc0048fcb01860c1418887631f9a0f3445a8fdd1fb61a7cadf40c389863ebc7c293a90bae1fd432f84f50fe614bc45a802f8bba3f6a004c02f0986519a003c345261d00160d481890d9a1b2c09780050cbe19fc13d8fb91f16014412984ff00f61e143c39387273600247f7803500ee0c14ad5831505964064061822f040a09e40a28007097d09e6a07815d2062128c3bf83d1271508160078f7505fa0bfa061c07b0f0a4c7c12986c70d920bec13c869d057240dc308871c801306240d48fb900f61e1c9cd8785270e094c32f86cb0d8e13a4ad780071fe208bc17d869d0d4240c41e68652800f06a47dc805103121b2410381c903de08147a2802f001201c418280c91eb6030c060806102224c241e8800684f7001433f828d04b61a8c3b3827b0f82207c7c18fbd04aa130c2ee8dc31bf20c1418b8fb108061d8a40fc27b0f821a8c278867f0312014403d87870bae4e6c3fa95bf05f608bc40f84951fe5207e3e081891fe207241028f4900120c1418c92e7203909ee35184f10cfe06242ed820704f614cc2968319062e0c4426187fb103e3fac3088ffe903f3c147f847fb9f6a3ec47d9835f1f7909ee35187f50ff61ff42eb931f273601ec7c1804f04aa09ec24a822f1fe23ec23b3c0050cfe0a3412d81890ece081c40f85fb9f7e17ec7e3481f9aca1a8c278805100f620dc2eb8305062e0c443fa852d0982207c782c22f05f5207e36686cb025e207c7f891e50a1a3fd23b3cd650f823c142618f8f0ece3ef2782c6a309e214b43fa85d71b8601ec7828fbe9b871a8c6e18ddb80a21d6a6e1cf8304aa37e42048dc29acb1a8c27885db0f8235947de8f831f7e130c78285310fea4c343f88dda9e0b0c446edc8b51f6535962ed87c10d4613c402880790bae1fd43b38f911f1e4efc18888b51f111f0636686c70f811d9e02880790bae1fd43c3939b0d4613c417d822f0ece1d6c03b8009277e1304016815d039607247a447678d460bec117805100f21e1c9cd8495060a0c4440f88b51fea1d8c1e68f7b0ece411a45ac6cd0d923c1240fc65f084e10b41f18fe70ec60eec1e6881e8cff06a478f8f0b1e0613d4351867f116a20c4793850d1e2e0f5cad948b583124ea42eb87f500b21a8c27a88370a5a0c1426384c51e263ca41e6876290631b3436385db0bba3c8c3e0c1cb2a7919fe0c493a90bae1fd427a86cd0d961b2409795af1e26131c9bb852d1e2e176c16584bf09c63c8c2ee85cf1e4d00160d4828d04b6062436586c9000a19fc0188f2a8cff1b2c364867f1f8600c628880308cff014413e851120663e549e48787273612547fd867f060a1d8c1e68d64892b0c5c24a427d80a20b2c36686cb0d9204bcad784bf0982139c13e87c100623e5482686a511691f0636586c90f8109f636586c904fa1f06018903284fb1b2c36483171ff600c61f0869a800b06a4146825b03121b2c36480312b5e0014adb8f652b561a6cad683d12b6605a618883171fcd00160e686cb0d921f040028f1f1e163cac78982510d26131c34e8168800b1f04002827c8f831b2c3648f8b1f2a3e247c395ad0d361a4c1e8869d05f24edc9bb400584a200143f493c9200d001636586c90f0a1e1c9c3939b000a01dc1e880350d363fea13ec6cb0d923ee47d98fc31f621a4c26380350d3a20c2018c1cd03520a3412d81890d9213b413e8fb91e16) (ReplayFast.packedGroup 6 0x18d45f1402f80b60d7c005802f05be3cbc7f184f3276a1fd498680ae85bf00bc17d950c815f02bc7ff402f80b600bc24482f90d3a1ae47fd82df1e2a3caa17cc6c70d92184438d42df9fbe0674795405b805e0bec81995b1005e0bec8198fef06be1b2c364828d093e128c27186910d2640ac1e88f8b04b63c7c02d902f00e717f416f405b806a016c268800b09f20be43dd87c325c21d249878073067a0d140638f450c170724052449f805e0bec819835f1faa3fbc31380050d9a1b2c143841f051a10b40978247079e3dd40ad8235077a005c5f284bf1e3e144c0c88fb886bf00bc17d835f1faa40c4819849f0c163ee40c88f1e8c171b1c27386cb0fe114c6308860a893f0d7c17d90310d8e139c01790330d6a127c81580051fde10c420f934b1e8a0dd41a28c2f18621a9c3bc92a0893f1b2477c903686bf1b241af84c70986127a1afc35f0fee1fd43fe92e1261a4e6c2988ff91e5202be27980ae8a6300bc00587fb0a623db47898053239514c6273800b0d961b1c298865307760b643bf803f1e0114c635f86b520a10d7e279800b0d961b1c31b84e70ff614bc29885db0d3a0d7c32983bb1ffe3e0401f82d90f6e1d24797805309291fee27384f3005e002c36586c70ff23f7c7e58f6b0d6a00fc32983bb05b21eb498687fb0f823e141e8805b05f11fee7d781951e1d1fe60ce81931e16139c36586c71e561fc635a865307d61f0231bc00b1fba18dc0ce8f288c6f14bc29885db0d3a0d7c82744fd9842305c31a8be0805f13f417d8e0d005d13f631b802f09fa1fc40ce8f048fe318447f144fd8bb613f400593850fea4c343f88f850016176c3088f2f00a64e7231bcfff0c2200be31b802e8f5f10241af40579ebe3fcc02b84c727790b7e36686c905bd147626384c30a3900be01782fb206e412c7ff8279208a1b24963800b000a1fe49a58f51068a12643d787ac8ff30014016803b02b21d9e0e48f50805f1d9c31b802f0bba09e4822402f85f61d9c31b80050ff200bca868c568ff31a743b3863709fa002c7ff84c70a561fd43d7d30d0fe23e5a3c4cfd9033a3c8a3b3c2fb206e18de36486c70a3d182e35f835e805f197c01795b48b070a34123452184f240aa28fc489093b0afc390435f8d8e1b2461242fb86620bea03dc19100f50bee073860f093a122c1d441458a7a12fa005c305028a0bec8e2800b0a3e0d7cadc451f8a3e0c3c1858fea8a3f3c6c1838f1280170c1417d91c50016051478b8fe7062a400c274d01506bf12241af449d86e60014218841f04f2566c1ba42fb828a002c18282fb0ec60dcc24595bb06bf1b1c364835e86e70014218841f06de075c1b6435f8d86182c38d42fb828a0c140028287051a0d7c2ad82fb19be55c40a28005060a0d7c2ad82fb03ae002c218841f06da182cadd42fb800a10c420f82fb200a0dbc300837486bf0514002841f085a0d7c668939286bf0a1c1468d9885f710c420f859f0c1e0dca0a2c2fb00160c140028287051a56ac0a28cd085f7002c182800502d233443b1835f02d305a478b83091e25098e9a08f1b0622400a005c00b05f6098c1828319093a0fa4023819d032a13a497e8fb089d304bc274881f1f5d0fa60808763000a33441afc287051a55c2080c69d0d961b2408087af1ff504063518fca808f0b2c17980050d9a10c41498427083e04bc080900509d23344ad791c50ec606e440f8e87045e13b4286833d0776147c0239049079a411c30b86371036175c9d48f90808f56bc276812f09d2207c179800506be14b4adf83e9008e3f621afd1c5067a001480281b90fee1fd439585d706be157c2ee858286bf00141af83e920390d7e21382cb025e107c3668431052613a4743835f00064ea47c7451f8ff63efc2af85dd0ff256fa080c0051fd604047fc85211f624b7c0319001049e440c1e883e11fea3fec277851f0c2e4f9a290c4f500a22fd47fa851f0fea175c3a3824f00623e1c12b8ffa8a3f56fc28ec2791fe5040616582f3000a1b342188293084e107c146812f09ce207c743810104ba3f2c7d8825317fa1afc7ff449d84c60bcc18286c9098612747f5849fab523fcc77c8ffe893b1d8c1e687668017098c17e8305000a3c7c789900519a247143b1800b0a42130c262851d0a3e3c8c794859f0c92315a005c2631e2656bc2868f27084e0b2c097841f0d9a10c414984e91d0e3cac18287630776471419e800519a208bc80281b905fa3c7c7b2849d093e002c78d85e1079a3ca434f8637103a20142c18f0280173d941318f132b5e14347938427059604bc20f86cd08620a4c2748e871e56207c785830509da001417e8f1f0d921e24400872b1062175c3fb8f6900161d1c296866711b53d9609782631e2613a440f8f0b2b5e143479384270596107c366843105263a1c79582fd1e3e04b41828763077656bc276800519a208bc1e68f290d3e185c31b881b0fda157c781c3e91e451e26ad7850d1e4e471419e8005200a06e417e8f1f06be3c8c41893de84c70bec18b812f0f12207c1898f0b0d961b3416584bf0a1a3c9c213841f08620a4c7438f2b1e3600141468f0304c6095c4188f651ed3064c7874f6597f63c163088f2e8f130bec1898317060a3c6c250c4e709c6128c26382c1051a4af4a13804b00c63c0c7858f231e523bfc27a8bf51e4e157c0ec816b1e56)))) (q (q (ReplayFast.packedGroup 6 0xbc1b9800b000a1b34365812f203a015c80f84f90abe036c25f85050a12408c7da815b2b363d020adc12d099a0b0c3648345000e1eb498687ed26a6185c331866b20421b0475040db807600bc80e805b09ba0dcc002934b1e820d144cf4057807600bc02b85f3204d015e36685030d92173a01dc6cd0d9200ec02b85030bee173a02bc03b00b6036c19f8009005e0dcc36686c9015e015c8158fbd032a3c8a02bc1e30a1e176201dc03b00ae00240ad860d2095056e793902f033a3f6a01dc057005e016c1b9815b205e137417d903b099a002c002934b1e9600ec00387b70e9251ac793415b80b6015c017837305f640ec19f82f3001614642f183331ca1015e017837300b60bcc0ad805700160be417d902b0bc20ccc72f42fb8d9a1b1ca1a405780ae00bc16fc373015d036e017837305e6002c06d4057805e0dcc02d82f302b6002c002805709464d2c17d805b005e0dcc179800b05bd015e02d802f06e60bcc005805705bf0cfc06d405780b600bc1b982f3001640ac16f84e7207a015c17dcf490682036e1998e4e80af176c27c802f06e6002c02181c901b6015c3528fd885bf001436686cb025e4d2c25f82d99e920d044cf415b8d9a1b2c09784dd05b212fc4cf833f0682056c16f860d2089056e00286cd0d8e16a40ad42d989ba002c00286cd0d961b1c28482d90b520be47de91d10f764b849a58f4900760d0416a8e4f261e14f41dd84d10ca640f217cc33f0bbe3a0216cc4dd0016001436686cb025e176c16c833f0682056c16fc00503ae0be202dc02f06e61b34363805b1fde137416f8ff30b5217fc7ff42df80b63fbc0178feb0d9a1b2416f85db0bbe51fc7fa42df80b63fbc26e802f1fd60dcc00580050d9a1b2c09782df05b33a04727899f0a7212fa0a2c34301960e3a057c6cd0d8e02ba02dc0091f9606747894009805e016c1b986cd0d8e00247f980af89c61ff2004c02f00b63fac1b9800b000a1b1c0048c21182615fc1a18bbd03923cea004c009005e0bcc199400980b600bc1b9800b000a1b3436586c7025e137460a82d900123fec28284bf11ae23142bc88d280131374017805b1fd6001436686cb025e0b6405781450bbe3fd42818009097d02be0978005005e016c26e8feb06e602bc16fc34326963cea16cc6cd0d9614e446484be828b0b64469814518ad0b662a5853911aa12fa057c69d0d9a1b2c36386c9118a206c25f83ed0c6e3ffa02dc02f06e60b0c00580050d9a1b2c36386c9025e016c01f80af099a0b7c26e82d9067e304c61888c5118230cc98784bf0f5a13b429e85030a0a14e46178c2d0bbe15bc82486610fd90b6616f84dd015e133402d803f005e0dcc0058005025e0bec1af83bb05b21edc3a494091e350d7e36586c70d82194a17dc6cd0d96107c363842d079e40841af83bd093e31244658579097e14e462242df815e016c01f802f06e6002c002841f0d8e10b416f84e7079e0bec27983ff20420ef46248c270af24e321ffd3db259e1f0a17dd01920620cfc1de8c2685bf02bc266805b007e00bc1b982c30016001436686cb0d8e1b2409782fb05be406419f8c31118a2304619930f185a15bc25f87ad0bbe13b42eb902f0fda4d3c2858fb9206619b497742df85f602bc0178373000a0b7c19f85e318590b7e27980af099a016c01f802f06e60b0c00580050d9a1b2c36386c9025e4d2c16f8f410bba0d14003901f186223144608c330f5a4b842b784bf0fee1fb428593770cc2408a17dc0af00b600fc017800b000a176c17d934b05bd0bee057802f06e60bcc005800520320cfc1998c1285bf1334279852f0fee4b849ed80071e8102be02d802f06e6002c36686cb0d8e02bc80e84e30b52176c17d901909e64e341dd83bd2042194c35f9026815f016c0178373001600141ff87970caa02bc3bc83bd182e232c3f882df20551fc600286cd0d961b1c09781d709c63d1425f85390b5102be0028341184e0ef405790308cab00bc1b983ff0f2e016c00284f30fe20d048148c270bc20ef4823865520791fc602d802f07fe1e5c28c82f3001600143bc83bd0666305a3cbc6cb0d8e139c329869d0d7e1b0481b8797208a00140eb8f5087ff016c01783730016107c21683cf09ce1fc4002800b103a1fec61e83ff182920761f38c148ff700143fd8c370d921994620481b9866199461447fb89ce1b3436387fb0ffb072c2d847fb8d9240ac9d880028fe30eec36686c70d9213cc9c685db0b52411435f82bf0e391f0e27985e327091de6002903d03ae3d3231bc5390e3513f636686c705f616a224fcc31118a309c25f862d0a7a30ba1afc6c7182e30843168c1f0d86409a003c03b000d0bee2ff902685f317fc7a842df89ba00140add34b1e9102be7ee8005118a1b34365828d025e137425f85090a0a09747e0904d04a62fc202dc05b005e3dc416f83730016001420f842d079e139c0ad80af1ee90b7e002833f06823de40eb8f3282b71b043648c13185e30cc1f38c29276219947bf40af8d9a1b1c27980af1e6640a42ed85e30b523de2057c0052695016e01783731ee2016c36586c7015e194c35f8f80815f00bc7b882f30016001436686cb050e1b1c146812f1efa091c27e815b002e010c25f8f0106663ccca4a85031ef5016e0028287083e1b1c146842d09c6139ca968f791efa0f3c19f8c271862) (ReplayFast.packedGroup 6 0xef4804823525d501ce327926680b715ec02bc43d0da9011e0478a2a805f00bc57a852315ed00ee1bd83871d0100be29385291755002e23183a6801300246288ee90a4e39c2004c009189e148c60d40098a4a14a4737400787063a6a002c00b0812001c0058009000a33442188293050e109c20f86c7005e0b748ce402f800e03c4005c287000e1d8c1e680050b063342004c00707ea0fac3b140078012001c031851526324bf2003c03b00120bf401780070016011c7f78fb9006a133419f8051261e1edc3a4805700ea06447ea405780120bf4017800706f20dcc06680cf1eb609ec7a24047807600bc003837906e6002c00286cd0d92178c26180471f6213d40ca8051205a016c3fa81d50bae1d1c02b83431e764d2c13d84a31eaa406c2ec8ff480af093c004800706f20dcc00580050d92304c619803102023fec617866f07e630a2023c0070076178c017800b106e4b843fb902d008e06747d74047801600bc01d80070bc620dc97087f7205a0cfc1bc8373000a30b49c284ef0bf500ee00482fd059600bc003837906e6002c36686cb025e00ec0728ff3205600d41a08f49008e40ec28684bf09ce40f402b8fbd032a014413d8f5f019a01d43a192e120123de202bc0e50012011c81d800500e5011e0728ff3000e00240238fbd00c6001496f851500760d047a480430392055497b83e12851011e072800700763fcc1a08f4900120bf4815802f006a0de41b9800b032a50f413d8f5e8077001c1bc837301b6002417e800706f20dcc02b802f006a001c8cf87b70e920394023803b005d011e017800706f20dcc0ce80af1fb10026003837906e6002402380af2015011e0048fe7008e401c0038379005e0ccc1b9800b000a0cfc609819d1f99011e01780091fce00d4003837906e6002c002812f09ba011c80584cd067e4c3c3d8880502b606e40eb900d028a176c99a86c32029075e2ef93de82b700247f38007008e402c19f802f006a002c266930f0f5a175c26e80050d9a1b2c0979425002e12fc282850920223ecc03d8fcc828b1b343658503097e26ac2f99014808f002417e800706f20dcc17d85ff202900be0178009008d00be0048f17000e0de41b9802f015e3c8a072c00706f20b7a06dc0af1fe5015e057902a805f00bc16580070016001436686cb025e3c7c7938f130a1a12fc2738f2900ae036c9e687f725c2402478040db9e3e13d4785807380c64cda02bc6a51e1d00be003800b000a177c78f8f1309de00bc77d902926ea1ec43e780571dfe3da478581e11ead015e2ef8144805f001c789833f0b6a0de41b9800b000a0a449a5827b0946139c77f8f291c9e00bc97b80631e1607b4a37402f87c20fcc795869f1d05001e0048007005e3c7c023c2fd1e2d00be003802f0012011c803800909d1011e003802f05fa0c941024007805e002400380471fce3fd445a85f91ffd011e003802f008e002478b86cd0d923c9c28687f2808f001c0178009008e403402b80091f9a06748068d65202a002c00287af1839015e01a80570986002400586cd0d92176c0398fb32b5a01447e6875b2022142c3c185d080b706540288834808f001c017805709862fd41928519001600141468fdb033a011c6e1825b1f223efc5f7825504f9011e28a85111f7e376c8244007805e039427780570bba130c00580050d8e016c0ad92e1064a036c0ce8c21183a18440238035000e12642bf87671779011e1f4804681b7015c261800b1f9600d4003849901b63cda0adc4ef0bba130c00587f70a5e40b40ce8faf064a4bf202dc0570986002c787805b0fee14bc29586a50d461fe4794405b9e26015c261800b000a4b840038efb00b64d2a072c05700123f9c78b803509de1774261800b1f9a06749c287f725c2001c24c8f3d01b70cf4072860a80b70c9425040578012015c13c900a80af0bf429082cb0d9a1b2c364812f00ae143425f85cf09c617e482240578016001414682790a3a3fcc81d82c100ae0c9402d903d01b6000c1f0922d0061036e3648c23117a13bc3a786170fea1fb482285b70c22307202dc2790a62411202bc2790f1100ee6af8f8e805f0dcc01780af203900be01d8feb0012400c17e9019098e002c02b9021005e016c80f80db1335016e7e8800920060bf480c8057204200bc01d8feb098e002c36686c90a1a016c0ad85db0ba207240f18f411f6a19fc003415b8012400c17e90191fa2016c02b9021005e3fac00585330fee4b848048f7081b71fdc970800702b5015e004900305fa40641658feb0d9a10c43658293084e107c09784e7103e3a1c25f84ed0a1a407c2ee90231f6a131c7e8819301863c6a01dcfeb0012400c17e9019098e0dcc00580050d8e04bc02b8f4103ae40741a2800725c21fdc01d902109ce036c40f8c31177e3ed42bd902d1e3500ee7f584c7000e4b843fb8345058200bc7e8899b203e1434161805b00750b0e363805b1861075e36686c72ab1015e004900305fa4064002804302b2139c810802f0946075c80e8feb098e0b041b9800b0d8e036c01d8c210812316a01dc6cb0d92409c01d902307c21ae4348403b8e9e185c27887f500762efc45685730fd900ee2ba857f11821fb2017c6a51fa1002601780090076015c06d901882b707247a040db9fa2016e0ce8f1a80af00bc01d837309ba13f426e803b00b6)) (q (ReplayFast.packedGroup 6 0x182e99685fb823217ea302c01f004a532a2ffd2b5289917ee1f685e3803e0094235881529c517862338c0e8bbb117c44d45d981be275a2e7c12112f116f606f88a88b6f02b444d45a98d9252aa2c1c60f074d15d6150859d0db915ce15090788a970e64232c45508c914f65eb91af078513c62789213214514ce043853186ea18241b742f5845a0bd2297c273057514ae38a859d27c5148638a87e68a3b0a5c93344fd88aa522a27cc223207113c684f8311062e48221cdc453079d0bf61cd82fc868b491c1a291268203037c4d884b70952005c1648025014e16c448380971fd2447489692b5067e0402277c39f248d13a64c4809711d513361c688628987037c4f444a18bfa461a24fc7e10ede405a244c271057512061c1847688ff0a94155896a88cb0b341649406886326244c984b709520b3416789970b5215e4000904508690e3e22786c7059a0b3c082838e87ff22ac056892887e70fcc4d5857f11fd0fce2bc857b11dd0fb606f898287470e8c1d3844d02b50e3e232843486e713eca17436391f625221a3c09111dd0d0643788790af6213a17cc44d28b9072622680a081bf037c0e4827984f20b2c16682cf05be123423e8485060e404c80a843484f30b24246847d090a3ffc7fe92b28393037c18284b109520b2c1b181c9062a0c1c18990c106e642ea0e4c36304f20be40e489c685f70c5ca6241c983120b2423c87e1256a1dbc0e4834125523d649508f31006e021c268856d06e203c44d087b70e6a04f405483471266050c477928b05f6084c43143478c5e0d1a1b1c2c905f20d8c92382cb246a037c18284b1095242b41888373247d0d8e06f82cb05920d8c1c7923707d30c64855438f85960b241b1923d01be0c1425884a906e71b0c306855286c7037c164830f216e037c186830f059242bc06f82f9061e0c1422484b109521b0c2a985ff06c6021c7ac92b50fc2271c1c4847508be226c08b886886c70b24858837120b60d0c4cf427985f2037c13c8305096212a416582c906c642b486690b906120dca1b1c305096212a4165838f060e0c4c860836321750e3e18284b109520b2c16490b721560c341b190ae84f30be406f8305096212a416582c9071e09e43f08479062a0c3c18c923d06c648da13cc0df05924ad43b782791eb23cc4043856d06e223140378863022e048444a82a912e10e3e06f88cf00de21b408b8121113e0aa44be427981be0c1425884a905960b2413c8341248e48d41888373a1860d8e361855886bf0a7493c4347880626b217dd2a10c4e1b3c25b84a9059206e42d58fe900b626acaab89e485f3039c06f8305074e0de44e384790fc20be495a886912324a2c15388f5041625e217cd2b503ea21a494588f4828b21cca23890281bf037c4e3814505bf122c246847d090a409481392b281bf05144c6844905f20bec16f80df05921f8495a876f03923d649508f31010e189c2b6955713750bee06f82fb0fc20d0695a876f1eb20d1479842fb828a263422482f885bf051423c80df131a1f840e482fa852702443ba40df81be10244c640df828a0a4c06f8f5904fb4ad4080c7e108f1037e04380df028a263436784a9059a12ec164810113a2267c8c2865304fa26ea080c1450202025c04882c901be491c16f8869041a23d217ec2cb0592518216fc6cf057e1c9206fc1450526263417e80df07360e4c4cf82df13990bf60a28293131a11247ac92b50fc20be623b845b07ea26fa06fc0df10d10b7e22495a7262615e4209834681bf021c0a281010526037c17c809105bd0be60a284490d9e12dc254856d0c0a3cc42d4871b107a0d8c36487cd08ee116422f92b3020a226a16fc14505260b7c17c845113a211e43f0876f0f3226ea17cc14502020a4c16f898d0d9e100422b42df859a0b241ba89ad05be0bcea7a883c85bf0b2416792a10f32189c1e789a081bf039c1648145052626341988479216e49343f092b50ede3d649508f3101be1a9490740df803e0b24012887305be03241c8915513fe037c2ee925085bf21cc00b82c9004a02844d6809122390a4e0a28101138d09f6316924282030b24080848d248d05164c6827d080a0a4c20482f306f205144fc92f905bd0bce13c829305be100420289e285bf0a4c1fa86cf095212ec1dd865305be10144fc42df90521f84164862d24a63fe47fb848d05bd0a4e224829304f21f841fa82c28527112417987e110520be416183f305250bce1bc82c9256a1dbc7ac8f31010e15b41b882fb0f3210244d6427d931a075c1bc82f304fa051422482f90fc21dbc79882c9256a3d64043856d06e20bee20089a085f30b0c1f389ba84fb0de41fc827d134105164f189a708a20512179c1d7131a07243f0882908120a4e1dd86cf095212ec32989d1080a0de41648799107a1cf47ac808705260514979841f07ea0b7e31692c506f21124165801f002e0b24161893b13da0ccc28c86a70cbe19a4124895d0b7a4c92161c27b08e90a4e014801f002e0094a978fa107ea268a13ec44d028909ee22d89be84f34ad43b792911eb108164cf83811399075e1a0833f295d072695a876f25520ef4950415b8d92118c9594101891212040804145859a0b24a2e836f0ada021ca57410185923ff47ff847f256503c61de82da81cb128c25685ac81b7013c0199470815f01f406484ca80eb) (q (ReplayFast.packedGroup 6 0xe8c08b887883932de42d482df002e009408f838f03920fca167c0e101ba0b7c5bc86e90dd60b3c24189c709de1c942298455086e112e23c87e1256a112ca268fe9022e218a225c8ef1e8e045c4274437938e11e43f092b508620d0447b847b054a03d447294290c150d0623c87e1256a3fa41a0443191d23fa44b842cf8d9216a49598001059e10c44c088e90afa25c2218c3410552228c2be888486830aa444a42cf802e0b34164802501630dd4058836c81c30b7c16784b7095216b416682c90682271c24580e10f050d065bc82df059e16a425b84a90b5a037423780e702510c8e18490d481cf0b3416480e701c1037609080dc859f12dc25487790b59037616780dd05be2de42da84b709520d041918717086216b2191c5b516f20b7c16784b7096212a400b89c709de10dc2f286f308321ff440285d30f0651b419181f702b2421422545e596f20b3c2da82df01ba0d044e384ef05361b2425b84b1002e1bb42f292b30dbe0a2ca0e87fb2a7d17965bc82df01ba0b3c2da8341086e271c25b84b1095211542d687fb05be16d4254801f002e056499b91b9089510de5bc82cf0b6a0b7c06e83410ada0a6c37089c70bda0b2423c87e1256a10dc47783a5068910dea268fe910c50d062f684a909760fcc4e384ef0ca6130c23c85fb0fc24ad41a084b7095216ac947862d0f9e280a1f9c6c908c6121425b84a90b560b3416492b306ea057c00042cf96f21bfc1f98b7905be037438586ff0e0a12a425d8653096e16ac4e386e90b6a048426184790fc24ad416783418682037c1d1cfc9120d0b3e00184790bf61f9439d85e50d461a7c91440dd96f20b7c36484b709520b3416483a301ba1c2c37f85ab059e047421b92b30002057c073836c886f114421b89c701be241c4d888a908be1f0a1f9c0df14050b3e16f84b7095216ac4e385b50bda20740af87cf1399057e1f98a03120e15f44d840dd87460b7c5bc86c90b6a12dc258815f059e114c9f193dd0ada03744e387fb08971f3c46940dd96f21b24167845327c612dc06e81270863122c3c1415f87460b7c5bc84b7096212a416582c90b56206c2f6881d0202271c22583fb07f210c40ad85530916057a40ec2cd0592566240dc2df096e12a42d5881b0896114408089c69037206c09389c690370b7c16682c901ce547c3fe43a385be2de425b84a9083210a43758463138e10041d185ab0242201616682c90bda0dd43fe43a3896e12a416682c902424f8c2f683a329051ff625b84a90b5a4f8c08047fb83ee174a3fcc3bd22e50b7e16f84b7096207cc2e947f7810e4b5a16fc2df16f212dc25885d303e2523a3f9c44f02b51fc637f8c388f9f564423c43c7a82e50521cdc29f25950b3e16682c9059e0f1c1cd416982d256aa3e5c2a911251f0ea1c8fe88f7704a41d284550b511ec69a187e08f5f037c506479793060aac5064783896e12a416682c90bda0dbc1b8877988aa16aa3bac43f08ba11dc15b87e1108e4d0c44a44cd899a21bc1c189aa899b0e042664767859a0b241bc836d040918160db90688b9f27341c6886889fb50e45eb44ef81be13f42a58605022e102420183f708de0b243ba85cf13be263c4f989a3070e1be416984ee8b9f1024302811702421d9c30281171136116c27e843f07ee100c2048605022e037c0908775070e0abc3bc85cf12b11de621f838708e61f8495a854b08de1de4154894c8ef319f427c825f05021de48a786c1073e19b23bccbd7128d1dd621f854b13de27944c988a31356116c1bd84730fc24ad41578bd712c213e449f476791260aa44b644fd8c0a045c20484fd0ece0e1c4c647678a9627323a7c0df124913f621f85dd08e61f8495a889b055e13f42e7c4730fc24ad420189bb17ae173a27ec40312b22f5c49680df09fa259a3a3d4a1230d19fe552838115411816204854b08de0e9c30285a9086e4e84055874708b61d3c33f820508aa176233fc4730fc24ad4336886101be4a6c7a3899711d619fc4c4466d85960b2433690c306121d6e18890ac8e9f1b0c35d8f728e8f0fdc4df467f8df230e2302c6050bba152c20186c9113627344bc886913760e3421c84730fc24ad415782b317ae51344aa8919126e23d4672842925591816154889a8b9f13e449b454b8b9e0bf617e854b1f3a1812336c2cb059248d417d92548b9f173c2a582b92659152e17e840305fa10241fb85d90a9610fc380898d133e26fc4dd837b05a6116c1d584730fc24ad43e88fe9077e23d431385748c6f1f2c3f242fd85fa176437d8661133d178e43c944d120d0bf62ec85cf01be10fc37d82a505fa178c33642fd8df60bf431b867e8e6b46dc3f0467f8b9e0bf433f86fb054a037c21f88e50bc73fa495a87e10bc519fe14f86fb0b3a4b8c20c8dc50cfe1bec31b467f854a0a9c48842fd8b9e10fc89d87e1256a1f447a38fe9054a176437d866d0fce0a7c17e820703ea19fc106885a8cff12c400f8183268d0bf600b88e5109e23dc11183ab048e54fc31382fd077e0b4c475466d8df619b415482a7110a205446e466d854215d42ce9167283919862a58c3929a1121e23382cb059e121a32ac26d057518de8c189be8bc744ec2f189f32306259a2f1c5e30bba11d22f1c1170bc516a608285a88bf7037c50345cf8b9e17ea305c9331fd223822fdc5fb0c16226c0ff82b31231) (ReplayFast.packedGroup 6 0x1cec7f485eb10c615b496b4183909e53443e1886281ef03dc0c142cfaa661f820c1c119113503de167811901460de409289c708be11dc3f092b501ee0d042a58182868350ac47f40f781460de409289c708be11dc3f092b5059e048415a80f703fe2732167c11901c6028c1bc8125138e0b3c441834706890b3e08c81690bb604944e380a306f20d040c182cf0a4a27421a3c45f28710b3e09289c701460de4090816902320b3c25884a901c615542f686ff2252023c47a434181c604944e3845d01460de423b87e1256a0d143f2873b024205a408c85db059e12c425485550bda0b34164942b120614948ba82bf225215b496b8340868b50ac4584169824a271c051837902420464434843f09de05a40c1c90b1156117ca204169824a271c051837902420464434843f08ba11dc3f092b5056e50ac442415d833a066484740e38242028c092821106c2038a07bc85328562372071c12103ee028c1bc8125138e038c08c843f0306211c159885281c70d1414d8211004a12dc0fb81b701460de40718125138e02c425480170dfe1bd437880f7083210a422c89cd04b2421c971815d0ada06ac28c85eb102e1f340b443458242028c1bc8125138e046416742f9a5ea4ae2167c5bd08be10fc06f94390bc5060e0c1890b07fe4a6a0c1c45d08ee1f8495a944d056a23720b4c43f08ed057e22f944681ef02c437a85e10de1028e09080a30f0604944e3854b0592028c2f6810106e215b4ac580f70146057cac580df120d057e3c180a281ef511c07b410188ba277207bc2cf10f1029e185925e814704944e381010746040425884a905960b2405380a301ee495c92081690aae08540af830b218905a616480a701ee4904165925702024314107830b02bd03de05184b701ed028e08084b7095200a400f8017004a05a42d68211042a07fc05980a322f602a433688bf09d20e5a0b4c0a702020b2c1649257248249b4184815f0596495c1649241061212a4014801f002e00940fe820f22f605649fc88be82bf26244758017004a028c8918860814f0404058856d014e057c0b4866d030505a638a861282bf029c080866d02d1029e2b68101096212a417c815f0aae154c0d48711014e02a217cc56d020212c425482110c1a156417c833f8d82565a17cc017095208440ac80a9003e0cfc1b1418391d626242be899282030b2c16481010665029e00b82c9004a49ec053834505f2449a080c4b7095204042d68183016212c400f8017004a048405182bf068e565c9f186c10832155437a81f7017e449c866836d0192457a1a3c4b7095216b41a3439f88ba511a1b6c87f056a214a1a3c15f24f50406090810086830d1c427410183fe040438a818302320376012801f017e03748af4101824a271c16582c906661834080433f83fe18349958285a19a06348fd4205912a3fa44424183824a271c0c1834110d1060e09289c7042a08120b4c98911d615fc4cb40e3850a1b1c09284b70952038c2d88169074a057c1cf8331041e40ac3c488c882d30a1430884b70d8e12a407185b1208a038c14280050d8e12c400f821103fe183c1b181832109038e1668285083e0b240b4837501c60b34164841f02d217b41ba416985960a1436384b709520b242d58601072205a44c642858d8e107c16482cd050a0db42b686c9024a271c4ee89d705b31174167c43d0e6e1b52142c6c7096e12a400b82c9004a16c414280a3059e3fcc16c901c859f1b1c16742f9837623ba142c125138e085414242cf93ae267c2bf88f4850b12dc36384a90b62107c3b3815f2039056e18683e8824f2f0481a40dd913624640568868816302c409380dd138e0e542f882f8824f0a140ad812707d9056e06e848b138d049e142815b01ba271c05884b70952005c1648025090a11f409380a1041616c479c92b3059e025c048884e859f0b241678f49067e3cea0adc9790862056a142c0dd138e11f4242848d01621b1c95982850be24b8a218c0dd0246271a1f6c0df13610e5e886818f22410d8e46288d70afe22c2191c9b5012221fa0adc2ab01ba271c13c815b080a26620adc0dd138e09e40128017014202c400f85c90e0e02fc242815b080a512443042cf89163cfc7a0848508fa4aca06ec323055603741918363072e0b3c1f6843f12e211741f9c7b108ed0fb6155885e859f0d8c19180dd059d0d8e1b18397872e0c8c08e82ab12f10e8e4cf837b13190e5e19182b711350d8e43480dd06830e0c4cf432381620b7e2a589dc859f0464090877484330d8c4f540dd8162037423285f90cc10376058854b01b9072685b8323218103763d780df0f2e0adc08c85bc81630b341648b7901620de406e89c70392176422a85a906de021c2ee80e6839303744e382050161039e21f847501c31f8495a810c81bb02c41bc8b7901ba005c16682c9089a0be40ad836f01ce086206ec0b1024627344cf838510d102c616780e105be2de400b82cd0592009405880dd07e6027c05383972785037622787f3050a4b8a058c1c901c2037416f89c7016223a41548884816311e43f083a3256a005c16682c9004a0fb41a0845501610fb616682c9086210fc3fb810c87470fb415485bc871f0e3c1d192890d42489a1d1c69f0d4a48ca1c7d23125261a8c94341c985be2de40e489c708f21f8495a85a90896114422a84c301be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183415f80dc830700140c18f9f1f4e08d47b34183a67a08cc11b8f6a82fb39e46c492c51cd5036e5b88b33258a2daa031c0051f463f54018828d1e3e065c06d81ab1f7205f40318183206609741298bf283073ee40028fa300663f540cb86cb0d920a342888f8b04b60944349869d0d620264818417d8062036c7dc800503563f547d18f1f032e0a347c5825b2895036e00b80051f463c7c0198fd5032e1b3436586c70d9204c47c5804f02fa036c3a1874125c24c44986817709a640648188183103e12fc80384ed26a9060e0028fa309ca137c7f79521205505f678f86c70d92018c0be8fef062a060a0bec131103e3f547c5804f000a3e8c0198197051a139481884d30ef64e6c038817d203203347ad8f2103c21ee2031c6c70d9205dc031418382ee40620bec6c70d9205de308851e80f3001426484c51f4d018e13190191e3e0c3c80340319e5e01e40bb8063206e05f401880051e323eaa0bec0051f56018c81b807902ee3cbc0be92fd1e3240520bec06320a240dc7f180051f563cbc7e3807b0f024c448cd8f8080c701e40318def20a1018e00b807900c63f8c0028fab1e5e065c01986cd051a10b40be86c1209e134c3b985d700f63f1c098850926e606120becfe304f601e40bb8005050e0a3413c82451ad609547cb41779fc61a740bb821920a21a8413c904e82ef1a747f180050d960a1c36386c9051a40dc35295b5209e1a4c251820480f30b0c03c901520020a34a314079802e0b0c09886cd0d9601e481b8509097e069c0bb40799fc600147d58f2f032e00cc18884c91f2e036c3a19311030604fa031c28d00f2096c03c8fe3000a3eac797819700661b34365842700be05cc031817d02f23d8c08a90150a6a05dc81b831109e62f4457480ad268905de7f180051f563cbc0cb8287051a136426d954b209e56e41198be080f33f8c0028fab1e5e065c36686cb084e10b403c8063202a3e5c164905107c609541eb8bf71b8205dcadc83110a6a136c81b42c980c6405479780051f561b2c36485130d261aec34e8f19206d01e603c9051059200c6018901485933f1c7f180051f563cbc0cb850105921e1c16542c99f8e140403c90511fc600147d58f2f032e00cc3da82c9209e134c3b985d7059750bc7cb42c98d8e1b2435a9531278e08641dd8fff0efe40da03ccfe3000a3eac797819700663f1c02580790f024c44269904f0f0e4e6c12982911f2e036c03882c9202a01847b180cd204e2fd482581ed03b23412164d3c72b710b0e146825a84f3001436582870d8e0a3413c427b800a3eac36586c7045e08cc82786c1256d09e612192b684331b2c3649504840b090c9b74183800a3eac1188f80828b1b1c38a93dd052904061448283048501f603e84ca81bb1b1c36486c30e39009609c81c0803f098437486b90e45005e16482cd06c6005c00f89c7004a152c0808145114603743f087e5256a1cec2de843f021a021c0c188470432081422a837506de15b41bc83930bd6148c3e54219828a005c0c1884706c60a9c0f988888307007c4e38017028a10fc06e87e1256a043404385bd059a0b24048942b112a4bb444240dd81ba005c0a2889d003e3e844e3414585520d8a080c363002e007c4e3802509de0aa445340dd803e271c01284ef13a204041b1826d01b90406012848712a9037606e8101003e271c22f84750fd61cfc15d836282030fd40128487003e271c2a584ef002e0d8c45388931146223c1c3826d2ac9037e13b82ba81bb007c21f89c6804b0d8c1558363002e0aa4455401f880a09e44c64017802e007c1fe89c6803f005c23780dd003e04042018a08803f005c1f589bf002e0d8c21f846f01ba1a741558117003d005e08b811b002e009406f810185560d8a06fc9c7087e27d406f8a0d003e060c3f092b50431007e4e3801f01634b6c7d04025802e046c4e3843f022e0d8c1fb81010fc24ad4155801f90fe271c086944d068a0c8a00bc11b138e045c1b18017016212c425482fd230e16a4277872508aa133400f83f5090e154c24784790cda1fac4a789950e7e195200fc11b138e13bc05893a105fa045c00b91870e4a007c01287bb017e0b0c13d814485870b2c16483330815051608d89c7087e13bc16187e30e721f8495a80b126c2303c32f801705fa461c39285a908aa045c1b184b1095214642aa932f03de051430582730d59086621f836304320a7c3228247044611fa1b6c7d30f910d8e00b8978868f0e34ab24101820211d2191c0170f5e0c8c485872318710d1604382cd0592152c3d78f110645060e21f847508f2060c2e74341871a11e206ec9c7002e02c417e91870b5213bc229872481471a0ca02402988c61bba00bc12110d2046405181f1123204944e3801709de0acc15a88aa802f27440518029003e005c01280dd068a080c8bd40dd814607c434e8341096e12c425484bb0232419406e8203057e15541a385b7059645848ab914722a6148c292937d22710d1e1a082b3114503761a080a3024a271c3a7892311120e3415b89290dfe1fc41d280dc868b07c405143418416028a16fc45d0901060e22e82de82d31bfc37a40f78e223d72071d06b031a066c8ff40a3824a271c21f8169024217b408c80e301460de409289c7059a0b2407b884f108e21cc42580df08be21e40c1886f0a4a11dc3f087e5256a) (ReplayFast.packedGroup 6 0xf341b891132222183c184911685bb189c49c89e10a7a16c44ad4145826609940138455028a0de41c683891392262c999859b053e1b6c1b889350c4e0b744db85b10a7a25420a2c1330bc2031c0a28265003a008c1558909230e50349d045e182660514aaf82ab01564e844ec4133826625d2132c13304ca25d22eec45d2885099609980c70bda525c36385dd257e0a7c2e786f9026204d4152825b04ca17ec47145dd8bda270a2e7c2ab13b105162ee81338d8e0a6c15f92bf27ba04cc0fb88c682670afc363829b257e031c2f08e3d2891009e06386c7097212ac01382bf0536178495f842127c616b430481ff1c7a3bf2013c5ed018e05142e78133004e548c3a9874f01a602aca4447838bee1bd23a7c74f07060e242a789868bbb17b498241458266009c09a814502da07ec2ee896f055626ca2eec5dd11ce26144bf944d08ba1dee95a87e11fd905163bc89748267009c2f680c70d8e088410b8129020a205495f829f0266239c15589088267173c09988c312de24c413885fa8267031c10b8221026204cc21d8383028a1dec2fe81ed01564a6a3bdc131025e41746a780a8828b22ec15588d8804f17b400a801d004e008c06288f92a5e24e4049814512f61dec4668135054a0a9c4ad816d123d1dee7f4876d0f1e04e40de41458bda031c0998135057e0a6c24e8211028a23323a9c5cf0bda1d4c95a877b134a1dfe21f810c8ef74d0c3a9475da7ba4afa2dec5bd125e09ac49545ed824a1d744ba42658bda258c13289428ef30aac15389268eeb118c37a4767870a4a647a3475d82361d6615488968bc3041436385e08e9f0e0c1c689a88e831d04497474382620a6415f8fc71f8a4afa38ec131025e421232dc6cf045e100c355871d13ce25145eb92b50fc23e8432d89f08e3b1c743a0c5b1054a24aa38ed2c5026204d412d82a512ad1aae08f89fb12724b144f0465b85560a94505865b12c917b6139826d1255047e1f8811e8b9f023c04888ec823f101c4e986ab023e1a4c15482a70236221a08fc11f08920aa415d87a10ede17b4369411f8b9e27f408f89010bca250c13285b112c5047e94282a910e2047c45245cf84da09dc13985cf0e3a06e415c812304391c76098871d0bca046c154888a8b9f173c3a081ef0bca22da3a0c1310e3b237c9a388e28b9f1c743a085cf127a4cbc4af45cfa50a0aa42e7474191a24a14424471d823e07e415488808e2f53ec9b0470b8d6a0922376c3ab0885179614e85e48d57101c35546cd853a090a355c4b3097a1a442ee813104c117b6313812f023609242f645dd85561772349c46328051a0e09893468ce34b6489d466d887a1b4a330c1050bfd196e09881351049182e22a958c8c0310f423a45ff8d924afa2fdc2bb0bfe1e822fcc57b070e10ca2f6c8a50c5e222a2f2c135025e090a2bfc57f120a23f42bc88ec8aff15fc500857d135d15fe2bf857b1351178e4b2857b12bd178614d92be8bbb0a944b445d984ca0aea2e7c11b1089171e95a876f164a4d6a2e1c5c30b8e45bc18a916a8b8f0c2c187916c8b8741d4839830720ed16f61338271129516de7f192be8b6304c409a825a8b531c8c9714597811e22ba2c6c5890dea106421292e3050615aa2a5c3230de112fe34484be8a7b09945c845358b921bda296caa30a3f0e241c38ac089eb0e3466544f395662924528857914a913be1c68b868143006400780a0882b0d2420a83c089d306d4ac144cd871211e2265c4d925c90356a1880d4898f11fc37944c58d121a1403144c3811e549ca2643c3875611cc60c83c2897f119c37744bb88c6113c379847f0de912de31782730d55110e22180f50a7912c6282862100c512a626986170ee62084338449d81a221aa24ac6df0832108437992bf05f901462638051032a12543ac95a4891f12b411184af09460b22243c249200a555a241d4512855120615087ab29ee4b8c2c8806288ff142c971856100f111f633e932288cb0184984445986e23fc4054444d887211d2146c28d0d8e0a1c00282430cb5112e30c86b10d2d005e00b94de886f005c8a64431802e506a216c0172a69109e00b912a883f005c9b643ff802e52721f6c01727a10fa600b93f486d7005c1b543a3802e52d21cbc01722910d8e00b93e0851f005c1474345802e3bb2191c01726b10bf600b8f34859b005c78e42cb802e1632164c01722c90b0e00b85c284f7005c2e34279802e203a122c01728b508de00b85968327005ca2b4183802e210206ec01726b9030e00b87a680f3005c8bc4063802e12fa015c017005500ce02780eb0eba00ca018c03100c61ae413c40638306018c018827b0d8e1b240bb80791f6a0c64785407984f21afc03c869d03261b1c36484f5046e176c29687f50bae030c7ef93c91f29030e0c993a91f0a1b2436382370bb613d403c8005051a0a1c12281930a32030c0d580dd1e5208cc783427b80c6060c0c985190062001436481ab18460aac15f8c0284c750cc5184183800a0a34143824304c600c4364827b0306362415f82ab1ae109ee35f827884c700c403192fd0d8e1b240bb826284f3123415f9366846f123424e421983ee07ec3904205a7de097c0bf403380664faa0c9c005032608147cf4193800a06640c98f9a840b06640c78fae81bb3cac0028f071e1e0a34785825d03162f7a031c0630062)) (q (ReplayFast.packedGroup 6 0x9a46f8458d8b82163229ac68d0a6917ee39280d087471ba41d1436d86da27122f6c273068d12fe2e284be875b119c1d69361022a0f8c1f391b48bcb14d439245e3858e0b1422f93f28ba310f433892b88783114c21b436d824a17421a4c34906da0f022e8c5d112ed178619b80628bbf46242a945d18552046c44c45cf921e24749d9890c8b7b193c8de45b78c7208da2d8c045253d15fe383938b207e15fa2cbc2eb05d2003ca13457f8b8a00a22bdc2e915ce139436d4557a57609cc9534293870a0a4a221c6330885152e111948c85270b041628f47088e0a4a220c2c1058e18b4220933b0f31131e69b80ad170d13168c593a2897b0af408a44b9a44e43540c891fe896712cc926830b24c912ce18b83112479111636a844508823a3216fc7b105bd12ae4168da31da618d477744a983d601fc9c742df88760b7a23fc29b08aa11fa24ec7050de1123e1c694428903141435b8552802b00543e1447f802a131a21bc0150bc110b600a85ec883f00542fd43ed802a1d3a1f4c0150a950f1e00a84c48747005423f4393802a1202184c01506110dae00a848e802f005400b4345802a10da191c01508590bf600a841e81ff005407f42cb802a0fb2164c01507d10b0e00a836a857b00541d14285802a0d1213dc015064509e600a82fc84cb00541654245802a0b2211bc0150585084e00a827a841f005413c4209802a09120c9c015046d060e00a8192828b00540c14135802a202a061c015018501e600a807880c70054031402b802a00aa099c6a10951009e02c93e880471154a054015802a008c1098027118d04c63068df2825f504c09791fd031a433a097c19b031e4262013c023004e183438e4027825e04c40264023802a12e425984ab026204bc09981fd041e08242e989c9028a099409a801d004616ac2ab80270afe177c1c982850151099600a8133041e231a0a2c2bf026504d6099829b0eb904ce4ba8015022e1d6208fc4290de9038ea0a83c724ea0c5c866404da99247a48e1818d2151009e098812f23b9008e098812f240a477c0c690de803b038c83591bb032a476200ac0150046173a00ac01d002a07fc4ba4023803a00540ff8975004e007400a81ff03ea1a4ca4b813509661b2425584bd06c60a8c34182a512a1005600a802713a500560268145002a21f415b8844802b04cc4ba811f0266013415e8265004e007425c84ab026200540978023057e07c42d5809f0b2e47742bd88f0857b05140268a05056e22820a2c1330fe2051408c897e828b047c0268133071a099408c8105004e047c0268133087a11bc0988721130a22ec22e84770fc20af495f8789028a3f1a15ec221009a009c08f846f0e4204bc14e85c70e81099600e81ef03ee239c4c2845d0f910136099804d0cc20af44ba404d82660074132849d10ba0af40fb804d109112760998265023e007424e81ef03ee239c448845f0f9112760998265023e11bc094801d004e12e42558131002a04bc01182bf057a17fc0f885b71f523f142d5809f0316165a132c01d026204bc4bf82bd03ee17fc3d488d08267047c15c801d004e04d4099822102da0a9442b88e30bc6130a099c027023e11bc15c801d025e07bc09987210b6217943a085bd0b8e531a099c01d03de047c23782b9292e009c25984ab026212f409a86c90862096c15c874108de04bc2de82bb0f4204cc2e3411f804e047c15f826512f621ac062872508061aaa132c48d023f1274013811e828b0634797401d828a196c10182bf097212cc3e5801d0ba216c43a18265124e23640b0896884cb0adc08c8265114116de15f8fe10b6d196e00e8779003a261415a8912803b009c00e811f823e04944ba41338cb61c9200ec01d028a04c409782bd040617fc33087a9026622ca3e5c145041625d43e581450416009c08f801d8252007401194ca8f9727640a282ab041625d20a2c7cb028a21141598850828b1f2c25e84ab097212cc83287f3057e0af40a28f611ec64afa3f9c21d0f96009c25e84ab097212cc8328015004604a404f811f112221744738913015a023c87b8707056a26123e5c7cb023225d23f8c11910b91f2e15389148b6f0afc15e85b68f930e34ad04597915e165c2bd912c84cb04c4446888104ca221a026c02710ee17fc330804d108a15ec159884d03e22142013c02710c91d7636382bf0eb91f0e388829b07d11eee22a86e28e1f1c3c9ea47b98a4e01bc18e47af829a109a3d3c60306e11dde28781eb27b10d7633b822b04bd0d46176875f06ba0d441e2843486870d0c267813d0eee568a365c45b186d0a36365828c81e300fc0784703833a357a17dc31305f516f62de88b88b1b1bec2c644b1826a12c2039c29f00e5135622a9580828313540a0447d8e0611f23cbc59326ad1e260028faa8f0f1b24775475395ce544a148c28b29f10a3e148828e868b1c041a2474f88ce1bdc27484c48bf7119c26286f28bdb119c2f0c29b098f1bfc26381688b5f1bec99944bb871a30ea24bc7050cf508a6114825a86131bf425d42dd8d8e125a132c5b902c248120a2c915015a225a013c5ed018e1b1c00a801d004e0a8495f8105292e0afc10181f127ba16bc099c2b31101009e06380150046027c0998265004e11542f680c7096600740a280c511f224e424e859b0db6023c16e958f13ee09cc89f8991260e) (ReplayFast.packedGroup 6 0x1ff425c4827a99a53f41d983e28863088c347843081ab035423c4825871a0e0c740481f8d7e091a3add0c305f61d6c91a481785560ad467f481387123992407c47906820e0c74f47f79ab6351c3cc8d5c89670e0c74241c989660722064d0cd22be032489340dd81ba0ce23fac3890706393a3f9d0cd248e497c185831e8ef30ac46d9476d884e1fd23aec3831c251d0e1c18e828e6b4804a0088268bcf18d43168b3e88fb11f4105829288fb0a4c0f8871d08de1bf455e87a9187211f41d285e68e3b046414946fd857e0a4a31bc27b1e85179e55e87d50182457a1a9c353074911f63fb87791dc10e1638e8eae85271cd41fe87a905260e14203871326660a7c7118d8f1d660c2475143858c6e0e143f98e2287f3449488d83bd21f90e1655e87a90e6a0a4c8bf87fb014a1a4c31b87d501820e1487784050afe414c876830f1cb50e16389844f0bfa18248e792e285270a4c758430984e637c2149ce230c6e1fcc31b8e23157a0e1439a87a908c61bf461c847d043a0c2437a85cd05261f9c2da85cb0bce1d0440987a486132af47118637070a1ea439a86fd187211f4184829f07f2179e15d82a9167209cc5ce447d88fa1d0a1fcc7a1256a331c7e48ea285270fe414943859d62388c39a88171cfa1ea439a86fd08c62af41c283090dea0a842da8f470eda1cec2f38cc68c6f046c39a4473a9ee09e21a5c43b05a611cc31b834a8e6b04a471182ab1c461d743d48eb7102a1cd23e5c81502511d9e13c86f08ebb3abc3b3875d0f9638e23aec7670f522af41c68e230eba203c2ee8eb68ebb0e34150882508aa30e42d3872322fa564c1558d9f087e1d7440f4825855610fc1c68e931e8e1d7695a87e10eb9207e5eb8ece8f573b4405447679d621eac3d48abd1c461d9c1548b83104a207c75983410fc21fac95a873f289a0aec32a8c9104e609dc63d932f1789209621f838d0ff64f3c086481f8df2461c7b994b7103d1d9e71187ab025206b43d482a1157a1b1c0828821052a1d9c2d391bd104a4ad43d082bb054a3acc6eb82732ac2363a412c61d087e06b4086808703a607bc273823f19a21964200942090431be4a7b9187103e3dca3d5c7351c451d9e73e94d30ecd19e637c94f707261eac16186790de100369c3800c903f19d4161481d8b461644031481b9dce3b946f646678cce3372310c2590c4255022f3c57d0bcd1ea675a836186c204943d447f18ada53823d4c3610f521fc4711881782361fca3f8cabd0d26101c758811b1c464a146638eb30aae0aa43a18b3904460a747f2816d0f42037c57847a986c2388c08d87f086c31ea415c83608f531ea41b08abd018a36742ab92c51d9a3b8a3d4c1291c461ea41558eb6901f0aac66e480b964a0aea3d4ce23087a1ea455e880b1f3a07d475981fb186e09dc2418cc690171ea471182a510161c9474b480ba69a375a3d4c3610e6b0a9c6994285a9460a121b0c3611c4607fc39a4737a75a10d239acabd03e21ea21b0c3611c461cd408c87371dc62af40628d9d0c5e082c7e98cd88e6f2af410587371646057c633466799b6199c64847358e6a352408c82b317311cd655e81190e691cde1598b828e6b082c402873518ce510c1c484091a411cd639b83890e69201622f8b828e6f0acc2048b6c8e6b510c1598b0a8d070e24a2143619c4604641b086831d5d1ca629282750d5d1a0e7588abd0d061cd45c14683957a0a645c18729071a10f422f82b308ee1f843b794bb0d051ca615982af1a110d8608c83610e520adc39b4361957a1c1406880c10e3a1f541b0915e8ffb0674aa847d58faa2e0a3fdc091011e32ea394c72917411fde1c68e8e8feb03b401547f385560aa45d0474385521d0a149c38b1cb505ae149816a8c530a4c314473385261cca006c29300191c9e14987268fb30a4c3ec47ef85261fba3f6c2930fd91cb6149872c8fe30aa41538b228fab02b469945df89ae177a1dfc2d1077d1f2e1558ee68f931f843f58b252afd1f0e17987988f533ac49428cc68f1353bc08a802104591de61c683831d211d7623b845d1d6d1d0e1528b4c8e6f2c8c15a8ba08e6b117c15987c918cd1ca61598d4c8d071a0c6a5471d871a3ac2341d2b919e9178e0a193f08b9f30e439491bc88831cdc95c43ad8f324b64226436da9ce1f82163c7351fd90b1637d85728583144438e42938f52273c1b6843f058e0b149f982930eba1de44ea897708820eb4152895285270b042e787890ef21a0c2f1836d10ce462c149838d01562674aaf91bd11e5173e2e787430bc6272c40a82a7122d1a0e08b85e28b9f1d744bb42c18f121d744bb836d08b60b044dc83eb13790eb63a185e30d1a0eb44dc42c186da189c21f82c1058e1a0c1df87d50fa21cfc3f086550ef20db422d85e30e860a9c3e183410b9e20544e547c38bc61d0c08b8859276621523a1c74313b51ea61fb87790f130db421f82c7058a4fca3bcc36d08b626f23aec1190bc7178c44c4759854230e41748ae709ca1b723a7c4e505d1178e1b6843f0bc51d0e1b6843f058e0b1422e93f28e83114c06186da8e3b4bdc03093a08d6f19f49c8842304564dfc32e85c50b820824a568062845708aca4246ab8d8e3d7414f86450b2a162424a4683858e110a338c4530dbe1b6c14085a10b1e09ec1f491d30585198614d86ff0dbd196e1d986248bff))) (q (q (ReplayFast.packedGroup 6 0x556a038c3f708de04a40888341003e0f441fa867f2aa61ebc866922322e646ac923804f006a03ac07e93870e8a1c0c03892750312156a3d7c1290e4a462c36b93630f5d1fde11f94b88f5f1ebc36c94b88f5f4a94178467b8dd219ea17ed18b1ee6461c01086d705f90d061f5846f068204a23cbc2ab054a2d52226c41108990d061a081f50eef1e5c1b3c2ab054e34f21a0c105087e007c237877707ee1fdc391836718721fcc3d783410fc21dbc3cc82ab1d951ebe1558ec886cf11bc41283a50f5e0d9c95647f787ee11bc3bb801f0e564ecc41284790fc24ad47a382a51b951fce1558eac8f5f0aac1528de08eef007c14e846f0eee0fdc3cb8723187255dc111956a86830d047dd8ec48f2f007c9d9877d854a0a9c68247778eee1df43f092b51e8e349c15a8e848efb0aac4074777803e4ecc3bb87e1256a3d1c15282a71a051dde41284788eb346f4326863f02f91cae0d68105053a1b248c5884b020e02e405b82bd0f5e02740e981e50b4e3e922e0c4690df61bcc8c381c50b820f1a38bc455064519ee3cb83c68c4714d45eb45c997ae117c29ad2b50fc211320bec2c307d9007e1fa801f1526007c0be8303855228720bec01f02fa29bc2968469060617641558a83158e0a9c74c85c914b90c0e53787a1256a2f5c1f58aba82fb11bc181801f087e14d40be884d08ee1f8495a8bd707d6287a0bec535003e0fdc31183eb087e11bc23c87e10fd64ad439f8bd7021a2154043817d05562b42311cac3158a0bcc95d4535803e29ba0bec2a1231611a48c186fb02f912a61e69420865b119c29a42eb96b62f5c598401f88de04a41f5801f05d61fd41c48d7f1cb2381c9628e6305560a842d7881285d7007c175859d03ea0cb423c87e1256a462c36b8623187212a48de4623887e21ac6b945c39c6e2f5c6be432d803e0bac0fa859d07ee11bc1968851187246f48c586d709534a7c30880ab06e2124e0439432865b0a8437d85010b5e460c3ac83a10fe6488a175c3f7003e176c08881b907a211bc2d9832d0c6a218c175871f10c24a048d8845d07420cf42cf917721c24a3c075804f01fa1d84395959509250bae1e8918b0a020bac25481e1030d12a625484a18c221282254d1a7219245c492d921f23ee01bca48432d803e07d41fb801f087e11e43f092b50ede1fac39f832d08f21f843b782ab054e1fda196c2eb03ea20da175c68d109101a6380867a803f0fac23783a710ee0fdc03484790fc24ad43bb877d003e1c8c3ac9247219a038c185925f25fa0f8428394690e99007e23783a710ee0fdc0348777003e30e48c182ea803f11bc43b83f700d20e9c280918b08f21f8495a877d0eee0a84234832d05d63a6400f84a902f90cb68de945507be0cb43ad8135253e1c5c36b42eb88de21dc1fb8069074e11a4280918b08f21f8495a877d0eee0a84082885d05d606b4311884a85d721dc23783a70dae0bac3ad85c32312154c26e80a9046235ca3bece0917ae35c23bbc7250b6618d4940406988de0e9c43b83f702220f4403487770e461d648d59247244645cc86680eb007e013c07e8761270e4c5c3a287bf0e064a0493a945528d11dde1fb806908de0e9c43b85010eee1d648c1925f219a491c185877c8eef11bc1d3887707ee01a48c58501054211a40828777237a515419688671096211c30e877d10b21962433c3df28aa21dc23c87eb0e7e11bc1d386d70ba64a7c74c875b05fd1dde23783a710ee0fdc034918b0a020a8423481050eee06b442588470efa188e31183e30d0a1a248f0881d00260bac9b1875b03a613742a9485da4224284188830b24321e6c905477d863e1df2423ce9903d6007a3bed169068e39a407a8d848eef11bc1d3887707ee01a48c5850108f21fac39f87e1256a0a8423486d705d64d8c0be82ff0eb6170c8c4855309ba02a415d8231054e21a2280c3e1108d0bfe18f82ba82fb3a646c3801f05121ddc8b1806d8346074a034c87708de0e9c08883d10e4a10fc2d9928123560bfc0be84790fc24ad49119173219a219c11a80eb00da01a443680fd021a18b43b0808912821cb20bec2ab02f90bfe1d3872523560f448c59183230e21743be925f23f614049119173219a0bfc18f42dd835a0b7243bc51f071a397a439c0911c3521c68de929f2a4921be545865515b521b61558d9a90d33d1c678486597ae2b32428c2ab087e2144432886908f211d41c1841108863a82435cf47021603d470a48698fc24ad44288bd710c9219e940922322e608d41558dac85ff01bc17f4837906e219c5eb8dab0caa35b2433c2a70f32405c67c4837906e3b7432a8de8906f1b4c15388371a8521961538cfc90c738246b892c51c1d218671b8d7d258a3932429c85315a1217e1c18b6690bb461c8da918a90b74b1456d485989ca1d6a42bcbd714d1215654a8acd0caa2a12429ca7b258a2b7a3a6d281244647ec94191730e9a4332428ce37054e351a06ec0dd013600aa427cac107022ab2426c45f143909961328063029e0bc2425c6c9035a0a52424d4ed26c1211e9b091b5274115962b293fe908b179c5ca4007871a001a420c2b31a2920de95c862d054a358a41ad163264918d641a8d791c9218d47194835a6f235ec3168d7490630e341c18e18905b2b7c56e879915a120a615882ab14f9164e2d2859300c5037606e802a8ffb) (ReplayFast.packedGroup 6 0x414a77814f04f64d8441a93a0827704ec0c1868b02ea4c92428c1b326a1211e1118105053a53bc423484f8e1a1f9a425cfe91489211ea5f82132851210e71d86651b7520de22d8eb6904f0aac1528dd48f3f1c441cd42cf859e11e2270c4e109ca565a3bbc6fb0eed1e465c5947d160d0d361c08b86837f0e041a68791037d0d3621d87cd0f3e0d32373c45d10861b9a412c37b07062a8a407c37b0706291a3ecc38d05e70bcc02d47b58f6a1f623fec70923051fde22e8b8c8f7f2edc2078bea8ca31944aa247b98742449a3d9cfe9192d1ebe1bd83811ce91e767f48b148f2f3fa4525475d8eba2a4a3b2c38b0f711d6601f87be8787116c1e1416b80b205aa3a2c8770a591ade412884e88e71be423946ab85521e5a1b0c6cf06c111f600f847c8cef1be4355422b8cee08aa268c6fb0d6d132e35984ca81e3134407844958df212521e1c439078505ae27f816a80eb00fc03a427f833209fa39ace57070e3a7a395c2a705522c7237bc2a705522ca2353c2a705560aa4596468f854e0aa459346258df6163414f85790306106c36e859504120f1c3124085810a00aa259c4b3158d1a067f48c9c8af30a7c0c186de8ac33fa465544b98af21b5214ccd1109f233ea0e5c45f16b101c614f864d0db9014618b8050803f007c0f880708387119c74c868d0971061e1588a8a80e3007c10580710532061c00f81c3092e01c40e58a3485fb1494353429994ba0ad45634071803e07c41fa80708397460c39a818f0d020132038c01f041621dc23783a707ee070c2ad818724ea04649b5915f098e0bf4292852700e2348a0e1c203003d0546159957a82071b1c10182990396070c2b093e30dba0a540a8814d020519ee0388d388ac31b1c0e581c30ac22ea22efc15d21a917062a280628ac306c436e455d8122446a280c2b117f509960bd8264897307ac130443188324f0220fc4671d31001e1c1838d1d3a001c3168e8887bb129c2ae43418712305217ec2fd0a46305217ecbd905662bda132c68f04c108161fa83a0832b02a40ca90a1031a478a0cac19723cd063e25c87fd215206548f4418b8152063c0cc818b23e1063e90c818f23c506c611f8294830f0afc00f4141871a0e0c6954071815a2e22030c43f09f9007e1f5846f025206c40a0859f00e2007c0fa80610a020a74111918b268e543c102814326c9018600f81b1028207d42cf826500e20a74407918b083e053c9b28061101e107c0fa9183030e0fd40a7820704920134a4c8c0309ca07220d8c46f025205040fa807103623454178c2b51c5906c623481050282099400f846f0d92461c7b9918b0b820bc20a0c071152611bc0948265028230e4038834103620fdc00f846f0e5610c48c581e1268e1de20a0c071068206c4132801f045e06e41e8846f074a04a408883b5092605348d580a922e603ac1fa8745219a491c027892102810bc62b2845707ba10d20d8c071152601c41a083f704ca06c461c846f025211a4088801f053a08bc1e883f5074e46ac866922322e6013c07580fd0eca1e743d991fb25fa209c1118779030e10c20d8c46f00e20994094801f10620e9481381b105e1029e07190cd248e154c28380a68363041414e91871ee6462c17e86890dae4d8c95581b10ac21fdc0e944319c6e392c3e18e4c85e3177c716426584ca07d403882f104ca007c2378a9907ee1c8c54d87250eb22a441c084790fc61ce409484672766462c53e81ef03ca28bc37b852504de4e22178c26503ea0bc4218449388d212f2218c46f0e46007c39086450d8e09949968469020e0e5ea6d84bc85e309940fa83f704ca11bc392801f0eb201c441886c9020e0a742378129292e462c1cb80ab057a05340f78493208509961f58071152611bc1fb82650e3e007c17891bd0c9a18fc9b3812900e2007c082867b08621402178c2f107ee09941fa80710eba007c23787450742381c038801f0cf6081c1f0875b293214142ac467ba85214063bc8e2c84cb01c454983f50cf6007c17886fb07ee01c43d784790fca1d54420826516c62d843e18b5a84cb203c37d8467053a462c0558501104e089c42486890baa09923d7c3891c0d19ee1fa846f02520bc423783f7003e01c43ae84790fc21dbc1d087450df6462c05585010c1a50cc3ad88731c121e6470745df8eba10fc22e83f31c250b86170804886830e3471342f188de04a400f83f70e461c948c582f107d646f432686d70cf60fd428083a706810bc61fb83f508de007c39181292766061c8c584690dae4d8c10f81430356177c178477788ce37122d2c29d25610e5e23385910b460e5c1e386f6813b0a941538a5a80e3007c14e846f0252525c23483b500e20fac3bb81ad097a13ac0a6809d03a6169c2d283f70f5d203e0d8858a868311a47b983e30e4a10ac2d3887080e30fac03881f506811ebe32994da868311bc1fa83a107ea01c41fb83410f5e0f84155880f1556546456e885d04ee081c51f480f8f5e0f8423783f5003e554c03881290682462c9d986850d121b5c9b1820704ca129421792a30eb60a943a947af87ea007c03883f70682203ca14954f08f21fac39f82ab0f5d203e237884902511ebe56e865515191d4e53f837b15011d1617484e50ea501c62378129003e0ed42348341087e0e9403884bd109e05341fa84792aa61f840248703a56a)) (q (ReplayFast.packedGroup 6 0x48408182b71ab5040e00e845f087e11d43ef87e10fca4ad43e8873b01b211f415782b7110a35646898a6507560e34111835f17ba45d42b6810d1e8e105c0438d2f066a147422a83bf06e9036622f8870803b222414b86ff0cf2080c08181c52a120abc00e822329de03641f4401da8ea00745e748898242086c4438297268e068c9f8488788be55b4a23888690e30adc4384887855e3182442cd1300e6351a441c057163e0aa468a44a989521f82440ca13071a2c9a438c87114c901a614f933280af01a402b81191a291e7e22a879e80d301a402b887f823235ca0c5c6110c1a062a3c4c1050f124e7a327d447190513d61c68d92870b11bc27a845b07090bc653783891afd01a608b806882e7092402483cd272d020616093cb26c101a608c805705e201a414e8081055a36ca034c11900d1020608282232852421c12d93a10102542c0b980be80d3015c17880690526116c3278a9280d3007c08c8069231602ac21f8a931c4e32741c6929a80d301a408c801f097e0fac7148e21152632746298e2a80d3007c08c806904391fc67ac8f31010e1fc227ad44709e921661c684790fc21dbc3ec8bc90f322f0a41ad44719891e3e3348a8c8efb116ca2381ae8dcf511c64342f18232015c178466f80de1024708464fa88e32722f1c6650cde2a22243c76f256a3d6436a80870ada121a2e2d2b5050a327464684a9852e52ea13ec38d04fa513202bc11700ad0f1e33286e680db0a7c03641af8d3a199c3348c96829f11542d383c6828706bc19c413b880212a202bc2a700ae33ca036c64f0fce54a4391405780ae0a9c52e4057854e01b402b814f08fa34e42e28835028611e43f5873f01be041432a8bd3027634122e2c2b908de178c39181431872171423c45e39f421fac39f82ab01be081c5ee45c58fc24ad41558f471a5d053e1b3814f18ca050c15c94430efa116c3c7414f8df617120a1c38d1a6d015e153806d1a72216423e814308b6178c30087e10fd61cfc06f82a50ede19b431380570ada4ad421e814f021a2f3c04394368bc70a747d087eb0e7e037c1528bdb0bc6344242cc3671a7610f4632944d256a1df43f093b310fd050e14e8fa10fc21fac39f82ab01be19546ae8bdd1a26050c42c487fa2761ea243ec45d158d17168c3829f0b1a17140c186eb0db90efe31383be905b0fac416487787d60a4a142d44d1999027676f8fc919d501b604e806d054e0a1415582a519fa4f4c6774285908e1254abb409d90ee01b414282a714b2161c04e428580da0a9c67982b907ee0a4c1428c6b10f302c4a2642858b0e19dcabb406d850a21e443e847d10fe116c1c682a719f610f4155843308ee33f4152856d0fc233bc95a867d19c2097c130828105120434043806c90fb0a1443c887d10ff0a9c52c487d850a21e41538cfb250a317a43cc877108e21e404e843d08fa116c2ed82b9071a11dc3f0876f29e619b243cc877108e0a9c1528d1090ef176c15c821c907733b4a268ade850b0a9c679883b108e55dc14282a51a1920ee41d82ab054a356427c8d0c9077297441d8ba50ef920ee41d87a908b60aac438d44718d920ee2a595768f1f4ecc14947678e1a1d0622a839a8bc31a2c343819306e24c9c17285e08e671e3c41d46eb8be2181c8c341998dd61ccc0cb8199219d1cce852819b24491bae8e091d7033a42321f6c3ed16191b6658683ed167519e621084290e66047a338c41f27660faca2a83df0ba509e622a870d0b361b6c31c94b70b1a09e4a8880628cb7166c37d858d0e82171437885050c2504d6a2a924f06e204d437946258df616347b991870a161d02125c6fb0b1a092c31245a98446552c2aa94eb0a0a4c922d0c1210cf109be137922a868b0d14338858f0b4218f416183e887db04e457943c7853e564c2d443a38446471c14f8766868b4b3433887410c9617341f442cb88d6163c2d08871068a3dcc16186d927c905f6165858f0b4205f41e3863f0cb50b2e22a9041259a1c5c32685cd07d90a2e26a84550d8e172c2e683a305860b2c06183af23a61bac3dd83cf05160d5a3b3d4290c9a11541d184e904f50b2637c94b70ece0b241408877058613a403148778df218e48994767895a17343b348718b1e168413d48638b421c5a399c3a30de518a609c8bf88c4b163437d8741018616544388208897f1bec25f862480e3163437d886326fe1a2c03842398e6618a411c44738df211ca439c6f910e50c6e18d80530e5a51ea33cce25022e0aa45c244738cf2106437a86f30b9611ca439d3910cfa197421184190b9a172c11580630c82369436d487184f64f920a6c14d005521b6294806f20bd21ae09c910890d3025c84b8fe88b470a842d184d90dc5219e05490c7033649ba431c6fb0b1a15e4125c4a3049501c6343827b041201c2125c5c507d1053e111814f053a092a430ca81011e322a410ccc128562ada377c58d0ae615d4a7b847308321bba24dd1871ee6142c235829b020a4eec24a847310424f64a7795970936045242ecfe9193104ee150822329de04ea377c6390dde171403148598446092a06cc0d90ba6143c99248559952569c65245919fd2293224ac29d0d921be43228f5d29ee164424a48358df615d42c68f73230e142c0c1452b8aea14ac2c68183083217147db413b844604ea125c76f0495053e0a1829d0446) (q (ReplayFast.packedGroup 6 0x150403780d5057609ac41382ab0f6503564258a9080df11e43f5873f01aa01ba2a0c42f0ab21424306874c80df482c8b490a10576487c1de806f1c11035605581e101aa06440ce91f0864b0a7c363810503ba0a52122c34108f21f843f592b50e7e0814a269514840b2eec5dc86551791077e2378204836303f423c4069853e00b4a9481050d8e462c0ee8295047e0784034860d07ea062c842834083170a7ca9480690d8e041423c80fd03c207740d8818a81fb1f8495a803d289a091a01ecbcd05622ee2016c11908de1c8c0168293098600f4019c69508de1adc1d28032807b0a7c22a86df0c7e218c370858f00c605c434a86c7020a11bc01e804f0e8a150494e81ab047e0a540d981df03ba027c28b811506422062027c695250647ec9118253048900f631f88630b1e018c0b8829f0d8e04141d38541035608fc14a832503be145a019d22323564a0c12a8244805b0464237872302220f4423483b5097a00b42618189049a051c32683f5074e1d1491191732356433405480eb009e04ac01980fd014e1d8402293110e5a449c045803c89870464110436b9516130ca218c94848b3774332877d1519064e11b822306d609140c9828f26612226513942b1629221e1c68ac4910b0e341c38aa89107116c40248818586077c27545018a023162438cbaf05622d42431c4a3094a218a2bec1e32a850d6e57a857d15c10c8e51d8523147102ce059815909460c8a1aac35506b6184a1d7c45105ce20e41e783af032521be8028248906f117441b485da9ba0af2426c5ab1aa120e617395392aad1ac632386b090271be47ae46b18d620b0c8c346d18c76090436840afa152454c90b80af22311f66944926507ae46b2057c0af245d12ee99f84bb14711ac6323863b0d621f623fdc1150ff61094192832106dd1b469818362850b1f843f592b50ede1cfc368828510de2a72408cc21183e1e6460b480d831e50940264809a5061ff68d583d724bd1fee0b780648a8315042a48062835f19940d7477fa56a1dfa123ca2d056228fa0c1c10527da060c12347ef8712204c1cf8cae86830d0451a47d985864d820f5c1eb1886514a03ec0c900f91f560b8929c8f2307840c7409d813a2b7203ed25f22be449c03e927e867306cc19c469b9d8a0e3456345b9894e128c34d452b9726016c58444f396a2016c58044c39bf60e34545434d8dfe1f9a14bc05b0a55071e1c38b86820707140818297038e071402b834d02421c54ac58abd014a0dde3fd936b0faa43da14bc05701b207140e382b3052d0d3609087a8852f0a5c5cd8121157a1ea437e847d16164504261951716ed071e0e281c7069a015c06c82b306ed12fe21d8a57092f51147f443778242007c3c88121097e007c1bb87e1256a0ad43ce4377887611e41c1956f08e90d3606c82b306990d8619e84f3256a1dbc7f48f3114a90d360e281c701b2015c090801f06c20d341bb8497161e481c5894497a6f645045d6436186c20dde508914114410d861b082b516290d861c1944322820d821a6c01f0dfe0cf4052846f069a0e94893809106ee284442682c6838f0d7c0e280d900ae071a23fc81100b5119e1c48a1c838f071c24b82b51719071e09081c684fb16e45c641c796ea09f40e384670fee2e241d683eb1701071e38487fd042251d40e385f7031e2bb2233d58b171509f615a8b75003e119c5d78a2704fa2c52233c46708fe007c2dfc5bf0fa72eb4512827d162516fe5c38a1d0fb22c1a2dcc5b9170d15f602d8af88a572eac1d68b92895338aca3e8c9c882f0eb454a41d78f3220e43e9862d08761f0c1d681d710190f2e7148e2b075a38821dfcb6116b6072c1d6436188ba2eba0dfc57d012e06fa0e2c1c506bf0acc06c434b90ba381214cc0d9054e2d620e2c0d9054e015c5ac4151870e2da20a0c4ef143903de3f788090b7d0366679801d803a015c44180d901ee082c0a082b702a105060a881410242117421e8297110211dc3f082b129762c5a0a8c141165a3564090845f087a29941c6847709520abc689414182820adc595858705622c5a0a0cb2d1aba161c0a84103824211f207bcc6501ee2c7c090810281ef050469d845f01ee3d3c3cf856d08120adc1af414196562bf459680f71e9e1e7c22e856d16422c7404b834b08122c6a06cc883003a015c09080d90416080c27c8141163e0f2c27c81c5055e0efa0e2c47d08b613e41578d0d179e0e347d095950fc21f9495a87c525520ef43b284091a01050600e80d9092a015c14c82af16550366441801d00ae048424b829702820d8422d80d9038a3e8206cc0d915f905060a086771a7505060908889092e2cac57e8b2314261e7c33b845b0282510a1dfc4031a0d0d7e6368d471a5e349404b834b86f60d2a00ec883003a015c1af8b29052e117c21e84750fc23f9415782231a1d0d7e441812100ae00744418b1f06be0efc105847d087a44ec15787e50f8a1f843b792b5052e3f940868f312542080c11180870ada189c5e78d0d14b6481c68184012aae34041f4c2d10ec90efe23e843d22760abc3f082970ede1e647f282231a0d0d7e02b801d11062c7c14b845f087a11d40e2c7e11fca088c4434103852e117c21e8475288e1f847f2822307950366a238a12803b015c4418b1f1a760074090810304160362081c71500e214ac443401d803a) (ReplayFast.packedGroup 6 0x15040ce927480cb00b408c846f0e3e013c03280ed23160faca838085026d03b61498695097e0662032c46f06f20e8423c81b107ea10040c58292809f0194076824d009e0cf4016846f0812100c792875f043207ec3a283a72502488c8b991ab248e03ac07892e90eb103b6027806507ee052412481590b725094a4393c5200a00b408c817701da10c4a2f81148293013c03283f7005a046400795390492401441b843f08ea03f4237840901da052411085830f4d05263628f0d031d03b6237872102ee181c1b840e7951e0a9453f40e181c20ac47c68e1081c3023c644409f8ede4ad4950883b0556383a032c119009e01941fb8293005a039c1fb846f08121b04018809f01c205bc0d5409f8c9204141209303052a4fb40d981fb03ba027c1d39547249e0452073c3f70526003c070c46f08121afc35a930903f61d141d3880880cb0464016804f087e0fdc149883700ca191c0ac86270d7e1b0435a847501c2203496f87d902ba48cc8c783d7242d03863f0876f256a091ca26866d1795019602786470c920a3400783f7106e0464149802d087e189c08284090d7e1b0435a847526121f6403280e70092090498186d1052a03840f481e70a2d0386070811481cf1c0c3f040e1884a1064298822080cb0b44802823f00ca0574854819b238501963f092b5048e51345e1404f830600b408c846f01ce09340748837009e5374200824910ba052421f806501c207ec3a2847680cb027c01584bd02de0194212938b03f612b4426404f8d2a11bc38f8293087e20dc23a87e1256a09ac1c782490816153c19881a5009e1a6c1c281870556105a074c3b50925038619c8087087e0382073c0e708a25374016818301d220dc08c846f079a0a142008479087e0384043951b097a10941ba836f0c120e9a073c02d030603a441b846f01ce021c205818505c202dc05c82bd084e03b420d842b0c362d4c19542e1822a0ce421184190ff61db20c2c14705c103a6234918b076a0fac24995312a0e051c1fa92bd07c6106c21583b30ca6137c272949906ea03a40d54183864a06141bc8183005a046412490050736537422893ab079e54e421184bc8737401441b869508de1c7c21f84750fc24ad4135838f28ca50441b84325830a060c01683b5092610fc1bc83f50fde0924a9c887d200a0dc423a856d0fc21dbc4168f31030d06160c1802d023211bc38f818507d60a4c1f5869508a2537443781c103320f3c21184bd0c1220e20c2c183005a0464237871f087e0614149883708ee1f8495a826b0d2a11bc205819906620e3a135c09d056237720c2c02d03060464234918b076a124c05c846f0e3e0fd423c82490fc240140a992b50ede09ac0c2818f0b0615041104185a5be06142848513071e07241f187f11ced09ae3f5873f0fc24ad4102944d1469060e0168119030609ac1f58837050b0de431383cd087e11d43f0839b050909ae0c183790c4e00b408c846f0e3e10fca838325052620dc1358475047e1f8414282d107374ad42b6955b06e10c968c58085a8a60fd404283408307060c08c802d07d60c94149883700de1a54228846f0e3e0f3423c81990fc24ad4237871f0c1e063c0f0843f022a1094aad8530864b0a4c237871f038101be21f806f08ed070634a846f08020e9c0cc4183805a0464237871f2a62130c0c1829308de06641c8840a8333013c94192df0ff9060e0169507023211bc38f918b026f514c1fa81b1010b4e640c7402d853e00b4111825b02f6060a034c45b087e11dc3f092b5064a01b2016c02d00d204dc05281fb0c8a09348ea8225097a1064ac980e5260202120b8c45b087e11dc3f092b503320ac47a38e8c810b191412691d51e4a0a2411285ad29660af42b18084826f00b4322829f2a5204dc2048744826f00b4201829f005a19143dd858f10c61154a94874100d209342378409074e1d2c23c87e10f1a15b412686c3103e09241448227044a04dc03182bd097a05c421281ed06de16d478480870f9e1d6c0e08cb080db1644557406980d2046425f806c864b116c21f84770fc21fac95a873f03320ac46258f8d064901b6034802d0c8a1a7423784c3109e1c341cd8f5d23aa10242c491cd0b2a089c1d08063248e14dc897927523f601448664069823200b4322829f2a520882016c02d03f604640368069097f12cc155875c86430a4c22d843f08ea1f843f5806f06424ad439f8383097e0ac4a268c8a80d301b40348119052600b423c806f03161f9c30381ce83171fac39f87e1256a116c190818b097f027406f83258ac2387a190c7e1256a116c06a82ab097e2ae20cccf471b99062e15882ab0dcd01be3f5873f0fc24ad4123944d040901b608c80690526116c016829f08de54a4431806d0b36189c31f823709d21c5c0378379031609ac11f82d1081614e40cc426b906a2a141588ad0847f10e47d083ab18990666218833306e2045428a945f2109062e07e8fa080df00b42cd829f2a5218fc431823709d21c5c276846f023201b419e80690d2a0a4c2ed86cf03aa102c0d88305072214e40c58115249e10c49a583210152219c0cc8b4f0256133c2af858110024c3440387ed0ea216ec335925c80d301a41fa806f03bf1fbcaa7406f823201a41fa8245076a124c05283eb2aa601240a9802d03be462c23c87e10fd64ad439f8325047e))))) (q (q (q (ReplayFast.packedGroup 6 0x91ca23803c809f013c5e4403f88de00b40948007053e001404e86ff01fa553425d803f07ea05f41d4955301c653645f7403f800e11bc016812900f2102c36580e9007e01da03cc6ff0de21bcc2e685cb083215e201fc305013a001c37f84bb2a9a0a7c33c800501fa197ca1d9549110205a420c866100f24f8c31384ed0a2203940e6833d047e00fc1688365066501de55e9447178900fe23c87df0fae00b40ea83ab078608fc1ec803f015e1a6405980e70f5a1edc2eb874902ce01dc84d40e78d7a12648ec40af815e039c419910f228e50fc90240e7a1be426c30a9070800f001404e846f01ce1c6c00383eb0f5210041f587450381001e237802d013a039c38d800501da001c1fa855b00870e9c3a29275219a06749114007805a027400280e701da10fc237871b0d2a102cab984750fc24ad43b780f129321554198832f29d612b4a83880d009a16ac3a6804306e2001c3bf951d06c20abc4304007887e001c1c192a1104103c634a87a901da11bc38d818f25be1f6421f957308ea1f843b792b50d2a11bc38d826b071e149431388710da60abc6ef40ed887e55d428084750fc21dbc0768859288e2f2a076ca29255e28f2073c46f005a4c54002809d01e2553407e818f01ce12ec076810187d61ea207ec1e303b615f408f84ea81e311bc01693fa81cf116c21f84750fc21dbc07340ed987e30d43e18a3b10b2315a073c35b055e2ffc5fd92af1771001604e802d08de088c002829f27e2124480280e681d328dca238bc281cf088c14f86c70b0a18fca9681292852096c2d4851306c6108421482ef086e0afc6c094491e5a3ff481a93dd07ea4682002c02d08de088c98a942904b6499c9f8952d29fa1864289800507d60d8c0948d8108520b0c15f86f481c30424428409f88de00b4094409d805a11bc98d40339c3a1d7423a875b0fc2383c64c95011c0900b608b802d00664e8203ac63b0d6100ce016803303ca1d1a036ca31288e2ef2019c02d274200cc11181e104b501a65548f471ca900ce2378119005a00cc032846b274201a40368075049a186434b91890fa901d6032943b27420af41db82c3230e07ec392406d87d603a40a3824d09964bfa034c46f023200b40198065274202e4055846b03d601b4124861900d20204a1d869725ca0b0c8c494dd079a10048c38221210a0af402486110682021c3ad826280d34e840f5846f00ca0fd41f5868907c24e64972908509ca01a425083a680db11bc08c802d006601942358075287601b409894a680db046403a802d274202e4040900528be11bc2618e73013a1004308860706e202143f092b500da46fc1528ddc80db1fac39f806d06821d6c5f786551805027620584a1066501d6802802d08de0464019806507ea03a41f586850d120f840a982c300c60a3c2ac91870e4a18442c58069010a1f843f592b50e7e01b48df8f8d1bb901b603a806c810b11e43fa8825155901d6278875b04ee1d72036c7eb0e7e1f8495a80df069501a61a084790eb61f843b7881080cb11ac2f28f72806700b43648119020a0a7c40a803300da019412182490202089c32682c326c21884aa48221096206aa032c02d27421b24034806480db088c3c34069853e02e405b8105028e07741ff4065823200b440a8220809f513451d4033902a05f40528069044100b60168033044605b40278403087e096ca468803106e0d74a14811908de102435a870b0d761ae423a90050fc2072495a876f00ca01b427181e103c604543098419084a043429983a080db11bc0c9823707420d2c30982ab0ada111441d404f805a0464237871f0066088c12d817b285205b408281d5009e499c1248287200a01b44018691094e12d40ac80112a7201d42aa842f060a1004198860306e2115c19d80ff022617dc25f807c80eb00cc016811908de1c7c027822302da092412d817b285240140368691094e0564a9c80110c3e499c1438075010a0ebc1e78401074251e420c8e950c250216401846f0e3e072434884b5094e20dc08281d5087e102c23a83330fc20e4495a876f08ae0cec07f8113010a078c057809f013a0aac8df409f84ee0f2a042cc0d0556317441d8c4b03ae30ca03ac0330232088c037c16d044101b6111825b03c2462a032c46f0e8a0e9c9119247235645cc94080eb00e9013e111825b02f650a430c81e1098900ce037803300ca0934074883702320a4c027843f08de102420184750742554c3f092b501c20214940924722e60ef40b8806c810b00b4237821880670464032824d01d20a4c027802d08de1c7c019406f809e00b408c806f07ee20dc3248627087e11bc20486bf0d8211d41d095530fc2038c04f406f805a0464237871f00ca013c0528069052600ce0fd803280d30fac1fa80e92aa6546a032c06f009e01941fb883702320a4c201843f08de102423a83a12aa652c43f580fd0e7e038403480e7010a1b0c94087f9248d039e98492df2716143405c81ec81c312cc3fa82b10ea5021605280690eb60fe407080e680df013c03283f7106e0464201802d0c8e189c21f846f08121afc360847507420ba407187e10fd603f495a876f0e7e0d2c3368f8d1b8d0196032802d023211bc38f804f0492088403783a1010a03b40a980e880df10fc1fa8401052620dc1908475031601ba042c46f074209140ef9223219a) (ReplayFast.packedGroup 6 0xbd201fc38906f6286a016c48f144d00aea238a24800b08bc0028057005a00741538b59024200aa016c22f000a0acc00e402b845e0014081845b00ae0074159802b288e2872015c22f000a015c58340058056100c015803f000a00b421f804300e607e41f5809d17622e74a3e8b7d00f255e204ec02b007e0fac0fc8073008610fc04e8005005a027ca3e80b3110601e441540b396ee02cc575409f973e02cc57c4073813a10fc015803f000a00b458881f907d62b840598b0a80e3558c89d4043805a001404e802b00e6010c21f8071005a001404e802b00e600fc15c81f915ca10041528b4716a20e1cab2403f807e027604f80058056100c0028201013902ce06f834f22750276154845f087e11d4015800502420394059809d044601cc073843f0fc21dbc71586d300b6189c20784871c31039e21f846f0e4a117c5dd80e719523284aa6913b10aa1f8464d8fe5090e0904003409d800a048422f843f013a0014090802b01ca117c23a87e50e76073c2b682af17da36e46dd917508020e1c6d740e583f2001204ec4750fc21dbc15482af1b7236f49578c86800b00ac201800503f60272059c3eb0055027604e845f23310276016846f2642001499780b30fc2027422f82af0ede4ad41b5944d255e2a1a059c00503ee327204ec02b005a11bc059809d0a4204a2059cf4f02510276016846f264200ac3f382af000a01cc237809d069a36ca04ec1f70e450136200874480870a94580402b80560274021804d0b0e03a401580e4809b0aa40768c9d005700ac016804d087e010c0598071805a01c41fb87670cee55cc23a82ab0fc246dc5bf4071805a01c4355932f04020012038c29f0b5e1ddc038888308ea1f8495a8fe9054a2d22059c1ff0166508ca238201142d02ce0ff829f0b5e2d5c0e584968057010c01580b3005a161c07486aa816700ac02680430b0e00b40598b4516a21e7c0df8b48816703a401683f72ae6511c059879f05622d92059c0b3037e2d7c0908a2081672d5c0908a1a805702cc15c802d009a010c14f86c708de042439182a50226499c070811f005605ec6c094288057088c2cc825d04524ec401582ab253a063c57d411f853e1b1c933863f044654b49f880e10b3200b41da932f28524c749eb826507ea0d8c1f082ab024e2dca089c2ab16a90426059802d009a10fc02182a516964ecc1d18109175645045be4109821244ec23c8b9b07022dda084c7e10fd64ad439f8fe9265e037c57540b3809a027e01680ed16b1013615482b70086013404f81ff08be511c1008a9e813f10fc22f829f0b5e01c40ff84750fc24ad47f4809e809b0aa40268043016610fc22f944708ea1f8495a8fe90b0e042409082b7055e36fa084c1090f3e0adc54f4109856e2ae207ec2b715b902ce02680b3024203c615b8e2c8167117ca238005055e0adc9978a8c809b0aa402180e908be0134a2380b3024210fc22f84750fc24ad47f48e1507460abc6da40b381662a52026c45f288e010c02680e98df21914a4588132952106437a82c309c60922026c43f08be11d43f092b50086013409080e9237e0e8c1578dba81d31f8495a8fe90fc61ce4090829f01fa0abc0748121055e03c207ece1907460abc6dc40f1874636ca074cdb124ce50a499786270cbe0bf460240d588de102a04fc2af1b61013622f8535009a1be4322948b102652a4124841909c6083a026c00503ee03541d182af14f9010e021804d013b00b4583404d85520134021809d0242039a04ec09f0086292a026c2a9013a117c021809f087e11d43f0876f0da6189c0788121009a0abc07440f1948a0abc28e8a42813b010c04f8a5502420aa465440438086080404e804381e2027c21f802d01fa2874090804316b2042408987e11f763e845d0854b0d55044e3b7805b05562eba084c02d01e203f404f8a1d02422d64021843f0212116c5c1854b054a2d2a084c02d02422d6423a87e10ede0a9427c84f2808700b404f80f101fa287409083bf02121fdc21f847525b2010a084cb8917021e641d6883f08b6201439f93b30caa2d2a07ec0f1005a2e2a078c0f104020274078c0f1013e03f41548a9d056e2b7c059845f0e0a07dc157836b044652042cc93370cb903f615481211c5503c621f809f08be11d43f0876f00b60aa40788acb024238c2078c45f08ea1f843b782a90da6189c02d879901e2048472280fd056e391a07ec121055e13e46dc40f1953214741578a8681db048405940e7856e32aa072c2af056e325a04fc09f01ca10fc07340e989f2321a073c45f08ea0aa415785c50fc103960af809f818e00b404f81ff0b7d02ce0fb8004815f0e34760407d9fa62e2a03cc76f251a121a026cc9f0f32329a021c52b052e1e64588403f8572027a01ec45501c9001e00385df2151001e0038ce32385001e0cb815d23b10016003802d08de00149fd87e6800b11bc0168129000e001404e81d5007a00fc021855b29320cc4194830529d64cd415f804d101a519434c807d0d360adc0a04043813a11bc0168129007a01e415f804280f30fd4182809d000a001c237802d025200f401f829f0d8e075423682bf27ba063c3c8930b25be078c03c80a5074a1adc03e4079844a089c1dc829f0d8e1154370829106ae0d4c1994077856e2b6201fc29f0dfe03f4aa6818e807b0014016803f2aea)) (q (ReplayFast.packedGroup 6 0x5c9d08401022e013436b803500ae012420180330fea1d7455a8557158900d61e483c505da10d425293fe8067045c00b809d0802100c04f8049009a015c1f5871d08b64e8401a804f058200ca027c46f074211ac36481051ee64d842f991b50aca030c994875a809b11bc024809f013a100c032865f0802005c08b8005087e01343fa875d05e22ad425b8ac4809b005c024843f000a0a8c04f93a1016e027408b8401080611ac01a846f00ca0fac38e845b07421b2408284710fc24ad43b7804d1fe20f241e28435067655242b481fb04b2065461f804f0ba21efc5f1404d802e012408b809f013a0fac38e845b274211bc20180650582100401a8033887e11c43f5873f0fc24ad423783a1000a04c43ad803301ca202c034403588de00d2024c09f2742005c23586c9013a041422980490b1a1bec31291871ee61654285856501fd012602481170439012604e8117013e005c9d0840308d60fac0268815016e114c364810500920f141e68435067655242b186e3050201ba024c09d07d6100c04f93a10172020400b81170d6e029423784010742001423c87e10fd64ad439f805323b60af402480eb02960882075c017022e00140ae834b057603941398e531e8e2a9a072ca6b289a31ca029d43b02ba0bfc1a5404d902a354c9b04017823202741f581170e3a0274002804d002e014c1c4840108060bc4061ce630ba23982029c053000a005c1518117013e027410e884909420422029c005002e0a8c0268117013e0274228846b0d92041423793a10802100c032803508f21f843f592b50e7e014c7f882e705ca0f141a89371057a10d42f083b1066e0a2431084b10356421461f928b0409014e04f809d022e005c23784032742013423c87e50eaa00d405580530dd63f5c0694053813e027408b801708de100c9d084a1006b1c946a99186802f013404f809d02de0e1404e809f02de045c10e809f02a60b0404e816f002e013419e846b0d92045c1dd8111020a11bc20083a701ca11e43f092b5006a0b2c34592cd06e2547c061842b06b100d6002943b02ba0c7c8c691692142482c90880eb00a600d416a87ad05ae03ec152944d1931054e04e8117013e4d840b7815282131b2408293a10806008436b817126e21782026c09f000a027408b810902b201341bc843f0e3a116c23a87e10fd64ad439f810d010e17840b64171aa924784848416985ce12f2084c117013e1c74084815902d210fc22d809d08e21f8495a810d010e05c425085e082e3045c21f871d08b611c400287eb0e7e05b20b4c005022e0274237840108060e9c39293af24450566084809f1ee60274237840310921c92084c09f022e02740b7804d013a027c00b8117087e1c7422d800502b211dc3f5873f02d2015c0848a9282df166c312416988b610fc23b87eb0e7e05a20b6ca9314de17645414169902a0b0400b845108d61b242378401074e03940b482cb0d164b34a9280c31f9d05a6a1d815d02d22a3a072c10505ce0f141ab83cd097a03943dd416994d6176453f415d814e12043ad4159813e045c7b993610df6054e6a993a0821314bc084409f8232027408b809f10ed052652b83831985049e21f8a5707e6330a04fc09d02a6056404f8389080232ba04fc119087e116c23b87eb0e7e05640938149013e32ac67580df054e2f340fd8c6c82b321e40a9c1530232045c0a3400d801a03ea0a9c117158d04de55c8ad9058e295a04fc119022e049c09b809f02a60aac713415388b6123c0a4c2ab1939027e09b845b0d36027ca218ceb19d217b46554137826e051e1558a92826f1a6c54f8add2b12027a093c4030139047e27a8a6e81cf09a433494ce81cb0a041d840a3870639ea04ec0a301ce027405182a71a61027605180e70146045c002809d07ee2aec662843f090636341398ea8813b028c04e8117000a1c7422d80e5023e21e463c8cd50ba209cc66b8347102a334a08fc00514e22b34076c0b31f410396051809d022e4d347ce94bd01ca0a9464740e5891e0a946f240a3814603b4072810302320fdc71440ed814603b402b83f70206044e1538d3882130a9c530410397ae4ad43f0811281db028c08b809d23160fdc07681090205044e226844282132f5c95a87a10bb20c240e18ddc82070014081832d054a3582081c0ab000a13d4aaf80f9800a31da076c07917ae4ad43d085d9057609cc0e18a8881d31a34a0240b384e6558a051c11701461c7422d8fa10fc24ad45eb80b2814703a421c809d08d61b2408b8105000a0ae4149845b07563e843f087eb256a1cfc5eb8f47288e015c63a80ed19020eb432a80df0c9e31bc5db8455014503b602b8005269a0a9463740e9822e001455e8fa10fc24ad4074811910ad03a608b8abd1f421f8495a80e917ae015a074c117157a3e843f5873f0fc24ad41d5845b0872027423586c9020a00145eb810d1482025c53682a514ce4d3453b83ad14f2115406f8a2b01471cbc7bb9405066a1cda04ec0a3013a039e08c8e2081471fcc04ec09d0146117431180e5800a21fa059c119000a29a4a238c7081470464716409d86ce045c05982ab0572001404e809f256a1e843f08fa1052612241848c4101463b22059c2ab000a027495a87a1013e17646f0409f800a365a04ecbd714f63f246424079800a29ba039ca7914ea4abc520404381f2) (q (ReplayFast.packedGroup 6 0x1e60038031006a01b40818ec680db005c002806d00f2117c1d68d9480f3179c7e9406d800a2d0422f864e80b709f458f4007800e05c403685c900b5001e0b8800700da016c03c8103002e00ccac5843908122df41c182ce80f305c400b8a1c80b700ccac58017000a016c22f9447002501b601a8031002e001403c806d02063b02036c06d006901e6036815f167901b61c68439059d00d60b880350b9201e201ac03102e2005c002806c80631024003c017000a00c4003803502be036a01ac0070872027a003c031000e05c400b8005006a117c2e48a77075a29e201ac035142900c6003843902e200cc00b8005010a0354018958b288e0b3c22f885e8063001400b80d5087200c416781030b920e345d540d5887228640718a6a810b10e40b88085013e00ccac58017000a004c2e480d482a3562c38a84e105d1038e07a816c81ab422c50d80f502a1021621c8085013f0e2416740858066001c21c8171002e001423780d5010a1bfc2168455075219fc05291272116117c23887e1256a2f5c0094085887255bc03684750fc24ad45eb8073856e29ea036ca150206288a028cb7316de00f622e848e806336145358b3308be123a003c171000e00c401e83f70f51011e50a839f168500f60b880070062005c002845b1f421f8495a944717ae285415b82af10a6299c97d835e80630fdc01981ff2b161c640188bd7256a1f840424031814a005c002801310f20dda009ca1502b229b2003c171002e004c003843901ea4b140b687d2802b0db47d0400787ee00cc388829b00261a740b882b9002e11bc003803d002a06ac02886390d6a00c437083a90cfe011c054403188720b3424e803080a311bc36f805108aa19fa028c6df240611541d44047a4ea45cc13f9222802b1c44237853f0d8200541d4867f240500f60198711053607dc34e8017000a11bc7f881a3035200f437083a90cfe433492391fb00a249d201ec0051fe211bc5f381d101761d141d380e301922a8a003c0330e220a6c0098171000a11bc7a9821b000e1b841d4867f0f55001e019829b0e220fdc00386c1292600f436f400780660a6c3888171000a3d4c009801708de001c02382c907522b9c44180e300d9011e21c8031aae60db423a401382e2004c1fb80050f52116c7d087e10ede511c0394013806605c400b8005008e07dc06c801305660572009c171008e00cc388829b08aa005436f86b5294a00cc388829b08aa1b7c35a8171008e005429f84ad095e07dc34e8031002e001400981ab0a1e127404f40139fe2068ca078011002606dc1168295206a3cb47fe80511f89027e06c82b3013d011e1fb80330e220a6c00b800508de3d4c10d8177075219fc05280a9219a488c8938197008d05de22a82c90dbe55cc36080071456123c5f44171824200ca0b6c45f0ed211d20aecb3d037e2cd20acc45f0876125a0a9c45f0881054621d837b05a605443f08471082610441a441518f8e1f4420a414b854e2caa098cbad17262cf4088c49f1f4101be0378e26821338dc0818e4a81ff0adc1598d1e81f74b1471540f181b22f5c68b40eb802e2c1a072c5d11621030e2008b0281730aec13986f6813f2d0c04ec2b501b1025622f804f87060fca024c77b1e8d00ce00b846f006604a201ac10310b500ce04a809f006a00cc0278049013a092c05bc2af1b6501260278033013e100c1cc865b087e025422f80351c5601242208e28809300d4024409f812a00d4078409d8952384a04ac01716b200d61548035002e01ae1538b1e806b0804019c09d006600d4420403380d610fc04e845f08ea1f8495a8035006501ae01a8e27006a327404e8035009e0014200806f07d635cc0358e2280df0e1c703406b887e117c23a87e1256a11ec201810d0802022c04a833d0fc61ce43f2873b0f8a1e2c3c983bb03f225cc7038e29180e148c09c917504ea01bc18e85e90ae2533c03584f70471027601a801716b102061f58b5c80df04e48ba82750bd24b440cf85710d5a13ec16d86630f6900d601a806f0552005c3478017013e005c8a0872a80df00d402782a9002e10fc0378b0f16f63fa495a87e11f420fac5cd406f800a005c0378081160a0e0423c87e10fd64ad43b7873f097217645898b0105561e744399589162102068a0801716e900d61548017170e00d4027843f002e016c040809c813f0a9c57e409d802e11d423c815107ce220a040c0170fd61cfc15382bb04e6014e2018b28806b0aa40278053002e020400b803508020542038c27300e102062008b6e80a7005c0e3803588f21fac39f8035002e001459e848903f22bd201ac479006a1fac39f8017000a2bfc201852f162100d623c87eb0e7e005c15d8035091209cc20181f915ed00d600b800500a600d2037cb3d15fe450459a404f80de10fc00b8b5908be013a037c2a900de005c21f8081013e11d404e8b80813f1f843f592b50e7e2f5c24482a715de07ec5904081802e10fc0408fa108ea11e404e8b93171e0e1c1fa8b6a813b040c44183f7171102063f087eb256a1cfc5eb8489054e2bbc0fc8b2080df0aa4034c01700b7001459b40538fc21fac3b7873f00b60a9c15d8b4101b20b2459f827703f22b8a027c4750fc24ad4024804d97ae3882024c0051ae500d600282ab1685005e08c801680671a047094017820a027404f86c908d6) (ReplayFast.packedGroup 6 0xd415480b6806b00c401f8117087e01cc3f087eb256a1cfc03b8b3116be0bac5a28035010101de32a80b9165d01ce0e38478806300c41548840806300fc08b8b59006200ee15380d8806309cc018843f000e00ec8de86270ce2220c23a87e30d1e1ce42b3403b84e600ecab2406d887e117c23a87e10ede4aec71540698fc21dbc95d814a8067116c17c4031800e07cc090803300623992023c117171100ce00381f3024200cc08b80471a3e0acc5b240478552011a019c03300d20aac15a8d1a80d3027421f845d08ea1f843b782ab25760ad468e4033806200cc72582a9022e2eca019c03f000e11bc3918c39006200cc15084790fca1cec08b86a71c8e387c1be856d25c6114c08481c48063045c01882ab056a2c62028c2ab16c1011e3538b64807f0834003403d87a2210a019c7af0e6900c615480fe805b041416e401d8e1a1bba00bc0d919ed004e04d8142801708bc00e4007800a002c00b843f005a05c4019803d160e117c003804f1482004c41e873d0f2d004e95d840914a5001e0058017000e004c0b88033160e117c21f802d007a001401884770fc24ad43b78f4725422904317840314a500f6589809514a900ce0058013002e00b4003843f080600146608c75160a054c65f4031901e29241c48cac805b001c2008033000e00c4016800b007a092c0ff82af0566318201ec01308de05c41d08033000e114c01886ff0cc2192c7a7800b0e8a0f340538cae806300b4005801302e2117c0368079149500b600b800b160d004e015817100261ea41f580068027001c200802b0026001c005800518e632d42e88403196500ae01980070026005c00580c3055e00ac37f82b3080232241a28c628057002c00380170026030c15b8401196d004e0b88007002600b408040139f421f843b792b5013e05c421f80070066005c0058005005a00c4157803d005633347ac86d50da6021c2b686272aae3fc4172803f0e12011c95c800506be004c63740478b8e320201fc45b000a147c67382f918fd00f67d087e10ede4ad4182800508de176c1c383a7199a567c7ac856d010e11641718c7680632bfc0728b12805b005c005802d000e00cc14d84d502e2562c28f830508de0e9c04f84510cc21bfc1e680a6805b2c1c015c2b7199d002e0038401000a05c4005809f154651343b8883f0056398c6bf92bb1cc100ae0b8800b0056117c0198aa3091e510c72f958b0fe9002e015817108be0014341800b013e2b0c22f8683087e11d43f0876f257629ba009d2cd0c6d002e00580470056117c3418171158a027c005802b08be1a0c21f81710066001c00b800505361c54ac5845327021b7c0528627005a05640098475146600c43f1402d94ee28ec94b886a801700ac22f8683087e05c4002846f013e002c56b887514f22b6c16388850a462adc23b816d0fc21f9407980ef0efe1f1439d8087011600b40c48072805b00ac22f868302e2027c0058adb000a29e456b80070ab628f401693fc801700ac22f8683087e05c40038033000a114c028803d0782198437f800b0a5a192c01f80a9244608c40b6403d805605c422f868300ee00ac21f845f02e201a423a87e1256a043404580870fca1cec3e280050066001c01e805102da03bc07981890d0611bc1c38523056e04dc43d807380e60b4496a942080e70c6c18e405188a60a6c22f868314ea0b1c1c38a6d00e613541e086610dfe0f3400580a6807b001c2298033053600ac22f868302e200142ad938100a20afc01e83c1001614b4054927502720c8a01ec55b005605c422f868300d200f415b8a3e80d3117c34180fc80a3156c5158a7514ee14a41c3807307821bfc0059274808f0844019403f9fe2029a01ec1390a524b4a016c46f1fe24e540aa865702ae17d400784a32aae0fac180867f07521d6a015c007080205c40168033002e028c034802b2b162e2c317807d143900ae00b803302e200b40158b690e1211bc05291b3007e1ee2015c01716d200ac0198211005900ae0518005002e05c402380d5087e00f422e802b2572014441e40d582e200b40198017000a0a6c38a958b1ea602948d9803f221204e450795752885028e00b8b89013f100c0034051802e10fc39e87cd0146119c23b404796862ccc0238a1480631ce4018403d96862ed457d862f257214a413a8550805b001c2008017170e00b40b88017007a2dc49428a18807b05c400b838705e61f4a016c033000e114c01686ff0cc2192c0b8801702820f040058f4f079a029c5b4402d802e00cc0b88051013e0e1c23c87e1256a028c01e81f70059028e206845d111100b600b817100a2027c01682b5091e284a04fca21175e011e1c485dc807b005c0b88051008e027c1c3852708fe2ed401e8a2480a3014450c404782e200cc0038017000a3d3c14d84530ab64e0402380a327fa283caba944681472ecc22e848f1445027eaba8af90bf22ba201ac38708b620bc0734007806a001c6624085870650e203cc2df197101b60a48126806b00d400385c901f100d600380ea806309d4a81400780da001c0198017000a2e04018803500f23aac75491151b1901e6ac5845f0146510a01ac0070062005c01a8b8080db001c0b8801715762e0422f94430712102472c403588be123c7534031800e05c455d40078062001c01a806d00f2405c41e873d2899)))) (q (q (ReplayFast.packedGroup 6 0x10fc0108031000e11f422d888708ee1f843f592b50e7e2f5c2ec84031bd1019e117802b000e0084018803b00ce01c67618403045e01ca033c0210062001c23e845b0056019c088803308062aea033c22f0056001c0108031007611f422d840300ce0e341538a6280cf0a9c0308d44806b008404d802b006a100c018800708fa04447104035804208bc0158007006200ec201803480771be49e982a108e63dcc33a8076806710f41c680708027004c03f8082805701a4003809500ce02cc051843f005605bc2d382a1016200ec057847d08b611bc23b82a70fc21fac15292b50e7e0aec138810d010e354419b80b9006607bc5fe40b989aa09ec9b0828b1a71028e04a8067005602cc0b7803b004211bc54d8e45000e10fc1c6847d0b4e46f422d80a308ed02ce00380210076029c03c8293087e44ec3f087eb256a1cfc05882a7057609c47a38d2d03de30ba058c03b1585029e03c829308b610fc54d804f1c35019e01d802100ce029c003802b08aa00ec23e91bd058a189c05886ed1db102c601d847d0162116c21f838d054e11dc3f087eb256a1cfc15d827117ae350c0f78c46816302c443240a7804201e4149803b087e44ec3f092b510ca2f5c7a38e8a80cf38cc0038bd7016211f201dc0690076001c076847c8077026c01d802b00ce05bc237843f000e11f42d391bd2276028e3f092b5013f043404ec0870275019e015803b08a6019c162800680cf019c010883108f21f8495a8f471c25022e7a38db080cf0084549403b80d202347d080b30056019c0468021087e08bc89d87e1256a00ec003838d0542022c2d7875c8117040c7184067811a00ac117802108f21f8495a803b000e0a8403385af0115019e0158021045e11e400387e30e720f4404d809d237a189c1ef945500ce46f42d3845505421aa401085d326c2112c13d93a10b46139c9b2805f0356087a04ec021045e11e43f092b5011600ea04dc069012b0084996408b82063d1c70a4079803e001a033c1031c621ca40f78c088077215c54a4033854e53fa015c033004200c4003801f0526174422d803b0056019c21e874300e31f2423b4067800e00cc010801f05261744561402b805600ec01980210062001c00f829302221744754800700660084018801f052617443e484cd08023982015c03b00ce00cc0108031000e007c14981110ba210f456682a9011611ac03887e1256a1dbc152810d0daa1b4c01580870ada189c8ed81692aad01c622d860080cf00ec01980210062001c00f82930ba2044a01dc021006200cc003801f052617447144033800e3b1c0198021006210fc010801f00e20a4a019c0211c5500be21e80328043001c0f8802080572a242e88a8a804301a4015802101b2015c0338007092a02e2015c0670dfe0254237802100ae0364015800704064ce435b83a524ea0acc37f90cd244606745764021845e019c37f829b012a00bc01d93bb023a126c010403b80d20234015846f00ce00bc37f8f4f087e0254003820300f21adc1d29475007500be08c8069005e023623e8006805f00ac046845b087e019c37f809508de030435b83a522be11dc00387e104064ad499c8bd724ea026c159802f013a19ec511409d8a4a2bbc2008ae8813703048af809b0cf6298204dc5230a4a2f442008bd4811b019c37f809508de030435b83a522be131c560402b80ce1bfc61c802a80ef11ac3c440678232001c04d809d00d2007c3d4809f01b20444005843d08b6013c0518705040601dc1c6847708661f843f2856f0aee4ad43b78b250b8e1e2c7ac92a925420b8c668808d011203bc315920f08060b6c5ea891b0f5a1fb4393851b00ce068203bc0a3012a100c03b40a380d2007c3d4845b087a013c06c81110ba202542378b291a5a355c6a1838d08ee567c3f087e50ada4ad43e28f590802021c691942105a21d941018bd8813f036408885d100d229842018a5e813b001c04d809d00d210f400f87a908b6027c1c684770fc21dbc95086270146029a05cc2b3166d029e1598b370a3a0acc1568b4a81470acc2e881111712100c5c0409f80d2007c3d4845b087a027404a82b309de11dc3f0876f2542189c04f8b3d0a3a0ab45a8409f845e174409884031755027603482b31439026e69d82b3171502561058006811728942e88a2281031424130407d8426436a037c78f15b9010e8a181148043461c23581050d9204540108042807701bc58f8b4b00762bb2037c06f056634c203cc65d272219f420c83930a1e0982037c45b09f900f601e8e4b0cd236fa035c46b230e4d7c3924069824200c201ace3501f635ea018c00703e600c4204806900d600d422f843f000e083403787e1256a0acc078406f80de11da03bc0d9258a3502039cea7258a364a035c2a9006b00d400381f3022e01aa036cb351fda2cf2034c4030061011e3f092b5054a2f5c683403f902e347c1568dbe8063001c0f98121006238a41548031008d00ee0b0826723c500c601880d9056604840188117053100c601d82b3020634c42008030807700c408b810308022e0201ac11716b100c6090803500620aa470340358062045c5b44031800e07cc09080311c520aa40238031806208bc0e24031807e045c0188035055201b41af4035806a11e41c3868f16bd00d63f0876f006a2cc495d8b62806b01a401d40318062) (ReplayFast.packedGroup 6 0x392c01e826f03de304200ac29d108e5584a1487c1268d00360038069000a002c0f8932c800f002c00381f1002a0aac0068d72802b00746cb800d80d20054006802b0016001c0f88031005a0ac401985d10556100c6dd4033805a0ac41558dbc805b001c01680311f421fac39f80330ba2100c00e8e010bb2392a019c01d1c9a1764701402d83e2002a015c049002a100c01582ab0056005421f80311f421f8495a810d010e1dbc0058007035a476c237802d05b21744950856d014e189caab82b705ce014415e80dd022a05e4212924f03da17f46a8402d801a38aa015c015080600340188fa10fd61cfc3f0801d0056392c4058ef68057007401885d11d9500360248015005600340058007006220a47d087e1256a0ac40fa80330556022a006c00b0056005400381f10016001c21f80311f421f8495a810d03ea042c0778037003a11bc0a38089001a100c391400d800e00cc00582a1049e114c23786df25c618f440e817b056e1adc1d291ab23f60164096800c8057002c00a800703e2002c00380311f421f8495a81f508b60074019802d00563d1c74f838d2b12100c7504015802a0124155843f002a117423a87e1256a013200ac08d008e002c003801503ea00d40f782710075011e018843f0016007422d84750fc24ad402385c28093002c023c1f1000d00ee00e8015189500d600e8edb068e2b42018c00700d211f2005c00b023200d415580311a2900d6018801d1a7900c615a80308067007423785ce805b0074034802d153d00c6153800b023200be00e8e2c805b007403495371c3e10fc042810c801701a40054021ab1604a2005c00b000e11bc1058128801700845c3808d0066002c018802d071a008401a82b501b22cac0178052806b001c1c6801d29d20ad4594843f00b60f1a019c45b001600c4016838d004200740198b43000a16f45da843f086611dc2b687e10fca4ad43b787c51eb24a840438627286e1004aab8afb07d22dca019c01d0042002c016838d00662ed40178403176500ce018800b087e00b41c6845b0065002e0468021006a002c15a801d171900d60168021006a00ec15a80d916560444590403b804200b40188035000e46f431382b501b21bb4590403588b60e3400e8b9700c22d0a018c01d00f255cc0168021006200740248b7e80630ad416f8b1c805b008400e8a13056a289a010c2b7011a0acc00e802d1ab200c46a380211aba007406c8d59071a00bc2018d5a804310fc01082b3003a00b46ac80311a8e0e3422f803388de11dc3f092b5000e169c04f91bc806303641c6845f00c100b652e82b500570074563402180420acc01582df1a4d00ae22f801d1a5e01246ac4021803a0acc15b8a64803b008400e802b000a026c0fa80568057008400e802b00ae07d4003402b803a00cc1548b3680430084364846f005600b40028107053a06b4018801f006a011c01d86c9005600b40028107006a0084018847d092a013c0368fa103de1f843f592b50e7e019c7138f8d0caa315a033ca871e8e3742027c02d000a00ec364802b020e00d4010803108fa07bc033804f1f41019e5a882a91b71013e3f5873f055e2d7c7c68af480771b24015802d000a041c01a80210062007c0d6829d08de00ec023c09b020a11ac2758046807700ec364802b005a00140838035004200c423e8495009e07bc03680671f4101b60d6846b0d92041c2d385a50979019e3f5873f00ce0a943f092b500da3d1c6e9406d8fd61cfc3f092b501be3d1c5f84067854a28b406f8a88809f00b4002803b00560084018847d1f42001401081ef092a1b2408380350fd61cfc02782af2aa9013e3f5873f17e6037c6ee403b8d9200ac0168005020e00d40108031003e06b414e846f0136041423584eb0076011e0238075072d011e3928065230e50ec0a2403b805a00ac00286c9020e00d4010849503de0014018847d1f421f8c39c8db31c520014018847d0cd209bc6034035853a038411193f10b320532016c01d007600cc01682a51ad100b6015801d007600b401982a9167a00842378034807701a4003803b00660074016843f08fa116c015811f08ee1f843b7866d012a1fac39f87e50e760aec1528047269a3582023c01d023e00842378725230e16d42f486a51b2900ee04a801d005a00ac019802108de0a946b68035a9f601aa016c069000e011c01582c90066007423e802d1b523e843f5873f01be07bc5f4402d8056011c164801d1b2a00ac01980470592007401d838d055211bcab2847904ee1f943aa804f237a00b430e85a705924e84055803501a6027432c404f83de2b8a01dc47d14ee10fc01d913a808f007401080790526116c0238d8b14ea10ec0274047804201e4149845b006600ac00e800708e60aa402380671b2a011c1c6801d000e11e4ab287e504ee1d549d080ab01a602440f78be280cf2cd43d8806c808f00740038473004201e4149845b14da29dc7f6803b8fd61cfc06f81ef145500d68de85a7054206b427385d503a500ce00e80211ae500ae034801d00ae025200ec09b005600cc5d28f9d003a0084003802b006211f42018fa1054e011a00ec02b000e008400e803108fa38ac08884031c4100ce0108031000e026c015822f006a00ec038802b00ce4d341178007004200c401d847d08b601cc0888033080652f2039c02b269a)) (q (ReplayFast.packedGroup 6 0x194245861280cb1c3403580310a8614dc2a6806300ca1c3419f406b8c7208ac20d86da80cb085c0da856b083a1b6c97186b328b100c62fb86cf0bb6101c0058587020e00c438685f1283200cc204806505720a6cacb81192b16082c0ff821102a23d4c35a80a500d609848b18f570056047c87a90ed21d643948788b4f07a9019603281fb080e1b3c2ed800b09a20182032c6cf0bb6101c00585f10e1a041c044821700ca078c36e828104b5022636785db080e002c38681070aea15cc35a8419025209848b1811480631b3c2ed80310916002a018c0310bde1c34044844f01264b8a044c0310e1a0224999809385021ad412f4089820e5392018c5ef081200c2032c6410b6d00c638680230e1e041c1d040258ec6090a010c2a916d1006e02481288027004c05f40198032049408140198206006408d803080330aa431a400b805e01dc041802100ca002c105808300ee00bc0108065001607d400c80e5054e03b200cc2a50059002e00e800b013602240128111055a0252005c0c70016085c3e5801d0032009407f80c4803303fc04e400b803a1b1c38a829b03fe04447a993dd001605fc0c08019003612bc2568604801701ac06380a5001644040b080e710d2028a005c00b02c2442c0cb90568017002c0754065810601dc01780652b164c12032c0a700ca09e407f406580ca205404f406581fe029a010c02f00ee020c032802103f6024a053d58b0059024e049809fab160074030816f01f6049a049c70d0806008c313958b0e8200b400a80790a7a013a010c077018e020c017802100cb01dc0418093018e0844094402b80ca00aa035c0c700d5025e12b9130812701dc08c8093005a03c403c93490bb1024e08c801d01d60a94057406f823201ba03bc107006501ae0488097013d010e021829480cb02b4028401f823201ac00e80b5269a042c032802f0cbe007c05794d50171007e9a6806b005e02d4085801f003a01d4224848303ea02ca03ac557009901ae05a807501e61b24082934d0216019403b865f0d161a1c04980df23b60af4a7880b1255a194405382c304f60a3ca3e806b0b1603ba061c01d024d024e31693a4811b007409040859dea3b946fc4035835e199a012c085004a00d40574025810a009401ac4470905009619e81b9018e0294049808d0076111c08780f501b6009419384010806030c43680b8804b3eb406381b9067a029401d8093088e043c07a80db02620234012952b0ada034cac280b90802030c01a85290c1e4412087d097021d0216049833d0372031c085801d014a04dc042803b022643e4063810b012608d407a910701b6190c06987332a55044e04683270806044c07a80da8263031c0dc8220810b04dc138813122820212098c137003a031c13881010262042c97d82ab011504de00e80af018e0404085812919c20aac0554131818e06e410b4097811e025c077412d89f61ffa038c53b0b8101b6905921106164282030c06100e20ad4036406185560a9c0304127815e039406d85ff0171048605780db258a034a08fc11f0eb60bec0ad411f8eb6047c18a83072175047e857830f246d04761e992f10051044602881ff021a04440284113a1fe43ec0ce9054822307f4019410d857e0342085c109009a00b4139804e821300740194005800a0fb2083c0050b41040e00284aa8013001400440d1800a0342080c005174503fe0028df681fb0014a3b40fb800a513a07cc00518d103ce0028a9681e3001473f40ef800a2ac2076c0051a1503ae0028d6681cf00146e740e5800a36da071c0051be903860028e6681bf001456440dd800a378a06dc0051c5d03660028d3e81af001476b40d5800a39b2069c0051c8103160028e168187001470540b9800a38fa059c00518f902c60028a72815f00146bb40ab800a369a053c005149d028e0028c92813f001465e409d800a328a04dc005178d02560028bf8811b0014605408b800a3152044c005185502160028c4e8107001475c407f800a270203cc0051bb101de0028ad280eb001456a4073800a34a2038c0051a3101be0028ba680db00147214069800a3bca033c0051de101860028d5480b7001472e4059800a360a02bc21304c1014e0028cc880a3001469a404f800a3642026c0051d75012600281230b41011e0028e3f1aee18cc717403b800a328c76a8d76806f001436c4035800a328c54b8d771816385c09c837f015100ce0028abe806321145d8402f800a3af2016c0051c4900ae0028b84803f00142fd401d800a031200ac0051d4900362f1806e801700143148c92800f3afc002c00b000e00140fa801d055600740038005001606b4034801f001a00540f88778803b00b4152802b003a001c002800b005a00bc21e81ad00d2007c00680150062116c6fe838d08ee1f843f287eb256a1dbc3e2873f25524a840f782bb180209dc70084031bd60ef43b284091b9100be0038005001606b4034801f001a005400e82a5151900b60038005001607c4017402b80560a9421f8007000a002c0d68069003e003400a803108b607c400e846f1c062a346fe814f071a0fcc6ea402b887e001c002800b00d200c422d81f1003a11bc7268a9f1c8e053c1c6953708ee1f943f187550e7200ac32294c3182219bc06b402b800e001400581f1003a391c03481ad003e003400a8dbf0062) (q (ReplayFast.packedGroup 6 0x1dac3ca823b1046019c0188068806f0aac019c1fb021200cc05780db17ae1dac3ca808501b6042405780f50216011c11e81f5007500ae0158037005a002407e40378232045c084846b0d92176c004800b0d9e00dc3808f9d1f323dcc0208101040e010c0f493a08083176c08c811702120024005809d0232045c08480090bb6002c01b8f9d01f500de01980c3054a026a017c1a700ba137401b80ed0152136c26b84d90a8a15242518189005e486c920927723e6010426987730bae012c95e90c522b201ec02a80e90005012e01b80ed09ae00bc26d854901b100be02e80ed006e137426d84d90a8a152404a92c729821ba40ea802f01de037c0c480f101ba1dcc12984ff02c900be2a280952982075496386e500ba1ba426e803701da02a426d84d90a92128c26081892b0e4c1c01783d1009601240f7809901e61e043c293110fb604f409f80b3243e463491084ff0c2e095c3394099a3c647dc8c091f90d42095404c40f382c6059c27f922104a246a204ac4dd006e03b405484db09b2152425184c10312025495e9587260e00bc1e8804901e603dc02a914b22b60dcc89a40f7a3c647dc8fa918107a647e427b82550265015602a90c7243a01ec1e9927c81e71e0498892dd037204fc09e80b3243e478c90e914b231a157c0ec816b07a64882059c2332ad2449204ac4dd006e136c26c8549031202543c0931101e1025601b84db0a92062406f80ef012a496427d942f232d02563f4907f0166464a02ec049006e03b426d85450a92025402e92fd01cf039c923405d81da00dc2a285490a8e062402e40df81be4252078c0a9005e007c26980efa416484405990a080bb137405484db09b2130492391fb2406010409f87730bae03bc99187752982075402e83d324bd03be2eb84d92502135c93d84dd015204ac25184c1234649fc27d855f00aa1fb48af8617257a4a0c92f959d07b903b62a4873081d31ba4963409189fe024206cc0d92481037e8f580b323d9036692b80b3218900de2a280370946037c26d8545006e020c2a480d881bf526c04140d9891a014a053c0cb091a437201bc0490a92033401b8a93019a00cc08d8302806f15240668036813f491c866802124e9023604f808d01960314851409fa41642840109218811b4274056920c80ff4694065919480eb02cc8cb407380c6196c305859b0b1a04d202fd03f25e24b02029c053016202e485b4053a182032c91e401f803e496c86480b324850146a4c82492a0e1562017c0a92afa0104856401f803e48e405c90b2803f032c046401780a6206a009d221214e02e490a40078556001a004c02d0026041c01981090216005c04182bb0f421e9495a873b003e0144017841f01d216d42f483f5001100be0838293002600b408380330212005c08582bb0f424ad400f805103aa1e8c39c87a50e76020c372804d00fe013c01780a701d6037c2f484f70cc61abc2af863101ed00be0098107021600b415d87a1256a0424017405181060334017c04f17ae100400a401f803e00b200bc02d002e007e1538050803701d40274017820e007c09440138026027c20184f90241004e0098ba50035004e04f802f01060124019810901da027c33e9285240e04a49d0936104c2143c1ae805f054e005c07c8073258a164c00980d881db01249a6812881d7029c356409f820e027c019401fa742205400f40e7a19a02cc92f4043820a0a8c021407580ea00b2072c6992a75038685a80b1217d0376922925d0166432a046d0bd01624322042c0310119014e04280530cca37f2060c403013703ac96280dc8123009c12b87bc811f003c3af406fa1a249c405c926080a719a4042402b842a00ac01bc125006500ae0928005805600140378052800b084410580370232038400240538416014a037c08f037a535c9454037842a0424027402b8056562c08882b300dd00ae08c81250422082c07280370136024410a80a503fe030401590e700560304052810905ee43a4829819121d5026e434809a806f0494105821102220074159803681cb049407840df819a037a070c2b30221037e05385ea81ab02e49fb8559239214240c691ee80430c5c01040d386fe0082066c38b0041032e18a8020818b0c4c01040bf8622008205cc30f004102d6186802081670c2c01040b1860e0082056c3190041029e291802081270cbc049405580aa04b201fd577007d018e031806c81471c1c014409f80621be4068409d815e208c06d4097813a025c89b825122a1025e1298096813b424c8a2409581a200ca049c3fd0f3501ae3ab806b20ce43aa044c67b158501f6a2a930680cb0194010406d820e042200bc2a5054e03ac00f8016801b003455e4035806a19a43328fd31c0501ae06680cb20b10196036941f213a0c3c9044063853e016e389933280b30ccc08f802080af0b4c010c0570042381a02bc12500b50086010811b00b500c62ed86cf0062101c0054031880e015c01885950b12084c38686030d8a189c3048f4f0b36161c1fb840915ce0984800811f00b2038437680d480af00c42ce81070b12165402b835d041205d40bd8216806300c4031917f041613440fa8060806300c43868107073a1c3c360861280c71c34035803100ca562ca5b933305020a0c9988063042601f412e8175042d0196018870d00ca184ca7280310e1a) (ReplayFast.packedGroup 6 0x1b0006197c0128061003600040218003006200e2001c01b003a0184000804300ee01a4002800700060172003c01b005e023c016400580d2018403b8007011e0004034807700c20074024801b000a001c04f900104c2010c0478021011a002c00486a300be4932005c255011e0232004ca89019a37e2003c005009e01a40248293003600740308006800b006c024801d009a0184000804300ee01a40198003000a003400b80cd005254ecaae86990191001601880ab0de1000e28380148003018400d80490002004c0218ac280030074026802700ee007c00186030bee000400280c7005203940644005803a002401380770086007c002802901721d8c26d90df20c6423c01b81890685000e00e80270005002600e8069004e004c03b8043003e002434a804d009e011c00587630056000ca9d8011001e008c00c805103f600fa00cc027002601dc02180a900320112011c0c70086008c03180bd28aa4e640d381fb0112025c6ee402b808615ec049874f2aa6012a005c6950016016403280b104aa180c6f383710056374a004c04d00d2009c00980770086007c01a808b0ec60214063943b0ebe0ba405d807301124b940048249003100d6029878300b1009e009804300d2030c00e80270076026404680210d2a00bc12a8ddc8057034c02b855c804f01a4ac3401f80d2012400e802b014255a42cf801f0186026c978958706a9007e024802b2ad2003c0348077002600740278293004e010c01a801f00320104124403580864f1ca838059040e4e6200fc01f2a7600f2015c06900ee004c024801d009e0a4c0138043010e00ac01a90890ec616c430982492706012e00c803d80de00f405f80b5219100f685e80ad24b500d6021805900420234800830127061444309802f04c215b412a94af1bfd00ae0348077003a557401540278086020405295690046016c03186270b620f7ca2a930900b2002c9cc806500e21864058945904aa379c3768d6a802701a403b80610092006c027804d003a004c0138035207e025401e4035806a0162013c093004d00f603080c100d24004149869d04c21aac01e40358f36000a009c055003a012403080690026008c01a9587207e0e3a01ac01d003600d4022c061000a4a0405c90e0806b013403080770036007400180292a761a6402287630492013c34e8acf0c6a01ac15580a2804b018403480c32b0e40fc017401380aa004c025869d00d201dca838d8100c24e2c2d986270092013c00e829300521d8c2d8929f02e600943669459006a017693592830172438a01ac69d006a0032009c06100ee01a402a804b0d3a562c02d806300ba0a04a2a938b1b020124026825f00521a74a2a8d81271616c494f869900ce004c035800c80cf019c05b8b5880cf09b413982ab1add0156025806100aa01a404c80530f06000a02fc0cb018a4352005c00b232601d483f400b801602e40659190805b00b493990d30172498a01cc01d00050086053807f004202b48c94027ab0e00a2005c00b20f5000e01380af000602e486a4027a4ea497c05f90cc800f1f6401687fd000702d405740018002006c00e800680030074000801b013a49ea000c0c3000249242838082800302cc858805f00f2165c02f80790ec64234264908307c2000c1ed806700f60f44791851900020da483092fd0072426409780270f024c4409f822f00da43649e3807c80db1a7c048405fa0024264047806d079a4364232906d07a64bc4841800321ae095c34f81d91bba017c69c40b38166030e0348077011f020c98484a3011d030603b8596816702b400d9240805b00b485f80ad24b902c606e80e1019602e491d40afa4ca02b486040918c2e0242055c503002902a636085b2807b1a5401e802e814f41fc83d80c52101028e7648e2d04e6365a004d0f322ba033c83740058012001204ec0a70009024e049800480b7016c002409ba786001204cc11d000902562bf800481174c8c00240858d260012041d49b000902068bf800480f71184002407987ca001203bc3fd000901b61fd800480d30fc4002406787de0012030c40500090176389800480ab1c1c002405388c60012027c1250009013608d800480970e540024047890a0012021c407000900be01780432196031486940438042032c939402fa49642d40569244805b02d405f90ca80574a54014401d891a001200dc48b000900562ad802f0aa500160028076800f437493d80b924d1001600a8005000d002e058907c800f007401580150bb64c14003801b001500ae00a80c7080600aa00ac10d005a034415c8015018e1c9400e8129000e0a9406080e2802b020c063806d0572034402186f902160aec3d187390f424ad46d08007009e01e40268bd7002a0fac37e8669080203aa021cda1000e03fa019c55b005e00ca020c763005100ee1e9913c806f15642178080806700c404085528063156c01792c88053014c0734009a182101c1f883fd0916497c056805324ca1d8ca9d8123008a447c06791c9015a499426d8abd001200a42ac8207149606ec3019268805302b493284db0a76141428180d524d6028c51d8665147d002626d87dd2592140c935802915861994563400782320024003802c805700ac0308109005607ec01980370156035c0458bd704e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35661 : (runProg 6 (evenMask 217) (s35661,get4 s35661 0) p35661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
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
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h39 h64 h76 h80 h88 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,Z6570,(R u1 Z3 1)⟩,⟨(R u88 Z1237 88),Z4714,Z7625,(R u88 Z1237 88)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5362,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2878,Z5706,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z232 65),Z4190,(R (R Z6773 u68 68) u75 75),(R u65 Z232 65)⟩,⟨(R u93 Z1485 93),Z4840,(R Z7816 u64 64),(R u93 Z1485 93)⟩,⟨(R u108 Z2472 108),Z5440,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3034,(R (R Z5792 u39 39) u103 103),Z3034,Z3034⟩⟩,⟨⟨(R Z536 u12 12),Z4358,Z6946,(R Z536 u12 12)⟩,⟨Z1815,Z5210,Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z5522,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3295,(R (R Z5964 u68 68) u74 74),Z3295,Z3295⟩⟩,⟨⟨Z984,Z4540,(R Z7324 u75 75),Z984⟩,⟨Z2044,(R (R Z5285 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2755,Z5611,Z2755,Z2755⟩,⟨Z3500,(R (R Z6232 u64 64) u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3850,Z6620,(R u65 Z28 65)⟩,⟨(R u88 Z1253 88),Z4780,(R Z7710 u92 92),(R u88 Z1253 88)⟩,⟨(R u109 Z2317 109),Z5380,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u113 Z2934 113),(R (R Z5725 u39 39) u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4238,(R (R Z6831 u68 68) u92 92),(R Z295 u78 78)⟩,⟨(R u93 Z1535 93),Z4859,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z5458,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3056,Z5815,Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4404,Z7010,(R u80 (R u76 Z820 76) 80)⟩,⟨(R u108 Z1846 108),Z5228,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2644,Z5545,Z2644,Z2644⟩,⟨Z3314,(R Z6010 u68 68),Z3314,Z3314⟩⟩,⟨⟨(R Z1015 u24 24),Z4596,(R Z7368 u75 75),(R Z1015 u24 24)⟩,⟨(R Z2078 u103 103),Z5302,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2777,Z5643,Z2777,Z2777⟩,⟨Z3615,Z6378,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,Z6684,(R u1 Z45 1)⟩,⟨Z1351,Z4800,Z7743,Z1351⟩,⟨(R u45 Z2335 45),(R (R Z5396 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2983,Z5745,Z2983,Z2983⟩⟩,⟨⟨(R Z350 u103 103),Z4277,(R (R Z6855 u64 64) u68 68),(R Z350 u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4879 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z5479,Z2522,Z2522⟩,⟨(R u108 Z3092 108),(R (R Z5832 u39 39) u103 103),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z908,Z4457,(R Z7096 u92 92),Z908⟩,⟨Z1937,Z5245,Z1937,Z1937⟩,⟨Z2664,Z5568,Z2664,Z2664⟩,⟨Z3351,Z6072,Z3351,Z3351⟩⟩,⟨⟨(R (R Z1121 u24 24) u30 30),(R (R Z4629 u39 39) u103 103),(R Z7517 u92 92),(R (R Z1121 u24 24) u30 30)⟩,⟨(R Z2158 u44 44),(R (R Z5319 u39 39) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2815,Z5666,Z2815,Z2815⟩,⟨Z3649,Z6440,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R Z6726 u68 68),(R u65 Z127 65)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u95 95),Z4823,Z7784,(R (R (R Z1411 u75 75) u92 92) u95 95)⟩,⟨(R u109 Z2409 109),Z5419,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3000,(R (R Z5765 u39 39) u103 103),Z3000,Z3000⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4320,(R (R Z6882 u64 64) u68 68),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1751,Z5193,Z1751,Z1751⟩,⟨(R u113 Z2554 113),Z5500,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3208,Z5853,Z3208,Z3208⟩⟩,⟨⟨Z941,Z4500,(R Z7162 u64 64),Z941⟩,⟨Z1963,Z5265,Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R (R Z5590 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3424,(R Z6166 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u88 Z1180 88),Z4654,(R Z7565 u64 64),(R u88 Z1180 88)⟩,⟨(R u108 Z2223 108),Z5342,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2846,(R (R Z5686 u39 39) u103 103),Z2846,Z2846⟩,⟨Z3759,(R (R Z6530 u64 64) u92 92),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3820,Z6582,(R u1 Z10 1)⟩,⟨(R u88 Z1241 88),Z4728,(R Z7688 u92 92),(R u88 Z1241 88)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5366,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u88 Z2882 88),Z5710,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u14 Z249 14),Z4200,(R Z6798 u68 68),(R u14 Z249 14)⟩,⟨(R u93 Z1493 93),Z4846,(R Z7842 u64 64),(R u93 Z1493 93)⟩,⟨(R u108 Z2478 108),Z5444,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3042,Z5798,Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4366,(R Z6958 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1821,Z5215,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z5526,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3299,(R Z5978 u68 68),Z3299,Z3299⟩⟩,⟨⟨Z989,Z4556,(R (R Z7331 u64 64) u75 75),Z989⟩,⟨Z2048,(R (R Z5289 u39 39) u103 103),Z2048,Z2048⟩,⟨Z2762,Z5616,Z2762,Z2762⟩,⟨Z3506,(R Z6260 u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z6654,(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),Z4784,(R Z7724 u92 92),(R u93 Z1292 93)⟩,⟨(R u109 Z2321 109),Z5384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2950,(R (R Z5729 u39 39) u103 103),Z2950,Z2950⟩⟩,⟨⟨(R Z299 u78 78),Z4248,(R (R (R Z6838 u64 64) u68 68) u92 92),(R Z299 u78 78)⟩,⟨(R u31 (R u29 Z1556 29) 31),Z4866,(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R u113 Z2509 113),Z5462,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3074 u64 64),(R (R Z5820 u39 39) u103 103),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4420,(R Z7026 u64 64),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u108 Z1852 108),Z5232,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2648,Z5554,Z2648,Z2648⟩,⟨Z3318,(R Z6020 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u88 Z1028 88),Z4606,(R Z7375 u75 75),(R u88 Z1028 88)⟩,⟨Z2082,Z5306,Z2082,Z2082⟩,⟨Z2781,Z5647,Z2781,Z2781⟩,⟨Z3619,(R Z6398 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3986,Z6696,(R (R Z87 u68 68) u74 74)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4804,Z7754,(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5401,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z2988,Z5750,Z2988,Z2988⟩⟩,⟨⟨Z354,(R (R Z4284 u39 39) u103 103),(R Z6860 u68 68),Z354⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4884,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z5483 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z5836 u39 39) u103 103),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z924,Z4468,(R Z7118 u92 92),Z924⟩,⟨Z1946,Z5249,Z1946,Z1946⟩,⟨Z2670,Z5572,Z2670,Z2670⟩,⟨Z3359,Z6084,Z3359,Z3359⟩⟩,⟨⟨(R u88 Z1133 88),(R (R Z4634 u39 39) u103 103),(R Z7538 u64 64),(R u88 Z1133 88)⟩,⟨(R u108 Z2173 108),Z5324,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2822,Z5671,Z2822,Z2822⟩,⟨Z3674,(R Z6494 u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4020 u39 39) u103 103),(R Z6740 u68 68),Z148⟩,⟨Z1417,Z4827,(R Z7790 u64 64),Z1417⟩,⟨(R u109 Z2421 109),Z5426,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3009,Z5770,Z3009,Z3009⟩⟩,⟨⟨Z406,Z4328,Z6888,Z406⟩,⟨Z1759,Z5198,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z5505,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3242,Z5863,Z3242,Z3242⟩⟩,⟨⟨Z960,Z4510,(R (R Z7240 u74 74) u92 92),Z960⟩,⟨Z1968,(R (R Z5269 u39 39) u103 103),Z1968,Z1968⟩,⟨(R u113 Z2726 113),Z5594,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3452,(R Z6184 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z1190,Z4668,(R (R Z7587 u64 64) u92 92),Z1190⟩,⟨(R u108 Z2271 108),Z5348,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z2865 u24 24) u64 64),Z5691,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3763,Z6538,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,Z6596,(R u65 Z20 65)⟩,⟨(R u88 Z1245 88),Z4769,(R Z7697 u92 92),(R u88 Z1245 88)⟩,⟨(R u45 Z2302 45),Z5372,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u88 Z2886 88),Z5716,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u14 Z262 14),Z4210,(R (R Z6807 u68 68) u92 92),(R u14 Z262 14)⟩,⟨(R u93 Z1497 93),Z4850,(R Z7848 u64 64),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z5448,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3046,Z5803,Z3046,Z3046⟩⟩,⟨⟨Z724,Z4376,(R Z6982 u92 92),Z724⟩,⟨Z1828,Z5219,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z5530,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3303,(R Z5990 u68 68),Z3303,Z3303⟩⟩,⟨⟨Z997,Z4570,(R Z7353 u75 75),Z997⟩,⟨Z2068,Z5293,Z2068,Z2068⟩,⟨Z2769,(R (R Z5627 u39 39) u103 103),Z2769,Z2769⟩,⟨Z3533,(R Z6280 u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z6664,(R u1 Z37 1)⟩,⟨Z1321,Z4789,(R (R Z7731 u64 64) u92 92),Z1321⟩,⟨(R u109 Z2325 109),Z5388,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2961,Z5734,Z2961,Z2961⟩⟩,⟨⟨(R Z322 u39 39),Z4256,(R Z6843 u68 68),(R Z322 u39 39)⟩,⟨(R u31 (R u29 Z1566 29) 31),Z4871,(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u113 Z2513 113),Z5469,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3079,(R (R Z5824 u39 39) u103 103),Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4434,(R (R Z7057 u75 75) u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1861 108),Z5236,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2652,(R (R Z5559 u39 39) u103 103),Z2652,Z2652⟩,⟨Z3324,Z6030,Z3324,Z3324⟩⟩,⟨⟨(R u93 Z1077 93),Z4616,(R (R Z7396 u64 64) u75 75),(R u93 Z1077 93)⟩,⟨(R u109 Z2116 109),Z5310,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,Z5654,Z2785,Z2785⟩,⟨Z3635,Z6412,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3994,(R Z6712 u64 64),(R u1 Z91 1)⟩,⟨Z1368,Z4809,(R Z7765 u64 64),Z1368⟩,⟨(R u109 Z2360 109),Z5409,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2992,Z5757,Z2992,Z2992⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4298,(R Z6871 u68 68),(R (R Z374 u16 16) u24 24)⟩,⟨Z1712,Z4888,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z5489,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3179 u61 61) u64 64),Z5843,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z928,(R (R Z4482 u39 39) u103 103),(R Z7126 u92 92),Z928⟩,⟨Z1951,Z5254,Z1951,Z1951⟩,⟨Z2674,Z5578,Z2674,Z2674⟩,⟨Z3385,(R Z6100 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z1140,(R (R Z4640 u39 39) u103 103),Z7543,Z1140⟩,⟨Z2189,Z5330,Z2189,Z2189⟩,⟨Z2835,Z5676,Z2835,Z2835⟩,⟨Z3708,(R Z6504 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4038,(R (R Z6747 u64 64) u68 68),(R Z162 u12 12)⟩,⟨Z1424,Z4831,Z7805,Z1424⟩,⟨(R (R Z2456 u44 44) u64 64),Z5432,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3023,Z5780,Z3023,Z3023⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4338 u39 39) u103 103),Z6895,(R u14 Z466 14)⟩,⟨Z1763,Z5202,Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z5512,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3259 u95 95),Z5867,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z969,Z4520,(R Z7269 u74 74),Z969⟩,⟨Z1973,Z5275,Z1973,Z1973⟩,⟨Z2738,Z5598,Z2738,Z2738⟩,⟨Z3458,(R Z6204 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u88 Z1229 88),Z4686,Z7606,(R u88 Z1229 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5354,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u88 Z2870 88),Z5698,(R u88 Z2870 88),(R u88 Z2870 88)⟩,⟨Z3773,Z6550,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,Z6608,(R u65 Z24 65)⟩,⟨(R u88 Z1249 88),Z4774,(R Z7706 u92 92),(R u88 Z1249 88)⟩,⟨(R u109 Z2313 109),Z5376,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u113 Z2921 113),Z5721,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z270,(R (R Z4223 u39 39) u103 103),(R Z6813 u68 68),Z270⟩,⟨(R u93 Z1528 93),Z4855,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),Z5454,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3050,Z5810,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4392 u39 39) u103 103),(R (R Z6991 u64 64) u92 92),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1837,Z5224,Z1837,Z1837⟩,⟨Z2628,Z5537,Z2628,Z2628⟩,⟨Z3308,(R Z5998 u68 68),Z3308,Z3308⟩⟩,⟨⟨Z1004,Z4588,(R Z7364 u75 75),Z1004⟩,⟨Z2072,Z5298,Z2072,Z2072⟩,⟨Z2773,Z5633,Z2773,Z2773⟩,⟨Z3582,Z6350,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,Z6674,(R u1 Z41 1)⟩,⟨(R (R Z1329 u25 25) u30 30),Z4795,Z7738,(R (R Z1329 u25 25) u30 30)⟩,⟨(R u45 Z2330 45),(R (R Z5392 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2973,Z5739,Z2973,Z2973⟩⟩,⟨⟨Z343,Z4266,(R Z6848 u68 68),Z343⟩,⟨Z1606,Z4875,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R (R Z5473 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u108 Z3084 108),(R (R Z5828 u39 39) u103 103),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z894,Z4450,(R (R Z7067 u64 64) u75 75),Z894⟩,⟨(R u109 Z1906 109),Z5241,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R (R Z5563 u39 39) u103 103),Z2660,Z2660⟩,⟨Z3333,Z6062,Z3333,Z3333⟩⟩,⟨⟨Z1095,(R (R Z4623 u39 39) u103 103),Z7496,Z1095⟩,⟨Z2133,Z5315,Z2133,Z2133⟩,⟨Z2796,Z5659,Z2796,Z2796⟩,⟨Z3642,Z6428,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4003,(R (R Z6720 u68 68) u92 92),(R u1 Z102 1)⟩,⟨Z1401,Z4813,Z7772,Z1401⟩,⟨Z2382,Z5414,Z2382,Z2382⟩,⟨Z2996,(R (R Z5761 u39 39) u103 103),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z381 80),Z4310,(R Z6875 u68 68),(R u80 Z381 80)⟩,⟨Z1736,Z4900,Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z5494,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3195,Z5847,Z3195,Z3195⟩⟩,⟨⟨Z932,Z4488,Z7147,Z932⟩,⟨Z1957,(R (R Z5260 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2678,Z5583,Z2678,Z2678⟩,⟨Z3413,Z6146,Z3413,Z3413⟩⟩,⟨⟨Z1167,(R (R Z4646 u39 39) u103 103),(R Z7556 u64 64),Z1167⟩,⟨(R Z2210 u44 44),Z5337,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2839 u103 103),(R (R Z5682 u39 39) u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3733,(R Z6516 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4044,(R (R Z6766 u68 68) u75 75),(R Z166 u12 12)⟩,⟨(R Z1434 u12 12),Z4836,Z7810,(R Z1434 u12 12)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5436,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3030,Z5788,Z3030,Z3030⟩⟩,⟨⟨Z525,Z4350,(R Z6903 u74 74),Z525⟩,⟨Z1789,Z5206,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z5518,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3291,(R Z5954 u68 68),Z3291,Z3291⟩⟩,⟨⟨Z979,(R (R Z4524 u39 39) u103 103),(R Z7311 u75 75),Z979⟩,⟨Z2030,Z5280,Z2030,Z2030⟩,⟨Z2748,Z5605,Z2748,Z2748⟩,⟨Z3493,(R Z6216 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u88 Z1233 88),Z4700,Z7610,(R u88 Z1233 88)⟩,⟨(R u108 Z2279 108),Z5358,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2874,Z5702,Z2874,Z2874⟩,⟨Z3795,Z6560,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,Z6572,(R u1 Z4 1)⟩,⟨(R u88 Z1238 88),Z4716,(R Z7626 u64 64),(R u88 Z1238 88)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5363,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u88 Z2879 88),Z5707,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4192,(R (R Z6774 u68 68) u75 75),(R u65 Z233 65)⟩,⟨(R u93 Z1486 93),(R (R Z4841 u39 39) u103 103),(R Z7817 u64 64),(R u93 Z1486 93)⟩,⟨(R u108 Z2473 108),Z5441,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3035,(R (R Z5793 u39 39) u103 103),Z3035,Z3035⟩⟩,⟨⟨(R Z537 u12 12),Z4360,Z6951,(R Z537 u12 12)⟩,⟨(R Z1817 u103 103),Z5212,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z5523,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3296,(R (R Z5968 u68 68) u75 75),Z3296,Z3296⟩⟩,⟨⟨Z985,Z4548,(R Z7326 u75 75),Z985⟩,⟨Z2045,(R (R Z5286 u39 39) u103 103),Z2045,Z2045⟩,⟨Z2757,Z5612,Z2757,Z2757⟩,⟨Z3501,(R Z6244 u75 75),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z6624,(R u65 Z29 65)⟩,⟨(R u93 Z1281 93),Z4781,(R (R Z7711 u64 64) u92 92),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),Z5381,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u113 Z2939 113),(R (R Z5726 u39 39) u103 103),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z296,Z4240,(R (R Z6833 u68 68) u92 92),Z296⟩,⟨(R Z1552 u78 78),(R (R Z4860 u39 39) u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2506 113),Z5459,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3061,(R (R Z5817 u39 39) u103 103),Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4408,Z7011,(R u80 (R u76 Z821 76) 80)⟩,⟨Z1847,Z5229,Z1847,Z1847⟩,⟨Z2645,Z5548,Z2645,Z2645⟩,⟨Z3315,(R Z6012 u68 68),Z3315,Z3315⟩⟩,⟨⟨(R u88 Z1016 88),Z4600,(R (R Z7369 u64 64) u75 75),(R u88 Z1016 88)⟩,⟨(R Z2079 u103 103),Z5303,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2778,Z5644,Z2778,Z2778⟩,⟨Z3616,Z6380,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R Z6686 u64 64),(R u65 Z67 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4801,Z7745,(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5398,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z2984,Z5746,Z2984,Z2984⟩⟩,⟨⟨(R Z351 u103 103),Z4278,(R Z6857 u68 68),(R Z351 u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4880 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z5480,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u108 Z3095 108),(R (R Z5833 u39 39) u103 103),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z920,Z4458,Z7099,Z920⟩,⟨Z1940,Z5246,Z1940,Z1940⟩,⟨Z2665,Z5569,Z2665,Z2665⟩,⟨Z3352,Z6078,Z3352,Z3352⟩⟩,⟨⟨(R u88 Z1122 88),(R (R Z4630 u39 39) u103 103),(R (R Z7521 u64 64) u92 92),(R u88 Z1122 88)⟩,⟨(R Z2159 u44 44),Z5320,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2817,Z5668,Z2817,Z2817⟩,⟨Z3651,Z6444,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R (R Z6730 u64 64) u68 68),(R u65 Z130 65)⟩,⟨(R (R Z1412 u75 75) u95 95),Z4824,Z7785,(R (R Z1412 u75 75) u95 95)⟩,⟨(R u109 Z2411 109),Z5421,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3002,(R (R Z5766 u39 39) u103 103),Z3002,Z3002⟩⟩,⟨⟨(R u80 Z394 80),Z4322,(R (R Z6883 u64 64) u68 68),(R u80 Z394 80)⟩,⟨Z1752,Z5195,Z1752,Z1752⟩,⟨(R u113 Z2555 113),Z5501,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3209,Z5854,Z3209,Z3209⟩⟩,⟨⟨Z957,Z4502,Z7165,Z957⟩,⟨Z1964,Z5266,Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z5591,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3427,(R Z6168 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u88 Z1181 88),Z4656,(R Z7580 u92 92),(R u88 Z1181 88)⟩,⟨(R Z2241 u75 75),Z5343,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2852,Z5688,Z2852,Z2852⟩,⟨Z3760,(R (R Z6532 u64 64) u92 92),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,Z6584,(R u1 Z11 1)⟩,⟨(R u88 Z1242 88),Z4730,(R Z7689 u92 92),(R u88 Z1242 88)⟩,⟨(R u108 Z2289 108),Z5368,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2883,Z5712,Z2883,Z2883⟩⟩,⟨⟨(R u14 Z255 14),Z4202,(R Z6800 u68 68),(R u14 Z255 14)⟩,⟨(R u93 Z1494 93),Z4847,Z7844,(R u93 Z1494 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5445,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3043,Z5799,Z3043,Z3043⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4368,(R Z6960 u92 92),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1822,Z5216,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z5527,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3300,(R Z5980 u68 68),Z3300,Z3300⟩⟩,⟨⟨Z991,(R (R Z4558 u39 39) u103 103),(R (R Z7344 u75 75) u92 92),Z991⟩,⟨Z2049,(R (R Z5290 u39 39) u103 103),Z2049,Z2049⟩,⟨Z2763,Z5621,Z2763,Z2763⟩,⟨Z3512,(R Z6272 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z6656,(R u65 Z34 65)⟩,⟨(R u93 Z1293 93),Z4786,(R Z7725 u92 92),(R u93 Z1293 93)⟩,⟨(R u109 Z2322 109),Z5385,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2953,(R (R Z5730 u39 39) u103 103),Z2953,Z2953⟩⟩,⟨⟨Z300,Z4252,(R Z6839 u68 68),Z300⟩,⟨(R u31 (R u29 Z1557 29) 31),Z4867,(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R u113 Z2510 113),Z5463,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z5821 u39 39) u103 103),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4422,Z7029,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u108 Z1855 108),Z5233,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2649,Z5555,Z2649,Z2649⟩,⟨Z3319,(R Z6024 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4608,(R (R Z7376 u64 64) u75 75),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u45 Z2084 45),Z5307,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,Z5650,Z2782,Z2782⟩,⟨Z3620,(R Z6400 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3988,(R Z6700 u64 64),Z88⟩,⟨(R Z1358 u74 74),(R (R Z4805 u39 39) u103 103),Z7757,(R Z1358 u74 74)⟩,⟨(R u109 Z2356 109),Z5402,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2989,Z5751,Z2989,Z2989⟩⟩,⟨⟨Z357,Z4288,(R Z6861 u68 68),Z357⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4885,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z5484 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z5837 u39 39) u103 103),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z925,Z4470,(R Z7120 u92 92),Z925⟩,⟨Z1947,(R (R Z5250 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2671,Z5574,Z2671,Z2671⟩,⟨Z3373,Z6088,Z3373,Z3373⟩⟩,⟨⟨(R u88 Z1134 88),(R (R Z4635 u39 39) u103 103),Z7540,(R u88 Z1134 88)⟩,⟨(R u108 Z2174 108),Z5325,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2828,(R (R Z5672 u39 39) u103 103),Z2828,Z2828⟩,⟨Z3675,(R Z6496 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z151,Z4030,(R Z6742 u68 68),Z151⟩,⟨Z1418,Z4828,(R Z7796 u64 64),Z1418⟩,⟨(R u109 Z2424 109),Z5427,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3011,Z5773,Z3011,Z3011⟩⟩,⟨⟨(R u1 Z408 1),Z4332,(R Z6890 u92 92),(R u1 Z408 1)⟩,⟨Z1760,Z5199,Z1760,Z1760⟩,⟨Z2574,Z5507,Z2574,Z2574⟩,⟨Z3245,Z5864,Z3245,Z3245⟩⟩,⟨⟨Z962,Z4512,(R Z7248 u74 74),Z962⟩,⟨Z1969,Z5270,Z1969,Z1969⟩,⟨Z2731,Z5595,Z2731,Z2731⟩,⟨Z3454,(R (R Z6192 u74 74) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z1193,Z4672,Z7589,Z1193⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5350,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R (R Z2866 u24 24) u64 64),Z5692,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3764,Z6540,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z6598 u64 64),(R u65 Z21 65)⟩,⟨(R u88 Z1246 88),Z4770,(R Z7699 u92 92),(R u88 Z1246 88)⟩,⟨(R u45 Z2303 45),Z5373,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2887,(R (R Z5717 u39 39) u103 103),Z2887,Z2887⟩⟩,⟨⟨Z263,Z4216,(R Z6809 u68 68),Z263⟩,⟨(R u93 Z1498 93),(R (R Z4851 u39 39) u103 103),(R Z7852 u64 64),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),Z5449,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3047,Z5806,Z3047,Z3047⟩⟩,⟨⟨(R u80 Z759 80),Z4378,(R Z6983 u92 92),(R u80 Z759 80)⟩,⟨Z1830,Z5220,Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z5531,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3304,(R Z5992 u68 68),Z3304,Z3304⟩⟩,⟨⟨Z998,Z4576,(R Z7354 u75 75),Z998⟩,⟨Z2069,Z5294,Z2069,Z2069⟩,⟨Z2770,(R (R Z5628 u39 39) u103 103),Z2770,Z2770⟩,⟨Z3564,(R Z6284 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z6668,(R u1 Z38 1)⟩,⟨Z1322,Z4790,(R (R Z7732 u64 64) u92 92),Z1322⟩,⟨(R u109 Z2326 109),Z5389,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2962,Z5735,Z2962,Z2962⟩⟩,⟨⟨(R Z323 u39 39),Z4258,(R Z6845 u68 68),(R Z323 u39 39)⟩,⟨(R u31 (R u29 Z1567 29) 31),Z4872,(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u113 Z2514 113),Z5470,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3080,(R (R Z5825 u39 39) u103 103),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4436,(R Z7059 u75 75),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1867 u68 68),Z5237,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2653,(R (R Z5560 u39 39) u103 103),Z2653,Z2653⟩,⟨Z3327,(R Z6036 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1082 93),Z4618,(R Z7490 u92 92),(R u93 Z1082 93)⟩,⟨(R u109 Z2121 109),Z5311,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,(R (R Z5655 u39 39) u103 103),Z2786,Z2786⟩,⟨Z3637,Z6416,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3996,(R Z6713 u68 68),(R u1 Z92 1)⟩,⟨Z1369,Z4810,(R Z7767 u64 64),Z1369⟩,⟨(R u109 Z2361 109),Z5410,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2993,Z5758,Z2993,Z2993⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4300,(R Z6872 u68 68),(R (R Z377 u16 16) u24 24)⟩,⟨Z1723,Z4895,Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z5490,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z5844,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z929,(R (R Z4483 u39 39) u103 103),(R (R Z7127 u64 64) u92 92),Z929⟩,⟨Z1953,Z5255,Z1953,Z1953⟩,⟨Z2675,Z5579,Z2675,Z2675⟩,⟨Z3393,(R Z6126 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z1146,(R (R Z4642 u39 39) u103 103),Z7544,Z1146⟩,⟨Z2205,(R (R Z5332 u39 39) u103 103),Z2205,Z2205⟩,⟨(R Z2836 u103 103),Z5677,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3710,(R Z6510 u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4040,(R (R Z6754 u68 68) u74 74),(R Z163 u12 12)⟩,⟨Z1426,Z4833,Z7806,Z1426⟩,⟨(R (R Z2457 u16 16) u44 44),Z5433,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3025,Z5782,Z3025,Z3025⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4339 u39 39) u103 103),Z6898,(R u14 Z476 14)⟩,⟨Z1765,Z5203,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R (R Z5513 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3260 u95 95),Z5868,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z970,(R (R Z4521 u39 39) u103 103),(R (R Z7271 u64 64) u74 74),Z970⟩,⟨Z1974,Z5276,Z1974,Z1974⟩,⟨Z2742,(R (R Z5600 u39 39) u103 103),Z2742,Z2742⟩,⟨Z3488,(R Z6210 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u88 Z1230 88),Z4688,Z7607,(R u88 Z1230 88)⟩,⟨(R u108 Z2276 108),(R (R Z5355 u39 39) u103 103),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2871,Z5699,Z2871,Z2871⟩,⟨Z3774,Z6552,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,Z6610,(R u65 Z25 65)⟩,⟨(R u88 Z1250 88),Z4775,(R Z7707 u92 92),(R u88 Z1250 88)⟩,⟨(R u109 Z2314 109),Z5377,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u113 Z2927 113),Z5722,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z283,(R (R Z4224 u39 39) u103 103),(R (R Z6817 u64 64) u68 68),Z283⟩,⟨(R u93 Z1530 93),Z4856,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2498 49),Z5455,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3051,Z5811,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4393,Z6993,(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1839 u44 44),Z5225,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2635,Z5539,Z2635,Z2635⟩,⟨Z3311,(R Z6000 u68 68),Z3311,Z3311⟩⟩,⟨⟨Z1005,(R (R Z4589 u39 39) u103 103),(R Z7365 u75 75),Z1005⟩,⟨Z2075,Z5299,Z2075,Z2075⟩,⟨Z2774,Z5637,Z2774,Z2774⟩,⟨Z3585,Z6352,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,Z6676,(R u1 Z42 1)⟩,⟨(R (R Z1330 u25 25) u30 30),Z4796,Z7739,(R (R Z1330 u25 25) u30 30)⟩,⟨(R u45 Z2331 45),(R (R Z5393 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2976,Z5740,Z2976,Z2976⟩⟩,⟨⟨Z347,Z4270,(R Z6850 u68 68),Z347⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R Z4876 u39 39) u103 103),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z5475,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u108 Z3086 108),(R (R Z5829 u39 39) u103 103),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z904,Z4452,(R Z7084 u92 92),Z904⟩,⟨(R Z1920 u103 103),Z5242,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2661,(R (R Z5564 u39 39) u103 103),Z2661,Z2661⟩,⟨Z3335,Z6064,Z3335,Z3335⟩⟩,⟨⟨Z1114,(R (R Z4624 u39 39) u103 103),(R Z7500 u64 64),Z1114⟩,⟨Z2136,Z5316,Z2136,Z2136⟩,⟨Z2809,Z5660,Z2809,Z2809⟩,⟨Z3644,Z6430,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4004,(R Z6721 u68 68),(R u1 Z103 1)⟩,⟨(R (R (R Z1407 u75 75) u92 92) u95 95),Z4814,Z7773,(R (R (R Z1407 u75 75) u92 92) u95 95)⟩,⟨(R u45 Z2383 45),Z5415,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2997,(R (R Z5762 u39 39) u103 103),Z2997,Z2997⟩⟩,⟨⟨(R u88 Z382 88),Z4311,(R Z6876 u68 68),(R u88 Z382 88)⟩,⟨Z1737,Z4901,Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z5496,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3205,Z5849,Z3205,Z3205⟩⟩,⟨⟨Z933,Z4494,Z7148,Z933⟩,⟨Z1960,Z5261,Z1960,Z1960⟩,⟨Z2679,Z5585,Z2679,Z2679⟩,⟨Z3417,Z6148,Z3417,Z3417⟩⟩,⟨⟨(R u88 Z1175 88),(R (R Z4647 u39 39) u103 103),Z7559,(R u88 Z1175 88)⟩,⟨(R u108 Z2217 108),Z5338,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2840,(R (R Z5683 u39 39) u103 103),Z2840,Z2840⟩,⟨Z3735,(R Z6520 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4045,(R (R Z6769 u68 68) u75 75),(R Z167 u12 12)⟩,⟨(R Z1437 u12 12),Z4837,(R Z7811 u64 64),(R Z1437 u12 12)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5437,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3031,(R (R Z5789 u39 39) u103 103),Z3031,Z3031⟩⟩,⟨⟨(R Z533 u12 12),Z4352,(R (R Z6906 u74 74) u92 92),(R Z533 u12 12)⟩,⟨(R Z1812 u103 103),Z5207,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),Z5519,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3292,(R Z5956 u68 68),Z3292,Z3292⟩⟩,⟨⟨Z980,Z4534,(R Z7312 u75 75),Z980⟩,⟨Z2041,Z5281,Z2041,Z2041⟩,⟨Z2749,Z5606,Z2749,Z2749⟩,⟨Z3495,(R Z6220 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u88 Z1234 88),Z4702,(R Z7611 u64 64),(R u88 Z1234 88)⟩,⟨(R u108 Z2280 108),Z5359,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u88 Z2875 88),Z5703,(R u88 Z2875 88),(R u88 Z2875 88)⟩,⟨Z3797,Z6564,Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,Z6578,(R u1 Z5 1)⟩,⟨(R u88 Z1239 88),Z4718,(R Z7629 u64 64),(R u88 Z1239 88)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5364,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2880,Z5708,Z2880,Z2880⟩⟩,⟨⟨Z244,Z4196,(R Z6793 u68 68),Z244⟩,⟨(R u93 Z1487 93),Z4842,Z7835,(R u93 Z1487 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5442,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3037,(R (R Z5795 u39 39) u103 103),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4362,Z6953,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1818,Z5213,Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R (R Z5524 u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3297,(R Z5974 u68 68),Z3297,Z3297⟩⟩,⟨⟨Z986,Z4550,(R Z7329 u75 75),Z986⟩,⟨Z2046,(R (R Z5287 u39 39) u103 103),Z2046,Z2046⟩,⟨Z2758,Z5613,Z2758,Z2758⟩,⟨Z3503,(R (R Z6252 u75 75) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3855,(R Z6626 u64 64),(R u65 Z30 65)⟩,⟨(R u93 Z1286 93),Z4782,(R Z7718 u92 92),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),(R (R Z5382 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2942,(R (R Z5727 u39 39) u103 103),Z2942,Z2942⟩⟩,⟨⟨(R Z297 u78 78),Z4242,(R (R Z6834 u68 68) u92 92),(R Z297 u78 78)⟩,⟨(R u31 (R u29 Z1554 29) 31),Z4864,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R u113 Z2507 113),Z5460,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3067,(R (R Z5818 u39 39) u103 103),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4416,Z7013,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u108 Z1849 108),Z5230,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2646,Z5550,Z2646,Z2646⟩,⟨Z3316,(R Z6014 u68 68),Z3316,Z3316⟩⟩,⟨⟨Z1019,Z4602,(R Z7371 u75 75),Z1019⟩,⟨(R Z2080 u103 103),Z5304,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2779,Z5645,Z2779,Z2779⟩,⟨Z3617,Z6382,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R Z6688 u64 64),(R u65 Z68 65)⟩,⟨(R Z1355 u92 92),Z4802,Z7746,(R Z1355 u92 92)⟩,⟨(R u45 Z2337 45),Z5399,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2985,Z5747,Z2985,Z2985⟩⟩,⟨⟨(R Z352 u103 103),Z4280,(R Z6858 u68 68),(R Z352 u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4881 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z5481 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3100 u92 92),(R (R Z5834 u39 39) u103 103),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z922,Z4462,Z7105,Z922⟩,⟨Z1943,Z5247,Z1943,Z1943⟩,⟨Z2667,Z5570,Z2667,Z2667⟩,⟨Z3355,Z6080,Z3355,Z3355⟩⟩,⟨⟨(R u88 Z1124 88),(R (R Z4631 u39 39) u103 103),Z7523,(R u88 Z1124 88)⟩,⟨(R u108 Z2164 108),Z5321,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2818,Z5669,Z2818,Z2818⟩,⟨Z3656,(R Z6446 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z4018 u39 39) u103 103),(R Z6734 u68 68),(R (R Z139 u68 68) u75 75)⟩,⟨Z1414,Z4825,(R Z7786 u64 64),Z1414⟩,⟨(R u109 Z2412 109),(R (R Z5423 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3005,(R (R Z5767 u39 39) u103 103),Z3005,Z3005⟩⟩,⟨⟨(R u88 Z395 88),Z4324,(R Z6885 u75 75),(R u88 Z395 88)⟩,⟨Z1755,Z5196,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z5502,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3211,Z5857,Z3211,Z3211⟩⟩,⟨⟨Z958,Z4506,(R Z7207 u74 74),Z958⟩,⟨Z1966,Z5267,Z1966,Z1966⟩,⟨(R u113 Z2719 113),Z5592,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3428,(R (R Z6172 u74 74) u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u88 Z1184 88),Z4660,(R Z7582 u92 92),(R u88 Z1184 88)⟩,⟨(R u108 Z2269 108),Z5345,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2861 u64 64),Z5689,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3761,Z6534,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,Z6588,(R u1 Z18 1)⟩,⟨(R u88 Z1243 88),Z4732,(R Z7691 u92 92),(R u88 Z1243 88)⟩,⟨(R u45 Z2297 45),Z5370,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u88 Z2884 88),Z5714,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u14 Z258 14),Z4206,(R Z6801 u68 68),(R u14 Z258 14)⟩,⟨(R u93 Z1495 93),Z4848,Z7846,(R u93 Z1495 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z5446 u39 39) u103 103),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3044,Z5801,Z3044,Z3044⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4371,Z6963,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1824,Z5217,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z5528,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3301,(R (R Z5986 u68 68) u92 92),Z3301,Z3301⟩⟩,⟨⟨Z992,(R (R Z4560 u39 39) u103 103),(R (R Z7345 u75 75) u92 92),Z992⟩,⟨Z2050,(R (R Z5291 u39 39) u103 103),Z2050,Z2050⟩,⟨Z2764,(R (R Z5625 u39 39) u103 103),Z2764,Z2764⟩,⟨Z3528,(R Z6274 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z6658,Z35⟩,⟨Z1304,Z4787,(R (R Z7726 u64 64) u92 92),Z1304⟩,⟨(R u109 Z2323 109),Z5386,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2958,(R (R Z5731 u39 39) u103 103),Z2958,Z2958⟩⟩,⟨⟨Z308,Z4253,(R Z6840 u68 68),Z308⟩,⟨(R u31 (R u29 Z1564 29) 31),(R (R Z4868 u39 39) u103 103),(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨(R u113 Z2511 113),Z5464,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z5822 u39 39) u103 103),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4424,(R Z7030 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,Z5234,Z1856,Z1856⟩,⟨Z2650,Z5556,Z2650,Z2650⟩,⟨Z3320,(R (R Z6026 u64 64) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1070 93),Z4612,(R (R Z7387 u64 64) u75 75),(R u93 Z1070 93)⟩,⟨(R u109 Z2110 109),Z5308,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2783,Z5652,Z2783,Z2783⟩,⟨Z3632,(R Z6406 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3990,Z6704,(R u1 Z89 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4806,(R Z7758 u64 64),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2357 109),Z5405,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2990,Z5752,Z2990,Z2990⟩⟩,⟨⟨Z360,Z4294,(R (R Z6862 u64 64) u68 68),Z360⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4886,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z5486 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5838,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,Z4472,(R Z7122 u92 92),Z926⟩,⟨Z1948,Z5252,Z1948,Z1948⟩,⟨Z2672,Z5576,Z2672,Z2672⟩,⟨Z3382,Z6092,Z3382,Z3382⟩⟩,⟨⟨(R u88 Z1135 88),(R (R Z4636 u39 39) u103 103),Z7541,(R u88 Z1135 88)⟩,⟨(R u108 Z2176 108),Z5326,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2831,Z5673,Z2831,Z2831⟩,⟨Z3677,(R Z6500 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z154,Z4032,(R Z6743 u68 68),Z154⟩,⟨Z1420,Z4829,Z7803,Z1420⟩,⟨(R Z2433 u103 103),Z5430,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3012,Z5774,Z3012,Z3012⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4334,Z6892,(R (R Z455 u74 74) u75 75)⟩,⟨Z1761,(R (R Z5200 u39 39) u103 103),Z1761,Z1761⟩,⟨Z2575,Z5508,Z2575,Z2575⟩,⟨Z3254,Z5865,Z3254,Z3254⟩⟩,⟨⟨Z967,Z4516,(R Z7249 u74 74),Z967⟩,⟨Z1971,Z5271,Z1971,Z1971⟩,⟨Z2734,Z5596,Z2734,Z2734⟩,⟨Z3455,(R Z6196 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R Z1200 u95 95),Z4676,Z7597,(R Z1200 u95 95)⟩,⟨(R u108 Z2273 108),Z5352,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2867,Z5694,Z2867,Z2867⟩,⟨Z3765,Z6546,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z6600 u64 64),(R u65 Z22 65)⟩,⟨(R u88 Z1247 88),Z4771,(R Z7703 u92 92),(R u88 Z1247 88)⟩,⟨(R u45 Z2306 45),(R (R Z5374 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2893,Z5718,Z2893,Z2893⟩⟩,⟨⟨(R u14 Z264 14),Z4220,(R Z6810 u68 68),(R u14 Z264 14)⟩,⟨(R (R u93 Z1499 93) u95 95),Z4852,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u49 Z2492 49),Z5452,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3048,Z5807,Z3048,Z3048⟩⟩,⟨⟨(R (R Z776 u75 75) u95 95),(R (R Z4390 u39 39) u103 103),(R Z6984 u92 92),(R (R Z776 u75 75) u95 95)⟩,⟨Z1831,Z5221,Z1831,Z1831⟩,⟨(R u113 Z2617 113),(R (R Z5534 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3305,(R Z5994 u68 68),Z3305,Z3305⟩⟩,⟨⟨Z999,Z4580,(R Z7356 u75 75),Z999⟩,⟨Z2070,Z5295,Z2070,Z2070⟩,⟨Z2771,(R (R Z5629 u39 39) u103 103),Z2771,Z2771⟩,⟨Z3566,(R Z6288 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R Z6670 u64 64),(R u1 Z39 1)⟩,⟨Z1323,(R (R Z4791 u39 39) u103 103),Z7733,Z1323⟩,⟨(R u109 Z2328 109),(R (R Z5390 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2965,Z5736,Z2965,Z2965⟩⟩,⟨⟨Z334,Z4260,(R Z6846 u68 68),Z334⟩,⟨(R u31 (R u29 Z1568 29) 31),Z4873,(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u113 Z2515 113),Z5471,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u108 Z3081 108),(R (R Z5826 u39 39) u103 103),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4438 u39 39) u103 103),(R Z7060 u75 75),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1871,Z5238,Z1871,Z1871⟩,⟨Z2654,(R (R Z5561 u39 39) u103 103),Z2654,Z2654⟩,⟨Z3328,(R Z6058 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1083 93),Z4620,Z7493,(R u93 Z1083 93)⟩,⟨(R u109 Z2122 109),Z5312,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z5656,Z2787,Z2787⟩,⟨Z3639,Z6420,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3999,(R (R Z6714 u68 68) u74 74),(R u1 Z100 1)⟩,⟨Z1370,Z4811,Z7770,Z1370⟩,⟨(R u109 Z2363 109),Z5411,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2994,Z5759,Z2994,Z2994⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4304,(R (R Z6873 u64 64) u68 68),(R (R Z378 u16 16) u24 24)⟩,⟨Z1734,Z4896,Z1734,Z1734⟩,⟨(R u49 Z2532 49),Z5491,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),Z5845,(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z930,(R (R Z4484 u39 39) u103 103),(R Z7136 u64 64),Z930⟩,⟨Z1954,Z5257,Z1954,Z1954⟩,⟨Z2676,Z5580,Z2676,Z2676⟩,⟨Z3395,Z6132,Z3395,Z3395⟩⟩,⟨⟨Z1148,(R (R Z4643 u39 39) u103 103),(R Z7545 u64 64),Z1148⟩,⟨Z2208,Z5333,Z2208,Z2208⟩,⟨(R Z2837 u103 103),Z5679,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3715,(R Z6512 u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z164,Z4041,(R (R Z6755 u68 68) u74 74),Z164⟩,⟨Z1428,Z4834,(R Z7807 u64 64),Z1428⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5434,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3026,Z5785,Z3026,Z3026⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4340 u39 39) u103 103),Z6899,(R u14 Z478 14)⟩,⟨(R Z1787 u39 39),Z5204,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),Z5515,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3261 u95 95),Z5870,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z971,(R (R Z4522 u39 39) u103 103),(R Z7285 u74 74),Z971⟩,⟨Z1975,(R (R Z5277 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2743,Z5601,Z2743,Z2743⟩,⟨Z3489,(R Z6212 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u88 Z1231 88),Z4692,Z7608,(R u88 Z1231 88)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5356,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2872,Z5700,Z2872,Z2872⟩,⟨Z3793,Z6556,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3845,Z6612,(R u65 Z26 65)⟩,⟨(R u88 Z1251 88),(R (R Z4776 u39 39) u103 103),(R Z7708 u92 92),(R u88 Z1251 88)⟩,⟨(R u109 Z2315 109),Z5378,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u113 Z2928 113),Z5723,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z292,Z4232,(R (R Z6829 u68 68) u92 92),Z292⟩,⟨(R u93 Z1531 93),Z4857,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2500 49),(R (R Z5456 u39 39) u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3052,Z5812,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z811 80),Z4399,(R Z7000 u64 64),(R u80 Z811 80)⟩,⟨(R Z1844 u44 44),Z5226,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2640,Z5540,Z2640,Z2640⟩,⟨Z3312,(R Z6006 u68 68),Z3312,Z3312⟩⟩,⟨⟨Z1009,(R (R Z4591 u39 39) u103 103),(R Z7366 u75 75),Z1009⟩,⟨Z2076,Z5300,Z2076,Z2076⟩,⟨Z2775,Z5638,Z2775,Z2775⟩,⟨Z3586,(R Z6358 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,Z6680,(R u1 Z43 1)⟩,⟨(R Z1333 u30 30),Z4797,(R Z7740 u64 64),(R Z1333 u30 30)⟩,⟨(R u45 Z2332 45),(R (R Z5394 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2978,Z5743,Z2978,Z2978⟩⟩,⟨⟨(R Z348 u103 103),Z4273,(R Z6853 u68 68),(R Z348 u103 103)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z4877 u39 39) u103 103),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2519 113),Z5476,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3089,(R (R Z5830 u39 39) u103 103),Z3089,Z3089⟩⟩,⟨⟨Z906,Z4454,Z7087,Z906⟩,⟨Z1924,Z5243,Z1924,Z1924⟩,⟨Z2662,(R (R Z5565 u39 39) u103 103),Z2662,Z2662⟩,⟨Z3337,Z6068,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R Z4627 u39 39) u103 103),(R Z7514 u92 92),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨Z2156,Z5317,Z2156,Z2156⟩,⟨(R Z2810 u39 39),Z5661,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3645,Z6432,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R Z6723 u68 68),(R u1 Z104 1)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z4818 u39 39) u103 103),Z7774,(R (R Z1408 u92 92) u95 95)⟩,⟨(R u45 Z2385 45),Z5416,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2998,(R (R Z5763 u39 39) u103 103),Z2998,Z2998⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4316,(R (R Z6877 u64 64) u68 68),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1749,Z4902,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z5498,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3206,Z5850,Z3206,Z3206⟩⟩,⟨⟨Z934,Z4496,Z7149,Z934⟩,⟨Z1961,Z5262,Z1961,Z1961⟩,⟨Z2680,Z5586,Z2680,Z2680⟩,⟨Z3420,Z6150,Z3420,Z3420⟩⟩,⟨⟨(R u88 Z1177 88),(R (R Z4648 u39 39) u103 103),(R Z7560 u64 64),(R u88 Z1177 88)⟩,⟨(R u108 Z2218 108),Z5339,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2841,(R (R Z5684 u39 39) u103 103),Z2841,Z2841⟩,⟨Z3756,(R Z6524 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4046,(R (R Z6770 u68 68) u75 75),(R u1 Z195 1)⟩,⟨(R Z1438 u12 12),Z4838,Z7813,(R Z1438 u12 12)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5438,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3032,(R (R Z5790 u39 39) u103 103),Z3032,Z3032⟩⟩,⟨⟨(R Z534 u12 12),Z4354,(R Z6909 u74 74),(R Z534 u12 12)⟩,⟨(R Z1813 u103 103),Z5208,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z5520,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3293,(R Z5958 u68 68),Z3293,Z3293⟩⟩,⟨⟨Z982,Z4536,(R (R Z7321 u75 75) u92 92),Z982⟩,⟨Z2042,Z5282,Z2042,Z2042⟩,⟨Z2750,Z5607,Z2750,Z2750⟩,⟨Z3496,(R Z6224 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R u88 Z1235 88),Z4710,Z7618,(R u88 Z1235 88)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5360,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u88 Z2876 88),Z5704,(R u88 Z2876 88),(R u88 Z2876 88)⟩,⟨Z3799,(R Z6566 u64 64),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3818,Z6580,(R u1 Z9 1)⟩,⟨(R u88 Z1240 88),Z4724,(R Z7632 u64 64),(R u88 Z1240 88)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5365 u39 39) u103 103),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u88 Z2881 88),(R (R Z5709 u39 39) u103 103),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z247,Z4198,(R (R Z6795 u68 68) u92 92),Z247⟩,⟨(R u93 Z1488 93),Z4845,(R Z7841 u64 64),(R u93 Z1488 93)⟩,⟨(R u80 Z2476 80),Z5443,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3038,Z5797,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4364,Z6956,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1819,(R (R Z5214 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z5525,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3298,(R Z5976 u68 68),Z3298,Z3298⟩⟩,⟨⟨Z988,Z4554,(R Z7330 u75 75),Z988⟩,⟨Z2047,(R (R Z5288 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2760,Z5614,Z2760,Z2760⟩,⟨Z3505,(R Z6256 u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3857,(R Z6628 u64 64),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),Z4783,(R (R Z7722 u64 64) u92 92),(R u93 Z1287 93)⟩,⟨(R u109 Z2320 109),Z5383,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2946,(R (R Z5728 u39 39) u103 103),Z2946,Z2946⟩⟩,⟨⟨(R Z298 u78 78),Z4244,(R (R Z6837 u68 68) u92 92),(R Z298 u78 78)⟩,⟨(R u31 (R u29 Z1555 29) 31),Z4865,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R u113 Z2508 113),Z5461,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z5819 u39 39) u103 103),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z823 80),Z4418,(R Z7015 u64 64),(R u80 Z823 80)⟩,⟨Z1850,Z5231,Z1850,Z1850⟩,⟨Z2647,(R (R Z5551 u39 39) u103 103),Z2647,Z2647⟩,⟨Z3317,(R Z6016 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u88 Z1022 88),Z4604,(R Z7374 u75 75),(R u88 Z1022 88)⟩,⟨(R Z2081 u103 103),Z5305,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2780,Z5646,Z2780,Z2780⟩,⟨Z3618,Z6392,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,Z6692,(R u65 Z71 65)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4803,(R Z7747 u64 64),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5400,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z2987,Z5749,Z2987,Z2987⟩⟩,⟨⟨Z353,(R (R Z4282 u39 39) u103 103),(R Z6859 u68 68),Z353⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4882 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z5482 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z5835 u39 39) u103 103),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z923,Z4464,(R Z7106 u64 64),Z923⟩,⟨Z1945,Z5248,Z1945,Z1945⟩,⟨Z2669,Z5571,Z2669,Z2669⟩,⟨Z3357,Z6082,Z3357,Z3357⟩⟩,⟨⟨(R u88 Z1132 88),(R (R Z4632 u39 39) u103 103),Z7531,(R u88 Z1132 88)⟩,⟨(R u108 Z2165 108),Z5322,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2820,Z5670,Z2820,Z2820⟩,⟨Z3672,(R Z6448 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4019 u39 39) u103 103),(R (R Z6737 u68 68) u92 92),Z147⟩,⟨Z1415,Z4826,Z7789,Z1415⟩,⟨(R u109 Z2420 109),Z5425,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3006,Z5769,Z3006,Z3006⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4326,Z6887,(R u88 (R u80 Z399 80) 88)⟩,⟨Z1756,Z5197,Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z5503,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R Z3232 u61 61) u64 64),Z5859,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z959,Z4508,(R (R Z7214 u64 64) u74 74),Z959⟩,⟨Z1967,Z5268,Z1967,Z1967⟩,⟨(R u113 Z2720 113),Z5593,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3430,(R Z6180 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z1186,Z4666,(R Z7583 u92 92),Z1186⟩,⟨(R u108 Z2270 108),Z5347,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z2864 u24 24) u64 64),Z5690,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3762,Z6536,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,Z6592,(R u65 Z19 65)⟩,⟨(R u88 Z1244 88),Z4768,(R (R Z7696 u64 64) u92 92),(R u88 Z1244 88)⟩,⟨(R u45 Z2299 45),Z5371,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u88 Z2885 88),Z5715,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u14 Z261 14),Z4208,(R (R Z6805 u64 64) u68 68),(R u14 Z261 14)⟩,⟨(R u93 Z1496 93),Z4849,(R Z7847 u64 64),(R u93 Z1496 93)⟩,⟨(R u80 Z2481 80),Z5447,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3045,Z5802,Z3045,Z3045⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4375,(R Z6970 u64 64),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨Z1825,Z5218,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z5529,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3302,(R (R Z5988 u68 68) u92 92),Z3302,Z3302⟩⟩,⟨⟨Z993,Z4568,(R (R (R Z7352 u64 64) u75 75) u92 92),Z993⟩,⟨(R Z2053 u39 39),Z5292,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2768,(R (R Z5626 u39 39) u103 103),Z2768,Z2768⟩,⟨Z3531,(R Z6276 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,Z6660,(R u1 Z36 1)⟩,⟨Z1307,Z4788,(R (R Z7729 u64 64) u92 92),Z1307⟩,⟨(R u109 Z2324 109),Z5387,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2959,Z5733,Z2959,Z2959⟩⟩,⟨⟨Z314,Z4254,(R Z6842 u68 68),Z314⟩,⟨(R u31 (R u29 Z1565 29) 31),Z4869,(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u113 Z2512 113),(R (R Z5465 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z5823 u39 39) u103 103),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4426,(R Z7055 u75 75),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1858 108),Z5235,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2651,Z5558,Z2651,Z2651⟩,⟨Z3323,(R (R Z6028 u64 64) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u93 Z1076 93),Z4614,(R Z7390 u75 75),(R u93 Z1076 93)⟩,⟨(R u109 Z2115 109),Z5309,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2784,Z5653,Z2784,Z2784⟩,⟨Z3633,(R Z6408 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R Z6708 u64 64),(R u1 Z90 1)⟩,⟨Z1360,Z4808,Z7761,Z1360⟩,⟨(R u109 Z2358 109),Z5408,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2991,(R (R Z5753 u39 39) u103 103),Z2991,Z2991⟩⟩,⟨⟨Z366,Z4296,(R Z6869 u68 68),Z366⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4887,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z5487 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3158,Z5842,Z3158,Z3158⟩⟩,⟨⟨Z927,Z4476,(R Z7125 u92 92),Z927⟩,⟨Z1950,Z5253,Z1950,Z1950⟩,⟨Z2673,Z5577,Z2673,Z2673⟩,⟨Z3384,(R Z6098 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u88 Z1137 88),(R (R Z4639 u39 39) u103 103),Z7542,(R u88 Z1137 88)⟩,⟨(R Z2187 u74 74),Z5328,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z2834 u103 103),Z5675,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3691,(R Z6502 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z160,Z4036,(R Z6745 u68 68),Z160⟩,⟨Z1422,(R (R Z4830 u39 39) u103 103),Z7804,Z1422⟩,⟨Z2435,Z5431,Z2435,Z2435⟩,⟨Z3018,Z5779,Z3018,Z3018⟩⟩,⟨⟨(R u14 Z465 14),Z4336,Z6893,(R u14 Z465 14)⟩,⟨Z1762,Z5201,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z5509,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3258,Z5866,Z3258,Z3258⟩⟩,⟨⟨Z968,Z4518,(R Z7257 u74 74),Z968⟩,⟨Z1972,Z5273,Z1972,Z1972⟩,⟨Z2736,Z5597,Z2736,Z2736⟩,⟨Z3456,(R Z6200 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u88 Z1228 88),Z4680,(R Z7604 u64 64),(R u88 Z1228 88)⟩,⟨(R u108 Z2274 108),Z5353,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2869,Z5696,Z2869,Z2869⟩,⟨Z3767,Z6548,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,Z6606,(R u65 Z23 65)⟩,⟨(R u88 Z1248 88),Z4773,(R (R Z7704 u64 64) u92 92),(R u88 Z1248 88)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5375,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u49 Z2895 49),Z5720,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4222 u39 39) u103 103),(R Z6812 u68 68),(R u14 Z267 14)⟩,⟨(R u93 Z1527 93),Z4854,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2494 49),Z5453,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3049,Z5808,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4391 u39 39) u103 103),(R Z6986 u92 92),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1834,Z5223,Z1834,Z1834⟩,⟨Z2626,Z5535,Z2626,Z2626⟩,⟨Z3306,(R Z5996 u68 68),Z3306,Z3306⟩⟩,⟨⟨Z1003,Z4584,(R Z7362 u75 75),Z1003⟩,⟨Z2071,Z5297,Z2071,Z2071⟩,⟨Z2772,(R (R Z5631 u39 39) u103 103),Z2772,Z2772⟩,⟨Z3581,(R (R Z6292 u64 64) u75 75),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R Z6672 u64 64),(R u1 Z40 1)⟩,⟨Z1327,Z4792,Z7735,Z1327⟩,⟨Z2329,(R (R Z5391 u39 39) u103 103),Z2329,Z2329⟩,⟨Z2970,Z5737,Z2970,Z2970⟩⟩,⟨⟨Z340,Z4262,(R (R Z6847 u64 64) u68 68),Z340⟩,⟨(R u31 (R u29 Z1569 29) 31),Z4874,(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u113 Z2516 113),Z5472,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3083,(R (R Z5827 u39 39) u103 103),Z3083,Z3083⟩⟩,⟨⟨Z883,(R (R Z4440 u39 39) u103 103),(R Z7066 u75 75),Z883⟩,⟨(R u109 Z1905 109),(R (R Z5239 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2659,(R (R Z5562 u39 39) u103 103),Z2659,Z2659⟩,⟨Z3331,(R Z6060 u92 92),Z3331,Z3331⟩⟩,⟨⟨Z1091,(R (R Z4622 u39 39) u103 103),Z7495,Z1091⟩,⟨(R u109 Z2128 109),Z5314,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2789,Z5658,Z2789,Z2789⟩,⟨Z3641,Z6426,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4002,(R Z6718 u68 68),(R u1 Z101 1)⟩,⟨Z1380,Z4812,Z7771,Z1380⟩,⟨(R Z2381 u78 78),Z5412,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z2995,Z5760,Z2995,Z2995⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4308,(R Z6874 u68 68),(R (R Z379 u16 16) u24 24)⟩,⟨Z1735,Z4899,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z5492,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R Z3183 u30 30) u61 61),Z5846,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨Z931,Z4486,(R Z7144 u64 64),Z931⟩,⟨Z1956,Z5259,Z1956,Z1956⟩,⟨Z2677,Z5581,Z2677,Z2677⟩,⟨Z3399,Z6138,Z3399,Z3399⟩⟩,⟨⟨(R u31 Z1165 31),(R (R Z4644 u39 39) u103 103),Z7552,(R u31 Z1165 31)⟩,⟨Z2209,Z5335,Z2209,Z2209⟩,⟨(R Z2838 u103 103),(R (R Z5681 u39 39) u103 103),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3716,(R Z6514 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4042,(R (R Z6756 u68 68) u74 74),(R Z165 u12 12)⟩,⟨Z1431,Z4835,Z7809,Z1431⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5435 u39 39) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3029,Z5786,Z3029,Z3029⟩⟩,⟨⟨(R Z483 u12 12),Z4344,(R Z6900 u64 64),(R Z483 u12 12)⟩,⟨(R Z1788 u39 39),Z5205,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),Z5516,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3263 u95 95),Z5872,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z972,(R (R Z4523 u39 39) u103 103),(R (R Z7291 u64 64) u74 74),Z972⟩,⟨Z1976,Z5279,Z1976,Z1976⟩,⟨Z2745,Z5603,Z2745,Z2745⟩,⟨Z3491,(R Z6214 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u88 Z1232 88),Z4698,Z7609,(R u88 Z1232 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5357,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u88 Z2873 88),Z5701,(R u88 Z2873 88),(R u88 Z2873 88)⟩,⟨Z3794,Z6558,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3849,Z6616,(R u65 Z27 65)⟩,⟨(R u88 Z1252 88),Z4777,(R Z7709 u92 92),(R u88 Z1252 88)⟩,⟨(R u109 Z2316 109),Z5379,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u113 Z2933 113),Z5724,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4236,(R (R Z6830 u68 68) u92 92),(R Z294 u78 78)⟩,⟨(R u93 Z1533 93),Z4858,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2502 49),Z5457,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3054,Z5813,Z3054,Z3054⟩⟩,⟨⟨(R u80 Z812 80),Z4402,(R Z7008 u64 64),(R u80 Z812 80)⟩,⟨Z1845,(R (R Z5227 u39 39) u103 103),Z1845,Z1845⟩,⟨Z2642,Z5541,Z2642,Z2642⟩,⟨Z3313,(R Z6008 u68 68),Z3313,Z3313⟩⟩,⟨⟨(R Z1011 u24 24),(R (R Z4592 u39 39) u103 103),(R Z7367 u75 75),(R Z1011 u24 24)⟩,⟨(R Z2077 u103 103),Z5301,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2776,Z5642,Z2776,Z2776⟩,⟨Z3613,(R Z6360 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z6682,(R u1 Z44 1)⟩,⟨Z1342,Z4798,Z7742,Z1342⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5395 u39 39) u103 103),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2979,Z5744,Z2979,Z2979⟩⟩,⟨⟨(R Z349 u103 103),Z4276,(R Z6854 u68 68),(R Z349 u103 103)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z4878 u39 39) u103 103),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2521 113),Z5478,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u108 Z3090 108),(R (R Z5831 u39 39) u103 103),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z907,Z4456,Z7089,Z907⟩,⟨Z1936,Z5244,Z1936,Z1936⟩,⟨Z2663,Z5567,Z2663,Z2663⟩,⟨Z3339,Z6070,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R Z4628 u39 39) u103 103),(R Z7516 u92 92),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨(R Z2157 u44 44),Z5318,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2813 u39 39),Z5662,(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3647,Z6436,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R Z6725 u68 68),(R u65 Z126 65)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u95 95),Z4819,(R Z7775 u64 64),(R (R (R Z1409 u75 75) u92 92) u95 95)⟩,⟨(R u45 Z2386 45),Z5418,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z2999,(R (R Z5764 u39 39) u103 103),Z2999,Z2999⟩⟩,⟨⟨(R u88 Z389 88),Z4318,(R (R Z6880 u64 64) u68 68),(R u88 Z389 88)⟩,⟨Z1750,Z4903,Z1750,Z1750⟩,⟨(R u113 Z2553 113),Z5499,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3207,Z5851,Z3207,Z3207⟩⟩,⟨⟨Z936,Z4498,(R Z7151 u64 64),Z936⟩,⟨Z1962,Z5264,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z5588,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3422,Z6152,Z3422,Z3422⟩⟩,⟨⟨(R u88 Z1178 88),Z4652,(R Z7563 u64 64),(R u88 Z1178 88)⟩,⟨(R u108 Z2220 108),Z5340,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2843,(R (R Z5685 u39 39) u103 103),Z2843,Z2843⟩,⟨Z3758,(R Z6528 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4048,(R (R Z6771 u68 68) u75 75),(R u65 Z221 65)⟩,⟨(R Z1439 u12 12),Z4839,(R Z7814 u64 64),(R Z1439 u12 12)⟩,⟨(R u80 Z2470 80),Z5439,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3033,(R (R Z5791 u39 39) u103 103),Z3033,Z3033⟩⟩,⟨⟨(R Z535 u12 12),Z4356,(R Z6911 u74 74),(R Z535 u12 12)⟩,⟨(R Z1814 u103 103),Z5209,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),Z5521,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3294,(R Z5960 u68 68),Z3294,Z3294⟩⟩,⟨⟨Z983,Z4538,(R Z7323 u75 75),Z983⟩,⟨Z2043,Z5284,Z2043,Z2043⟩,⟨Z2754,(R (R Z5609 u39 39) u103 103),Z2754,Z2754⟩,⟨Z3498,(R Z6228 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u88 Z1236 88),Z4712,(R Z7622 u64 64),(R u88 Z1236 88)⟩,⟨(R u108 Z2282 108),Z5361,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2877,Z5705,Z2877,Z2877⟩,⟨Z3800,(R Z6568 u64 64),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35661 ok35661)
