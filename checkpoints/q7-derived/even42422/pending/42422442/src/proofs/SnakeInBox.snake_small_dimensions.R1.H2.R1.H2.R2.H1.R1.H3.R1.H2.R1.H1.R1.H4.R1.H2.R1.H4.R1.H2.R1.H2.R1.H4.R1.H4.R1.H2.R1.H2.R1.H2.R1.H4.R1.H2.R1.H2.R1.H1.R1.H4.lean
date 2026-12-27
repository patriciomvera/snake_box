import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s29323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 1288081174635470862) (lf 6346364587667236257808) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 417835) (lf 864791189650931766) (lf 417835) (lf 417835)) (node (lf 106390194929471084095537232) (lf 972858891963138068) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1677860873) (lf 3162479) (lf 1677860873) (lf 1677860873)) (node (lf 6789194545579406164104) (lf 756691609017630744) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 1071941933532561430) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 135255903092846) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745353871) (lf 878307490654584856) (lf 11745353871) (lf 11745353871)) (node (lf 7010555477762724118670) (lf 6715389548831227346974) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 9002677715489687502856) (lf 130306960629901) (lf 130306960629901)) (node (lf 130857454665904) (lf 1062968267906056280) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 47832447000599) (lf 810743601377476654) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 1008923975550238806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 114358605185036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293443))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 711647911599128592) (lf 29140078338053) (lf 29140078338053)) (node (lf 532541) (lf 1008918473160163404) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 101166210285606) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033287691) (lf 3441023) (lf 5033287691) (lf 5033287691)) (node (lf 15771984011) (lf 963862689435271192) (lf 15771984011) (lf 15771984011)) (node (lf 5973270597) (lf 891802896575283236) (lf 5973270597) (lf 5973270597)) (node (lf 16040943819) (lf 891803994274971686) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605734408) (lf 810737553727979550) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879702701) (lf 810734799982854174) (lf 11879702701) (lf 11879702701)) (node (lf 999913480043151502) (lf 9127854088) (lf 999913480043151502) (lf 999913480043151502)) (lf 2007221)) (node (node (lf 100615985488007) (lf 878307492533633076) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 7896026213243641315372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 792710508821479436) (lf 15101272279) (lf 15101272279)) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199943) (lf 7527046280379342618640) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309023) (lf 698136016963354636) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 129754720993336) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 810727102260609040) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 8264925054926368129048) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352457) (lf 972878684984377400) (lf 5973352457) (lf 5973352457)) (node (lf 15906676909) (lf 1071953476928258096) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 94569275613228) (lf 1204243) (lf 1204243)) (node (lf 7084346957107568115856) (lf 8265105202209998159902) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101206733) (lf 7969876220142187741192) (lf 15101206733) (lf 15101206733)) (lf 16577896633)) (node (node (lf 48932092846101) (lf 107214598209590) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 7896017207143898185774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 108861181181966) (lf 1827027) (lf 1827027)) (lf 3391773))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (node (lf 101716168335525) (lf 8264952072126085890064) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806492703664705601592) (lf 738675560569667598) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15369543845) (lf 134153707094086) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603750407) (lf 1008885487811190800) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060971) (lf 918817892505059352) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535388872717) (lf 1107999867945271376) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 1044942874280263748) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704687637) (lf 819749701120606252) (lf 5704687637) (lf 5704687637)) (node (lf 64324987412517) (lf 864790095776448564) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1044909888931430408) (lf 1761367) (lf 1761367)) (lf 16376365244)) (node (node (lf 972878684850667668) (lf 112163272949836) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639129) (lf 8265105211006091182126) (lf 12416639129) (lf 12416639129)) (node (lf 1810637) (lf 96766955749396) (lf 1810637) (lf 1810637)) (lf 3326245)))) (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 999903581552459926) (lf 7084234350616960499728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548459) (lf 7896125297933001785398) (lf 1548459) (lf 1548459)) (node (lf 12987084341976450662480) (lf 10067378198) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 84122371432581) (lf 3342703) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034123400) (lf 6715326495137909162008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5704884293) (lf 12349300792) (lf 5704884293) (lf 5704884293)) (node (lf 1908967) (lf 16509829238) (lf 1908967) (lf 1908967))) (node (node (lf 26939175854093) (lf 83568521404440) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715618958) (lf 7895981169550786134046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 90169080578056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577896691)) (node (node (lf 84022336846697872777953286) (lf 878307492130979886) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 7527055302971760164908) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 130851279847436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3482023))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 783718703803252752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 698139315229851656) (lf 12953559221) (lf 12953559221)) (node (lf 1876163) (lf 129753513033766) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 107212047671312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 6715389545532692463640) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094343) (lf 1107975678689460260) (lf 7047094343) (lf 7047094343)) (node (lf 1639370194860933196) (lf 8560118009296671146032) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 97316511015049) (lf 878301993499017246) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783057) (lf 819741999237611550) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071978770662473870) (lf 738665114269679624) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7986896983)) (node (node (lf 7896026205551489900690) (lf 98966985932852) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107957927) (lf 7896071249239915102252) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687640) (lf 7674728317161321299980) (lf 123159866687640) (lf 123159866687640)) (lf 3375377))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 6641611572038928285712) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 516127) (lf 738675560435449868) (lf 516127) (lf 516127)) (node (lf 7315693605) (lf 108864805060676) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 878307490117713936) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 810731501447970840) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101460473105837752328) (lf 1044942876092203076) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 15906676941) (lf 882806690624864312) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 100066833752118) (lf 10134659219) (lf 10134659219)) (node (lf 7717953587) (lf 918828893258481708) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 7674737322161552801800) (lf 16309215443) (lf 16309215443)) (lf 16443580601)) (node (node (lf 10330573028832560971784) (lf 918839888039215168) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558553) (lf 819750795330633774) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 135249460641806) (lf 1728667) (lf 1728667)) (lf 3522845))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 97318121824393) (lf 7896026197850478526480) (lf 97318121824393) (lf 97318121824393)) (node (lf 869299194305118384) (lf 936833944174329870) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 127557308317776) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 774708756306296856) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810447) (lf 1008889885857841176) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 1071984265065775208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960177) (lf 7969930297422576746566) (lf 16040960177) (lf 16040960177))) (node (node (lf 810731505810817156) (lf 918828892922937388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987297813) (lf 864791195288076342) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 78074720927756) (lf 65426780905495) (lf 65426780905495)) (lf 1720445434319454270)) (node (node (lf 1302683) (lf 1008918473160097859) (lf 1302683) (lf 1302683)) (node (lf 12416622761) (lf 8264961099116549947444) (lf 12416622761) (lf 12416622761)) (node (lf 6510338079) (lf 114359142055956) (lf 6510338079) (lf 6510338079)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 8264825971336519286800) (lf 319523) (lf 319523)) (node (lf 1564827) (lf 8265105215404137693238) (lf 1564827) (lf 1564827)) (node (lf 1013431976714764496) (lf 972859991474765846) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 6198790635083801870468) (lf 3342711) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3020251147) (lf 7895918115857467949080) (lf 3020251147) (lf 3020251147)) (node (lf 1026932878448541828) (lf 14496784472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908905) (lf 7969876235535350530084) (lf 1908905) (lf 1908905))) (node (node (lf 44533509398543) (lf 1008913529116033048) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365777) (lf 7084333437505344225310) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027415695) (lf 108860778528776) (lf 14027415695) (lf 14027415695)) (lf 1108019665060905138)) (node (node (lf 100615582834835) (lf 107214061338670) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 6715425585324827770924) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603545) (lf 7674584201973245181964) (lf 48934106603545) (lf 48934106603545)) (lf 3211529))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 918826692624613392) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548469) (lf 882790748243132424) (lf 1548469) (lf 1548469)) (node (lf 1892547) (lf 108863462883376) (lf 1892547) (lf 1892547))) (node (node (lf 42332338626565) (lf 711647910458277904) (lf 42332338626565) (lf 42332338626565)) (node (lf 26941055082509) (lf 7895981166252251250712) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047012361) (lf 936839992360697894) (lf 7047012361) (lf 7047012361)) (node (lf 1639370194458083372) (lf 882802292578353200) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 114908697043081) (lf 918823944785068062) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879686313) (lf 864777995511398430) (lf 11879686313) (lf 11879686313)) (node (lf 53331750395921) (lf 7969786148149640167432) (lf 53331750395921) (lf 53331750395921)) (lf 16577880279)) (node (node (lf 1253401) (lf 1008905283517022260) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 8265060173910305767468) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 891789700623810572) (lf 778323) (lf 778323)) (lf 3162391))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 783705505637187600) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292335) (lf 936833944040112140) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 129755526299716) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 89619862028304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 7527091320773662916632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 936857584546742342) (lf 15772262603) (lf 15772262603)) (node (lf 7449960495) (lf 7969885260326791331908) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220629) (lf 112163273637964) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 810743601713020974) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 891787501600555016) (lf 48933972254741) (lf 48933972254741)) (lf 135256306679992)) (node (node (lf 119307280507017) (lf 107215269298240) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974313) (lf 864786791604420654) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321749) (lf 792711608333107214) (lf 6510321749) (lf 6510321749)) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 7896071233846752313360) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115624272048) (lf 936833944576983060) (lf 106115624272048) (lf 106115624272048)) (node (lf 7986798631) (lf 127557845188696) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671497359) (lf 783715955561054232) (lf 10671497359) (lf 10671497359)) (node (lf 97318524510375) (lf 810740302507048990) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 81372987424776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906709713) (lf 1044943973791891526) (lf 15906709713) (lf 15906709713))) (node (node (lf 98966046916740) (lf 94563637682220) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716973740197) (lf 105564391243840) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 6789068428839538032652) (lf 119311441748167) (lf 119311441748167)) (lf 8657838145)) (node (node (lf 156136825323532) (lf 117660831105108) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953526425) (lf 8265006135112823734324) (lf 12953526425) (lf 12953526425)) (node (lf 15101321431) (lf 130851816718356) (lf 15101321431) (lf 15101321431)) (lf 3391789)))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 6641539514444890226704) (lf 1368227) (lf 1368227)) (node (lf 855787295240175770) (lf 963875879145603136) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709823844560) (lf 108862657576996) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 756688309946753158) (lf 3416479) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11745468587) (lf 810740302104395800) (lf 11745468587) (lf 11745468587)) (node (lf 15503909063) (lf 16510050422) (lf 15503909063) (lf 15503909063)) (node (lf 7449960491) (lf 8560262117887677497380) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398537) (lf 774708756708950046) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369129474381430800) (lf 8264925058224903012382) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13624729743) (lf 129751499767816) (lf 13624729743) (lf 13624729743)) (lf 2007283)) (node (node (lf 118208171548823) (lf 819754099167117364) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633258023) (lf 8264952087519248678956) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288981) (lf 7674638245168773726220) (lf 6510288981) (lf 6510288981)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3375437) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 6420241635954756255760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 1044920334828765192) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 107764488110136) (lf 1990819) (lf 1990819))) (node (node (lf 3020005381) (lf 774698305241579536) (lf 3020005381) (lf 3020005381)) (node (lf 59926403915789) (lf 7084333434206809341976) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047159877) (lf 891809493645049904) (lf 7047159877) (lf 7047159877)) (node (lf 15906726093) (lf 936845488106897456) (lf 15906726093) (lf 15906726093))) (node (node (lf 7674638247921714299016) (lf 107212987596830) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751733905) (lf 7896125284738862252062) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027432081) (lf 7305739390291907379208) (lf 14027432081) (lf 14027432081)) (lf 16577650871)) (node (node (lf 31337759301641) (lf 864791188510081078) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 6715425586424339398702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 90169483231246) (lf 1827037) (lf 1827037)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3473755) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 7084360451406527102992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 1098963530625744908) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 13154385988) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 963849490866397200) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 7527136356769936703512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 972891879123910736) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 936856483223175236) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704458261) (lf 123158389915744) (lf 5704458261) (lf 5704458261)) (node (lf 31339638579237) (lf 95668786593838) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 8560262102494514708488) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443613373)) (node (node (lf 119309428007061) (lf 1008911876090257472) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 7896125293534955274286) (lf 106115288719513) (lf 106115288719513)) (node (lf 761941) (lf 7231799298206673846292) (lf 761941) (lf 761941)) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 101716705222793) (lf 8265060158517142978576) (lf 101716705222793) (lf 101716705222793)) (node (lf 581699) (lf 882790749182656534) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 135255500439656) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222795) (lf 819744752580083736) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221927) (lf 963862689837924382) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301325) (lf 7305577260705321746440) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723298000) (lf 8560262142076933308496) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 30238247673875) (lf 1008900885470511148) (lf 30238247673875) (lf 30238247673875)) (node (lf 101716973625493) (lf 963882481718313036) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 96766418878476) (lf 135804116164807) (lf 135804116164807)) (lf 3195139)) (node (node (lf 1302559) (lf 1008923970718318659) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 963869282075836468) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 7674728321559367811092) (lf 14967038111) (lf 14967038111)) (lf 3359023))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 90119) (lf 90119)) (node (lf 10551960982613777367054) (lf 6420151563962208682000) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1414164371881738282) (lf 7896071254737473241142) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 12986944728738600517712) (lf 1098959681529741332) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9739988966106397196292) (lf 3211631) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8560118009301034123428) (lf 6346391613663047041048) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 11007123492) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 15972958318) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 918817891968114712) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 7084324430306089467934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 666607520231620616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 129757943038128) (lf 1098997064925085784) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 30238650327059) (lf 819750800632234030) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 6641611587432091074604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 118756651761676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326211))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 7895918111459421437968) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4094074925) (lf 8265105227498765598796) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 107763280150566) (lf 1892581) (lf 1892581))) (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 8633859947400709554314) (lf 1008898685709058072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047012421) (lf 972867689868099620) (lf 7047012421) (lf 7047012421)) (node (lf 1071986469458493610) (lf 936839990548758566) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 79724190736521) (lf 810734798842003486) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783081) (lf 8264952079822667284510) (lf 106114751783081) (lf 106114751783081)) (node (lf 1071971074081079438) (lf 7231862342004387381256) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16443547829)) (node (node (lf 118209782210711) (lf 918833290969448500) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 8264961094718503436332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 7231952416195958210572) (lf 123709622509721) (lf 123709622509721)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 774698306382430224) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 516151) (lf 698139315498287116) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 134152767569976) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787531) (lf 819734301515366416) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238057828838834188) (lf 6715425574329711493144) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094281) (lf 891820488761327684) (lf 7047094281) (lf 7047094281)) (node (lf 1941709) (lf 1098975074692530224) (lf 1941709) (lf 1941709))) (node (node (lf 1543675923) (lf 107213927809068) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 783720904437121068) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 8560172030501967134728) (lf 14027432081) (lf 14027432081)) (lf 16577798361)) (node (node (lf 48932092846089) (lf 1008906383028650038) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 8264952088618760306734) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 114358739402766) (lf 1827019) (lf 1827019)) (lf 3440925))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 7084369458605781860368) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806492703664705601584) (lf 747682759824424974) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449944167) (lf 135253218738246) (lf 7449944167) (lf 7449944167))) (node (node (lf 81604190059559036492267526) (lf 1008913528579162128) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 7896125281440327368728) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 114359612211280) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 1062957272789778500) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 864785697394393132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 918833291304992820) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 1062924287440945160) (lf 65426915254343) (lf 65426915254343)) (lf 15839494332)) (node (node (lf 7969822186296669536392) (lf 963882476215304227) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703145) (lf 7527091336166825705524) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826911) (lf 101165002326036) (lf 1826911) (lf 1826911)) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (node (lf 999903581552459918) (lf 7526956208386795044880) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548443) (lf 8265060179407863906358) (lf 1548443) (lf 1548443)) (node (lf 12987084341976316444752) (lf 792716006379618326) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 92918464454789) (lf 3482023) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034107016) (lf 7084261376612771282968) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115943859833552900) (lf 13154607172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257833) (lf 7969786163542802956324) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361898509) (lf 107212584943640) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 8264916051025648255006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 91268592222216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662547)) (node (node (lf 84023517438318590189256710) (lf 918829992434565166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772796967) (lf 783720898799976492) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 134149814779916) (lf 1777753) (lf 1777753)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 810740301567524880) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559213) (lf 10402988040) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 135251071254566) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 117660831105059) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 7084324427007554584600) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436399625) (lf 90170356400164) (lf 5436399625) (lf 5436399625)) (node (lf 1639370194860933164) (lf 7305793455477668479024) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114908697059465) (lf 864780749256523806) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460911) (lf 7896026205547059920926) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 747672313524437000) (lf 1712209) (lf 1712209)) (lf 7986798647)) (node (node (lf 7896026202252887867526) (lf 98961684193332) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 8265006130714777223212) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 7969876222341210996748) (lf 778333) (lf 778333)) (lf 3408145))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 6715398548333900709904) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 747682759690207244) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 114362363281476) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 918823943845543952) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511141) (lf 7896017195049270280216) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1071964473856475204) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 8560181064089500958776) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 105564391891008) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 94569274966060) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 7969885227341442498568) (lf 14430134419) (lf 14430134419)) (lf 16443449529)) (node (node (lf 84122774184073) (lf 918841539252813888) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 7896026214343152943150) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 9530507278) (lf 1663131) (lf 1663131)) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289447) (lf 8264961079325340647440) (lf 128104984289447) (lf 128104984289447)) (node (lf 869299194305118384) (lf 1044920335231418382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986864231) (lf 129756331606096) (lf 7986864231) (lf 7986864231))) (node (node (lf 87420906365063) (lf 774702703288090648) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 8265105198911463276568) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 76974940848136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040927441) (lf 8560226107782356140102) (lf 16040927441) (lf 16040927441))) (node (node (lf 83572884127876) (lf 918828887084392492) (lf 83572884127876) (lf 83572884127876)) (node (lf 93089501971846011145191444) (lf 918834390816620598) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 81373255860236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1720445434319323198)) (node (node (lf 1269907) (lf 1008918479804039244) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 7527136372163099492404) (lf 12416622745) (lf 12416622745)) (node (lf 778327) (lf 118757188632596) (lf 778327) (lf 778327)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 756691608480759824) (lf 352291) (lf 352291)) (node (lf 1466539) (lf 918839882737614912) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 91270471270436) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 684626317392527492) (lf 3449251) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7181017131) (lf 8264852997332330070040) (lf 7181017131) (lf 7181017131)) (node (lf 125357547602052) (lf 15570526312) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 882795695508586532) (lf 1925227) (lf 1925227))) (node (node (lf 26939175837705) (lf 92369916772382) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622097) (lf 7527055295275178770462) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040730823) (lf 114358336749576) (lf 16040730823) (lf 16040730823)) (lf 2007157)) (node (node (lf 118207768879251) (lf 963877534318641198) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 6789194529629104635916) (lf 6510288983) (lf 6510288983)) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3457353) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 92368641097744) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548461) (lf 891797947497889800) (lf 1548461) (lf 1548461)) (node (lf 1892515) (lf 114361021104176) (lf 1892515) (lf 1892515))) (node (node (lf 3020038157) (lf 92369916657680) (lf 3020038157) (lf 3020038157)) (node (lf 59926672416805) (lf 8264916047727113371672) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973352517) (lf 1044926383417786406) (lf 5973352517) (lf 5973352517)) (node (lf 1941739) (lf 8560181059691454447664) (lf 1941739) (lf 1941739))) (node (node (lf 114910844559497) (lf 918841536971112478) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751766673) (lf 7896071241543333707806) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223377) (lf 8560081958509419560968) (lf 6510223377) (lf 6510223377)) (lf 16577880247)) (node (node (lf 13745439023113) (lf 1008905279020490804) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 963864884029325356) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 7969930265536739541004) (lf 778315) (lf 778315)) (lf 3211543))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 7895990169053459496976) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 972862741059141644) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 130855037943876) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401546) (lf 79170474893328) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707709976289488486564) (lf 819738700702728216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1925323) (lf 972886381565771846) (lf 1925323) (lf 1925323)) (node (lf 7449927727) (lf 891820486949388356) (lf 7449927727) (lf 7449927727))) (node (node (lf 3556941843) (lf 13087604820) (lf 3556941843) (lf 3556941843)) (node (lf 16308953267) (lf 819750800967778350) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 7969930263337716285448) (lf 64327403610133) (lf 64327403610133)) (lf 135256306548920)) (node (node (lf 119309428007063) (lf 963875879145463872) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 7896071250339426730030) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 882783600880680974) (lf 6510321741) (lf 6510321741)) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (node (lf 97318121808009) (lf 8265006115321614434320) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115490054320) (lf 972862741596012564) (lf 106115490054320) (lf 106115490054320)) (node (lf 6912794663) (lf 135254426697816) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745239183) (lf 810737553325326360) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510351) (lf 819747501761806366) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871693) (lf 6051198663690790535176) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906709681) (lf 1062958372301406278) (lf 15906709681) (lf 15906709681))) (node (node (lf 98966248267908) (lf 107213927120940) (lf 98966248267908) (lf 98966248267908)) (node (lf 134702591025331) (lf 963875884648546368) (lf 134702591025331) (lf 134702591025331)) (node (lf 122610110881991) (lf 7231790286609372577804) (lf 122610110881991) (lf 122610110881991)) (lf 211114890362944)) (node (node (lf 156136825651220) (lf 123156241842260) (lf 156136825651220) (lf 156136825651220)) (node (lf 12416524441) (lf 918833285667848244) (lf 12416524441) (lf 12416524441)) (node (lf 1843423) (lf 134150351650836) (lf 1843423) (lf 1843423)) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 6715326490739862650896) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 1008911876090396736) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 114360215797796) (lf 876645) (lf 876645))) (node (node (lf 756688309946753156) (lf 3359103) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 15772000427) (lf 819747501359153176) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 1269888) (lf 14430036103) (lf 14430036103)) (node (lf 7181262891) (lf 972867688056160292) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035244958226898321416) (lf 774706001822973982) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1369129474381414416) (lf 6715425577628246376478) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14966907023) (lf 130851011411976) (lf 14966907023) (lf 14966907023)) (lf 16443662517)) (node (node (lf 118209782161559) (lf 878301994975412276) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258007) (lf 7084369473998944649260) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332377) (lf 7969786150348663422988) (lf 53332287332377) (lf 53332287332377)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3391821) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 6641602564839673528336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 1071941932593037320) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 108863999754296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167489029) (lf 878296495001272336) (lf 5167489029) (lf 5167489029)) (node (lf 90671650296583557193433100) (lf 7527055291976643887128) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973254153) (lf 936845489918836784) (lf 5973254153) (lf 5973254153)) (node (lf 130307900154029) (lf 8560262124484747264048) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 936845489248256140) (lf 963857187447791646) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12953460905) (lf 8265060166213724373022) (lf 12953460905) (lf 12953460905)) (node (lf 1843409) (lf 8560117987306438590472) (lf 1843409) (lf 1843409)) (lf 1112522164304265398)) (node (node (lf 48932092846103) (lf 918834390481076278) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925142) (lf 7084360467899201519662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 91268994875406) (lf 1810643) (lf 1810643)) (lf 3408153))) (node (node (node (lf 1543577607) (lf 3490139) (lf 1543577607) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 7527082309176361648144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 70922862534705) (lf 1107970729880502284) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906676901) (lf 114362497499206) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 963877532305375248) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707709976289488437388) (lf 864774696976515096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 1044949473161969744) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958119) (lf 8560262135479863541828) (lf 1958119) (lf 1958119))) (node (node (lf 46732801155093) (lf 783720904101576748) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 963865989043896366) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 8707836055084459556872) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 15906611389)) (node (node (lf 119309428007049) (lf 1008913531800387648) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526455) (lf 8265060175009817395246) (lf 12953526455) (lf 12953526455)) (node (lf 761933) (lf 7305586274501646270484) (lf 761933) (lf 761933)) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 128105521225897) (lf 963849490866536464) (lf 128105521225897) (lf 128105521225897)) (node (lf 614467) (lf 936833944711200790) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 15570305128) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 864774695634100248) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 1008898686111711262) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 7674512142180183867400) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723297968) (lf 972891877311971408) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 30238650343447) (lf 1008900880973979692) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 1008918477992099916) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068487) (lf 101164465455116) (lf 135804653068487) (lf 135804653068487)) (lf 3219847)) (node (node (lf 1288063580368977934) (lf 1008923977362178134) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 499755) (lf 1008905279020630068) (lf 499755) (lf 499755)) (node (lf 1826975) (lf 882786899415564308) (lf 1826975) (lf 1826975)) (lf 3506479))))) (node (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 855771350710796430) (lf 6641512492847125954576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564861) (lf 8265006136212335362102) (lf 1564861) (lf 1564861)) (node (lf 12987084341976450695256) (lf 108861718052886) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 92918464454791) (lf 3244399) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 6420178589958019465240) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728707) (lf 11141341222) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 135256305746036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 918841536568459288) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 7527046288075924013086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 82472499068936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 1099008060041363564) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371475) (lf 878301994572759086) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 6715398563727063498796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 127552744914956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 8264852992934283558928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 499765) (lf 698134917183275016) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 114360350015526) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 6420241640352802766872) (lf 1417261) (lf 1417261)) (node (lf 4765294601) (lf 1044925283906158628) (lf 4765294601) (lf 4765294601)) (node (lf 1941613) (lf 972868787567788070) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015053) (lf 878300893987373086) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524493969) (lf 7084369466302363254814) (lf 97318524493969) (lf 97318524493969)) (node (lf 1071978771065159822) (lf 7305649318299359805448) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16443547829)) (node (node (lf 6715326495144419672198) (lf 918833285130903604) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 7527136367765052981292) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384921) (lf 828739305840508940) (lf 14564384921) (lf 14564384921)) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3424597) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 7895981161854204739600) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228243487) (lf 698140415009931276) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 135252279214136) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743109) (lf 864780748316999696) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307602444) (lf 7084360455804573614104) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047159817) (lf 936856485035114564) (lf 7047159817) (lf 7047159817)) (node (lf 1941677) (lf 7305793459875714990136) (lf 1941677) (lf 1941677))) (node (node (lf 3422740499) (lf 95668787241006) (lf 3422740499) (lf 3422740499)) (node (lf 3691421747) (lf 810742502201393196) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 8707745983091911983112) (lf 15101206673) (lf 15101206673)) (lf 16577798329)) (node (node (lf 10330573011789929414664) (lf 1008906378532118582) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558581) (lf 7084369475098456277038) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 127552879132686) (lf 1826971) (lf 1826971)) (lf 3473693))) (node (node (node (lf 4764852231) (lf 3473761) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 7527091316375616405520) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806492703664705568816) (lf 882790748645785614) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7986815079) (lf 13288603718) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448974183116652550) (lf 92369916723224) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060967) (lf 8265060162915189489688) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 1044953871208480856) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 1071964472044535876) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516071190675) (lf 864785690951942188) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 98967321477172) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 1071931486695702536) (lf 48934106488855) (lf 48934106488855)) (lf 134156258083004)) (node (node (lf 972878684850667656) (lf 963882483530252364) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288703129) (lf 819754093865517108) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338135) (lf 107762072190996) (lf 6510338135) (lf 6510338135)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 684626313834856464) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564851) (lf 963870381587464246) (lf 1564851) (lf 1564851)) (node (lf 123710025179345) (lf 7231952421693516349462) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 92919001325701) (lf 3211639) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 7526983234382605828120) (lf 1400875) (lf 1400875)) (node (lf 125358017388738) (lf 13288824902) (lf 125358017388738) (lf 125358017388738)) (node (lf 1908965) (lf 792723702961012772) (lf 1908965) (lf 1908965))) (node (node (lf 26939175854089) (lf 1008895936929988632) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450033) (lf 6641611579735509680158) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 101164197019656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662515)) (node (node (lf 84023517546404981246148614) (lf 918841538044854318) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 7895990184446622285868) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 135249326424076) (lf 53332287348821) (lf 53332287348821)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 819747500822282256) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581245) (lf 738675560167014408) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 11141120038) (lf 1925351) (lf 1925351))) (node (node (lf 3020005387) (lf 123158389325859) (lf 3020005387) (lf 3020005387)) (node (lf 59926403964965) (lf 7527046284777389129752) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047159879) (lf 882796796832153638) (lf 7047159879) (lf 7047159879)) (node (lf 13429720636300764741676) (lf 7969876242132420296752) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844559503) (lf 864777994370547742) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702673) (lf 8264961087021922041886) (lf 11879702673) (lf 11879702673)) (node (lf 6510223437) (lf 7231916385199915925512) (lf 6510223437) (lf 6510223437)) (lf 7986667575)) (node (node (lf 7896026205551489900678) (lf 107214463991860) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 918828887621337132) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 882782501369053196) (lf 761939) (lf 761939)) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 96218610196615) (lf 7084333429808762830864) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575599) (lf 882790748511567884) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 118760409858116) (lf 7852564517) (lf 7852564517))) (node (node (lf 774698310208405636) (lf 918813493921603600) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 8264952076524132401176) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175328511995280900106) (lf 1107993270875504708) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906480301) (lf 936849886153408568) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 107215269986368) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 963864889532268588) (lf 12148170899) (lf 12148170899)) (node (lf 1089988771729391762) (lf 8560181037701221892104) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 15638143161)) (node (node (lf 119307280507029) (lf 105564055699520) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405154423445291032) (lf 8264961095818015064110) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 999920077649821850) (lf 7674593210272011567118) (lf 999920077649821850) (lf 999920077649821850)) (lf 3408159))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 7527136352371890192400) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115624304824) (lf 1071941932995690510) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927751) (lf 135253889826896) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956871) (lf 878296495538143256) (lf 9731956871) (lf 9731956871)) (node (lf 91276186993368266130636814) (lf 774711505488019486) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 78074452492296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927409) (lf 936857582734803014) (lf 16040927409) (lf 16040927409))) (node (node (lf 98966248267922) (lf 918841537910636588) (lf 98966248267922) (lf 98966248267922)) (node (lf 93091568025198314593337364) (lf 1008906383364194358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 6051198665889813790732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1720445433782452286)) (node (node (lf 1269899) (lf 117658683621460) (lf 1269899) (lf 1269899)) (node (lf 106115288604825) (lf 864790090139303988) (lf 106115288604825) (lf 106115288604825)) (node (lf 6376054815) (lf 127553281785876) (lf 6376054815) (lf 6376054815)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 6346391609265000529936) (lf 417827) (lf 417827)) (node (lf 1466523) (lf 7896125303430559924288) (lf 1466523) (lf 1466523)) (node (lf 123709958095056) (lf 96768029491236) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 756683911430455428) (lf 3187075) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154468875) (lf 774711505085366296) (lf 3154468875) (lf 3154468875)) (node (lf 1630279) (lf 15838961772) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 7969885242734605287460) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 92369580482590) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416605713) (lf 783713202218582046) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027382927) (lf 118756383326216) (lf 14027382927) (lf 14027382927)) (lf 64329148440629)) (node (node (lf 87421443301511) (lf 1008901984982138926) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508503) (lf 7527082324569524437036) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348761) (lf 7231916387398939181068) (lf 53332287348761) (lf 53332287348761)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 963862688898400272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 936833943771676680) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 135251742343216) (lf 1925315) (lf 1925315))) (node (node (lf 5167521805) (lf 92368640958480) (lf 5167521805) (lf 5167521805)) (node (lf 59926672416781) (lf 6641611576436974796824) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047094341) (lf 1071947981182058534) (lf 7047094341) (lf 7047094341)) (node (lf 15906726093) (lf 891809491833110576) (lf 15906726093) (lf 15906726093))) (node (node (lf 792713258540826760) (lf 89620801552414) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460909) (lf 8265006123018195828766) (lf 12953460909) (lf 12953460909)) (node (lf 15101206733) (lf 792708309798223880) (lf 15101206733) (lf 15101206733)) (lf 16577781975)) (node (node (lf 31337759301653) (lf 1008913530995081268) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 1008900880974118956) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 972854493916626956) (lf 680011) (lf 680011)) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 8264925050528321617936) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 1044920335097200652) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 134153572876356) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 107212048072720) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 7896026202248525037592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 1044943975603830854) (lf 1663115) (lf 1663115)) (node (lf 1648378493627318318) (lf 7969930296323065118788) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5704425491) (lf 117659019796566) (lf 5704425491) (lf 5704425491)) (node (lf 8929043885775664726162) (lf 864786797241565230) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 8560226073697495678984) (lf 64327135043605) (lf 64327135043605)) (lf 135255501242552)) (node (node (lf 101715094446217) (lf 1008911876090232867) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 8265006131814288850990) (lf 12416639157) (lf 12416639157)) (node (lf 794717) (lf 972855593428254734) (lf 794717) (lf 794717)) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 918813494458548240) (lf 101716168319113) (lf 101716168319113)) (node (lf 1597507) (lf 1044920335634071572) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 14496563288) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911371) (lf 810731500307120152) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155303) (lf 864783498035593246) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 6789068426640514777096) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906513073) (lf 1071965571556163654) (lf 15906513073) (lf 15906513073))) (node (node (lf 1237015) (lf 963864889196724268) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 1008911880922333248) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 90169349013516) (lf 135804250415303) (lf 135804250415303)) (lf 3162371)) (node (node (lf 156136825651212) (lf 123151745450051) (lf 156136825651212) (lf 156136825651212)) (node (lf 7084382990303170461848) (lf 7896125296833490157620) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101321375) (lf 135249863294996) (lf 15101321375) (lf 15101321375)) (lf 3506477)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 7084261372214724771856) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 8265105220901695832128) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 135250937036836) (lf 843843) (lf 843843))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 918826693161484312) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 747687708499165220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 792724802472640550) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389073414974177288) (lf 878296495940796446) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751783085) (lf 7084360459103108497438) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040648847) (lf 134149546344456) (lf 16040648847) (lf 16040648847)) (lf 16443662517)) (node (node (lf 100615985488019) (lf 864790095440904244) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 7527091331768779194412) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 8560081960708442816524) (lf 5973385241) (lf 5973385241)) (lf 3293453))) (node (node (node (lf 2483200005) (lf 3457357) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 6715389541134645952528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 1107970729612066824) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 118759604551736) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167751181) (lf 783715955024183312) (lf 5167751181) (lf 5167751181)) (node (lf 90673421238059478307651620) (lf 783709903683698712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7046995977) (lf 1044931880975925296) (lf 7046995977) (lf 7046995977)) (node (lf 1941733) (lf 8707836077074692112432) (lf 1941733) (lf 1941733))) (node (node (lf 936845489248256136) (lf 963877533244899358) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11879653521) (lf 963857187447930910) (lf 11879653521) (lf 11879653521)) (node (lf 15101206673) (lf 7305793433487435923464) (lf 15101206673) (lf 15101206673)) (lf 16577896681)) (node (node (lf 31337759285257) (lf 918841538581725238) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 7527082325669036064814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 96766553096206) (lf 1810635) (lf 1810635)) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3539291) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 810727103401459728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 85221547442188) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 118760544075846) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 1008885487810928656) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 7896071238244798824472) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1071971070926241872) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 8707836088069808390212) (lf 16040911023) (lf 16040911023))) (node (node (lf 3556941829) (lf 878297596391964716) (lf 3556941829) (lf 3556941829)) (node (lf 64325255864371) (lf 1008901985317683246) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726246480931749908) (lf 8781623031379431981064) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16376496348)) (node (node (lf 828746454143238280) (lf 112161125466188) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 963865983540953134) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101305037) (lf 90169885884436) (lf 15101305037) (lf 15101305037)) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289417) (lf 1008885487811330064) (lf 128104984289417) (lf 128104984289417)) (node (lf 680003) (lf 972862741730230294) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 135255768875116) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480967) (lf 864780748853870616) (lf 10671480967) (lf 10671480967)) (node (lf 96218744414351) (lf 6420241643651337650206) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 7969660047360073564168) (lf 130306960629957) (lf 130306960629957)) (node (lf 1071986469257216176) (lf 1098992666878574672) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 47830836387863) (lf 1008913530458210348) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 117659019165780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 107761535320076) (lf 135804116066455) (lf 135804116066455)) (lf 3227907)) (node (node (lf 1288081172555022350) (lf 5829855753602429288464) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 516147) (lf 8265105214304626065460) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 8781623037976501747732) (lf 1843297) (lf 1843297)) (lf 3178801))))) (node (node (node (node (node (lf 155659) (lf 3424565) (lf 155659) (lf 155659)) (node (lf 999886538786652302) (lf 6715299469142098378768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548467) (lf 918834385179476022) (lf 1548467) (lf 1548467)) (node (lf 12987084341976450695248) (lf 135249997512726) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 6641539518842936737816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 11812429872) (lf 1613893) (lf 1613893)) (node (lf 197919140266084) (lf 16375611508) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9346855575561) (lf 89620398899224) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651726) (lf 774706002963824670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 675614719486377992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986896979)) (node (node (lf 47832447049751) (lf 864786796906020910) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 7084333445201925619756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 129751768203276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3449251))) (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 774711504548495376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 499757) (lf 698136016694919176) (lf 499757) (lf 499757)) (node (lf 1990885) (lf 118758396592166) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3178881) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 6641602569237720039448) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973352519) (lf 1071946881670430756) (lf 5973352519) (lf 5973352519)) (node (lf 59930162339885) (lf 7231952435987167510576) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 114908697059469) (lf 819741998096760862) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702697) (lf 7527091324072197799966) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065127054) (lf 7969732104954111623176) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2023543)) (node (node (lf 7895918115861830975622) (lf 98961684070435) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407757334) (lf 864785692092792876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272217) (lf 7305793435686459179020) (lf 15101272217) (lf 15101272217)) (lf 3326223))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 8264916043329066860560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 516143) (lf 10403020812) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 12349079608) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 864770297789153296) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 7527082313574408159256) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532535098593296452) (lf 972885282054144068) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15906480301) (lf 8560172056890246201400) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570224147) (lf 98967322124340) (lf 5570224147) (lf 5570224147)) (node (lf 3557187603) (lf 864785697729937452) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 882780302345797640) (lf 5839167571) (lf 5839167571)) (lf 16443580633)) (node (node (lf 10330573028832560988180) (lf 1008913531129298998) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772813337) (lf 7527091332868290822190) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 129751902421006) (lf 1728715) (lf 1728715)) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3490145) (lf 2617434119) (lf 2617434119)) (node (lf 101716705222823) (lf 819734302656217104) (lf 101716705222823) (lf 101716705222823)) (node (lf 11806492703664571351088) (lf 891797947900542990) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7047274567) (lf 118761215164496) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365067) (lf 107213659242520) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060943) (lf 963853888913047576) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 1071975468972752984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960209) (lf 1098986069808808004) (lf 16040960209) (lf 16040960209))) (node (node (lf 99516071190661) (lf 878307491996762156) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 1008905283852566580) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 1098953084459974664) (lf 65426915254295) (lf 65426915254295)) (lf 8658018415)) (node (node (lf 972878684850651272) (lf 1008918477656555596) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526453) (lf 7896026217641687826484) (lf 12953526453) (lf 12953526453)) (node (lf 794719) (lf 108861583835156) (lf 794719) (lf 794719)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 7895891089861657165840) (lf 303139) (lf 303139)) (node (lf 1564843) (lf 1008906378532257846) (lf 1564843) (lf 1564843)) (node (lf 123709890961617) (lf 936831194455736342) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154485291) (lf 711652309645639704) (lf 3154485291) (lf 3154485291)) (node (lf 112163408068740) (lf 13959913552) (lf 112163408068740) (lf 112163408068740)) (node (lf 15638241449) (lf 7305793448880598712356) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361898505) (lf 1008889885857701912) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622125) (lf 6715398556030482104350) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027415751) (lf 107761266884616) (lf 14027415751) (lf 14027415751)) (lf 16577880243)) (node (node (lf 87421443301523) (lf 95668451049518) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508531) (lf 8264925065921484406828) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973401685) (lf 9396289548) (lf 5973401685) (lf 5973401685)) (lf 3178761))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 864783497096069136) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 828747552714588168) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 107763951239216) (lf 1990887) (lf 1990887))) (node (node (lf 5167489035) (lf 878285499884830736) (lf 5167489035) (lf 5167489035)) (node (lf 33538393350181) (lf 774702704428941336) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973270537) (lf 891803996086911014) (lf 5973270537) (lf 5973270537)) (node (lf 1639370194860736556) (lf 8560172052492199690288) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 97316510998665) (lf 878307491057238046) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751766697) (lf 7527136360068471586846) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436448785) (lf 7305703361494888349704) (lf 5436448785) (lf 5436448785)) (lf 13798700558169410289718)) (node (node (lf 7896026205551422750854) (lf 963877534721294388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7896125292435443646508) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 7969885229540465754124) (lf 761931) (lf 761931)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 7527055287578597376016) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575583) (lf 891797947766325260) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 127556503011396) (lf 6778560549) (lf 6778560549))) (node (node (lf 918813498284261508) (lf 918841536031588368) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739076749) (lf 7084369463003828371480) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 107762542444612) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 7674737355146901635140) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 112161461657676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 1008900885806055468) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 8707754990291166740488) (lf 64327403610181) (lf 64327403610181)) (lf 135256306680024)) (node (node (lf 101715094462601) (lf 105558753960000) (lf 101715094462601) (lf 101715094462601)) (node (lf 1405158271937331224) (lf 7527136368864564609070) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810525) (lf 747675612059320334) (lf 1810525) (lf 1810525)) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 864770298930003984) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115624304816) (lf 882790749048438804) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449927719) (lf 13959692368) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938927759) (lf 783709901133471768) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 783718704742776862) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 639585922467348488) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040730801) (lf 972886379753832518) (lf 16040730801) (lf 16040730801))) (node (node (lf 810731505810817156) (lf 94568939421740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025196665124454420) (lf 918839888374759488) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 6493920523659648335884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1720439936224313406)) (node (node (lf 156134677839884) (lf 117653516222531) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953526441) (lf 7896071253637961613364) (lf 12953526441) (lf 12953526441)) (node (lf 778271) (lf 129752305074196) (lf 778271) (lf 778271)) (lf 3375405)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 6420178585559972954128) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 8265060184905422045248) (lf 1400987) (lf 1400987)) (node (lf 123709958062288) (lf 101166076067876) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 756688309476966532) (lf 3219847) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7181033515) (lf 783718704340123672) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504384708614) (lf 15973179502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960523) (lf 891802894763343908) (lf 7449960523) (lf 7449960523))) (node (node (lf 44533509398541) (lf 107213659291678) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369121227842879504) (lf 7895990176750040891422) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040730767) (lf 127552476479496) (lf 16040730767) (lf 16040730767)) (lf 64328208916533)) (node (node (lf 100615985504407) (lf 1008913530592428078) (lf 100615985504407) (lf 100615985504407)) (node (lf 30239992635415) (lf 810742496564248620) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 7305703363693911605260) (lf 5973401625) (lf 5973401625)) (lf 3326217))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 1008898685172187152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 972862740790706184) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 11812208688) (lf 1990851) (lf 1990851))) (node (node (lf 42334217707533) (lf 774708755769425936) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723173) (lf 6715398552731947221016) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436383241) (lf 882802294390292528) (lf 5436383241) (lf 5436383241)) (node (lf 15906726061) (lf 7969930285327948841008) (lf 15906726061) (lf 15906726061))) (node (node (lf 936828446616682632) (lf 86867056287774) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11879686289) (lf 918821191039942686) (lf 11879686289) (lf 11879686289)) (node (lf 1712333) (lf 7231952413996934955016) (lf 1712333) (lf 1712333)) (lf 16577781943)) (node (node (lf 48929945346069) (lf 864791194952532022) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 8265105209906579554348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154291384394) (lf 81373390077966) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3326231))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 6715425569931664982032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 864796144030826654) (lf 1071941932861472780) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443613413) (lf 135253084520516) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648401540) (lf 963849490866135056) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 8264961083723387158552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246155) (lf 1071965573368102982) (lf 15772246155) (lf 15772246155)) (node (lf 1958123) (lf 8560226106682844512324) (lf 1958123) (lf 1958123))) (node (node (lf 3556974613) (lf 123156577935456) (lf 3556974613) (lf 3556974613)) (node (lf 1482805) (lf 918829992770109486) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 936823497874341896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134155989614776)) (node (node (lf 119307280490633) (lf 1008911880586788928) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719529) (lf 918829987132964910) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 82473304375316) (lf 6241820749) (lf 6241820749)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 128104447385737) (lf 7896125277042280857616) (lf 128104447385737) (lf 128104447385737)) (node (lf 565315) (lf 1071941933398343700) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 130857453863016) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480971) (lf 878300893584719896) (lf 10671480971) (lf 10671480971)) (node (lf 97318524477583) (lf 92369580621854) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 7231790284410349322248) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638077617) (lf 1098987169320435782) (lf 15638077617) (lf 15638077617))) (node (node (lf 17044108140563) (lf 1008900880973791267) (lf 17044108140563) (lf 17044108140563)) (node (lf 103916265447589) (lf 112161461010508) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 91268860657676) (lf 119311441649815) (lf 119311441649815)) (lf 3187075)) (node (node (lf 1279072875734794252) (lf 123158389325908) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 516157) (lf 8265060178308352278580) (lf 516157) (lf 516157)) (node (lf 1827031) (lf 9933160468) (lf 1827031) (lf 1827031)) (lf 3522861)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 7526983229984559317008) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 963882476215369804) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 11006902308) (lf 942147) (lf 942147))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 92369177968664) (lf 15772016811) (lf 15772016811)) (node (lf 5436399685) (lf 882795697320525860) (lf 5436399685) (lf 5436399685)) (node (lf 15906726059) (lf 882796795020214310) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605750796) (lf 878297595452440606) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524526737) (lf 7527082316872943042590) (lf 97318524526737) (lf 97318524526737)) (node (lf 1071978771065159878) (lf 135249057988616) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2007269)) (node (node (lf 118208171532435) (lf 864790088998453300) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 819749695819005996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288921) (lf 8707655913298387664908) (lf 6510288921) (lf 6510288921)) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3539277) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 7084324422609508073488) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 85221279006728) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 127555697705016) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 810737552788455440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421184014633310388236) (lf 7895990173451506008088) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047159889) (lf 936849887965347896) (lf 7047159889) (lf 7047159889)) (node (lf 15906676941) (lf 972874285125926960) (lf 15906676941) (lf 15906676941))) (node (node (lf 936845489248239752) (lf 1008893184392585246) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953460881) (lf 1008893184392724510) (lf 12953460881) (lf 12953460881)) (node (lf 1712273) (lf 7674728314962298044424) (lf 1712273) (lf 1712273)) (lf 16577896665)) (node (node (lf 48929945329673) (lf 100066497560630) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 810743596075876398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 101164599672846) (lf 1810587) (lf 1810587)) (lf 3375389))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824421) (lf 7896017190651223769104) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241712) (lf 10403037198) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547813) (lf 127556637229126) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 1008895936393117712) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189349415) (lf 8265006119719660945432) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 1098992668690514000) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958063) (lf 972885280242204740) (lf 1958063) (lf 1958063))) (node (node (lf 5704425477) (lf 810742501865848876) (lf 5704425477) (lf 5704425477)) (node (lf 29140480991253) (lf 819754099502661684) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 972852294893371400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16376496316)) (node (node (lf 972861642219094152) (lf 112155823800387) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416639145) (lf 1008901980485746734) (lf 12416639145) (lf 12416639145)) (node (lf 1843421) (lf 91269397528596) (lf 1843421) (lf 1843421)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 8265105194513416765456) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 1044920335768289302) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 15838740588) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 864774695835664408) (lf 11745222791) (lf 11745222791)) (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 8559955857719852957704) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723101360) (lf 8707908156658962727000) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 30238247673863) (lf 810743593928343587) (lf 30238247673863) (lf 30238247673863)) (node (lf 9002857885867424759972) (lf 123156577386580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 108861046964236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260675)) (node (node (lf 1288081174635470870) (lf 756688309945827344) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516139) (lf 7527136373262611120182) (lf 516139) (lf 516139)) (node (lf 70925010280529) (lf 9076770943156391444500) (lf 70925010280529) (lf 70925010280529)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p29323 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8741aa4235842e08d2103c1e9040d08360f4820c840b07a4102449188fe1242246c47f091915f633f857c9ec701e47b140a78436029a7aec0751eb93d1603e8f449ea711fc7a94f338bc23cca801c4f709214006209840f07710bde0c7802a85b701bc10c826905ee096216ac2d508120b6a7ffc5bd0a493ff632e85868dfb1b7c37e4ffb82d23fce01080cc9fb312042ba83be9faf16e42de85209ebf19647af4f2588a23c923e3c7c7080621a440e4f99899e1422397c72f0f6f3f5c3db4f418b8e16221d4c5fb099e147a12dc21904b609641d482f090872264421469f84ce3d022a6cf3108b9053638585cd029a1532124c2110491029e34f80a6876b01e410c83b51f313d0610c8f409eff08447bf4f41875e3d027b5c6691f9122460a181b7031922360ea8ff28af73e1c04142f38af60bca443c07b1fb1146e28d85cc8afb120403d857d093921e60338886800f001c072486f8bce3daa004c66b0d2a1cbc4468891112e208443787b70c4200240c64527912e21e2291c5230b86149a7fcc6531f011e7e44a879e910b223c4424fdd856a191c2728fdc9fef1f8c18b4f8384223e0a7fac1d71fe7011404b47ed8fda20844444ff18ca63f327f7c0f30131205644e881508053f261088fc89fdb15545b24feb83ae01140494fe984323d027f3c5a503c13f9639c83bc9fc7072c04b449388fe124a7c1c24706321f8e7c187e28f6322543d84fe1872a1cba7afc47f009e3d7a7efc4cf0a4919c610886709fbb1a543564fdb828606327ecc6770fc13d7617b8f5c9ebf13fc24842f38af21732164c4810cea3d7a053c2f30592029c1514fd7904222427eac89710de18827e9c21904b53e467e7863a8ce319c47c84fcd88fe3f327e8c7c10f993f3e26986a29f9b014c2494fcb842219cc1244f638cf23d8a7e4c2e3048d3f1e0ed8279013121de43b87ec9f730e441b3880f1f713f162e185029eff0b94123458789023dfa2c2c5850b82161a7e1c65d1f013c7623f8f1c873b0e747dc4877904221dc3434d91806600bc6c8479590be1e527e0c1d100da025a1dfc67f00e212721dec3bd081a0efa7dfc04302463e727bac20f1ee93ee61088fb89f7b06ac0d4801301e2024a7ddc7e70f47223c3d14fb98cd2019c12448878422050c0da8391049206343f487b5910e1ed21c3c27f01310e0e1c3840707053ede3b58fb59e2607fa7a0c07d1e813ece0cc85f90b053ec629d81ad8be618520d4c1ad003606a27d7ccf11a3a0da46844fad842e013411a4fab887617a42784fa9899e14820a4c14902d11fce44587f28fef20ac3fb4fa78cc208f27d2c0a50199082e20584050bea082a7d1c0f700550976229845504b93e8622883b6844b083c01c82b904493e7e05281029f3b02940684f2d83d23cb42e64f9b84323e66340825c9f2f16e42de851e865f0cbc30cc3ef0135185e30c85b90c2d207e201882b103d2036449880c9e8f11547a34f9587de11a27c9c1ed019d3e461c982489f1f11342344f8d803a18ea7c5c40b082e0b427c4c2190cfa18ea7c3c86d0f1d3e16136867d00de09623ecc7d9112e1e42400c88f10013e0e44a87fc908b224c4224f8188fe3dfe02484929efb10842304003800602fa7bdc20f04493de60368092940f283c503818713f93dde3cd87da8c2317cc308470b8e1617327bac3630c8600f4113480f879a1f8c44a880e81af035c08b81091b85035e6b481111b01034e0a4816a8023034c00880d69ee714c408f4f1f88a63c7a278c4f10c093dc6220817b03fd3dbe30384f188c613ae4338869104d08260f4820888e713ac2d784f088e315bc3c387ce82e717843b1416d82da004c0b9409b88e6101423840998136003c04c4f6d80a6123a3bdc54b0a2a16023bcc00d0ef61de27b5c6071ed31db47b3c89b10c11ef644987bc9ecb194c2464f6384320ebc137825a9ec3190c11247e189021f827afc57509393d7610c867904d6096217ec0a705fa040a7adc35308313d661a583b890233d444084813910e204a7abc47f042e015401544fd8cb213f42464881912a2202636cc6d0b993d567a888749ea7198402a8490905b217c4164f51912e1f623f0c57709391e163c287e0815307b405442f185ea0bc420c4f49845a00aa3c6c7d50c0e1e3443547cb9e921f2a7a7c6cf060d3d3610c825c9e9704041834f49913a21827a3c5fb03d204041054f4584321a0c12e479b911e1e6a7a1c42d08dd1ebe44387ae90f7223c43d4f418d06096a424c89d1091213e3e088628fe322643f8484d90d2213a3c3c78710993cfe2158f349e7b201c44987c29e770a641814f3987da11a279bc21b043a106279ac29905ad3cce21986cd0ec93c8621b8f208f131e243d6811e9e6320943e0c8990f813cbe115842f05a13cb60a682089e570db4412880591322012794c483090a1732793c5470add3c961a58f23853210bc20c4f21868a0e8a78fc1e9032e082278ec65d09253c6e3eb886d912a1f8a414c78d10511dde3bb886d0c411fe644e87f89e3307a41054f1790463c5644e87ca9e27228c3e9c8690fa5226e44e889a9e23226c44e88229e1f10e4210830f08c602cc41381f50f171e2c3e34f0d81663c2e0fa87ab823e119e3e088990f55119623383f708c93c262ea842103e5182e2f4843b03fd182630585ab0c113c1e1e4843708c9) (q (ReplayFast.packedGroup 6 0x3b5a872c5d51dae438e4278604a1c3175476b90df909e181a2e3c5c70b86160a1fdc201058b1f2c30242bf858a0fec15f50db864e436a7a0c5f71e8214a286ec5371fbd3b5e21380b303e9355676b8d55094a3baa86dc24b06094366076849b0a45435e2a385910ab5427e047833d213d43562dc85bd2141434620f830f21a1136e32f823c861316d426d8558860b0c242078304832717dc0c985a50b05434e07986df065a0c1a868c28f0581433e3618502a19b092c865d00106053ec62ef8fb0a1931a9485f43ed87da429a0a7c54b029d431e24d8fa8a18b011404a50c387e211b2860c5df217f10b43b150bd8bbe184a85dc5bb0b0542e67f48522a16f112485ac5ef0ed902a626a80a8a16710b423650b18cb608e2857c2a706d53d3e06c8f4ea15b1c841bf50ab87ce11b219cc3ef067142a632d8236a14f0cec04d4323864611ba852c44d065611ba851c4cf0a05428629f86df01e6149284fc3f30d220a2a84ec7210ec103a626a80e8a1371e0431046b78d821adc31d5099887a1daa234c84d0add0f5e1eb84689b5314fc6d450938866424a060c0c5018200aa074c0e90151425e2e18508a12b196424950938bbe41f2848c6df0605211e3e48846a11f151430b508d84560dfa845c4990c75422619a853d87e2026a0d6c53d0359420e2ef9082a10f177c2f846118b461842842c0750055420e2f98612a10317cc83fc53d0bbe185283ec6c50ec5416e13a905aa0f70f9c04d50798e961d8283ac44b20e941de225842d20eb0f6c236506d885a41b2839c4490ed63c4e7898200a0e3055c0f9506f881e0b4a41ac835114517c62f885a10c2541b6194844d08dd41ae396876aa0d30d8440a5067868a205282ed05d09d1419621185d7017a418e0b081f6a0c30fb419cc3390135417e0778306a0bb20f43e2505b808e025a426c84d11451eee3e087ba846b014411a505982ea415e39383baa0ab092c18043d988960f642364f73816e037418882011ee6414e3d687d0a0a3193c81f504fa006066c04b504d86e20d94163489580b2043404142ff80ea0bfa438c07511291fbe40a87ef058106263c787b110da1e4410882490722050c30e824310e20622408c363044519863308810a09719341b480830fb2089a824c04b02e13c9633080551e49411e425856aa05f013c2474f7f8c8640fa42fc801062d214e2bb888a9023015424945738ae615c42e6416382c6089a28dc6530a351ebe0298f1c8a37013c42f4519907a214a268c2b1062d0f36132902e875b146428d43778cde3dfa1b8c3650c9a089a178c4d10d450b2e1a583ba858f20441e641638f5e058a12dc2cb04b6188c11d823906e20b1c1788419075a095a165c2cb06ee08d2822c68304b1410e03780969ef307447bc504180c640ea81fc03905623dea81ec04704ee3f02124c0670722092281dc09f0212403a42ac84510a940e632f823aa06f0d2c22883baa06b16e42c14507885e3cd2064c0c90a0d40ce0c9814e839f01b40e78096a06309dc023806f205f19e432a8f259fa6096411d8f25047105de0bb877490630c3c5004783808e08d224bc7831062125a816c07101291ebe3d787dc8a1b012404a45078a0e16f4286502b8b72147a17fc2ff205319f47a6489585fe2252813c453077506260a181b50311409638c863a902f1fcc40b50238c0a20744315021853e18ea2e0c5c10b8e149280fc5c50b96148280ec2e70da9406e227846ea033177c3ae50178f823c2280ac3ab0355404e41b87bea00f401c07250118092194c248500f85c62262806c67d0dbe0962805c45304094026138806f0129401e3d1877ca00b09a40378896a00701c44394fbd8ca6124a7ddc6ed0a45328665085cc9ed71ed400643c188260f027b0c5fb040d3c860318f6a9e1b19ec24e4e9586b61dfa384c7570e121d52747c5c10b8e1482354c4d50055149e29386a8913b17d478c489981ca3eec123489785f2225633e82589127224c74a849f1d21224e25984a71d1d223e0d381ab08a617ec78c488b8d061272439c677093921c606f8778829b3ca40a6425b84ce096a434c0731f79219e2138f0c90bf11fc801485d80b23daa42dc05d1f9121661078f608453083c1144223841e088a113c20f044d122e23b848a90570f1479042438422090a123c211048d09161088244892f11e424b47d590561f523e4c82b0f9120d64348834904321a4433478390421e0a3d3c8210f4d1e5e41087968f03217c3c047a590be1e923cec85f0f3920f6445883c9067222c41947ad91161eb2403c893100d207644c881c8eff22643bf483b913220ea41bc89d106d202644e8808899b223c266481b912e206a3bac8950ee91886439862090af21c431045b790ba16da42ac8570b6d214e42c85b6906f214c2db483590b616da40ec8550b6d133641b84cc903720d42664403903a100a40cc8190805205e40d84028eff205c201400d8efe00323bec77d00191dd63ba800c8f031e0400647838f0600321c3c1db070d3f2e0348fca877f12041df425d843209727d3c2171f4d3e1610c8f84844b19241124f6d88fe3db227ec47f09f93d9623f8f648fc301ec3f042fd80ea0bf20a7c1eb029d0a8e10d82a284b3086412c423d842e08f211dc217047508de10b82368473085c11c42578432095a247c47f091d1276240849c86ab) (ReplayFast.packedGroup 6 0x313c1588ca098870c646438c3d187e32141728c96987f14746464319991e05dc6438c6d0632318c37287a5187612d488247a598d60b8c6594319991e321c61f81170822105c180840b186a0b4463685cb0b8a0c644ad82b1015a327463080630a4a03943d287eb0dca32747908ca48633323c6438c3f022e104420b8301187a102c61a82d102ee31b40f581ed188a0c640158c4318b20ac464f84b51949316651c808b1685310e2e585c5188531160f581ed08fe01240154c438dca149261fcc3d191e05dc63685cb03d617140f68c4f09021494621802b009230fa621cc8f0822105c1808c871896310408882e3027622f261fcc4d0dca12d462a4c3d892a323c0bb8c6d226244bc61d84a9093e332261dc049212930e61588c82986f0ac464f4c35991e07b40f5821702ee011c015831903da07ac7ab849f19150c662408c8c84eb0c5c18c8ce3054a0ac422d8e1b197e011c13a91028637448440841779eee31b40bb831b186a172c2e286e50a3d30d661c8cdb0956335218dc177192631b4372831a98631944240869d1f1210542e48fe90e6630a638c871086370c6c7bb8c3d186a30ec6188c3f096630dc1648c28987b44e461782c9187a12dc671876719c130f66678767199930be6178cc7096e3362617c4bb09823312612c73907750c6e6438f771902102c20b81ed03d63d5c168831b2266120410c802b00a600b46128c511892310c2608c53110e311402d81b320963162612c5c50b96149444581ed03d6120410c802b00a63d5c016840b082a309470d8c71056230bc66c81bf187a3d8c1be8cbf06c628ec55380f303363d1261ecc2f19b206fc2e285c918f6160c02d904b0e7a337a617c88718f6016c0d9904b0e8e337a612c88b03da07ac24082190056014c7ab840b082a13046128f45208a09bc1be8c2f194631cc66082b1037a0d8c553819b03c530be20884150592221c1dd4c25911607b40f58f5701e630946538c7719ce0ac42d28a00984b07b40f58f57184a0ac465182c919521d9c6554c258d22289a18dc88b03da07ac24082190056014c243802d184a30d461d910d022e0ac418d8fe90e7230fc614c76718790c6e614826f185e20443ed88010636116c61f4c81a27644b263bcce71fe2221c63b81b3190144ee7bb85cb082e171420881ed03d244bc181913b0a4913462688c9ea27f32c425b8cac8af701742bd8376a273337425b8ccaa25f1b94636512d9eee05dc643841703d6102c0f68c551872336c6598113225a33a425b8cc91eae0b446528285056244bc513512d80ba044c0f581ed05ca0ddc3f38801062e0ac425b8ca51eae33221bcc135145107660f5805106f207640b44f7782ee324c6c8c6f118d930ce0178035189930b67bb80be845b08b425784a5198d08b666184bb19a505de636822d0dce05da613c513184e12f4258912c984f30cc2518c3082ef31b41168c8703d607b489e86591eae05dc6128c2d186a0ac401c8f7f09521f6c619879b0a3a309c88d84d9091905de205841703da07ac89e8f5705a208b464381e9098a130c258913319b231446c88e1b19a2083c1588f7f0a3a3c343eb87df027231a42bb87951172285404f805918f605dc44a422d83d607b411691391eae44f689e84bd0986331289ecc35096a30c289cc22d190e07b40f49139184a30ec6168c3505623dfc08b87db1002442418b8c2705ba44ee09f8102a27307ac0f684c5097a130c2589133198a33646288d9119ba386c668847f05623dfc3ed87df10021e5418b82e519620864429802b18f6014c88e8c70845b321c636822d227212f4258913b226a313289dccb5192e145489a8c9f2276319289ac659226944ee1588f7f0ffe442265ac5cb0b8a16fc2e48ca1196a335a89cc22d190e309461d8c2d196b198c32190fd1efd08b6643841703d610440f68f57196a309461d8c31094630cc28a8c27060e042417381ed03d6085c240802b0a7e14dc5148a4f045a44de05e8a38996b07b40f58f57190e105c20884bd096231346658cc30226198c28a830718ca027c02c82e70a7e403c5148cad04c232d289ac4f5091944a68948c78a26704640898c50a263172c2e2851ea25f147409c512d8a26330a895c69d1f1144a60f581e90aee069a893c659224b13d42485123881616fc3a38760a2431f64041511f822e1384520511d80b606cc041511b813e042405f51199e36089288bcc8d0946324a88ac08b1482045c6474c598e8e3162889d11319a213046695113895612bc66c511188b62d1a887c04719051ffe7a887fea21b443402a8049185944366188047193d442e2f483fa9fb715841c4805b03663f6a87fc1ed03d243fa884c2e702120c5a883c67904b132d62088415096213146618cc71e8a222c34187e10aeb15d41dd4c6d881616fc3b14c6398c60b9c1718cb498c7172c2e285bf0b92318c1728c6ca20b32b41718c64a20707ac0f68239042e18a401551018876118287fc12b020543f67a888750d0d25760f581ed12ba256c0154f258d0601f479250fb817a07d287cc24b07ba0a2235fc3f30d22078c028828a8d6b1ad435f863aa1ef086c10c8300a1eb175483850f38bce175440e50f18d7a1acc31d50ef8e3a1c9431d50ed88a617e40d18208a1d7114c0cb8204840f17e40cc8206a1d317e40cc82088a171b0c28550e78baa))) (q (q (ReplayFast.packedGroup 6 0xa1627d84ff1989038e64a80e30116003c1bc87ff050a33523ffc4b10986334425e8c6319850de6045800f18720de42588285850a12ac66d437999aa313c2618cd10dce32d2142c4b1094a449c66440e3811601fc03e807701c60a141bc81390ffd0de603f808b00fa038c142841100ee105c180800f192a144c8938379196612f4656437986f233a425e8cca86f33e2c63582eb1686076461b84bd1885038e045807700fa01ec02b817700fe32541bc828918d2318c07181d9996e12f465e40e3992a318c6198c6b01c612f461a8cad18f2076442e8c6f0fd61e5488e40e398d630cc62a8c7f19661e94664809f0976038a635cc6b097a3192634c07f011601f41bc828900ee01ec02b800f02ee31b46388c6b098631a2638c07f192a31c484a913c98e3315463f8cb30f4a336c017809f0982038e0718ce50f1e076488e8c7498db31c465e437986f232f46368c71898632ea636cc95097a32dc631c4f51ea50de6045807700fa0de43d28c630986144c630ccb105c631a21bcc411011601dc20b807d060205dc03f8378800f001c0c64c5d82c226d262dc4fb1f25316609181290115315e0818528870b1c841c24c5380d6407a628c2cd2161058e326836902c5313617181b9072222547c38242989719742464c49882e102c0f680cf002201341694c458262010c04a4c4183d607b410c807d005530fe2e585bf03da0044066804f0a052266175866f1131038e108879f10da091c12180e30c3a060c3ba4c3d8bde080261cccbd096232e261ac4bd098a331a4c6c07d20892576412845c8b2f165c0be8c7c90bf02f451847ff82ee102c20885bf0ffe28dc6438c8f193611bc2ff8a2f192241e461a47ff8b8a16fc30a47e39efe0c663ff831684eb0b947fb837682ef022c6438c470212044c62f806b1855022e63681770116105418c81eb03da09d410b804704ee00ac2408505882a141213acc6d02ee022c20a8c8b190e05dc0458c6d082a0c6413a8c4709b2105c208803b19060ac482887db0f36446c62f90ff0a2e14541818271222d09d60458c6d0816105c0bb8275008e0b4437384150632321c2088c47192e1f8c18383030a2a09c428247e3808e320c15890ff18be04241738c5889a31f8c26884a30972334a3f1ccc3199212b466344d189a2335213acc6d01161bc462381ed03d6217c015848118da05dc04584150632321c205841104ea1b9c3f1826d04c611ac4ae8c3718c20ac42518ca492bb30d44b347e3882e104418190ff18c6257405e898c84eb311c0f681eb10be00ac2408c6d02ee022c20a8319190e172c20b840b0b8a104415282d104c630e43f18cc3195a199c0348275082a32b428b903b18c930e62408cb319aa19cc0348c390a2e40ec6354c398902172c20b85c5082209d23f1c481082e1044373830321fe128c6578c6719ae3c843f191089863018c807485f98da05dc0458415190e105c2058411042e086416886e70de20c0c87f8c6312ba262c61b80bd18aa315c62e84a309721d9c6278c531fb2316a20ac6590092449218cc08b02ee321c20b840b08220c6410b821905a2250420a82b110be43fc28b830290bf0864625841121ee31041718944882b085c62480bd0166253c29c88b2863305dc42f84150632022c643910f188e322c1588f7f0fb6200488b85130a2a325c8848c5e90bf07ac0f6802b09020c64282d117191513462508ce4882b324c18ccd91011509d618190ff0a51022e0bb8c6d06321344618808b19b609c442f408b82ee0c6410c8c45186233140f581ed0116011c20a408b98623144643831909a2022c4388c69021219f412c82dd02ee386c7bf87db100209d2045c177063208646228c31198a31442e585bf0a0a321c20b81eb081607b4136826305a230f40458415805612042518cd08117386c65f840b082a01140458c7106fa44541b180b5147530c62e585bf02ee0c6410c8c450a0a321c20b81eb081610540f68c47022e30c4138826d04c60b4461c848100560114045808d06fa30fc25a8c3718de28040ab8a3a987f332465282b1223d30e661c8cc9093e335261cc4a9096a330a618c319201a134242fc8710b961714618852089a305dc18c8219188a321c61c885f04c631cc6268c8702ee0c6410c8c451872217c1318c730816105c16885cb0b7e14142e2851f022e098c10c8c450b9607ac2e281ed03d21204015808b0a4a040c16e84d1223e12d461f4c7398a2331466e8cdb1c364144331864121f9217e61c85cb0b7e05dc18c8219188a1414643841703d6102c0f68c731902314466d91310902411401582dd008e0b4470d8f7f16921f6c05a885e990305dc18c82190b9607ac2e281ed190a011c6404c85990e05dc18c8c3918e6172c2df8219188a141420b840b08220b44898904505ba0c1c626811709a203cc88f44d19992327c26887ff1efd313662a84b5189932060158c778902147a639c2a518ee31cc61e4c77808e440a639c219188a30dc25a8c4398aa30fe1588ca49873172c0bb8319082e171420882710cf209647e983071872147a61ecc510562386a61bcc37189930e6208841520063fbc612c3e10336309261acc9b08b6322218cc177190e105c205841103da07a461a82d10632310c61e83030206041461f8c39188d30fe62c895c987b0c6461e8c3e98c3172c2e285bf0b92) (ReplayFast.packedGroup 6 0x1f1441e86570d4a40840598fb917be3d3c5ed502197622ed480fc0b51e9d405621887210cae403e35e8cc4a01b10c47b9500b99be3c626d0c6c50cad1ac66d081071ba11abe2a681ee8c371ac430d86ae9fef17dc4454fd98e4e3f26367876e9f7302cc21886571ee63ddc3528cd69f4f43bc7d1c29f1f9d3e4e66883a69f1b02cc6bc4f8b8bc23dda7c3c42108b93dde2108cb3074e31545d84f738d8605ca42bc421074d133626688569ecf01ac03981de9eaf074c1044cab995622927a7c52f091211ca79dcc6720b207fa707c5fb0dbe383a791c7c1062a38ce41284629c1f040486e4d91a16e3d3c61e4ce983323142673c5b9212d32d62fb90dc873317bc65a42ef87320bba17bc19505ed339603580948f131e243e84ce38b1e3c9a670c6ff0df21a441a04cdf81fa3e8a66ec4450401336e0f5834d1e45331e07d8cc699b33a8c70783911d99335e8688cd58fe61f12669c07904b133467988462999f065c6284ccd9e2e118a665cf1704013326209840906fd331e07a802a8357082479681aa8e230d3c3884cc586fe0e040288238998725e44be863a99772e8c1e48ab2987f0c545a745cb860632ec18345098b7e172c61f850899833cdc8108418997f10ec21b8b2c997b0c4c18a8b8e997310e465c41ed82ea08fc0f64cbb80ea3f4a06bc0d71af238cc0858dbc997310dc5e64cb7869e106265ac0dd040132ce1d38c20996321ec3ed4c77890631da657c31316b932b614d82f0995720a42304ca988760802653c82908c532960ba81e099470a6c3514ca1830e17b40ff4c9f864e1b6437d4c9d8c76325464bc255077132061a58c80992b1ccc39b863a99271b5c36d863a99230d2c8134c8f8bee1492119c42f064208cc646c29905a51b6636c86dd0c7506260338188989b11147b94261807a412a12dc26104b516be02e8c4c861316bc1844c4186423102619c44f186521762f2885c810b193404241938a96064a645c42d2185321e018911c8a1717842854c858bde41ca641c42520e13206217908c902300f4408414b8296405263fc0631f91133623d84cc903711ec40d4c7d836a3ee263dc42718d9319e2f78c6698c3110c6304c5b8be6316a32bc4310cad31e60388c4490a701ec429489d889e227263ac66d05ce1a5436a4c518bf63142116c65b0459222e03e888a98e701547d34c6f88923c5444d8c6e98e3113c8744c6f8bde319c0ff872702ea160a636c5db21f531ae2ed854d21f531a62ed84611e6243ea633c4490ed531961258fa098c317ac8354c5b899e14d42924c59883e0c5422e4c558bb23b5a629c5ef1e2a226c0ff83950ed50e9e2ed83a698a31154080820c989f1dc4621c5e70c09310612786dd1e7530e62f285d50c091da60d1900a88e311c40ff439991361da41cc8814986f17b40be81fe986b03c409b4c33866611ba617c5fb185703c478c4c278c0a22667b3876a90bb1634793485b88a241523ffc4eb0c0d1e960cb8453076d195e390875e8b9310b422790c28b8b0c0c18380a52109165e366817289a314dc7cc43a7816a07d21d2c6910df50e2e21b830f051e1174201838b05d90b3e037826901290a16023827318a108b602682cf0479089e32b912a83db0e9c1fe83a482ef194c2c340e38a864022042c369044d015e0718c2b02ee015c0358c5880af07b464a87a500e2015c243828509a1015e64a81ed0f4a01c42e585c500ae331c20a852080af32540f681770f4a01bc042806d00e2041402b84150459015e2e285c903da16042088417060232542cb8f5f00ae334442e8c7b0aca2d6a02bc057192a129c25f8c67189e32bc66a809f0dca226466b47a5984e172c2e2808b0ffe3d7c2928c8f191612d425986e519c9165e2cb8cd319a212cc66145978b2e331c2538cc48b2f128424f8cd8845b322c64884a1191905de0f68c95082e1044116808b02ee01c4037806b0602216c2cb87a5185e32f23d2c1ed045a022c0bb841100de105c03583010b2e216c0388c950f4a30be268841510ba12a425f8cd28b2f01c42e285c900da16040f48a2914a6285c04385971405216e116808b192a0a163728071050908b6613822d192907b642d81ed00e2309c0458c951ebe1ffc6178c8b096a323a282c093012a076c14141ed81c630ac2828c3303da172c2e286df0a3d07b60f485cb0b8a07b42908c59020530ce6298505a246141464a4c2fa246324a613c00f0086022a42ecc611975216e0718c2a8fff04c462d478f8082193c7bd42858b9617140358528845b07b406681d98d8e033a071cc9501c60a140ec9123045a449c88941d981c632542e585c503b2022c03b86e50f1d076664a8f5f09020a1462080e3190e01fc20b81eb082207b43ff851500ee147489f8c2f227200ac18182e5042e07644a247ff992a038c37285cb0b8a1e3e2928c950de2038a1bcc01f1f190a16007808b009e038c64a86f1191e12dc645428182c2056450241d98e9a0a02093c7d70f620632071c07f192a105c20880e31ebe076464984b1098612f489e8c35050a330c093800f005a012c0268c2718de327c6658515060e190c6328059021a0de4041857b0f221e3c6568f510f621a0c4458f45044e1f842b0838902a6063463c4379836206cc8944127890232540f68c4118b603546568127054a0b3c3348c65193e216c0198f1b10b1)) (q (ReplayFast.packedGroup 6 0x378a8cbc043019d3ce62278f38a32b0d441dd4f3b9e76208a8c9c6c30eb9458623f848322c2142a8c8c7cd0f8207ba364c5e10d914236361908ca31f05846b55175850645d41444c51843e0dba0f6cc5103da425a8c6cf3d03dd0c8e22683228d931b2438f875ca04b17840b987610d721b2481243d788960f5a896c25107793fce2f086c3099e44b240bc36306b6205c15d404b80963fcc8245177884645da636c3450f8e31b240cc8071031462e3e381eea3130d7c15d5185a30a216a8c3c33b0c3146162098c64a3071b7c86d508ba1161f0a8c0c3270e393fee0258ffaa2ff0d44632517d886e31628bdc7bf0f86205440390aea2f30a9c40a51778f7e1f1440a87f306b145d602384da86b310041ac82ba8203202440a828d18a204040ba8301047e0e7a8b9c2a7080545c61a884189e773c5461e4d919e2a226c79d84131b2145be39c819b1fca2634842508d8dbe42328abc4250bb205840f95155886e11826c8c4491b2132862208ca0a2970a3416b51498f8207ca7c5c7c3100e0daa7c3c32b1f1d3d2e40387ce98ab3cf41b644fd85ae0b4c026903887c7008c00a80ce846313f41f18c551b420d2c218872107aa40541c0837f18ca08c40694c5587c63d1c62a4cbb9fa231ea62ac721229645bc27e843107c636848988761229231546bc83271e962dd465f8f87104a1f047c54c55a29636843908431226245246c7916f09fa45548ab83e91af632ec22d8b35180a3ddc7e88c54a2df0f8c8b6c44d0d1545a60ac8cf0a15711341958f428d1710c485544fda29645a46d0868b175602cc390843122621d8432b8c1709fa306c2448d7ca2d710c484e516987c611346455167883e0af215fc6a5057d45960bd8e0aa2c70e04028837ea2c3009400b80cc98a7110c62987bea2bf17bc22481fea21b112462942cf80860b3a61ec44918790c2e06c830a9e2f3c5c7bb4f4b9e962dd2185d10d0615457636f90dca2b716b42b75159886e117284bc101212d455e56f83151565455661f8b74a2a71b3c06c8304a17342e41825151847e05d41cf51138d12444a655ccab0ed902a614e80a8a29f086c10c83029e2742dc22485ef1e2545361278304a1f71cb43b741a19136068436790b68343110478a889b187a0e6c06c8815051a0c1a0cec1a1033a00aa392c72500f20c021cdc4430bde319c1cd81fe8e4b43ec18343e38e4a0fa41f151158bc21b0c26843e3a22a10c46d0872507c604141a08721229635e48989148a297368408287210862195c3b085010021452605980b5176144561f3872487c744541f18cbca28f21342b551458a96173265dccbb1755402e2fd8f292015450e20f846283f73c543fc81fb05da05d48a0c23f076d44fe3e7908b8f7a071a269c5250a46134c8454fa788a63e9a89ec9e713d600aa79dc5ef08923c5444d8f3aa23b133c29b85250dae4472810d13b073132f665e902117a944ee3e98402a2730a0c145806f1e99414e829811aa26716f42dc867f0a3d44c62f09138a0430c4c1888baa8e4b44c439284310e423684082875f0ec21a942f0801120422eac4be897917621a2c65e80b51af235ec3799133197544e63618764a2631c945ea868b158204146d08b8f016632f42108997132a10c4390875f0ec217847c580110f8235e441286f3226244ce35986bd192a1d42392c4310e421d7c7b986a522661c94810c42701660c441478c5519ab33541604725a2661c84218875f0d4a3dcc6d0844720421f348688724a043368441d9020a26710c47b98da1171e31543df8f1521a21c8421887610ebe36844cb89950b7a16e435e8b190bde112410080d92266429c6625133881a0d3c2358c930dea1492177c4470ff20bba898ccb9179a0f2422e512f80e60692896cf990a06013c7d251298bf208327cfcf9f001e3e92892c4990a3d32ce2fd8f1e98ab109c62a8cb2a2471e2c45151218d221c0a88fccd50575447629b85250db618ec35a865d0a05445e14787c683cf111c78a8398835f079c0ee85a5035d44565ae8311169d444e3408750a21f3cc423047bb8a8e11c62f6847083931eec0e450ff8bb243fa886cfe90a5144160ca8f60a207176421090ff82b207ca87dc6e31fa60c021bac41306ea0b4a657ccaf16e9430e1f390c2a1df005c014816aa1a3113c23650c3813610bc236840d085e1c8432b82cd06fd3ede39381751f6d42c636286faa12f1b7c182508d8a6e1bfa38dc5490e621c6c3884f918d6e3e421c9ce2d0726391a842c5a50b0941ce2518d48a0e3122476f41d983b20b42835c20900e63c6282cccdf040941562dc85bd0a51412e0218092a08b03746dd503b913e31827dac5ed089231840c38fb48d5317ec66f820d0a4a065435450298b4a0792813c06f1fa53ee603790288f7320243dc46c186420a6438e42338d8208ca38ec4550e393c9e2c88f269f4f1ce40d183ba9f1b05ec1d14f778bde3dc230dc0b50c353d2e55183c916d91c965858399171d1a2e2188da10e4a0c5465e8c3f12fa25e47b9868b1eee1a943e2883d20411c961f581051b423ee480680111eee1f1441e86570d4a1c941938f8d20411c9621887210ec216f42dc86570d7a40544ac821d081a104c1a790f10db21a243a886810cfe0c0c37a851e8e3b1b7c7a5468b88621d7c38e87250db2327c3458fa69f7336842188f731eee) (ReplayFast.packedGroup 6 0x34aa3f6c2e70cde091c3f6901c9de73bcc6a38d5f0966355a779cef3098212ec76c4ef39dbe12dc77d4c7989261d6e3ad8d5f094a3b7a3adc4a1095e351a03bc7431f7a01dc73a854f8942396222bc4571dbe127c77d4457892a129c942408ba4ea3a6a03bcfbd0e8601dc7328c790eb501de7de873d0e8601dc7698eef1dee36c432584b30a9e00ec94286f70de21bac75a8ef31dea3f742728efd10f901de816867500e214fc04b900323e21ce439884810e8a1cf4945808b251a03cc28e809b08ae1bfc03b90f08eb739d472c84b31cdd01de03b875b1e6d4a36945853f02754a2e29f86f30dda04a47ff875ca51325244a583c5128d4a1e3a28e46a50b3b642508eec8eef19b43bb528389121562668ccd11e1149ee2c68c38a18b3bbc2be8fe91c220e447524d39a40a426269bc405080e15f444583b69a4b34dc2508d389a47348c2508d249e0b49ec782401b8036431277ec82d091522662f388989d9b386c77e83651d994a06099809aa4ff222c39c8fe8a4fb289c0408a94a4f73c042a78ee2a4f307c493bc84f0c0549d674b84a11d2549ce216875ea4e33f440ff526f99063f4461b524b8e42492a8bbc42d1ee543d635c82f0a16310940f94fa380ea441a7c8cf910a453abe2238c269d573abc25e84b11d551b2e19a90b087bb10cc36542cf87ba45da097c12f059d021601e8084986710ac61947fb884a43d2054c0f901511b863708fa2882f105c02b86a508160b5a1c5c7fb071517168a785c498d7109c63546bf811a1afa936c59f0b322b6a935c443178940ce2109032a4d31ce42bf491f888e247a7b4c5e71ed21812933c59f0b322a7a932c42703e9498e8918f08a4c3169424e525f8032003c06a525d8b2616644f8510f98f62e6a819d10f03e905960b29032a3fb03748fe525b887630da7bec43b1ef949665e28fb517a5495e445852299bb037466e52558bee1602929c019001e0332928c5e90f7e1f0478a8863040204443034f91991e1272765c59f0b3214b457042a185421a8a759cd37094634e2757ceaf094a3aca763cec7094a3b2a14dc63b05363e42927c5e71edd48e62108f6e9ab3350491c8d589a6734cc69684a31a5d493621381f2a49710c43b25205a40a228a44cc8990c0d4926206840506fd491e2f3843d1edd48ee10b923aa48b10f44375233843248ca7c7c4291f1d172e209834b0b95490e55d8f0f155931a62138c68a48314b446751258bee449291fc5e70c0d48f621081f4a477086c16952398946352a91bc5d30ba2304a91ac5d30ba22f5a904caf52412284a919c4810d06222c38d863aa46328242cd8a6ea067152c819522f8ba6174453a522d9ea612347b6865d070548ae9038a6ca45348a456d8595183148a62cd858d15b90dd62178374a44f174c912c5d113c1488e4a083151295309e2f38c26a4431784281521f867a04f290ec21704320a1a90dca1518f6287a90cd217117a0c3c45b5217862a0c4c4ad521598f62c0a909c0c7005548462228b54a0670d34819520f8f8231ea689c6590919045608a920f1b02041c689520f8216043c675520d80e2011c04a520b8f9607fa08acdc31ad2045467642c58bd20b140ff51f5808e339233fc16702ca337a2bcd20323e901de03b867f011612742bc83aca4130c545765207949e0c3c5204b4386222f4a517cb43145d48164108606a3eb2c0c5888311143928be5aa8a2f168d2d0e5a191f4a407480c57e83131429480e1878315142d3a2e75e8d9b05723a2a900c5e9087647fe30387cb040147f6222910a90f319bc43c51fb822615ea517c311145d47e6577830f15d90fee2f4843b07f547d68fa8a2896870c541898b42a3ef0c4c18a8aa4a3eb0c3c51351f3a2ae3f4465051f181e2081a00dc01b001e05c28f7c0f121d5040622a8100a3db31ec7989142a3d7114c61751e982c245ec8ab46e384aa1b8c18251e7889a3d0a7c5c1611f16455a615c5fb089e30aa8f2c34523813e362208f8c86f345041bc863aa3c7196c11e512f804244ba8f0cb6d16ce0f145ba51dfa07208ec32d875e8043008400d810286f30de401281028d971b2c38f875ea3bb2fec566859117f903fe07f8304a0c71094831517f87e60792831c5d920c545de0c8917e902f45dc40b81f6a3b71c4c3ae50fb888643ea1ccc447073147663898c54a3af11446c851d58e72069a8e9c42d2337112c8cd51d1868a31528e7c2eb1d39473620e836ca3970aac1b551bd86a246f28e4c1d10ea9471e20e8462a38b1cc439a86b6a20b337c882802a824314bc09051c382b6435a7c6c7cf101a3e328e0c28f08461dfa7c6c345078e3e328dfc6230cb644e28dec3df18c946ee1e3836c9f6f114412584490bde31947db83b8857b1fc43bf8361057946e66508b808b2f10cc2cb51b7886610628a5c0ab229508be1178282a36b0fcc3488288a367055c0b48de098ab109462a9156a283008c00e810285db10041a1914105d90e8e1e383a2a36310fc8334819884a20628d7c157084a20641b54f3d9e7a320a8d6c3450f8d46ae21281571f16320a8d4c4330d9a13f479951a78d8a13f43af4fff8b723ffa655c43d195546961e3836aa1f717ac87d4f9388423e4a2afc4890abd468e3e09156a3430f2c8878c82a33f085c10c8282a33b169439c8754a3370f6c2354c5582c231528ccc16d02b2)))) (q (q (q (ReplayFast.packedGroup 6 0x153c73246ab894e032424086ab1c7611fc2508e388d57116c355857f90fe12042bf88938972397a43fc47f094212b472746ab88fe1bdc35584a11c5d1aae2408e30894f03242538481094212cc72d44a7890211fc0648e4b094e3922064c0c90d221aaa3c2c9cb0912274211cc6631a5503263148017019208ec6d082388d5711fc72686ab094639c2355c4811cb903262408e5d002e007c045809508fe0324355878502663aec2518eac8d57032400b801f01160254318848308fe224c3558017003e022c04a847f188a04cc378854305aa366c756887f1d79224e0648017003e022c04a8893188a04cc3788e8a9127022c318801f090611fc355c6ab02521bb47c846ab9d6e127c75640c9802e007c04580950c62120c23f80c90d561bc437286c51286224c158895102463e424a8cdb3093e36aa449c48108fe224c70d46ab88fe39c42518e4c81930c3400f808b08fe03243c28c4505aa250c240847f0d56128c66c82b51db91aae74c82b31dfd032635586eb0192127c73340c9802e007c045809508fe3a4476e8ed50566250c06489510a5a423c4ac487f89ca25b23c2c7851daa128c77c47858952127c76d46ab861a1bfc00b801f011614fc04a408b9aa6022c2578e468aff120423f8e4881173524314801708fe022c6a08d590de21bdc37586910cae356c6988d5d0476191c34a8d2700820acc355887f0f0a33ba045c48108fe022c6a490830c52005c2428e831a7a1bc437b86911a96195c11d87490e7a348c692857f0b721d8c85f84331a5e12846a28d431a5934be6a78d2f1a870acc8884d3d890211fc69e84a1095a350a6a5d0831d063524240847f090a1bc434886570eba49cc2dc857f1b621d1469291e10b32254a6a4cd491a953566240847f1ab13a0e92e89fb0b1e27da6a6c0b512d934f669e84b91a99391e23f8481097639226a9c48108fe393472e84a51a29352e240847f1c8e35046a5849f1aa5391e240847f1c8e12ac25b8ed09c8f120423f8ed5094a3ba26d8c481090a49a263bc17d1bad192e22a8f18872717cc63b402d811e2562004c4811cca36c423a801f002e12942508e6f1cea348401687470e9a3a247438e470c961c141c986eb0de2025404b8fc11d0639fc09581b11c12372c03083950ad200221c9ce4704ee09c470f8e2d072601047e58f1b06e13a6e240847f1d3639242548e4e9d37127c25a8e5e9d2f120423f8e59093e39926d7c1591bd535266d7848108fe3522749c4bd20e535266a48d3d094e34fa6a4c4b3094235226d7c4bb1b5d3a3610982150efd141e19085069937326c7374e11816a4172702c481090617ec7024e0b8f8621142ac4e0581e21482701c42908dd37ee21e84609ba7238c11889b49937326c306860f1e5136c623f8e589b5f120423f84c1095e3b3a245c55509152d965b2815915312236037888c820f041c0414d338bea184a2b2ceab1a65158e2b18e050ace398a2b1c5650ac6381a6d3c64919dd340e2ef8d029acf04cc9064d658e9611b26b1c1d71abf04cc04c4d3590ee3c822bacfe90aea222a695c63d0d0d34a639a857e90d315dc0e888689a0f19cc63f8f1b0f1d340e216876099df0acc7bd4cd999b2128c2568daa99b3369c25c8dae98f301bc023826301292d7e3b890988d5b1a5415c86ac945f1dc462784eb22a9203e0ac908b21fd1fb6215833508dd1d6e047921e8e8710ec2f48f6e8d6310c42ef909c8aa717d4227820888af05ec7b883c7227d08a601e864d0451070e03680451fc5022e3ad8d2b1aa100b6348802c80ef31fc88d879b0fcd01564078fca8007000c041402d8d1a19d43a18077002e003c00a808b009200b493f82591fa6154c64a86f10dd60a7c1788f64805b1d0c94380770116014c02481c30e7a1d1402a8383009e00b400786750fda1bdc37886eb05aa1ac422b8a2f1ace358c69a836505662d12517ca2f095e017c7818ebf1c0236d40898260945f3ad47508db123f63bd2358c6eb0de21d0c94381c30e8a12542be851519de078c182853f152a2a5c4ff83110d611fb60e183830aa612542be849d03c61ce454c8a9b1d9a43142608d6706ca34a22a9c5530fda3bbc2558efa8fdb12bc2608eec8aa7357c6ab84a71aa1070e0e18d5f0382340a0e1c1c3037a380222bcd291d3612bc74b408b80ee4a1c3a2873d0e86022c7798045008e1fb4801927f0e721fb42be838308ae28bc5af85531d252d7e2598f031c023a6c86283650aaa2f92517cecd19b22d7a3f6c4571dda3b4c2598eee811701dc94387450e7a1d0c37886f70fda0114021804707060b54517927f011528be03b87ed00861bdc378804705aa1cf43a2804507061d0c0168015002e4a1c517808b811631e4683836306ca380a683cb65168a0acc78245539dbe3b9c6fd83650aa62d9263ccebf1d6a12847584a2f8d1a19d437586f70de24a1c3a2873d200615f428a8731060a14fc287863b01321a8c0d8840f081211ac5178ec31d3a3a34705839120991fb637586f70de24a1c3a1875b0fd901de3a180771f7a3bcc378868d0e8601dc7de8ef30dd61bdc9438c790fdb33bc69585151a0e49fc2be80590fda12ec01a8ea51d7e16bc70847ed9dc63b9474f8eb10d2a1fb2695ced309763bba683cdd50976374a677c6eb0dee35446b18d351aca15f428a86951a0e33bc03087ed24fe) (ReplayFast.packedGroup 6 0x1fec8ab890a8c63112461b414b829610621bcc9f118c2270200fc5c9003e18c431a86370c5214f4195837908221bd4081848120aa42fa48ec42d1f2906be2249020803f4184208853d026618a4014801f085a0f641f88c8b0b9210340d78cc51a59241607983049177007c00b80950d2227da456c48108fe351a208d177020612047cb8411085a1d843a3808a88230eac01688ad1aae0cfc20848ad915a39ac45d86f301161d3404d48bb803e005c208833b067e02544e348ad8d4a040c2408f97217d18366a688ba88d724cc63d891c8823040c38043ab8206420c24084830756183c81543ab82060e4c681842d2106183479484111ac9040e08183739f6200b21aad0b70eda17ac49e42a38a8e05640e9c309106d040e3678911115a241448f810303a6009400b80cf0baa356c69189ca83a7233c46485d31ab5040e36f891f120a22b4488847f0206233c69888d48207244448f8025002e033c4568481003e074c0818fd701ae1ba485f41d3889e17ec104808b0546074c85942a3923e24142f388ad0902007c01282a30baa42ac0818fd7217e1ba423542a3889e07a431a80290c6e00943f6842d21563d0c23682a30dd217ec20c927304120dcc1d58354923f22b470289110bce241448f894d0ee2268419f85d508d710b48cd90ef1aaa35841f38d1d081a11aa6b0c60310c2218c78a87c11ac2242c8ab88f69ac31fec4928f71133526862ea89cb0116162c480858113a226844448da1017a259a4c4c44f1e8525364828988925f03bc3b4491f922224bc3b89227123d24be456890512221b3c49780d90d561d6c4a64d5d934211fc69681611bf124be2ea892f1e2a218448285e70c0635562c5808a925f175448f88ad1c0a355461e853d125d247e4568e050dbe24142f386cf240a42dc48f876c929b489c4a68d5b8ee24912482c8ad1ab2381448289110d9e14b4499808b0892162c9128f689ab324446ab4905922224146abc533248126f66a48531139524166aa8771115a24442408029003e11fc6ab853d0a5a24148e990ef12da26f47028933034a05ec6ec849f1bb5355e29689ca9aab1dc419f833d129915fe1f2857e9a8f3b6477684a51aad262673788ad9a8e1754456852b0d9e49144c4886e9aa710ac83787ec9aa3110c4374d4f8baa272c4e88901016a352e2cd8888915b351c37386570a56022c2f38771115935263b888c8915b22b44d04d478dde1b9c04d92730e96022a69fcd471a7e35426a2c0d91e25192e077864a9313111c36f89889a8702ac09d4d4182b235aa69fc4a31ac134be21c84629a4702d46c04cc382b238024fdc5d50b0127de74d848108fe392c72d84a31cd11d0e2ea84210e8527ae93b915693b7061c3dd400988fe002472c49c7890211fc4e38d55094612c469f49c7890211fc7678e931dd5072687f8159039126d63898846932f20f4432497d89d611824acc0bd1b1d24460e7859722c1238e2ea8866915b162c2ea860310c61f048ab89d08f97056c22b45818c06213c3fd455f8f96180a285c181101d12160ab81c68147120424285a50bf21602016c55f11c6374c0518911005a120c23f8d23084a276c21e83cb132e20943e081ef074e02ac28589ea8abf157c00b8029004a007c0e7913d0146211c4be80d5017a00b4014801708fe27dc0b584891ae5211e21986c50ebd157e69189db005a108400b8029004a007c0e7913d0bb607cc3e188450146244438989f70b3a157a34dc43320f9073e2a185e10f4d028e014801f002e009405189b51ba610c46d08f7312fa27dc69185d9227a276c63d8847039d028e04580a313ee16944fd85470b161c4c0168d2f099b455c423855a814727dc212802d1a5e07cc3e088250f8621143df884911361f2469189db087a22b423a81cf132e0f0c1e28959138e1a448ce875113f63a0c39385470ab615642f5876f0e2a1c5c1ae84890b6e15ac33688150d36028c26649979a46276c4cb845c839f00b4241847f039e162c2d289fb0a8e156424489eb0d86150c9104997861a348c4ed86350c6218a400b8637004a238c1898c59132e330c14c859708661b1406782d69a7731747638d3a9a7b0cfc83d4d318912392a697c5d913ed34b6014801702e1349e1a58d1c9a4b1b1485f4d239a46026c19d89589a470fbc4ac4c8d8d8a3232662c72119892786227868a805b00b44f04d1d8e4233be218838098bb3acc25884bd1d8900b6691802d090211fc4ac8c5d1c92343c25886911c9d31764fb855519de1c8462e4d17894a345a677c48108fe34746778e609a4727dc0b08dd299df129472a4cd99e6207ca5afc53f1cdd00262408e650012128c73d49e193ee0564488496d93c2056448245519cea39642a88df692a3497430249438a62181a449c5e716bd22260ac92788f4f120c23f90ce894f09dc11d40c9863a3cfa045c0c9094e022c00f80170f4e0fc494090a701291e9e00f801701260ce404b40c9a10603222c0c1990b0103260e780c913b616644e846ab867e14f22bfc33f0135153e44487a701c9073e064808b0902007c00b847f094e1aac04a81330afe073c2a7887f094238ec22d8e3090ff38e422d8e2e839f022c00f8017039e025406484810e8a15142c28e828d57032404584810d5609fc43f84a1112521fe240847f1c9e12b472446ab8d56153e064848108fe)) (q (ReplayFast.packedGroup 6 0x1c9c39c889312ea22842ca878722b63aba3bec45122821bcc6e34729864e38521d1c3450745154e2de86a288db0f148e8407b84963d62039c07300f63f5a183c3070e520c020a5c307229e1df2053c44f0bea41ac2a9889d03d210b48608f4308da029c0a5499184c6409a1e9c34b07a60e024c2c5db016a40ca4b6c5db02b2073c24487c50f8620f442284e90b6a15624b3c439061e47b24a9c43b0626333466e4951853e43d249ec5391f3124e62998608926705f42ca82c4925303c47b0420588aa03bc1024925890e157248bc5950c0914d629a8614833f152c0cf85829223165461c49018baa313a47bc0b319aa439a476c42101663c8c93248cf887a450a36ac771119d028614c8c37063e0c0479a80a105a1153e2a786d491cf108466c894c91b73c5430548d5a27e07fa467c43d184d13362ec816109991c3e33a870f0c75232639c819b210922ee15a80be8c5f01ac0918fea8c5b18b41ea834b0c5e188c382467b8d3a19ec31d410780b200bc08344678236119c0fa48af8ba21812456c6910e0122ae2f784491e2a226c61e876d01b21b3c62d429b8bd2482c301400980120a6a33fc0090cfd0676004819c9153002488242f780120bda442c0092389220e00490249037002488e46a980121aa2269c00909a51f8e0048c928f4f002482c47858012337a3bec009198d1dde0048cc08b8b00242e24729801244aa113c009044d1ade00486b68e0b002464e46d980121b6235ac009193d1a5e0048c948d2b0024878465b80121ad2060c009018119160048f888c77002431d402b801200aa31fc4790eed17ce19683048a3f04ac672405180a20f3212fc25f1e4909ce1398d66894f011c253448380de09a47fa44818cc63d54695447f85722d1223ac3c522a911ae5cb80bd17e5104613c8d5e86f304c482543738212040a1aac6df0dfd0b8621d84210baa07d43e092511c65073e0ac81f0830b002416b82d3014a3d22081c2b10fc5030e00480c32425036e0ab8b64816302c406d8b7f0b2a2df206dc59b0b222e02058ca9f15461634550402da45200b2050c0090cb644aa045c6f10ebd00b660d8c1d0b222b7a014c0bd231d00961e99036802f0f0c8eb4009804a028400488630f82005c49c81cf22ae11ac6d08924802f028400b85f3005a0024430843d1e2a179c01440098012022c2d2858b0be600b400b87710bce254430485cf244e14ac3d340a18be600b46ac8009011616942c585f3005a005c3b880250c122184431889b1086224c39380a1127224f42e8854718c224a41f080b10be600b400b87710a6e22ec45640b1926612242ab8713004a245c051c6910ea102862f9802d002e1dc4045858b0c12218444d8f150012169421e85e70402182c06c80a10732036c05885d1014502c600b85f3005a002404585a50ee2040c1bc899121b6254a051c06101b217cc01680170ee20094004808b0b4a10f42c5860910c2226c1aa88930cd6218c421883b0bce040c2408475014622ac291853713ca12240c2883709ce13a40a3869501621b54442877c830b19ac2da86970ab2155c36a81430e0a220c7ea87790c8a00dc23940a38be600b400b8771004a002404585a5087a162c304886111360d54449866b0bce120423f85470ad2408c34b86d51106206c2448ed28143022c2c585f3005a005c3b8860910c210f478a80250bce0804305806101b2226c1aa88930cd6219441988631086040c24084751152235446d85d10a8e1ca40c285690a46408c29b86970142233c24484c7099215642ab863f0062426a014c411040100961b98103090612042fd851f0a56002478f8f470146005c3b885d50bce005c21e860708422184431886b1ede226c3e0882906f2455c7848dfb02a20f0c6ad80251a3a0d0c40a82e1132631844c24025935e31844cd401f81de43aa00bc0090116005c2d3802c802f007c014801708fe009448889cb0f0a14b44578da112ce035405e8da8915f007c48889cb0a5a27443c280290a7e3572014c911003e232400b8025019e272c05a801f08fe1e146be4009803e002401485f3005a352448885e70ee226f46a745f38be6177c794861508161d8c35286f500ad00a6014802d2106326c014802d020625b2275c5d5189e13ac4a64635816a35aa014c01f0052005c0b58635120227440ac8df68c6b3554014801702d6175400485e7189e218c43587c1105218d44a683c3135a22bc47b90e50e420e0c476822b11cd26b61e1842121fe0f244d68d271381322e80b8862986f0a6418f830693ef10744fb47ff88c2174c3ff49f7879611824f8c1592499271e22a905e9343213c62749739052114488083c31b21183e1fd8fab05ce3da21c9c5f90c95002600f84810052005c23f816b001224044e881591bca379c3c2849f0a8637a2004c393005a1dc40044393811606b4081860f072525b6295839280133a5c004494d884237ea4a1cf5721a1247e6e891cf1d8122267158e8105d63722314c53f1f2d104606c81030902104211dc44f0fd9007e00f83350c32007c19a8629002e026c1f3823b0d8a354a306c5e71285104629f852287570cec1eb401f875600b48bb801f129a10442958d550bce175430188630f82247c476860d111225ca4a6c53f0821247e2138c7b12da07ca194c32923a5242e21390fe8c6f1f04431923e8c6b) (ReplayFast.packedGroup 6 0x85c1f390ac82e3186c227817112260fbc30d844f02e2429c489417182e2186c226862b12b614f4225844d13062604478817b0efa1f348af477d889611344c183c7068a108c402815706d918ae3be87c10c36112c3d2853d003a1f0431589b122ae27ca315c7c10c3610d431587a923ca26a23d4c5d10c7227c447947a59332455c4df477d8bde186c22588630a7a00743be89c311f226fc2e8859b22ee180c29689ba8efb186c21a87cd0a7a3ddc47988e90c72241a3bbc5e919b91d660bd8e088e531b3c48f82e705ca373a326c7c720c905c638980150046186c20287610bc203542e7844d0896113c21a862b004e00540b8864d124226644d180bd24ca1efc78a853d1eee23ca338c345222d1936211864d131e26fc4ee828f18d9193621182170c9a260c4dd828f20ca02f40b087bf20d235b2326c423042e0d1431c898b22ae058405e87bf1ada45e46b74639868a108c319c28f102a1efc8ab462b8c36112c227895f123225844b791570f7e3c547bb853d11d1186e10d821d085a10642df90c900ad15f6302884f24c913360ab8de10566377224ec0ef060110a6366843324750f3e2a384cc877f166c6d743b783d2113c1df43a382c223ca1bece011bfe1d9c6fe41d98856005410d821700460cd40ec923a834f32948af416f8e5a0e8a00ed0812106169c0138015003a024c0d386330b421274315849302de085c1be88f302c20eda1bec21706fa056c1dbc3b71bce12946f243b799f233dc67984a319fe1d343a38cf506ca34021bec8bf010245a20d3d083004e168400a85a702de177c00e8217120e26a40d38935014e27341e581ad012623440408faf0e9634320d3c9ed120e007401385df03f205f40d381ad120e005400e809311a20204682437b802a008c066859707c5090e348919e83f7066c7f241498efe257208dc4252341024600a8027043a085c0b5837c80ab0c846464001843a085c1e780550e260004218837e800308641e7821d06f6090c0a4807f012200040828015003a257c08d87a50125046e10c821b1242046c0fd83b701b20c9c18043b7a0a630f20fdc21904360c34848411b924208744c08429051e1114188811b03f61ea21bdc243029201fc02a8713079e000410b844b08a61144924899d124210a44c0895f062a414c1cc4243820a085c00083cf00aa090c6ba83651af50a1e348875682930f3c04882170432052202ac3cf0122086410b805502931a44143405580020f3c2be8149020a101410c8015003a008c04983b700aa0ef40f0873d0f5e072c7b980d08397360c6c284b91af901560828015003a024c0d8838900020f3c0a4845308a21014319821d042e072c0cd837d093a0dec1218d7b1ad635fc6ba836300a90dee08291410432085c7108e131b760dec6ef43b78432005439f8f7907790dee1b18428829315f41e780910002041410c801504360874011838907720edc0668c47083235ec10b8d75002a1cfc39e8d83243a36141638d6b06f6072c0a442c786c63dd40e082c68afb041400a8023000203346c54429924203744c043cf87be0242164d21905c6261a048c9410002086c10e82c9188e02444a5844b085a1062048c00101220b246bd8c47020a18cc3158639043a116418a8d79068211443bb8431042e35d400a8027128e0d8c0b88d6a812300041648105002a00741f0809111ca020467542c9820a090e00a802301990006059894107be000408282c912b6090c2298919228203746df42438432000471082171c2e08741c483b9076e0f3c3eb886d04850f3e01c8f7b10b2193471f873d1c850b2610b80011c2e00e410c8e2119122504319862b0c7208741c4845118ca1ddc1dc82430fca3d441128f7b1c8219343ac8e4284873f2c2be8e3a80030f0c05989410002090c228821904360c9c8cf86e50605090e05983c304320874121891903d2114c3d283b9076e23a40ba82c9077e258a164c95b0796257c44e86b112f1090e059895b0786041410c801d004e08740fc80dd2282090c47482c912c60f2c4af8993076e47541dc42c991d2317c00a802708963cdc214816912be055c6db42438166256c06e810503f2450462f80010d4a25041e180ab04861ce4164896308960efe2168f368593041490c8dbd0dea1bcc6e181151b8a0efc2548dc0848704140fc914112b6037410c821d07720ef42258963243236f43be91c92439000605983c3020a086410e821705921e9448c8001077211444ad914101ba371c6dc82250fb621ec30d400181660f0c10c821d05921e9448c873912ea17b43938105042e00047098e29044a1f74409824312b64504822424384320f0c10e87a5123206c44a0821b0712114463283cf02ea10ec0ff87d311463f24193830280030f0c10e80b30712086416487a5003a18cc39c849d0ce20b7448c81b1042e1ca47e582450486386433480011cbe413439e8e608e532504315801507121f943f48f5110260f3c39482250f1e124c7284729878608747db821708b61ca2338c919020a085c4ad914101ba371c6e08db922323f2a164c0b312820f0c0828219002a007410b838911d2024c14380811a32342468582250fae21b47e58d1110e643b4338857d059234140dd8d148ce3246410c8d0b078608741dc8d1f08a219c44ad914101c233b24c9c2170e42492244ec7710bce))) (q (q (ReplayFast.packedGroup 6 0x18c6e4804100d2347c01c8e63193204140688e6d022e363402182451b4e1e3c73e82a51f3a140427984b5096639e47398573200509160318dc90072398c3eb886d048a09fe28e8e80848b034473680631b9201a468f80391cc619bc1728377048a12cc03383891ce621a470340d180c6372403bc0390a2a398a031c0410072398c0348d1f00e20c3410f823f00c6145c6c6804300ee04140888e6d0a263a041bb87e51ea2369c73e86f11cf2141425c8e7280ef0b8c02080d11cda12d473c827f00ee0c643c74077856601da13fc0691a3e018c17180d9061a08fc74083050cde3e0c7d88e8908b61dc4722827f16b903460348d1f0a2e363402180630072398c28981311d0219bc1bb87e51ea2369c3c78e7d054a13ec068809d1861145e031864f0072398c15890510212027c3eb839d10da13841bb851680d300cc034857b1cad145e28b8e8080d3017401c8e6300d239e43f583771e423a0428e8dc88fd700cc3f28f511efe369c6c68f5f1cf901a601c8e630ca619dc02e80691b92145428e8e6d1d02046426083771ce61fac7e687e10f2a37d46438e0680d324d473984c100d239b249ac0391cc619dc01987e11c0e16bc3a68e448af700e4731857b1b4e39f425e8e790de224c625b8e6c8ce712ec3a68e728af701743eb886d06ee3a0425b85178a2639b2034c0391cc614546e4851b1b1a01a41c3c5131d0101a63379040807324c401c8d1f006612ac25284af1cda395c739851b1fe236346fa81130e9a347c72281bd0dd615ec7404039926219cc03489351cae010424f84a11cda39cc01c83871c8a145c3f283719ea20dc43a38e848a2f0ddc63f8e810a2e372249acff9126339e4339830d043e08fc25884a9094612b468f8e6d1cae39cc01c8931009214147bf806b0fae37244368c7e926339e46c684a31cae13de27b902e82573c846e440778dca39f201cc673026204ac6c68dc9056200e463f80771a0e1f9426c8e571ea2404442c8e7884b701bc023825a92571ccc1a983ba8c930c8479a436786ce06f454c44e382860e540da818c863f138c324822519621ab2050c451063e43dc050488d8ff6213c488425382a207da050c45105320c041298433014203040f59170814310cc2288299082e3d6c050470f884213c20dbc4211046209478a87c10c1606dc0f941ad8b7a06b20e7c5d9039d122e01f848a8cab17a4626439788620e5a1b4c21d0e1d07ee1f081fa833f17e40cf426d84da2232114c3690451129e32a84a68d771aec6564817884e47a215ec42305790ff62138816835741ac0d542ed87fa0bb2382c1e920151946228870489a717dc26940098fc600222e5c40d0b950fe632891be86b30fe41ac491986763e5247cc3e1233923ce2678539191d22762fb915c902725f4302474388764842214c30d085207f621981fc8c6f10146174429885225021d1c3a32201086e10c821b06060c043678d4488530c3404843b7987a0b9c85b412d843238b410b8e1f05ca0bac71b8dcb066e0cf40948125025a34846c78e6f0986250473d82b90de639fa1cec039185a3dea1cbc21d042e42b21c5c99d002a009c8d988fc86f7019c1bb8e81073a39da164c5db20650ade2c687ba855f1c4c23642a7878a0d148e641fd8d8a48ea0ecc421087617a43a184630216332a000c1d9003a041400a821b043a085c01182b700aa0334164838b113a311c0008d79064e0dec2188419086a115447c8531126227243b882e08003085c08280150046033444e8d75043235dc00083b7062a0acc15382af139226dc6c383a70a62179c22187bf1b023c5440a88f31e8e0e5c06c81fd12550ede4b489630bb614c442b87710c6d0e2e15b821700aa041400a8023019a44521bdc217020a005401180cd1aea00044a589411292251c94484210baa10dc1a287e922f90b260828015004603344eb8979062a02cc6bc832712ad01562198054856f04141bd81d9003a0edc1c591150002041410c889d102635dc16482b713ae08c44bc89c3087a26c41e28c6a856f041410c8d77059235e410b8d750a62174c48c8d810dde1bd46c48d8705d60adc308898687170edc00081d9003a44542148813071626544c38983242e10dc48fc77123d9204e48f89e68f13107c308438b8622176c2138c7b10ce1f043c58531104a275c1c589c2885322744bc895b12d2258c29883130f56215a1f1c015004603341f1833108510ede10d821708661b1416c41d9803a041400a8023076e45dc855914103b2033c0b8889d061a0cec6b4881312ae25143c489129243108466847898a621e22308c43d0c21247e4b489c913161dc42ea8f0e9233258c21e87711f25241e21283a691f3255c4a58941129e107c2e986118ee2493a2d1c5a30c22066410385150b0923ce37386f506090076358801c8f131ddc06e878891e30f848b748e98842176c0f948d18b1a0b1245fc59318710b4616c86f505a1227605980b512d121ee19b813a9027262c49880dd119501ee1e8807a8fd3208c41288150f820aac93243a390463c5444d87a881230244121c3f30485024600a8027012205a41d18df681230fa421880908fbb17a47b847af861e11723d4cc3d22a642da24ec2190436115424e47a58bce1db23bec59b115d18ae3c59172874718ac1d189068c5705640ab89a882e3186c0b88405043a) (ReplayFast.packedGroup 6 0x39cc3a38e8500b715540b1405180de3114021806f0cf2409c01e8e6d00a2016c7319003012e0f847f3405b8006127c72b40518086000c72b8679204e01bc827849f1cc500f601e8051000619cc72b405184da347a024c0491cd900f60018e57007a347c498803d1a3e01444c6805b1cc501463788e7d1c8a000c72b8c9900b6398c03e8fe900a2114470e84bb1ce6221c2ba8747206e101c20983511d0a41241b28d8d05b211fa02ec6f71c69016e00184a51cad014e28a84a51cc5012600184b71cad00f60e1806f220e19e48138451206e0eec022821900de19e481383510056104c804904901d100c613e82771c6a00e470e40038006014c7b686c90925000e031803d006239140018e791bea190c87e8f74807b00c4722806500be38d40018e791bea326433386690cc6398c7158e8104be214c445900505f2387470385611a3e3d147ba805b0366050c1c481268063017c71a80031cf200c433380671cc500c6032805f1c6a000c73c8c99007a38ac13380491a3e017470e825f0061012602481db20850176032805d0e963a1202ec05f1c6a00f4715826700ca000c73c8df5010a1f5c3d8805d1a3e0124034405d84ce12c4731869f1fd2222c7ed8e06807b198470e806500be38d40018e79007a347c024827900d100f60018e79047e017425884c31cc639b401e804f0a26363403b87d710da01b41234077844a44d473e403da24e39f401e82b909ee363201ec0031cf237d401e823f10b21f5c43682470a2601b628a888880d3076c04b8d5f00e201a47364065800639e47398065098a347a033c6690cc638ac740807d04ce225a032ce7300ca3874024805f1c6a000c73c8df5095a12fc7318e6d00e2105409985131cfa025474082791c8a12047ba40659ce6017c71a80031cf212b425f8e6304e639b202fc06300be37240018df5007a019468f8e790962398c26185151cd9019673c80671ea221d403680650106398a032ce7d1cf21474032406d8cb2105473684a90b0e398a033cf7f10b2369c6c682a51cfa13fc7df405f8cc2387401c8e2b000639e46fa803d00be0b741738e8100ce39f46d38f5110ea01dc68f810d00d901de6fa803d000639e47c28fb91c8a0e240418e6300ee3ff47038e85036a4132041c6430cce1a1a03bce45000639e46fa8853058e39ca036c0031cf2198470e8df5007a369c3ef8795007238ac64384b1098a381c73188531ce5019e3308e1d007238ac0018e791bea00f402f82e71d0219f416e8643061a19647af8d8d0212027c7bf82b1073a1f7c26c87950922003c02482591e9a347c1458c87075e381a02fc3731b1a3d7c02f8e7d1cc6369c15987db1ea2200443a8317022239b4289806584723a0202fc6670c863d7c73e90fd1b4d00c62588e62800737d40018dc900ca38d402f8e63006238ac01c8062806305dc68f810d006201647de8661009e38746c682b1013e01b407282dd131a09bc722806710221f6444a406d80621e843d18f510f26088c0ab810680bf019471a80031b92194c6fa806d1cda146c6c68037010638ac03b901109223d4c68f800f1c3a040c02f8e7280ef146c6c6809f0212136427a80771cf9020e28d8d8d013e042401c8e1d18c63d4c73e84d900ef22ec3cc88810dd631d4740406d8ca63e042558d1e80cb000c37b80650226347a032c0651bea000c6e486f71cda01b403f80771cc61d3444386f30e8e39140ee8e850cae0d9a03bc4951f7501b6087803100b209ec1358e451c56019c04181891c0e221c0684065800637246fa8e7300ee347c0bb804904fa40443768e631d0211e4032866d0226146c07181331b1a38ac04a8037013e08440368e070ac6050c24b411382ee3eea03bce730dee1304736400380ee000c031c6611c39000e6fa80631c563d7471a80031cda146c28a8d8d1cc6040c739805f1a3e09c4024851e80bf0ac401e8113037e017c13080831d0a1e447a888110e923912081c2b1007a3fe468f811300be04941378e4500ce0c6a001cdf500c638ac7ae8e35007a194c0818e731ff2347c08c812504de39140338363091a124c26c804f1b1a0ac411187db0fbe1e6c3ca8002824b3fe468f86791fa61d1c3a683891d0a3914033904c8207018c71581030982347c138850c82073d742958ff9027e013c7de40d18956398a031c0391c6a018c37b8e6c80ef194c007849280d71bcc73e4067837a3fc46fa4063807238d40318e7900ce347c25584c11cc639cc28e8873110e3fc43a68e810ac2381c6fa88791c89019e035812904fa1432031c0391c6a018c6c6804f024a130c68f806b097e025473982791f863de431780671c89018e03184c31a3d018e03180698952398a033ce851c0e31f46fa40638a3a3a0418f8c3b1cf900e601c8e6300d2347c0318e5702ee39e403b8dc90a3a3a041728067020a048c0818d8c80cf018c72b80691a3e00e473180671cda05dc73c804900e20c3410f823f0a0a12fc739407780d2347c01c8e6300c6395c0bb8e7900ce39b41718f2106e604443f38d8d10023d7c18b82b31cf9019e0348d1f0072398c0318e5702ee39e4334864300ee34d46e4406380c60344736406380c6372401c8e6304fe09140318dc90072398c0348d1f193212d42598e791ce619dc80187e10ae2381c1d6806704ea0a9415982b11cfa36342808fbe848b)) (q (ReplayFast.packedGroup 6 0x1f6000878480ef000435b406f80021942036c0010db101ae00086b480bf000434b405d80021a52029c0010cb500ae00080c0804f000431d4023800200aa00ec5e12325005620e86108003014c035800100a6024402f800100ba007400a8027043a085c011843102d60e12011c015004e05a4011806d02ae1dc4486406d8ee226c2011c05303fa085c6f08ddd004635ac158877112f1008e02981fd002a008c06a80cd0d86150c890405f80ba014c00a8027042e008c47e81fd12c6017c1c58169133a01b40ab8ddd1bde0ac436180d51ad5017e02981fd11fa0054013802308623dcc0b589cd01aa017c6a0406d91fa014c00a8027042e05a4266899c80d31fa422e405d8002014c121400180a601a403781fd00da38dc00088b300d2252c037805d0bea41fa034c05300d201be029806f00d6252a037c91300a6086410e845900de108403b8429061e0a944a283a304360f0c2289015251101de48985ef084201bc21d80530432118c4118f15113630f43d4876d01b21ca44a2406f803a0172036c9411296014c911830f116612744a2406b83fa05c2034c44f0c35019e1f5901480bb1dc44ab405380ba014c19e833f1f62255c3b8894a80cb02f466b8c7a80c7050c01b801280bf258c05e89c880bb014c19f8337067a0cb418689451282252c21c841f00be0174411845f078647ac1cb928880bb017c2fd8053067a0cb44a2833712820a3c19f894b083e017429f830d1136018c4a482ef18c21b3c4aa90dd0a4a47c44a781ad11ca255c2cf83c90ba628ba031c05f23d6014a02fc053067a244c19f894b065a251421c833712820c3409691431046226c85a405d80ba014c07880d9067e0cdc19e832d061a250448987431e76450a02ec053067e0cf44a5405b8bf63f7a02cc5f50a69014e000830d00a60c9c19d8331116e000446288bd08720f8c7d8911511be247c4654053800222ca028c455236d012621e8c6a8083093407f403f8bc21d9201ec7010d3a1c0a01dc0fb01ea00ac0ce91bc806b1a4419380318512011c141402587660ec420c401380c2027c8034003806239e40018e57096a39b42518e630076190443b80311cf2000c72b84bd1a3e12d473684a31cc6004c70e82731c6a011c2898071097239cc01a85771c0e0dec715868318f2098c28a8991131a025c01280a10f0500d60188e790006395c25a8e6d0946398c4458e2b0a2a04aa009c03f1c8a000c72b80311cf212d473684a31cc600ec25c8e73097a347c23b8c99041e010400981d103ae381c6fa81431eea1f5c43682491c56222c01a85150a1e38d46e48573007a01846c68775008604c427c809d019d004e01f8e450006395c0188e79096a39b42518e63007612f468f8071097239cc1bc8d8d007a38d401a81331c563fac0498df500263dd43eb886d0492381c2bb8515111d00f60188e790006395c25a8e6d0946398c2898e810c8200f201fc0311cf2000c72b84bd1a3e12d473684a31cc6144c7408071097239cc32081db08220de471a8d8d20b6387401ed03f05621f6c40091090a2a372201dc0311cf2198c1c3403986a2053a01ac12f04d2263405482f505ba3fa41c4868305b63724445856100de08640188e79090615dc6fa8e070286018401a8e450aea06d41a8818d00561ecc0238f511eea387201ac12f1b1a027c0018e57007611dc64c825b1f8e3874082820f200d00c601880351a3e000c72b803f1ce612cc2508e6d1cc600e470e853f241900e601880031cae00fc73984b31cda00f4715803900b900c601a8d1f007a00c4715403f806a347c01f8e1d008e012473180710cee498404b40498e9a00fc70e80031cae125424f8e6d007a00d468f80470a3e1bac4448e2b1c8a40f47038391077a129c5a9830520aa0a14925403f8e9a391401a8d1f007a38ac0018e57043e00e471a803f1cc6127c73687471ac63a141c18df506ca3fb201fc0031cae010401a8d1f00e2221c7fa87471c0e37d474281b50286016a01ac0031cae00d43398e44806b000c72b8035007a38ac25284bb096e398c7398e6d110e145437b8e071c6a16bc6e4403d8006395c01e827104ca09ac1378d1f1c3a38d47228035094a12ec25b8e631ce639b444385151c0e37240dc889506e21e4201ec04900ba00f402480511a3e000c72b810d00a6372201ec0490dee017c0288d1f0006395c01e8df5007e38d40318dc900b220bc3cb889480b3012402c86f11cf901660288d1f00c6372402c805f007a37d40018e571932191c25d8e730e8e3a14245826109ca129470e8d8d1cc6013403e83cc80c701240288d1f0006014c72b404980a2012468f405f80a2347c01e8df5037a06cc7228f631c0d01460018e57007a37d401f8c99206238740288d8d00be372404f80631cda138408580651c6a40147408067017e0ae4035406789c2193c3ce887d0d5a01aa032cdc91b1a39b408580031cae138404f864f05620e72031c0031cae00fc3788e7d09ca0ae437b8e352236018c3ce8e6310fa144c7ee8e8080c70ae40018e5709ca00fc88d84a10f3a39cc3ef874704523a1202fc0511b1a000c72b8c9920623874327806f220e19e4813803d1bea3d744388e351d02017c73685150de2398c73e84e51fba128443e8e73105a1d1c2458e8480bf000c72b803f093e398c8018fef0362066c70381430966) (ReplayFast.packedGroup 6 0x1ac452f4133866a466a086cf6b112102362198597091a344c32e875e8017162c0fe4005821a11f423d808d21e6227c2f381330f9217540b5815103e60fdc3b58727216200140b183f12046162c41b88410ea61c4c390800b135505ae002816307e202342f3810d0baa11f423d90f32046162c3e685c9034e085a0b1c10d08fa11ec04685e702c6175481185991211058e04685d508fa11ec08685e70b3e408a002c08d0bce04342ea847d08f6408c00281dd011a179c08685d508fa11ec87988630c0e14ac811858b104a227c210843d11261184231876d0e4e0f0c18686cf025b1d4c3aa86ff0e320316344805c800b02342f3810d0baa11f423d90f310c6181c09987c9104a06c4062816b084210f491e8463000a045c0b188b0800b023423e847b21e6227c44985d5021a179c8118421031200143db812c82c7058c23e847b011a43cc44f810d087a1754412842108c6224c23081330f9248f449383c5071e2454491881f213e0aa4115891a82d702342f3810d0baa11f423d90f310c6181c29590230b161f3444f892d216e062461e915f18ce1b3c4e980d902ea1c9c0fe4163811a179c08685d508fa11ec87990230f9a058c0ba819b0c16076a0b1c47d08f60234879810d0bce10f409987c91e120544412842108c20f0c2ea90230b160782062c0c523d603142298197011a179c08685d508fa11ec87988630c0e058c04685e7021a175423e847b21e6218c30381330f92209444f8421087a224c230923d08c61c9c1e18117059623048ab88d2818b031404685e7021a175423e847b21e6218c303852b2046162c09987c9104a227c0b88421087a224c91e84630eda1c9c18681170d9e230c0b588d9116a06647d9819f0d7e08620b8c08d0bce04342ea847d08f643cc431860702c714cc46340c5811a179c08685d508fa11ec87988630c0e14ac09987c9113e17ec49480f1185e10d43b686cf0a4a13540548089186a02ac062923d24ca2592086c10d0f9204ce04685d508fa11ec2f385b6821b043404685d5026645dc4ef8c7b12e236844d58c83120e242435588d2826702342ea847b08fa179c41b883922ae043423b917702e217fc0b1859b03ae04cc27386a50cae23d435588c083af240c0de89a482e345dc04685d508f611f42f38837108243cc43184770c0605c42ab81590e26211c0eb890312d61aac76b88cc83af023463d853111d61aac45c410d844602342ea85e70452274c4e781d70472043439689b8847302342ea847b08fa20dc42087bf08ee05c48ab855702a205644cf871311fe10c41e94229811a175423d847d106e1efc4e7822902e2455c0ac899f037a23fa114c08d139e07748ab81bd133d08961a98c2884471dc404641bd8b4a1c6c32b872107d6017439a875282c702340b1859313dd058e2cc808c827f1cd43988026811b3ec404689d9027e243c4fa859d02c506e605586a51279030614e80c082ef17ec07885391fbd04fe09f8fb108ee11f423d81b913d2176c41b87bf107221040bb89b30cae3684352897b017a13ba0bbc5db1f6206f44bd88470e2605dc4fa41bd9f6241944fa41b99f6204fc23e847b0bc21b0c4fa916b0eba17644d98713106e088a09fcfb1011a27642f185ef0bd624fc4fc91f111c2025409f89e8812b07a426786c90a6e44542f086c31ee6173428184050a92152c0278091012904c60559114811b3ec44fa8fb108ee11f42ec808d121e056409888e1046226cc8ab87c3108a16742ac41319f62023448785d9185624fc2f78449037204c44bd817b0666474c4e2408d8bb23ec404687bf22ae26cc11886ab11c102367d8808d0379088e4208176837b24fc0de8c7113f1087602e86fe843710247e7412f887204ba0bbc47708fa05842ae408d88fa11ec0bb4023811a0b3c0438022843301f42e042178b3224da0fec5c7191d07764e7859b11fd002e23b847d0ba21572002c00b000a11f423d843b106e04c4411818d072a11820c4c47d08f620d4224818883b724ec2c6893683af274c2c689ce838702940ef8f670086008a096c47d08f6207409640eb87b63e1a073c0eb01ce008a0b8c47708fa11ec2e8817082330f5408c41bf8ee211820dec47d08f617ac41b410d88fa11e408641b988fa11ec2ec9013121504ce23b847d08f602d409941b38dfe06b638c806c833b013c78e4189826206162b38c66821b0434823413f8a5e04fa0bbc5ef106d05c642a855882d711f423d85eb106a31820b4c42107961534641416388ee11f42ec81591c16440a0a4c34b1f4d04fe23b847b10ae176c70841338a3213a2098c47d08f616dc3ea81fe825f0c4c7c9412d8876187c30e889f0f9a209463381ff1fc24402095c43d051e107c0a4412988a2092c18183a308260f0c7db4127824e3b842528ef0824f12f42588ed2824b3c5444d83b682330d2c677411381fe04464278906821f0a64190806d074a13f2086c47b08fa2072085c4512199041e3b88b8682070c4c7b740ff8ba6183207dc3c7068a476207ac6c50dfd039607783048077169c6994001800200ea071c0010cf50346000862c819f00040c240c38002030a004c00100110336000867e818300040ce40bf800222a2054c00105ed02860008884813f0004441409d8002206a04ac0010d51024e00084d2812300043f1408580021e9a041c0010e09))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c0878fa524a609ba12cc06316821b0c2f084d1015608c45fe841d17c20c4c06e8c3d0f9a1f040f7859704b22eda0f3c11f03b31b0c2f084d10a6e428c02781e90bf6165c7d2809d0eb9047e0d38c2300c608c460e80b5023e2d040ec8be1021e2edc00883151af20c9c5c0410f88661b1442383dd0e32043a0ecc85703ce1efa08fc1a700c6307412d88570f8220941188bfd087a1f143d685db016a1074189816908ba2bac1e28c1121d60364297811e834f07640d38f730816106c2f086c30eba165c031853709a2428c0559253009e3e9404e85fb04d21b7c137c52304d721cc37c42698ee22ccc5e985d503ea3f443bb409d899e1c2c04e41a783b21dc42ea8063182a14c40d38b330bd209a45d490e70f82218c30185991831069e0318c150bce14c42ea82691752439c3e088630c063d1c5d490e70f7e109c5e981a7088e0a3c43388f7102a0364352865717de48a41a290eb180509a62988da117de306448387c110c6097e2cc8602848f174c2cc84890c06265c23941d980c6097c135826904de10f40ec86c30bc214dc26890a324a6013c7d286df0a46091c18688730df907660d381d922862094138c7c121cd09be134826b04be179c13742478d861784364875d0e3201b44a880270d121be4295824684df10f436185e100c614dc26885fb1c1e428c0d3804f1f4a4374367876d114a108465340cb9e66015432f84330d861924026829903d2032c22a9039236e3104386806d0d76009a136ce6f0dea38da135c06304ce09a612f85d50d8a0f7442384210e32024400486890df61be4186852b0c21099e00882658026363a12fc06304be30542f385971752098e29990e084c31c64048425f80c614c42f3811321c22fbc6d08ba884b73d1c5f042598fe2107421c828f23124702126c18d001b1ed400642498baa23b2123c4210baa491a0ecc1d9161109160ad81c684870f5481b423f87be1c8464041db8d220fcc384875703b61d520d3c1a7047d021e1268087236908fe5c68313175108e621281f483b30764170423387e23e1a117c217043108a61da875484470cc41174013816a02cc5d74005800a004a006c005001908660028620842f00143c04133885604ca0a5c0b50a5e16744b640cb88aa07a4363842f05320c841198507196e032c0a54121810204820fec3df230907762438556829701b466d814a83b745d4340824b0e75075e19a8e0282130b840ec8109022e48020d3c315168506865ad8311169900ee2ef803a828b1a9403240639f62018a086c59b0b01018e53f80630ee229c4216810d089e069a086c06314fe1dc45388a7b085a04345228da1066a1b144238a5f23a611bc389842503fa0584534840f0f860d14169880718a10436511844900c629fc3b88a7122ee29dc2168427017a31ec3df87c51e2a1fcc8af8c3d021a283c1f881451f0e294a0a2c005141e0fc403088d7051e037c40a8343028a068452f834514d206348e987b3061a1de411082ba834310b432b872102c71a941bf821f05850436511806314fe1dc4538842d1eee41d4534409f9f1a3dc2031c0631446027c2f38a7f0bbe0684538843d0b56043408d81628343027c0318a23014e179c53f409f813e3ec453f410d8076283a053c5f5089e10b405389432179027e086859714ee14b40868a7b0d8a175430388630f82455c04f410d834229c452285d5087a043453b91ed18d205c663d830d07861efc3e0889b10c642643b686070c0a1c9c367852b0b1604b2086c1a114e210f452284270baa3dcc361843114be085c44d876d0d9e043429586ff061a24840b08a7a821b184418686fb0d2228d204fc65714bd018e002817114e2075c8498a7f013e018c52985ef0892235c2ea8421124213c42318823104a3c5444d87c122be30f43b681f50286038406f82e9006e062408641d7813e018c5298a45051e05c4538841f0892450c411881503123c548af8145187a038406f85ef11361db406c86cf000a450c4138821104a1f0420f88d712ce29dc62d8a7f12421754480889103ea1ecc05c877882e3027c0eb8171067628d20ebc42d0896069e48c8a34834345dc53b81a7148906262248f1511360e6c40a41718a7a05c204fc09f14be018c5298125042d027e0318a53024a1efc6d08a45061e29c48bb8c7b14ed018e04f8062825317bc22483df02523edc36784130eda216c45180d90fa630f204fc30d031229c421081d714be076c52281dd146a29dc10b8f1511361ea4127824b14d20684202809e842f1efc0fed15714f5076e0eb8a5f031229c4186859714ee176c53d816122ae239c3df83c3078a076a0ebcda103ad07762248c6918f602f40b583c30f7e076e8eb8a6883af29142188721226229dc0d3c01112b1062618691e682e3283c0fc8a6903524592031c00502e2297c16e844911ae10940318a7f031229c42318823104a3c543e0915f187a22ac53b85db11d248f40a9815d0025018e0b88a5f084a0b7422488d70baa42ac53884631046209478a87c122be30f4031923c831310b41918a3482e305c4522844908623dcc8558a7723da29c20b8c00505ba112446b817114e210842318823104a3c543e0915f187a06240318a7f115629dc47480bb0286004a031c00500c63c220c4d23d0bb229ea0b8c31d07ce3e3a0b5c5db08920b24629923c82c7) (q (ReplayFast.packedGroup 6 0x3641b8410d805e14ac0458bcf15b2111c0d18ba5051e043411fc53314d904360d18ba5182603c43b4837117fe2fac48584272359022e296802f805e1dc4045810d179e2ae458885e90ba62f442cd860310c61f0412d408b805e1dc4045409386360fa43a8408b821a08fc15985e9011648dc609859b060a180c536886110c63c543e08c3d01b214fc1b887fb17d5022e086823f056649b42f485d3088a0a6c301817b10c2218c78a87c1187a03640498847221e0e5c39c843107aa0dc404587508127174c38f87190e420244049853f00420e5a159c10d047e2cbc2e985e71662166c30188630f820d8a11fca8b047e2b1456d8a8b0bd20bd211fc71b0cae45ac6d0805d07221b6c24c8628805f0acc11f843b0bd200bc2b085d50c0e2184431886b1e2a1f0441481ff028e10ec2f48abb11de174c0d2860724022184431886b1e2a1f0441481ff1e1248f44a6814300c2138c01b80af001908fe159802f021a2c4c54285d30bce181c431886b0f8220a421e89f7161a25341ca83c9161e08fc57742b3805e179c5e785d30c0e218c3e08bd104b731ec8ab8386805f1754017414788423c240da9100805f051c21c802f021a096c2f4860710c221ac78a882903fe049423281b5076a0d4212dc4390bce181c431886b0f8220a41c589f704b6440c590425b9b42440c5834147a46e0e6c2f3860710c23c548af8175088e21bc15982eb01b2049412d88990e4e1b3c1da8f41028e0b2a1dac26d0cad0e6e08685e70c0e218c3e0802f165e0d8e1b18da12429051e29f8ea31d720cf44c6402f821a00bc1d981470bd2181c43588290716096c1cd8b5f14010e6e5af8020828f179c6ad86070d9e21ac414838b15060e6c010402f821a179c56c88fb151617dc2e9844710de226430382b304b61b3c36886d310c2218c43280d901c2037c504853f1e2a20ec41985c10a46323c0ff8c6f092a132c2c5881d028e1c1c56d848909ce13a426484c7005e18f411743ad95b23dc45ff439195b2282432a8aaa86c7320c58e422b8a7e3ffa086c10d0ee20eb4086822b087a179c876802106c6292c51c8a4f14060f2420f87fe845703c43b4822b0bce1754303886310d61f044149103129a0f245e4422b8bce2aec55b85d50842181c308886310d60c343e08829072248f48aa827701560f0c55a8a970e4208aa1d6c10d0ee243b41d68021021a0d8c2f3922f0c0e218c43587c110520e2c500910314850ece2e983b18ba22b821d6c3ad02190ebe1e4894c875b03c43b485d5084214fc6ad86110d9e0b9417385231e8a3732086c10d179e2ae42f381a317a22e1c1c2c5d3070904360d1810d21da0d8c5048a6d147e175405e85e71a9629ba086c1a301e21da429f8371246e0eb41d78beb1826179c08643af872e1efc3e088630bce111c301859b174e0e76600839d17d90eb656c8aab159e2b6c562844707470a3c1b3439d851e109c833439b8a7e1b1419b86fe872f31ec6418b92871710e41c5439598f6440c5c5439198f62a921c5c30f22850e268818c83177d0e1e5dd8da1170d0e1605e8d4a86ff05645f6402b805621ea1b8c6570e3645ac35e80911ffd0d9e21383450c990d8e1b183710bce0d9c1888ab9179e174c76b837b8f82218c2cf860286cf00841b1836686cb174c1b2437186c60dc42f3837b06fe174c05b926d0703180c43287ad02410dfe1b183710bce0dec2ea80b31a96304a1bdcad906f3174c1bbced706e71f04431926d0c050dc6010836795562e942e985e706cb02d46a58ba686c71dc421e802106c647dc18a831317122e141e4898486c73e4c1b187892286174441388210c12167c5704363955a2e7478388271042167c3044353970e02dc5e7431b8e361c8c01342a189ae0a82049c7190e3e024a02bc0570636105a197c7ed081e0cd4215832f234d0d460b68df68667455c50c431f8b761d8218dc6a518910c662ea8d4a85ff16e47e2428985fe0a2217bc75505ee1d5a115c22b19923cba182c5e90abe1dda17ec59915790bde32f813e84471a3c11140218d3616fc6d081a300410bd62ea859913d50bbe1a2815723750ba62cf829a84af095c73d40d38e420e048b180d285c70cc489042e1886e10e452542dba246224a167c3131a5d04262ea8108859b2cc48ab8b1c84af128c73241a58bce34e2028c8f10d2223e2012c29900a100862fb810f0d3610cc1ee88470b761c6404880090e6a1a2424c8d290d0a41542c485a500f20bf401080250349068e36085f70d8a1a6c1ee88470b761c6400480910e6a1a2424c86850df6162403c83310346095a165c16d050237da164c53104b500561868014858f455c52c42c385860b1c2518d16858f397c25e8d108587392472784b11a1d07ae0f5914485030a04506815714b90ace2f491fe85633a3c2c4429d887a2184435910d105206fa0a4c3d502910a2e2958606850b16ec81a427f887a111c935407d80fa152c1d6925484fb126439a858484f715242c14127824e34fa13cc7270da9040e20e810284ef107423a42758b6a13a2139c3e50d161c8432b853d059a4922137c8470d361d0485d4269908e047c19a86c5085a3684237840f0c3213f212dc5e90f1a1dda12cc0910df1047e7d8811e83cf1ae402f41a78796055c357411f823e1b0c2f081a700c608c460e853709a2428c02781e704b2) (ReplayFast.packedGroup 6 0x4ea021c043021a121c545877103750dce20f91ed07fe0dea0ddc10d008600bc29685e70ba6181c43187c1021e04f663d8a82821b06ec3b8813d004217a402185d3090e2aac504810d06ed04f60dd87710bd2010c017810f027a2aac29685d306e631ea09ec02f065a113409e852b06f324748e98478827b00bc2e985e9065a113409e86030b160de465d842d1f0e457c0ba83850d4a174c05e8c7b0f8a20f427684cb0bee42821c2d0bf24e61d041424379923a2a5209ec8630f8245b463d813d154d0d962a48c288377010c24381bb004214b42f485d30c0e218c3e08c7b1402042455541bb8a5a2d7a09ed157155d010e0218487027a1dc42f381ba84b71dc450e40438086121c12d85e9027a00840178365016e0e1419380111af20c5429885e906f10e162f483650a621dc41c28b7086cb14c4010877106c9124619386dd2299096e09e8043090e008400883cd08fe1244295825a8923195c38d805d0e6a000c6c086e70ece362223fc28108f705b46b543cd817a0f063b88a3e827b010c0108011027a051e1e68d8f017a285209ec0430ba600bc2f4813d0c0a181c2988147036e48c20a3d16d059504f60218021005e2184431886b1e2a226c3e088292156319c8af872702ea051c2f488611e2a3dc443187c1221e090c09e413b8dbe22b419680f308f5025e12583c110b5010e017813b08fe010c08780970ee206ee017810f1606125c59840438ee200bc24c81bb065a17a424887bf1e2a3dc40218b9b1802125e29683848923174c1cb8c7b0e36195c5d386bd00ba166c03686890c0614ac380413b805e126409d8097865a178c079853f012d04ee017847f093204ec248849710c61f04881849d98f62c1a248d2150bce1f04431877d166104ee2f485d3027618140db926c82772184431886b1e2a1f04414813b037717a44308f151ee2218c3e08043221d06de2108491036e44043df81bb11b51266087802e892f174c2cf860489233c2421081b70382440209ec86b1052218c3e088611e2a174c1cb813b828e182a06ac0f30bee025e850813b027a135406a4043865a03cc36f853f027a04ec86d90d90086025a245c0f32305121e855802e89070a34869448190c2218c78a87c11ee2320c63d8b9088ff41b4017447d8f8211da23dc53f217111e607986df217111de6418c7b15fd10be09d813d01ab010c06a42fd889a0a64869415b909e0aca017c15b005e0bf41c3d18716ad0bf6017815b05fa10bc8c38a9685fb179c017842902b6119419f8c2b23a60bf455a841715790bf617e85e70ba60e1c1dbc52d0c050e1e43088631e2a1f041db8f77070d0fde63d852d24ed056e2ea815a863314c405a81590632073c2d985b10f8a1f0c41e884509da156c35283f688eb14fc04886fe86f731ec05e8cd482b700bc1bd815b085211e423a8477088e461c5188b63051e108c5b5834508bd11de2168021160a113c48c8b4888eb00842f3847b08ea05b423b447594162b445638475073111de0088477121605643df8d6b1e2a02cc7bb8a6488f72ab45ce8bad172a166c3e54479a0ee00ba22fc7c71dad056e1bd8447005e0cfc8e9842908ca056c5568ae115a218e4563415b88ca10a419f91d31856111c22f8b37164e2c7c582815b084619c4858445f88ca10a419f91d308ee167c23284290bce056422f8f7708ae1f345ca87c11215117e19f91d308be2daa23bcbad180e2fcc7bb8475882a1f32232c33f072b14fc07a42e98a5a0ba21bec39502da0df21bdc02f08520dec23a91870042119223ac37b005e10a419f853f08be03d4232c5e708ca31ec3e088630a5a499c3014465954e105c55743818b3e0e021bdc37b085f00840178429230e00440b6842f017a036c6b5442f813205b4217815724fa33c21bdc02f08520cfc29f80f506f6117e29f833f0d220fbc3818701007a1af409f80910e321d421bdc5e708be14b41bd8c7a88bf179c5a2852d24ce27ea07ac84707ba098407a442f9476052c5cb44298e421c6c32b83e720f6017437987350ea110667e88f76882f14b417a4415888e47921fbc71324e50f8e6418b9487a71df4427890a879b02d46c743b798f62e121dac42d0e42195c6d08e0307ce0e6e206900e872b1c841f3875287231b5c36d83dd108e1c6401342fd8b3e0bf21c3cc7b15f90b9675f82e705ca37547d18ea4836b02d489b408ba20607cc0da82c5166d00e60da8c8a805f00e43b885d50072022c21e802f0a56096c15883510b3e313c435882913ee05645f941a58ee206920dfc43d037d06de2ea81b68117136404542ef884a0bba043c327010d01662ee805882df110c0b743718ee213aa087cda1021d09a60108268844b1ccc112407b88a201ea068c45101a10d7621387e882df06040b7431b884e23da06dc1b101b50ace2ea860285632b8456385e70b3222bc0b08c8a83ff008452041a38baa1084409400b8bd2227c3e6886318ce42dc8af8c3d0c0a1c9c367817501b2002a086cad90a62282201cc10d005e022c5e7853314da2b642cf8b2f088e179c29585d51826096c0ac8beb02da068c22b87fb084a36bc5ff87bf0e723c54001820103fe1d9c06c81751be200e4158849b0ae200ac1128ba501220a3c38f868d102a37cc6f6835d09860722158c5f70561096e38d865722d61af402e85bd012244920d1d10b06a2))) (q (q (ReplayFast.packedGroup 6 0x1f044319229076d004e2f3842d005e01ec8c390ab20ea004c172868b0e420f9c1cd86568027174c0318531002606841c0407b805e17f416d807a85cb0b941be41bb8f7206ea1bec5950ba611dc1be87bf0f861f243018809108a11a4590854702b20e22234c15702de2ca41dac54707110b9631887cd0f8231ec1724389861216da172c6310f9a11242e9926f07110b6e19f872107ce0ed434885a90ead01ee158807b0b3e174c1db40f585ca174c01786c5108e0f746d0871901ea179c91482db0a5a180c43183af039e2fb21d7c7c10ff503d64238da10ba630cc19a813301ea09a404d852b0bca16543a486030d96218443186cf11361f0487d87fb039e2f92172c3af05c90f4620791a6875f16544238da10e26174c02182e9163a0f3c59842e98ba605f422482e8808716546d085e7026603d4295860310c2218c78a880910921f0431880430e5a06040b78f27164103d619a80f485cb1b14423871907ba0b6e13481bf866e11d20dbc7d3114643ea0b8c5e5122d04ee02685c4818331ec521407b8ba60df2021cc83163500d602180c1006a00bc02182e500f6174c2ca8c4f10c61f0436a872d02e231ec2e98c4f10c61f0409d41718ba6165436a87270bfa0f5439085a90ea501ee1728043005e018c03d85d302e2209c41085e70c0e20943e081bf036e0ca20dfc171104e20842f3877d12ce2eca0b8c43d0bce174c16d841f228605c40df42db875e2e8203dc035008600bc1e8847d00f6166c5ee85fd129a070423488e90e4e0b6a03dc5d30daa313c39388630f820ca403d8c7b16990f461e8847d904a1f04784815102310f46218834b07162d3401c83d11612114c2fd80f101a60832234c07b01610b966d08035808600d4060c0ff10c61f0442b4035808600bc01a80c10596174c2ca8c4f10c61f0421e8f690bfa0b942e98595189e10ae43187c118f60e260e78b9685cb1b3c3628337021e1bec2d4869105ca0e22060c0350182166c5fc40c18ba6313c43187c1084243fc5fc4035887a174c08d400187be0c9c12580350002216c06091848763218c0a3c7c1072d04663908118808700bc0218147023e16542fe83ad8b5239d20ebc44f03ad099e3968468828f010c0a382670b2a179c2e9860510c60eb42988378875b099c0a383ad0ba6179c2ca860510c2226c630886321c2073c83b8b9e875b174c2f385950c0a218c1bcc7c118f6290c0e7c8430f8216542e9854702b2073c87984dd0ab1051e19a842b2036051a133c02f04cd0ca663d8b8c828f174c017826706c60ca40088146865300bc13385d30bce165430288611136318443187c106c604cc50d80b5039e2ca2133c06304d2099a17ec6cf1ffd034607787250409010e01780430ba60bf42f3837906522444430886311361f041cb8c61221e03448b586570b76089402e43798d82043c1bc891110c2218c78a87c10c6248521bcc5e706532ea463d87c110c60ec217ec32d089a0bf407782b1040a0ce485284090e490bf617e85e722da174c194837d06f2181a1bec863090211f21b1c4491265010e01783631856174c2fe804312221654430886311361f046308c8318f60df45cd8b87072e3abc1ea843106961c9c0698c9086fb36845f6816d0b52330a021c3631856179c1be804307610df62fe8da117de48a40b685a902ae3802021c8630f8231ec02143638bce174c1b1837d122221844318f1511361f043188c61190631ec58d8da116010df61b181a906fa2ccc3ac8c0286fb174c2fe83ad162e2cf4223859b02b23da461386cf0e4e16a41be43ad8ba60eb423cc52d0c0d0eb643088631e2a1f047bb8c8318f62f9c6d08ba086c7174c15883ad122221844318f150f8218c41b143ad85622ccc5e983ad07631df460c43ad90c2218c09287c11c6e31ec19b8ba885630cfc8e9408b8eaa0eec1dc86910d12334a021cc2b175100be021848701162b643b8804301160ec4021848701162b640178021155a282c049c3150a661e22017c04301160ec4021808b005e043c556832d075a024c0dbc52b0219024e0178043011606dc077832d021e2ab41d68ad1090e2b646a881a50d9e1c9c4e385f3153a0ac414f824f0d22024a0dbc08b008600bc196810f155a0eb4568848715b2107c57085e7151a0a740db43ad805e24bc021848701162b6420f8ae10bce00bc5468497036f22bc765860681ab10dc21d8b26811703543b880430116035401780391e8e17540108a1f160a10f447640d5890e022c0108011008600bc5368ba50baa3b5c05987bf1e2a03540db8f47165d06de2438043005e17a41d6873900061d9c36f8d8881ab175476b87c11e8e2cbc2f4847921c1022e0458771090e010c0178c130b3617542f3810f174a242c3e0886301aa180a01cc4210baa17a421d81b70c0a204c01c82c487a7320c5f5408b805e010c24385d5021e022c077876907a612642cf8c4e8933218c43587c11052440c4a683c9180d022e017810f0baa010c24383d30842010c045859b036e2cda1e9c5e7174a0f4c609408b8116313a24bc86112e621aa045c43d10c621ac3e088291e1225340e0808a81ab14ac19680d488f314ac00543798a560cac226837887ff14ac3e0800a874b320c58f43859906242c5f94377864e0e92122c49100b906ee1e38244808700bc7a380428277440c5cf410d865a) (ReplayFast.packedGroup 6 0x2ed48ab83558f7e3c548af8c3d02ea0364495821d865a14fc37186df0439094e1968127003e10f4228825315f6005c22d8483070d094e093801f15f6049c1f0843d08a20cb463d8c6b0f7e2dfc40b8f150686457c0ba892b1f42095402e853f06a9049e196808f0d2243e203ac09b024e094c1608bc307d61c848b585b90b7a14fc5ae833d011e1a448da87511e8a3e6c03a852085832f345c7841f068a0f145ef906502c21f0c403836b043e427c5ae425384a6028c5e1425386ae0ba45ae412781360e241ea825317320fac5da922d09120b045a7833d011e1a448da8f450aca116c09342c19d920b04186887e85833a9c19e8b4e84a7026c1c484210bb610e4187828f017a0edc1f586570d4a0b043f787f506861e2c1298d1c876f0a3c1878439076d0f561c4809b06ae0f545d183c507b60c345a7808f213e1a441f991b518e63d1469d43db97460f141ab8b4f067a023c84f869107e646d46398ea91e8a31721eac357071210e404d830f051e0eda1c4c09b07120f540518b9887ab0a3c187842103fa087c051909f16cd0e261c4835707a714fc01e8b4e879b0cf404791b4876f107c63581fd043e0ed684f91e08763066481443a58bb602f493287c3100e1e2c1e2834506d645cc6354325811e0c9409a439d817a2eaa10ac213042a205209bca0d062a2aba039c92901e201cc7ff8f0d1fad01c67ff8fd71e1a497c038813687371a2437d40a78bbe029a1cbc45121a506de0db8ca0837f10f43df87c1024a38ca00bcc7b0f7e10f400b8c6881373ec40df8397108e1c4c574833508ca284404d813304620f0c56b91d115990e5e0df90ab037e0e5c549844f085a2464551439795662b040df8ae5072e2b341188d3d14210e5e222828f072e2ba41b38ad6872f10b41d58aa283fb02f488f8c7a837f06fc08781fc870b43548b541fd837e07f4566823122d6435450841fd83fa2b7c5598ae515ae0d141e2843718d6205c57441fd837e07f40008aa283fb06fc0878ab315be2a4c0df8ae503fa284405b8315002235e41938aa283fb0cb463d87bf1e2a457c61e817501b207f455141bf95822b7c57281bf07090e26187828f08720e1a0dfcadf07123684362884707ba2b34574816d0e3205840df8a11062637841988aa2871310e40518ab3159a0a3c18783878bb602f41fe8c6a870b2b5c1c28ab31b42211c56682af855e2ba21c2c12b159a051432b412b861e0f141a2812a86f31f343e08906831700340c540a78be2029a1a5c5db2479099e1408de2847f2b6c0b08ac4839f163c3dd4147878e051c64141a1884a0f1c40741198b2a179c221872d023216b4613411998c2060413340438baa010c3b8811882e336840514119805e004c02181a102e2218c3e08f0902a2320c8818bf3023212620d0c5e7087a046c5fa8da10146307c24c877c808717541a585e50086004c0d089e11b42028c5d28c1317fe242c0c0872d039e1efa0d0c34b0b2a1794021801303422fac4fd823f0a562fac1e987bf101205bc5ff87c3108a304c8e18713108e00f45b741a1889e30ac21689190b2a004c0d083790f7e20245b1816f16d50de60b68c8306f22fcc5f18335108e0564396809b0e821d2c6ff41a182da10b4009813307b6474c0088f87061a0e1c2238b6302ae28c45a480b3051e06821c0ca6501662e721a5c013005e30548c38b7880871754009804306960df4597434b80860d2c2ca801302fa3684051837d18262ffc2a384410e5a11c21bec6570e4210c46d083e70d16461c1cd40438696004c0218b2f074a2c7c3df880920ee05bc593404380260d2c224863124de1f345f587c100860de61c283e2869700bc2f38013182a2ce460f859b02b241dc60487dd08ae1f345fa87c11b42242c5d740358796107422e4013806a1dc40094319865a03bc29f86df24ae425a172c41f08721eba151c3cb0909073e4248f26828f055c84540f583021cb4793407b807a2dca009c0f5002601ec2f3814705ca45ac051834b0b2a174c0e7884b10c60c643018c7b0a621efc3e18a6f108a0a8a115c0f104550d2e2ca85d3039e227c42588630c0614ac18c8c7b0f7e1f0c42282a3180243ec07882fc86332e6c5d3872d030221720e7c7c1039e31ec5d342e5828e165407a801300f6179c01a85d305ca004418c83b10c050c6629883cd08fd0b960a380f5002601ec2f382e485d314fc01e42e58b2a174c1cb87c110c6180c17283970f8621143df852b10120a8c1748319088e0e7218cc31902de04345dd4319821a2f12174cb9b02de2e4a172c5950ba60e5c3e088630c0614ac3e188450f7e00f41518b70807b1a4419e83df0e021c0c01e86bd00be1d4438c822722e9051e01780f5002601ec5d48c7b0f82218c2f3852d0ba617f4016860280f7113c216891913c230ac008807b05ca051c29883791016212c516872d030205bc42e8a5c85cb474c1ed830d065605b42e981470a620a045158a29144e111c14780bd03430ff46b841478bce16542e9860313f610aa03dcc2b089e10b448c802f00c6174c2fe8b7d01620c62009c0f5005e179c009807b028e0ba459292150e5a06043df88491e4e2cc20a3c5950ba6028c0a39215163a1f0c3e4815713f621141da8b30828f028c2e98631028e1f32051c4310e42195c1ea834b0d7a1acc807805f014501ee2e98ba918f6)) (q (ReplayFast.packedGroup 6 0x1b7c482403380d200cc361854302f22d3a019c0330d5601a45d581b1009a2ec2034c06900ea031e36185e10d92150c88a90a3018e124a03ac0330d562fc40d8804d17ed01a603480750c6e3dca03ac03300d2108c35580751836305c8f78c05068a110c1ce836720c60584146828f0f862f544038845065a115406a80d080eb00cc03484230d5606c40268c21026a302c1e28345086e05840bf807519d2081461181750e5a20ac40587c1100a1dfc8e5906282ff10dc1a283c508460a3c40a880306d6087c84f8b7a826b47bc019406980661aac03485e10d86150c0d9875d0e2604d40bc8b7502fe2f342368bde82ff04ac5b64179867a448209ac0690bc21b0c3ae87131ee610142038543006600f4612854316fe2e048ab85d902c2151c3e18845124a428a034c42300661aac09a80691836305c602834520ca05843e18807108a2dd406ac5d70d561a441f9909f043e0dbc38987570b16169424485590a8e3072034c135084600cc35581b1009a03546058c21078a0d142ec8f8b102e01a209ac0330d5608dc01981b10d5601341748b7a81bf0a3c211837b03fa30f4353822101c2037c11740978bee07ac061407597aa0b045ed4033826a00cc6159177013601d45cc8ba3161605ec0d08bb480eb00cc8bb809b185601d404b8b23083208b20b4cfd122bd025e0198c2b00ea45dc04d842d012e08b43df8f151eee2c641918afa812f0d142118443051e100c3c5822c80eb00cc09a833916d900ce03a8ab317322eac09a8ba3068a10dc1e5841d176a17648ab81690f7e0c3478a8809012e060440a8bb7051a00cc07784550602454489440339732107455991570f7e10dc1a2881510120f2c2ec816908da1c5438b87131f1625dc5a78b8f0d220a5c14a82df073e0e840bc817f0e4e1cac3a782190b16085c01981c8812f2acc5d18f77161501d609a807517e22fa456683c9083e2fec48587bf0f823c5441282e517863ddc59180ef08aa025c89481750b3a203a04bcbfb159a2ff48ee850a80eb04d403a809715be301460d83450846110c0c08c1d07262f54147881506ce200c60b82ab05dd025e09a8075012e0f2c2118157038e10dc1a28087061e06ec0d9917b045906ee40b8bde830305bc0c085910375071e0ab83cb181e455c3e187c10f7a20941728bcd01de115418c912902ea16740e3409781362b5c2f086c3055e1d7203ac13500ea2cd46028441068a2b7c1e38b75067a2b7c60d881704a501d609a8cbf012e0cb40d9809b054e0d141e5815704a60ae43e68f7700ea2cea15cc423100a42bc3bf42a7879606cc09a8cbf165a302c2f78c7b0bb631ac5b687bf24de3c54608820101b2303c248881706860a9c36f8376854f1acc35e805d027e0d9204bc097079632fc15383f5067a094c1878bcd17be0d1440b42a782da055c6f141db9eee3d2c1534135856208dc09a83d283670cb42f086c30a861b240d9875c826b0ba45b382e915460f2c0ed813501de1da418c42ab8bc21b0c8ed413585d2076c551832d087a094c174815703b62bec196816d16fe0d442ec9157102e49bc3df834317023c5439c8c3d06ca000c06c8767026a37c46ee806d06c21c7c6f941db83b608de1748b7483b70ba45a782e915460aac0ed8bc305ca20943e0890b17f5076e15e81db087a00d20edc421104a1f040ed86c90d8608dc0b682b883b720943e081da857b0c3c5ae42b982ae37746f782b903dd0aae1e58b6680cf112478a889b187a457c06c817521b63f64033425382da055c6f041359f5a1e0c09a424f96ce0d145b6424d882a227a0d0c59d034108b64858c7b1841076e63d8b7a83730aa440a4087886e107c22e882502ae0d14043415fa2ce06e415d41438286057c002415582aa093204bcad7158204ac5664087900a1f040f7836b06da0ae415582bc80eb107c0ab83a480d70f2c795803480cf114404b404d813601d4129806b009a0e145cc404d810e019c84f8385164603bc32583250b72013411684db0eb9019e196838907d61c8432b80670d7a1034209834f00ba01b48898302810f0cb463d87bf1e2a30f406c808703b6478432b80670d7a1034209834f060d076e04383c318f61efc78a915f02ea0cb484f8691043e076c0de83d483b731ec3e287f30f7e3c5405e81db194205ac5fe845b057e195a0edc38517d1021e63d87bf1e2a30f406c915f010e2d9c5b681bd2371021e1c283da80d7094c03a843d065a026c20e806b17460d140438b0b040a33a40ba8bb70e5a20ac405880d0efe2284146835521f5021e5d183c506ae2ed48ab87bf1e2a457c61e80d907b62d3a035c07504a6026c0ed806b078a0eda035c43d065a01ac5b68345083a31ec3df8afb102a115414680d080d7427c34883f3010e169417b87090c4a1acc0354087865a023c8da824f06ae427c639808683b7026c03a825306ae0cb42ed80bd24ca1efc3e18f15108a457c61e817501b20f8c1e183c5076a47843488c0f02c20f540ed8c110b16151c94143e3887a0d5c63583db16da0d1440b8b7e87b705d4196808f213e1a441f9849118e6021c1eac5a505ee1afc312823c810f0fcc348808703b6498469d43b79e8e2cb21c4cf471645058e1a184010862058c3af43558d9e271a129c0750136007c22883e10146094c5cc8b23017a0d541a5425387c2007c22882531616) (ReplayFast.packedGroup 6 0x13c04180f10a7e1d6c5b04083809e30ac027805b00562b140638042809f016c0278095005629648448082812b020c010805b005608ec5f785e70b2e211c2ea8bed17d61c4c2c685470a620acc43188430912155a041c04f00b600ac04185c914b1020e027802b00b617245c9831121ce06942ea87bf0f861f04352884510c6179c5f6808317de16342a382b3106e14ac29884cb17d6178491081550eb9020e2f390e70f82218c2fd85d5012a2fac298825e809f00ac02d804f047600ac02d804f22ee00bc0218ac70baa2b2c5028aa7159214c42f28ed70b1a056a018c2830062478a027cac50086165c52c8b9306222b1402185fb099e14dc0d286a51ee6178488a9221080a3cb4027808280e3218c93d405b80b6073c0384085867a0f340bc82270e0101c602d85c900b600ac2f384471b420fac0388a3f084e0a3c80687210cae29b453786a5017a14b42448473107220fc40a87f702c501c60de811f08623dcc32b86a500e201345d340718a66163415988630f8220ec873901f1749016e01585fd00b627848b585e1005e010c2f38add005a2b6c6d0854701462b3c39680f10a7e08ac7eb86cf092a451c87d405b80564034021805b13c2282202dc43100861c848b58da10cae1a9435e86b300b60134555405b889e461c1f38e03201e1ba437986f5069e1d448998026809b0c440d2402b809a00ac02d808501e214fc3ad8b5080b71084042802b009a2ad402185430ee210f40e086cf01e2016a015c771010a01c402685d501e224a429f875b031e065401580a9015648f43e0882507162d12054cc2f081e24a461a80e9015101c6026808500e2010c563877112ce02e455340718ee210e4038804d010a03c42fd85391fbe1b3c21085d503823da4564858d159501c604285e10bf203c426785391f5207ac24d80c322290136042900d009a01c2101c7c103ef227c4318c6124f62f22026c04d005d078e0f185950b362f720f1cabd0b1a2afa0eecc7b1561073e0de807180e245aa0b3d1f101e217ec4948195039d01362d2804d02ce01340cc808903bd073e29c8fa91e1a3f7a0e0c5d50bce3da465587a50382498a0e4c58d24ed055638981dc822f1cb4630884d10b902162ea8155010a045c6d0826914ba211c1ee858d0e321b541b887270e5a0f0c0048a571456065c8964117810a09a408b8da10baa165c5df8bbd0b1a268442b411784d236842cb8771062610e42f2812f032216345f9408582aa116404281171492028c0de85d505c2292c08f872d0ee229440d0c58d184d045e0428155022e28ec187843908b21dc48a191ed104e296c2fd80951042047c93d8a5c822f17542108459014640340de811f0ee210e422c81a1061e48ac51e852d0e5a2262042c155010a045c5c180938baa024a08bc459037a047c05185330ee210f42f284210baa23b47b78117170902160aa80850ee2175409784211e1e2e541678825038f1f040ddc131247902163b88084834b0a3c18d41518b9e45aa042c313087211642108921059e05444138821010a22fc08f408587d634741a6840d0e420e0c0cc85a503c6011c042411798c21cb444f81a50f82045c91e41a18bca118c27888230b1a226c0c0cc6114cd05560aa87710302280c5028da1201a195c500816514161a941b9418183022ad4189843903423e4c56341a18b2e092455341819b4240348b5865723ee173c1368531248505560c0815483231754387418188b217f4876811f0b2a1dc41d6415582aa010c8068771059505563b88155008605fc5dc8597086e09245c141558ee205520bfd00d008505561898043201a055443588291e0e0e2c2cb8b9082cb0c4c41841558b3e24e206fc5ef088a0a3c2118c7b0f7e3c5444d881522be30f41a18349068e05d41dd87270ede1b4c36882e701bd043629f810c826b0ae43e640ef83224652072c0d905d9034e2ed91aa81a30f442374033806602e619b8394809b081c0b280e6806700cc806804c815302240544073884e0a3c1c58823031217642138823104a3c543e08c3d22be48f40f98061017202b40aa404d806601340d8807308520b6a039c04d00e600cc5d587210cae028c35986bd17462ed488187bf109203d45db871b027e0174344875107d22d3a039c03306fa013401980a30cae03440398c171816308488183c90f7e1f04424882501ea0b946118bdb0e3603bc1228b7a80e7034402681b1006645ac2dc86570d4a10c40398c1b00ca2f7c0698b7e80e702f42138073088600cc8b585cf02b207dc3df884901ea109c019916b0b7216ec32b86bd0d661c8409a871b027e017434487510e9e0f0c1f4858b101e05d42c4923301c62dd4635830d01ca0af209ac1b1006645ac2dc86570d4a10c460e806517c22e04069c0ef08aa0fa4248820d01a60d3c02e40f58bd603d2068c04d0066028c0688c171676302c61080d58832440a068c033009a45ac2de85b90cae1a94039822d0f7e3c547bb8b3500ca428458c4073806645ac2de85b90cae1a940518c0500ca42845e6404d806645ac04d81bd009a01c629f8072809b00cc051809b0afe034422181bd009a2cec6108c23030e1cb40e7404d8066028c04d857f01a2110c0de916b009a2cd460e8c1b0bde061c39685470b1e15bc42887d50a7e080c06c807081a330140268c0a80eb03cc10e4069865a)))) (q (q (q (ReplayFast.packedGroup 6 0x2268f58f47011230ac8f8802b02ce067c6068bb317ba04ac60c419f844e045c5cf8bc912ce301a08bcc611e2209da073c437078a31a2044c5d11e8e00ac8ab84250f7e1f0444d882510c6059c08b927b0056174404482371e3e178c2cc8604811343a421a8199040e11841e185e72132313c393858b033e079404480e6846f09dc5e5838b1741089e7a391eb17a23004113903a822f30ac0518117046e3d1c61791f123d610d460a8ba917a60e8c6014237805633a45f741178bca16342a3815102c247ac4948175022e2ffc5cd90650f7e1f0c3e08837108a218c1848600845b32cc0c0ca67049a0602113cba7082a30020a8cf470055028e0a88357014601cc2c983570146013c06183eb018a1c9c75741a1a41e2992051cf47044e028c58385d5018608b4581843d07d606f40628b090e4e0682117cba70b1a2ea2113cf470146175421880c3044e08bc2c583eb0e4203143af87570cea1a4437286f30b96403a117c0c307d609e40624227818608b459882270b1a06f45994227818608b42f390e50c0a287443187c118f606cc59741f78f82218c48040a38862030c11383eb0e4206f405180c50ebe1c9c0fb86b3045e162c3ab869106d2403a117c5d50da903a6084843b084e17542f4860510c63a340744227818608b411381bd014630647da8c00844f1754061822d0bd211241f581bd201a03143938c270b1a055411340c588621c843b085bb0ebe1d4438880c4845b10c41f28f8684271754084843b006e084c0c4422b9fee4282113cc150b1a304a101c0b501662c12060c0c114e907ae37a875e81873684061900d008600bc1018357024a45b4113877103d5089e3b88adc841b1dc4545417f95a231ec55440c384064034021802f076608341ab812522da17f401680a3005e08840e0817f1562030c56a420da01a080c2f3860510c61f04430889b00860d5c09281dd027a11241628c6702ea1c9c12181c118f608320bfc58d02fd0886547858d152108760bf844911a10706021802f038206520eec02f03ba065209ec13d151908662138cd524c907c62ea90e303e102a605482b2842f4524431420d98c22aa2102c4270baa07ca101c3571e8e04961be812483ef189c311873a83c71634570417f836a2a3a092c1f70ee207dc0bf80730072080c21c8da1014606d493d812503c5080e01c81f702fe01cc0158a8f24f621ac414838b1b422a0a0fbc17f00e600ac0f5d00d1b42028c56c8aab19762a2c6508ace83c717942e8858d058a061c0c88ace83833ed456841b59f6a2b4a039c37d00e506968bb802e831f1a2437686f3028b0bc40134073807200ac806818f034a01cc0a285d3087210c43908da10ebe1a940328bb308421dc40a1414588621c846d0875f028a2c22039c02b007240340c781a5167206540d889e31b422ebc60f877100e506965998c150bd2055621887211b421d7c5d48c190d4a05520cac04315c5063e80681bd005d0496092886083070a24380405380a61be20b5c5990b3e2a3a0b1c599160d050e2cc860e812b010c56e40858bee14e486340398056013c58685e9007202145dd809517821aac524814302c62ef42e985310c0616345df4163809e02148bb8bba8287013c0428bbb00721aac5248095178200ac586886110c63c543e08ca1177204cc8738b82812b00e40278085177600ac58685e922ee1aac5df9235177a292401081b5170649943e0886302b502163b8802b009e2c340428143177602540998fb51771050e0278163020a02544bf802b161a050c5df41638056013c58681091491025601c804f17821694042859707ba2efc5de848d0b3241c2042c04f012a2f040428bbb00562c3401c842d177e49ec4308f1519420f645dc4095809e02145dd8b83012a292419c8b50812b1754015804f161a17a487083ff21cd02160278b83010a2f0404a8bbd18f61f04431927b177d0216027802b161a042452485d5087617a401c85a5012a2ef463d8c690f820f0c5a888630d22181c38487570a56021204ac04f00562c340848a490d86150c0bc8b50809f00e4015809504e6013a0adc5990a66180a027c15b0d56195c80681bd01461a94224816314a22f742c9804e82c717a42cc804f14720554527404f8baa17a4299829b0566218c3e090e7009e061c5c2415b95fa195c80685e70d4a2c540aa8b12812b368404a4143a4f603a62ea843b0bd221844318f150f82182c10081431e11025601c802b01d202520a1c143247903a62f484310e4203a43b086570bc21a94083877117a205545e740e98e4210c489881bd014649640748fb503ee2e149078bc682ab02f4078c52d048d03a65ec8b8d1796030e05e816a812b2c443b8872108622bf489881bd01462c4c58b820318f5016e3b88a4c806f17a478a910d0c16080481988e7030600da027c32917b100e601c804f012900e60278bbb0ee200ac0278b0d177600e455a404f86fa013c0bf87711571013e015817f15721754210804f201a00bc0f1404f950a17a4302829d02e22ada01bc037000900ae015804f00b603a40e780c281d3013c015805b01d217245dd40e98b923684526900d179e2e1c1a98c7b0f8a195c41e86a51e9e2f42061cc2b177502a642790e680b7013c02d89e1012b2ad4041d1770085016e027802b177605fc55c404f809e020c355805b0056) (ReplayFast.packedGroup 6 0x63a002c0890146005c00285d5000e002c5818a3f174a2e4c2f480418a620442005c089002e0014003800b0bd2098c008895914d9002e0518b1d143a044c59740078baa001404480a30a6e179c0038b031726010400591a3174d01060518b93222a02ac5d3822f02c207c2003c089000a179c29b85d5002e001c0208ed721ca1efc3e08f151136002c030811e8083005c00280a314b24454537804b001b05846fb40078bce098c50e40058112028c0028109000e024c582811315fd001e00281090112005c26785370126001c18692032412035c36f849124a63e42003c43d0212028c57f892102c22c1a002c5d5002e01042f481270146001451d80e90c0e14ac0d8800d000e0302002c017024e01042f485d5014604c407486070a56028c09884210baa00141868163001a48f463d8381240e04a451841318bd2175452d822718f614ac00641278082175400b8537037600362f487bf0f823c5444d88630016182c44986050ace018a002c43b0bd210842ea8fab1242118c00680048083022400b8a15008200444ac8a1e8083022421e853701462864093830d2406482436f889d0082148c361826a824f24840b08a2081d3042443187c122ae0302070c3452276328200cc32d0a7e01a436f842f0a46006426a86831f210016411882502ba054c78a87c10c16080491e8e8d0009005e05180170baa039c2f480e1174e031c60982050f82218c23c40e18b32005c07385e90baa028c30288630f8203845f68ba704720814055854302722dc2070c01701ce17a42ea860510c61f0405180c701c1039e04480a316620b343e088630bce067a070c205048d02b63df80759e2a226c030c18522bd005e08281b102be1754210801700ea001c0308b8b037e07d429f80ab02722d2a030c1b1020a001c16e8131173e049c5a54007884210ec2f4915702c21efc3e081bf12423c5410988630c16080493d831700c2001c3fe40758842175421d80a3172e01d40a1803880eb028c5cb832d0b3210842ea843b0bd2028c0d186050786218414e91d71721005e2ea85e90146005c03a80e9015a00340708bd701ce31ec3e08b5910c60a2c01e40e1801a058c210843b0bd204140d880e118f61efc78a889b0c1608040a8876a81c3301c0938b76815b03a40b3800d82c610842ea843b0bd20e2c18781bf104624840fa8f15113608540ae8153015a182c100876b0ace0384006889082cf058c03a81b30a86028c5e4803d16b1058e095813082a3159c0b14131884209dc109882281d310842ea843b0bd206440d1860510c2218c3e081f303ea0d6c0dc4075884210ec2f481050362455c0b087bf0f82248478a8863061e182c0b38200806f24ac03a40178baa10ec08280a3026203a44d3846b17e60d2c4b391ed0f7e00e41868037002e2f92074c59901d104c621085d5036600e40df813103e903a62f4815101d104b6367812c82cf49ec0b1c89b00c21db43b5866b02ce20540b1818906921cba0b3c2910526153a0b1c189102a0d1c0c640078f3e1ec4003415f848602242ea815f02ce07dc0448163160e2cdc4b3843d162a31a41e28af709162ca20b1c1f70112058c8ab87c1104a09dc3df889b02c2028c1c5853f049214fc19686df11ce224c1e1812d8e4e04b2124cb0f048b00f457741f78112028c12f41678baa059c0fb824882bf02242ea80a30a860914210825f0bce10f41368b0704e62c541c5830f051e208c4128921102a226c3f8835f0eda0bf40af42738a86457403486df0bee495a136c43d0bce150c051915702c216343df88e711360f143b686cf11e62cac01e8af8848b150c044824502cd097e2cc8b2084870224051858b018e1754121825f0bd2181443187c10499097e2c58b1d046e1f0443185a518722cca126c205174e091e8ab8b92840b31ec1028c1302c22faa121c247048610ec2ea85e90b1610744098fab0c0a21ac414827710c61f04410915703e607d41ad824d173e2d2c093860f171509361548402848714fc1214247818e162c04481670baa162c04482470493179c59b860510d61f2424e42478b1607de0fb9156848b022405185d5189e0dc443183c50f82455c594803d15ed090e2c5808902ce17a421d85d5048a06420b3c0a30baa2bfc2f38c4f087a05440b382431ed10916302830d10c61f046a1923c8273023c19e8138848700e458d86cf21b62bc211bd1571661079e2f0873f0d92079c3ae422da21e2ffa088c1110c0d089e87085d514b6296405e90df06950606707802a82a310e41878190811305440c08c711e8e02242f3822704c62e9a113c5e70baa08da044cf47005610940c08c7102a202245288a4314de111c1c5828f025620943bf8a670686114c612418182a206047a382270b9200ac21285d517a22e9c2f38447051e439c22f87bf06860d1444d8c010ed6065c22983e120ad089e7a3802b02a202245288063045a290a0c0c5d502a2022422c811f0bca089c0c08237887a024c5c583130a6648e20c0c227005610840a8808914a210f4521838b061e0a3c0c08823102a065c22990eb07c21fe4072422782a2028c1138093172e045c6678b9e844f054404480a314ba045c6678a6682a3179c0a891570f82218c0cfc599115d059e21e842110c2218c435889b0f8220a444981f5129a450c1c781b881cf2e2c5e480e717ad)) (q (ReplayFast.packedGroup 6 0x6cc04a800f00f6003c018810d08a2007c1f08c19166611240738175006d01ee08685a503f6066c46487390b8e08aa007c00f00f6031c017400f8ee202e4063803100e6179c0078bed17262fac030c599011d003e018807300f61694028800f16aa00c4039807b0b4a01440078b4700c22dba007c3cd07e6427c34887550eae3e6c00784da80c301ec02885a501e60f341f9869104520182079c27f16d20a3c079407b818e1dc4018807317a63054223853f01722fbc5d4828f084631ec3df8815068a01ec60140f386ce2dc2034c3450c6500f62c683ce806300f4355803122da03a2018c0b9007a42ac29f803d0d5630ac1589177008600c4034803902862b0c564843f030e1cb415b406995022a6c8f98a9e80630cfc1f7869102f21c04018867d227200c41fc823d001e3d3201ec03d018600f43b88da102e240341f580c50a7e1c9c2c985d50ac2073c034827f01e6304c5ff89db165d03ce2f2852d011e180c03a8b02807b1dc401e40ad847e055c1bf402d8ac217f401685d50bca010c56c8ac515b608fc0a88547011b1efc3e187c1106e2114431808c807b02e4063803d0ac217f401685e500862b64555808f8baa0fda01ec0c7007902361848602807b175405c85930bca09343e088630c0614ac01e852d16dd00f6047833d07e600f434881830eb501a636f806901e6495a03ac86110c63c543e08ca10459012e0638019803242ac09c80c3027a00bc021804b157e2b2c092844500ea2b5405c8ae707462ac203ac2b10031012e00c833f23a604f40fc8139008607042e9821d036a061c93d886301721f040bf40198096043c0798018809704e4017804300962afc56e812512ce0234558404b827204f4021808d00962b645558c7b015a01d2025c13d027217540468fb50086056c0a98abb00962ab20adc0c30072012c55341538272030c01780430a7e05740a9413d827a42ac09c815b00862a1409c804302b62a342e9802f152204f41588a8904421cb4757415b985604f609c804302b62a2c0af8a850272010c0178a910bca030c54385d502c604f43e0882510c609dc3038a89150214ac01e4163853204e40618a87022e0e5c544415f8272010c5468967011a2a0a0adc15b027200bc18c415b8272010c0a1808d0272030c01780430a7e054c0ad8ad9012a2aac63d87c110c622fa0adc139005e010c0ad81390186010c08b815d15a200f454e415d8272030c4b38aa9007a2a520adc12512ce2ac20a9c153007a2a5a0a9cabf1572045c55b408d8272030c01780430bfa05b42d4808d1cea15442c98ae682a32b6c8328aaa828703a40158a86827302e400241318ba2056a04ac02f012904b62128f8a825311448654127884e07f2041c1b101050496017819482230ecc04d40ed885a3e1a042c0ed010900960f4802481f300e45e140e986ae0492039c35700e5013e1ab804e8027136400940438362010a03ec1e900f9010629685331481001607c808902222c1c0748a430bd2028c5cb800522ee2eb42e98040822303e409380e90ba20444093859901ad04460029177085a028c51d8b950466044206bc42501ad049e07c8089000a14f419d8aec81f303e40028089014610b40939177046604a42f490e721c21efc2988f150eee2f5a094cb2102262cda093c005085a0fc407c80e90112028c5108a5d0baa108c8bb82330182004453a8a510f7e02f414784451b4a20541fe8345061a474c53340d78ba2058406b411d851e06ba07cc59901f10446164803881f303a400283f122ee004407c85a51b6a0444059885e82230cec3488ebf0eaa1c2415a873500ba3c0207cc00522ee174407c91570f82218c62140f98022022405180f904ca179487240f9943201d452d40e98d560012073c5e924e2455a06bc5e9042e181203ac5e90ba602f42be4067864e019a030c08f22fd002e2f3800a809710ec20f838b0c1e01d4411400b887a204a002c00501b2002c02580610bd2028c12687bf1e2a112410040618016039a025c005018e005a011c5d30591005e29b8ff28017001406c80a30baa108400b800b0bd210ec08482010f9a3c543e088231e1248f47be8463009631ec15480231d2a296a025c00b0bd2001406c843b04021f343e08109002e028c51d91571485008e00585d50bd2001406c843b0402071c3e6400b8112005c00280d90146002c0088023160a2bfc50a80b5120e14c46c087c50f8214543d688631afe047425786088047022400b800b0baa0014051804b0f8220940118579119d008e06c80f90045012e76b921a8047008c50c8b1f062a14c4471400b802e0014044800b0096022400b8a150a66179c2ea8607038e218a025c0170baa0224051804b104a1f0476b83331441012e0448017000a0364051804b01f2008e21e82770842175447684631436284c186824b004646d2025ca19062a14cc47140178842175400280d9002e17a421d83fb240208042c58f150fa6208c4518f7d08c60f0c186852b190a04b485b4017800a031c07980170112012c044853f00c220943e09157160d018657e84390842028c13b8463160200f48fc4017818e001407980890a7e012c00b88250f82455c63d8b36802f028c1c58245002d012e0518aff163e259c01c401784ee0e2c587400b9f3e4452003c5370bc21b0c7b9875d0df21b2484684090e32) (ReplayFast.packedGroup 6 0x195c352800f012e2e945d385e701e1003e034808d0026003c06181bd023e179c299809c804b211c362802506420dd2020c7710082004c034900d00860834046800f165e2cc46d081bd0a62013458140078ee201a403985e5000e00ac806808d0082004c5978b311b4214c42c680a9160501a63b88007011e00ac009810f001e02c40218ac5011a01b45f5853119d2047c0348bec8163001c0c0808f8082004c003877116390236009800f0182368480683c10086031c07081bd023e1dc42c685e50026003c0478a6c809b01a408f4041808214cc02640758b2e1b0c00e86c900b61c640488ce0809b01042ff8013001e03046d0900d02e2030c05c81bd07d6047c0628727009901062f48013001e0234020900d018636840b887210cae06f41f580110baa047c05880971af6360437a86f11af21d5c22d858b00ea180a058c5e9013b164c054404180260104087806d011a003c05880110bd2027405440b180b60102036c013000e0342020c00700260234007803900da09a4020858d0ee22fb2036c007007201b40468771016101b600980070b2e01b4068c771172501b6036808d8026003c0608da1201a05c41e0922f008602e406380e1088206f408f858d011903060098007001e1dc452c40b18026001c5f5865517250136220800f0161004e1be804d22ee010c0038013018200bc56381431592179c5658531021e16340548aa68183013400385c907da2bc2009c04d22ee001c00780130b922862026c37d009902c665081870f9a1eec3e080c0811b17a4301829b10c6061c0d0404da2ee010c003804d002600bc5638acb089214c42e98ac90b1a0c1414d8039030e0cac8e98ac2809b0cbc0268007085a08cc01c87771e2a21842f4806d02622e5a036c77704e21f32026c007001e0fb45154013800e003c502801314b501062ea8304800f0104087804d001e01b41e08771021e1b7c0038ba50bce14c40464097801e0f043b880b51749023617a8ba680db01b4046877121ce1f0443185d50082003c0878011009a179c04b85310c06027604e8593023d027605986df0bee36243b380030e721cd4398805d0dc20ddc09f868d0e3e1bec3ae875f061a16f420284090616238a04bd0e70f82218c0988c12811b01b4026800f018e1dc42f3841714d901b6020805b803a1b2438c806d000d01461f0805f192d01368558040807b00f45e840418ee2003c026826900b60104423869b0b2e1c4c2e7803d1826241c3e0886300a101363b8804c80f70f1401840698bca025a026c04100b6013408385d51dae1f0443185e702622f42026c05b00821dc42f3804d00d22aac3fd87c1174e218c0984069851e01041888423001e016c02684470ee20d5c2ea8ed70166117c3e283fd068a1fcc15d835f06c205b46f98de11bc60d041ef874b159e0efc600404d8ee2016c0268069174a179c20b8ba680d3016c3b8804d0082003c3618173003a102c5d391570f7e3c543bb80691605013614780410622108c22385e70ee2016c00785d51dae02cc026845f0f7e0ff435283451e2a1fe43bb807b002202740468bff082e3002046c45307c2023204ecaf507e635ea046c19701ca43aa03dc05b001e05cc00e86c908161c640348af50d2214dc12c40698bc217ec00b809c80b7461c02d917716ae2d642f3841680b7461c216835700b60cd4068405ba2ee01042ea8069005e010c02d87bf0f861f044228863153a01ec5578ab10bce0584073407b8a6217f405885e7015101a68bb85d50082172483b8069040608e43df8aed084a0a3c8d88af280d345dc02087770f9a1f0402dc90721ce01ea028c5e50a66164c301404180d2010c020808d01c2016c00785d5084a031c8ab81610f7e1f0c3e0884510c61dc42f38a6d01ce047c1348051078202e4079c28f2361039e2c6854703a6180a046c043001e1724042c02f1416283403185e70b1a151c50683570baa0a0404690b080d3010400791771ee600742cb805b08361c4c1e080c7007a0a3c08f806921da02e2034d15723621efa020c0f300860104070805b001e096c2f3808500d2047a070c00f0ee2282202dc00f00b5021600785d5018e455c0b0858d0a8e02143e187c9108a1dc42db830914d90106079800f0bce010450f8417144101060798043001e0104501802f141a111483b8a0701cd0106079800f0bce0104527841714a1010600780f30bce0104031806984d20144222842500d2105c5338a430ce20302034c42503fe29940348a74808303cc00785e700820434212841714ce28cc07081b70d221b3c36540e1888a290c533828f01c1043653291f314e9010600780f3085a474c1d5830d021a04cc22583f1245e049c52180410109049e14780df041e049a086c00f146103ce00785e722ee007412d87130e3e1c6422480c7007a455c08f87bf1e2a080406c80911969031e007877114dd02e6007877114c5025e2c680a8812b1eac11c40858bca07248ab407ba2ae2eb2030c7130079014e2938874806f14dc0294031883a4562007c00f00621aac0d24031801e00c4355917718560ac4021837d15222b9c5658ad508920d148ab84250f7e205405c8ab1051e41b455f401f8bc244542678085012d003e3b8800f0062007c0d98095021e06cc01b81bd17da2fac5c985e700c100de2f38bef02aa305200fc00f0062))) (q (q (ReplayFast.packedGroup 6 0x41e0008772820700045e640ff80022fa2078c001181503be0008c0481d7000453e40e980023082073c001167d03960008ae881c3000460740db8002306a06bc00117bd03460008bb68193000459d40c780022cb2062c0011645030e0008b348183000451240b980022b7a058c00113a902b60008c16815300045cc40a580022fda051c00114c102760008acc812f00045fd409380022fc2047c00115ad02360008a46811300045d1408580022c2a041c001176101d60008baa80e300045da406d80022a8a034c00116cd01860008b4e80af000457d404f80022db2026c00116fd012e0008b7a80870004508404180022f6a01ec00117a900e60528123232d00ce2ac84a5038900be210854d220500b60008a7314d60f14530402b800208c2012c16d04cd008e0008032804300045d1872d176d007e389800a80331b0c00e82ff033a339a00bc001187d00360068013800232f2007c00116e900360008a73148e0c3c52a400b87e60a1a003c00116b9001651b8001800e00046d080a28003001c025804d00d20034002802b0026000408f80430016003a000c5d50bce0014007800706c6165408c891121ca2e444318b9315fe1f0421081f30002036a009cac501262a9a006c02b000e0b2a002c007001a00148bb8018800b00342168005001e004c191801722ee020c0108aa0802f001c2ca858d141a044c0274013804a003601c801300560032009c02b002500362ea8007087a046c0b68069001a28340498aae8027001c0b680ad1bed001601c800480171b7c00b40058016179c009801f001e001c0028117111a00bc0118ad2800b003c00385d5111a00bc61c886110c6226c3e08c610472300456980ab007a0012009c5e70026007e134801f000e175430288630f821fec85891570502439455740138bce002c0038013087a165c002888d005e04dc0c840138bce002c0038013111a00bc5068adb21ca2abc216800f05320c741eb91a880270104005c5d5000e010c00785e70c0a2184431886b11361f04414806118c2004c20e843d0daa002c2318f690e4e0c34367802d021e00140bf402d8786001c021800f021600b454e811313fd00b6094825508a2001c00280ef08660a6402b8f5b00ee0b5c09d82d28027175400385e70c0a218444d88630f820184630800f005a42ac009402d8baa001c2f3860510c61f04030800f00d20014016842d01d501a6087800e80c3010c00f826903b90096216800f089a001c002831d08dd004e0128012809b42ac007403d8d9a0322015c00f000e008e0878004803f001c002813904d1005600f81d8801f001c025803d002a008c003802b009a30ac0078269011245dc034404d802a008c030810504d201b2015c04d00e2001c0028015004600ac0038597022600bc5eb4071802a008c015802f157901b60038089154a024c55c4061802a001c00781390032007c55f400f802a001c0078a02809b0054011802b000e012c0178a50802b00540218447004600ac003804d02ee1b3c3d283af113d013600a803d808607640114015807a013400a80230056001c089806122ee0492030c007022600bc027d17715c1013600a8023005630ac01e8a0d005e018c8bb8020807b008c2e48015809a0054011810503b100562f38447000e008c015804d009e01b4413882101fe005401e8124809f01340828015004600ac003811303b22b6200ac04d002a01060038597000900560038005004600ac02085d500290106011802b020a001c2f385d50082218c3e0811322ae304a026c04d004600ac003804f00c2012c011802b088e001c2ea8597222a28040b280ab051e0ff48194061800e012c504404f800e0064042404d804600ac00385d5000a013400ac6c507ba211c38c809100121a2437c86fb0a560052026c007027200141348a6f005f001c017403d8222001c20e8313009a00f2017c02f22ad00f600384390205008e0118039800e012a011c023007a285c0038039000a2bf4542808301262c4201cc023007a285c01c80070b2e044c589403d807a03a40118447009e01c48bb806080e3008c01e80e9088e013c2f380710af205ac00390e503222c0a039c53700e901c6223804f0b2e01860038043151a044c543404f800e17544fe8a190106046c50e403d800e00142cb8023000e00142238269007a01846d08007000a0cbc0278b1f025e2c72030c00701fe49ec59b404f90c621ac3e08829046e0c4c8e3403d84d2368450c8a2100c2211a00bc0171969008e003802322ee00f42cb80a3000a05b47b98df70836013c01c816102122f42027c007014600140b68df70bd2254c056403d8046001c2cb80a3000a0b2a011c0070086008401e80e9009e01a40118071024901a600380430072044c55d404f941a018c0348a04807b001c002826908661b14039808d0072013c197875f0e26042401e408d800e00142ea85e90eee3c5443081091b420cbc0204073800e00141348073007201a45284073800e001413485d50042164c222800722160b146138f690ad20bac732888b1c5901c600380430222008c0f191fc80db10741674069800e163406b404d89e214c40f140418042047c003927b0c0e29bc2988c12805f1f040384025920e2ffa010c007005e00840024013858e29ba007c2690009001e3b88069000e0104012900d0026) (ReplayFast.packedGroup 6 0x27c05d803301aa024c7bb8157084602cc8c840d587923c5c8be4033806602a205dc44102160234051802d1eee0d1404381570269027e015810b01aa03aa040c44101023684015800d021603ac1e4802e8103110404080930146025c1e48071005d02060d8816d02f607e41e381571bc6375c1fa912f0d2236dc2f78f77013e115c3e687270b161f043a780450e2603740ed810a806b03bc0fc8113005603fc1e58125010200d462c8313006602860878102810317bc41188251e2a1f0492d8ca90732028408d80d9113a040a03fc443026e18ac0f7407782ae02cc6f08ffb1af101b60158907012501762ef8022809b0314052816918f50126014800f062a0122014c00f00ee02dc18a802b020a31ec3e287f306b21efc78a878b084604a4036845109b20a9400883c3087a100c7c9804d199e1b7c02b80291b12457c11a876702ea35d4001892b055a1cdc02e8d8680ef00ac034406d89b20a940828011016e049c1a08d7880d702cc05e810880830204036401581ee02ec03f80771e8e01ac00a804080e303e41898092808302b4189804080d700248768f4701ee01fc0388101084a165c04d80ad01e2055c4238123068a1c4c03541018b2e029207bc07f00ee03dc059810081ef01fc07b8101802a020a07ec159012d03de00480f7002a026a07bc015084e01fc03b8071014a055c0f787bf0f82209407b8f4721da02b413f803918b103de216804b07560cec0788345078e110c40a8101051e010203fc07f00e2002426c809b00ee052c04b40cd851a0a3c38e80f880ff01fc06690ed09b201dc004809b084a0e9c3e287ad0f7e02d409084251e8e0c344c480d781de00f40798074819b43b403b800909b2026c21283a70f86201c03f80bb01de02fe4da82ee81770cd409f407f8012136404d80771e8e43b4091807e815f0cc409f407f88b202d4096830d027e004a03bc02300ee042c227842d00fb24640024077804601c40518f4721da044408980eb08da04ac00f4071804627847a3802b0012010c0a4811302160f2421e8da101d60034017404581f2455c06b403f8842215c0f980a502c203a201dc127000900e605680a5078a03c201bc0710159007e4da808c801300ec0cc85a5040e01dc0f281e1008a01f42e780cd00fe036487691f119d231c400f811301de040c210831308ce02cc0048088803f081c03b81990b4a078406691f103ca006c6748c71006e00f407c80d7003e11b201bc20700ee06642d281e503c2011407b80bf0a96495428e80cd01fa47c42fc877b03260504874827d04ba10148768c71036207e42b081430422090401f803701d600b40978109007212246d18e0d015e02ec0c54037840e01dc0cc85a503ca078402280f7017e152c92a851d019a47c400d81930e6201f42e7807f01b209f40a384210626119c05980b50d22002401b8082828f081c03b81990b4a078406690e9086a31c404980db068a051c0048074828f109414780b3102a1efc8314143807e050a03bc1990b4a47c46748c7107860f841f983eb00ee0a142d180ce8287389c71284b31c45033e002800f009e01a4026812722ae00c679880308143215c0784077a1d210142d282070e821d1439883f319d247c40cc8c7100ee0c7c92a407784fa145428e86f90e0201dc1a040098bf216940cc827d0142008c10390e9081a1014207800903c20fcc0a140098332169413e820701fa43a412e840f080a17e40508023028e075400d82230662033c00487310325051e2fc85a5033209bc1d8414383be053c8fa81c305b104fe36283dd108e1c640048091073504be0f484cf0bc20bcc1d4403fa12a123c78e803e825b10840d340a7878a0d1409685d9102e0d7403d40718bb214bc24480b504ea157202cc02b027d00ce02c807102ae00cc053858b0b422c245838547079e17648ab87130f86211400e855909122c12053c03302ae0d5c0d8908f0c2e28542a08011040611ea019c15706ae06c40b68033014e2e7c0bd8dd7210e06a2053d0830bde11240ab858b0b422ecc0be88d5079641dc5d3403382ae17648ab87bf0f8621243de8845014e050c0a38deb0b4204bc2f6817d0a8e00cc2b6412f86ae2d348c383df17520f2c09741478b16420a053d1570f7e3c542ec817b1ee2051c2f180a6828706c42ce8deb0b4206a463b8ba080e301641ab808500e2455c3e187bd0b3a01848c3807507960a8c097817b07be022202cc0590286167403841438bea0164053c58b217901660a1815102a617d42ef80a70c2a01640ad83cb02a9056e2a28a3e82ab177c2fa8157084a06c46f1907902aa10141048175101e2d2a02cc0a702ae0d5c0d8810500b20f2c6f1874b02aa406404c90a901023eba02ccba700b2052c5d241558bea177c30a85a107be41e4202820b0a2206aa0a9c1510286055c011808d00c2461c03a83cb1bc61d2c00e8083002218d20a8c357036205b20a1c15706ae06c40b68dea827f008c046413b865604ea09ecf47010904de0ab918d026d04ee19d80068273461c0024137868a055c8d241319cf6348425e8e588143028413d8076825f06c48cc40018002093a04dc001013504a600091e0824f00046574125800232fa091c0011971046e0008c1082330004559411780022372089c00114d504460008a54821b000458c410b800229ca084c00114f1)) (q (ReplayFast.packedGroup 6 0x5b401680330266211c2cb82e30e96003e04d8de3001e0f2c03440339f6200040b8800d005a05b4018800b09b21b2400e8f7303ce1c643a58407080a000c6f68def0772199431e86450d0e1a4c029400b800205c4016816d00460014008800a801b00cc7d880010dd2474c35e86b300be1b14361802300420f843a8871900260014008801f01c600346cb8d9d09523662019cfb100021ba48e986c50d8605c4011801480633ec40008171006200d401640319f62000401883df006500c60108fb1000205c40118031006b0f84019c7570e121c7c0484031800a05b404c804119fa33ec25f8cfe805f35ac016c02d013a0584072402d82ae03f2010c02100571c7c130402587720eec32286a10299008637386ef24e6211c00e90190046001400f80110dbe00346bc40158022001400f809b02da35ac03e81570105004e38f81ac8017007c6b540058016010c0098171000a04e4085800b0086028c1e583df0049002e0058cb30001002e01081090016030401583f1005a00bc0468133002900be08b8015089605c406f80a2805b00ac088813b23cd00ae0608021021200ac08885ef0002043c0468c7b0f7e019c002402b80420304224802b015e0012015c2dd02160424046800d00ca0a3c35283870cae028a010c02122ee042a010c45900e5002e060800b0212010c010842d201a41dc05180eb226203ec0894021a01a042c015804280170304021800b02160084015c0a3079600d401283df000900862ed8da1011a02f493287bf1e2a3ddc0b881128017176c83b81131eee1f343e08c7b1906023486180a28013004408a80048003004c00a80010136403404d91770172002418a85970231002604d91770172023c04e83c5083a10dc22e88250f82455c0724001802a00240058001211200540828009001600ac000802d0042043c01d402d884a1084049402180120054005802b025201a4027804b001e00c41d34001805601a403080010096108c024842d07e243440768057023a001a005c015001245dc015810500b604a40674009801245dc00a810500e500261f98009002a429c005401f820a018a005c01f020a1a4405781bd0b4a0044005871f091a008401c80b50395008671f8e3d097238e200fc105023e00ac05780110042007c0318d7a804300ac08280c7010202ec193807c803f007c1e280c50152061c026401f8186024c8f980da80130054016802b003e002401785d9007e02bc01980f100420292019c0b50f8220943df88491136041408f85d9084210f40158691015e00cc04180a901fe11742f5872d21f61b3c01b832701f20a3c40a838d19c500de06686fb0d4a0862019c43d004202240408387051a0a3c8c08102805f00ac04b80e901c2215c0578021878a10f408287bf0f822024412807b18b20c34006802103d900b600f80db003e0054015809301de0d1405681050012047c03687bf084a110c40a889b21f61a6463087c3108a1f1441e88490e5a17ac05881610a8e041c45380370e261c5c38a800b0c7e162c2b5401f885a0cec79c401580260054011804300460fb400240158046004c02180230216044c00a83c3005a36848068657000a0234075922d0212004403586a5091236b422d8d9500ca0c9c08840158046042c01180150146007c423871308da03aa00fc023011a10dc05380ea802b008c6d08059201a0fac0758109002201ac91684891b45004e00a80230026044c08583c9003e368402c900d002201ac6bd83e90009007e011810b022610dc1e480a3068a03ac053801f18a9004e0098023002a0114015802f007a00cc06280a901fe0f2421b8c6b03b20292019c03d00660224059843d025900ce01e83cb0056021c019403d836200ac01180750126108c03b80b302ae07bc00787bf064e035a017c02f007a0cc4007402f8056015407f83c9086e00bc04b405580560f2c02a83310642008c06740558362094a009c015008a0c34009803d062601c402a80a080e300ac087807080ab10dc362843300aa087c03f4055868a10dc362843305a60a3440c80be807b1b14219802b01de030c049842502ae0f1c1a28055007a10fc03f821f05a60b5414680ab231501fe1a283c7084a46bc8a5813680ab032c02a80ad043e034a009c02b002602040418345010a01d421180b302ae01fa042c3150279020e04983150151020607783150111005e00b800e80fb00446bc8063816a01ac0414015808a008c03e802b01d6044c06081d700b2242c3df884901ea0054031407d808a02044238d250e26173c03e823b018a3cf4177407d810234942e788470e2645dc022807d018e03c407f80e1120e055c3e1884521ae005408d4081808a01f48bb842d0102021406280c70192109c48390a50f7e03cc08640818102113c2168919009d0206022807d22ee02040548083120e1efc404801502de0342040c08100d210b422789188103008c8bb806b002206c40ab847a80fb10b401180c1089e01f2022c081004617bc8bb90ab013e02ec7b887cd065e01140468111082a028a022c32f0bde3dc43e887ad22ee011405280f901520c4405b8120808b0cbc2f780d51ee21f343e0804481ab17bc7b887cd0f8245dc20a8907010502ee08980f1020603fc1bc8398813f17bc01580eb02263dc43e7878701ea10a40314081804600d601a8081021e) (ReplayFast.packedGroup 5 0x31f620002001cfb10046000c36186c50d7a1acc02f80090022001400f802e800705c4004800d002e004c00590930266211c1ee85970d360cc42de8ca300be009c34480070eaa000c6258413081e40041dd8683001e0744161400787c205b40168df7004a37c2001c01300161a6c84981330b720034198859702e2000c78f800e80070024009800b07ba005c34d85bd1946009c34486f9108e165c02f87551896424c0998005001a0cc4087830d02e2000c00788f9000e00540e6801b077a222c1614007a126165c34d800f0006211c625852b0b9e10cc003802101560064168876723be394c0238d1b097a39da00cce590262095c0e88683077900566fb87671be1003e0b6802d001d004e0068009065a008c02e854520321d8c37c87490031002e00b800d02e2002400591770d923dcc00a8407080a102437c82f10a82009c014800500560f7c208816d005a0104678400b80261d8c2ef8005003e002c00e871f0012004402f802f9b12363c012c7670005004e0058017003a1c7c013800900261be40068171080e1014216802b0a760092014c02700be01bc01440258022001400f80248057017c1f0805100530ee41288340803b002400986f90a560044006830d02e207ac80c875d000a007c2dc85bd0b9e0074012c16d005d0076002801f083623e41f087511a6e14a406c8f0a8017002400986f9001a002c0f5875d0812154a005c0090542004c00e85b90b7a177c3518413081e0a7c012873f00161d2c1dc83bb11f201e4445819718ad0096009801d0bbe18942468005003e00440e5402180d2058404a80dd01cd0076004821b0ec5004e00b800d0d1a1a24348802720ee004a00bc719044a16ec3ae40138dc20d02006c1710012474c37d8691027e004c00a802300190056344868d001200747b9871908120512009c0090df61a2434685df20321d8c38c87470812009c35185c30c2500360088005002e007c00a83e11b260184014804a801300847d880230002002434886e50dda474c009813f0019004e0048fb1000200747b98749002600663a3873d080e1014045400d800a005c7b28011003e36546cc8d9f09be012a004cfb1000241dc7d8800100660f8401888f900420034381802300120cc401586c9003a3dcc2f081e70a12006438c8407080a0092015c021001a1c0c00483311f620004019802b004623e41f0875f0ea234dc002801f002235fc6c084a91b0900267d8800100660f8400680210e0600c401183910682004c17d82f9003a1d7c2038fa103a20022019c00d00623ec400081710042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29323 : (runProg 6 (evenMask 217) (s29323,get4 s29323 0) p29323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h36 h56 h63 h80 h103 h106 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4736,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),(R Z5656 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2456,(R Z7277 u128 128),Z2456,Z2456⟩⟩,⟨⟨(R u36 Z159 36),Z3818,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1036,(R Z4921 u20 20),Z1036,Z1036⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6278,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4080,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1195,Z5210,Z1195,Z1195⟩,⟨Z1970,Z6761,Z1970,Z1970⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z7826 u128 128),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z522,Z4370,Z522,Z522⟩,⟨Z1356,(R Z5403 u20 20),Z1356,Z1356⟩,⟨Z2237,(R (R Z6938 u16 16) u80 80),Z2237,Z2237⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z900,(R Z4777 u106 106),Z900,Z900⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5797 u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2505 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3883,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1088 93),(R Z4946 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u36 Z1820 36),Z6366,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2719 113),(R Z7604 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4202,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u120 Z1231 120),(R Z5240 u106 106),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u103 Z2025 103),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z555,Z4428,Z555,Z555⟩,⟨Z1382,Z5448,Z1382,Z1382⟩,⟨(R u124 Z2274 124),(R Z6981 u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z953,Z4804,Z953,Z953⟩,⟨(R u29 Z1565 29),Z6030,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3999,Z276,Z276⟩,⟨Z1119,Z4974,Z1119,Z1119⟩,⟨(R u36 Z1836 36),Z6506,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u120 Z2773 120),(R Z7684 u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z406,(R Z4254 u20 20),Z406,Z406⟩,⟨Z1248,Z5298,Z1248,Z1248⟩,⟨(R u120 Z2070 120),Z6841,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3082 124)⟩,⟨⟨Z581,(R Z4488 u106 106),Z581,Z581⟩,⟨Z1412,Z5515,Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1017,Z4833,Z1017,Z1017⟩,⟨(R Z1629 u16 16),Z6114,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2558 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z317,Z4031,Z317,Z317⟩,⟨Z1152,(R Z5022 u106 106),Z1152,Z1152⟩,⟨Z1937,Z6622,Z1937,Z1937⟩,⟨(R u103 Z2829 103),(R Z7758 u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u14 Z478 14),Z4322,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1316,(R Z5341 u20 20),Z1316,Z1316⟩,⟨Z2189,(R Z6873 u128 128),Z2189,Z2189⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R Z614 u80 80),(R Z4596 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1449 124),Z5572,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7190 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z773 u80 80),Z4740,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),Z5674,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2460 u16 16),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z178,Z3825,Z178,Z178⟩,⟨Z1040,Z4925,Z1040,Z1040⟩,⟨(R u36 Z1723 36),(R (R Z6306 u16 16) u80 80),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z356,(R Z4095 u106 106),Z356,Z356⟩,⟨Z1199,Z5216,Z1199,Z1199⟩,⟨Z1974,(R (R Z6779 u16 16) u80 80),Z1974,Z1974⟩,(R u113 Z2921 113)⟩,⟨⟨Z533,Z4380,Z533,Z533⟩,⟨Z1360,Z5422,Z1360,Z1360⟩,⟨Z2241,(R (R Z6942 u16 16) u80 80),Z2241,Z2241⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R Z4785 u20 20),Z908,Z908⟩,⟨(R u93 Z1527 93),Z5962,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2509 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3894,Z244,Z244⟩,⟨Z1098,Z4954,Z1098,Z1098⟩,⟨(R u36 Z1824 36),Z6394,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2755 u56 56) u62 62),Z7637,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z385,Z4208,Z385,Z385⟩,⟨Z1235,(R Z5251 u106 106),Z1235,Z1235⟩,⟨(R u103 Z2029 103),(R Z6805 u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u63 Z3011 63)⟩,⟨⟨Z561,(R Z4442 u106 106),Z561,Z561⟩,⟨Z1388,Z5458,Z1388,Z1388⟩,⟨(R (R Z2290 u100 100) u106 106),Z6993,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),Z4813,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6046,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2529 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z4008,Z289,Z289⟩,⟨Z1125,(R Z4984 u106 106),Z1125,Z1125⟩,⟨(R u36 Z1840 36),Z6546,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u126 Z2777 126),(R Z7696 u128 128),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4266 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1261 29),(R Z5318 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),Z6848,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z591 u16 16),Z4518,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1419,(R Z5525 u106 106),Z1419,Z1419⟩,⟨(R u109 Z2324 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1021,Z4843,Z1021,Z1021⟩,⟨(R Z1653 u80 80),Z6138,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4062,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1164,(R Z5037 u106 106),Z1164,Z1164⟩,⟨Z1946,Z6658,Z1946,Z1946⟩,⟨(R u120 Z2870 120),Z7769,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4334,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1327,(R Z5352 u20 20),Z1327,Z1327⟩,⟨Z2209,(R (R Z6886 u16 16) u80 80),Z2209,Z2209⟩,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4603,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1454 124),Z5593,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2386 45),(R (R Z7194 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4746,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1491 93),Z5693,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2483 u80 80),(R Z7382 u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z188,Z3857,Z188,Z188⟩,⟨(R u29 Z1050 29),Z4931,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1761 u100 100),(R (R Z6322 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z7524,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z363,Z4104,Z363,Z363⟩,⟨Z1204,Z5224,Z1204,Z1204⟩,⟨(R u103 Z2007 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R Z2942 u125 125)⟩,⟨⟨Z541,(R Z4396 u106 106),Z541,Z541⟩,⟨Z1368,Z5431,Z1368,Z1368⟩,⟨Z2246,Z6951,Z2246,Z2246⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,(R Z4790 u20 20),Z923,Z923⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5990,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2513 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z260,Z3983,Z260,Z260⟩,⟨Z1107,Z4960,Z1107,Z1107⟩,⟨(R u36 Z1828 36),Z6418,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7651 u128 128),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z392,Z4218,Z392,Z392⟩,⟨(R u120 Z1240 120),(R Z5261 u106 106),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2045,Z6822,Z2045,Z2045⟩,(R u124 Z3028 124)⟩,⟨⟨Z565,Z4450,Z565,Z565⟩,⟨Z1400,Z5476,Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R Z7008 u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R Z4819 u106 106),Z971,Z971⟩,⟨(R u93 Z1590 93),Z6070,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z296,(R Z4022 u106 106),Z296,Z296⟩,⟨Z1142,Z4993,Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z6570,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2802 63),Z7734,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z459,(R Z4280 u20 20),Z459,Z459⟩,⟨(R u93 Z1292 93),(R Z5327 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,(R Z6855 u128 128),Z2151,Z2151⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z600,(R Z4528 u106 106),Z600,Z600⟩,⟨Z1441,(R Z5535 u106 106),Z1441,Z1441⟩,⟨(R u45 Z2330 45),(R Z7117 u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z4853,Z1025,Z1025⟩,⟨(R (R Z1657 u80 80) u128 128),Z6202,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2590 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4066,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1175,(R Z5195 u20 20),Z1175,Z1175⟩,⟨Z1950,(R (R Z6749 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u120 Z2878 120),(R Z7786 u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4343 u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1335,(R (R Z5366 u20 20) u106 106),Z1335,Z1335⟩,⟨Z2217,Z6906,Z2217,Z2217⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4652 u106 106),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u124 Z1458 124),Z5603,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2409 109),(R (R Z7198 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4771,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5732 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7402 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z192 u100 100),Z3875,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u93 Z1070 93),(R Z4939 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1808 103),(R (R Z6342 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2694 49),Z7546,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z372,Z4194,Z372,Z372⟩,⟨(R (R Z1226 u20 20) u56 56),Z5230,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u103 Z2016 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z545,Z4422,Z545,Z545⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨(R u36 Z2253 36),Z6974,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z4799,Z932,Z932⟩,⟨(R u29 Z1555 29),Z6006,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3991,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1114,Z4968,Z1114,Z1114⟩,⟨(R u36 Z1832 36),Z6458,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2768 126),(R Z7666 u128 128),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z402,(R Z4228 u106 106),Z402,Z402⟩,⟨Z1244,Z5279,Z1244,Z1244⟩,⟨(R u103 Z2060 103),Z6830,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u124 Z3035 124)⟩,⟨⟨Z573,Z4471,Z573,Z573⟩,⟨Z1408,Z5509,Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,Z4827,Z985,Z985⟩,⟨Z1606,Z6090,Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z4027,Z300,Z300⟩,⟨Z1146,Z5003,Z1146,Z1146⟩,⟨Z1924,Z6602,Z1924,Z1924⟩,⟨(R u120 Z2817 120),(R Z7747 u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4296 u20 20),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1309,(R (R Z5333 u20 20) u106 106),Z1309,Z1309⟩,⟨Z2158,Z6863,Z2158,Z2158⟩,(R u126 Z3202 126)⟩,⟨⟨Z607,Z4535,Z607,Z607⟩,⟨Z1445,Z5553,Z1445,Z1445⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7178,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1032,Z4871,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6254,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4074,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1181,(R Z5202 u20 20),Z1181,Z1181⟩,⟨Z1965,Z6755,Z1965,Z1965⟩,⟨(R (R u120 Z2887 120) u128 128),Z7797,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z515,Z4350,Z515,Z515⟩,⟨Z1347,(R Z5384 u20 20),Z1347,Z1347⟩,⟨Z2229,(R (R Z6934 u16 16) u80 80),Z2229,Z2229⟩,Z3319⟩,⟨⟨Z724,Z4675,Z724,Z724⟩,⟨(R u29 Z1469 29),(R Z5632 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),Z7249,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z750 u13 13),Z4737,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5657,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2457 u16 16),(R Z7291 u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z162 u20 20),Z3820,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1037,Z4922,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6294 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,Z4087,Z347,Z347⟩,⟨Z1196,Z5211,Z1196,Z1196⟩,⟨Z1971,(R Z6763 u128 128),Z1971,Z1971⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z7831 u128 128),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z524,Z4374,Z524,Z524⟩,⟨Z1357,Z5418,Z1357,Z1357⟩,⟨Z2238,(R (R Z6939 u16 16) u80 80),Z2238,Z2238⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z904 u20 20),Z4778,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1505 29),Z5802,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1091,(R Z4947 u20 20),Z1091,Z1091⟩,⟨(R u36 Z1821 36),Z6374,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2731 u125 125),(R Z7611 u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z380,Z4203,Z380,Z380⟩,⟨Z1232,Z5242,Z1232,Z1232⟩,⟨(R u103 Z2026 103),Z6796,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u124 Z2987 124)⟩,⟨⟨Z557,Z4434,Z557,Z557⟩,⟨Z1383,Z5449,Z1383,Z1383⟩,⟨Z2275,Z6982,Z2275,Z2275⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),(R Z4806 u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6034,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2526 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z277,Z4003,Z277,Z277⟩,⟨Z1120,Z4979,Z1120,Z1120⟩,⟨(R u36 Z1837 36),Z6534,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z7686 u128 128),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4256 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,(R Z5313 u20 20),Z1254,Z1254⟩,⟨(R u120 Z2072 120),Z6842,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z3086 124)⟩,⟨⟨Z585,Z4494,Z585,Z585⟩,⟨Z1413,Z5516,Z1413,Z1413⟩,⟨(R u109 Z2319 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1018,Z4838,Z1018,Z1018⟩,⟨(R Z1630 u16 16),Z6118,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2576 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z321,Z4032,Z321,Z321⟩,⟨Z1154,Z5023,Z1154,Z1154⟩,⟨Z1940,(R Z6626 u128 128),Z1940,Z1940⟩,⟨(R u103 Z2832 103),(R Z7762 u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z483,Z4326,Z483,Z483⟩,⟨Z1321,(R Z5343 u20 20),Z1321,Z1321⟩,⟨Z2197,(R Z6877 u128 128),Z2197,Z2197⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩,⟨⟨Z615,Z4597,Z615,Z615⟩,⟨Z1450,Z5589,Z1450,Z1450⟩,⟨Z2382,(R (R Z7191 u16 16) u80 80),Z2382,Z2382⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z774 u80 80),Z4742,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),Z5675,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2461 u16 16),(R Z7342 u128 128),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z179,Z3830,Z179,Z179⟩,⟨Z1041,Z4926,Z1041,Z1041⟩,⟨Z1737,(R (R Z6310 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u120 Z2661 120),Z7505,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z357,(R Z4096 u106 106),Z357,Z357⟩,⟨Z1200,Z5217,Z1200,Z1200⟩,⟨Z1975,(R (R Z6780 u16 16) u80 80),Z1975,Z1975⟩,(R u113 Z2927 113)⟩,⟨⟨Z534,Z4386,Z534,Z534⟩,⟨Z1362,(R Z5424 u106 106),Z1362,Z1362⟩,⟨Z2242,(R (R Z6943 u16 16) u80 80),Z2242,Z2242⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,(R Z4786 u20 20),Z920,Z920⟩,⟨(R u93 Z1528 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3950,Z247,Z247⟩,⟨Z1101,Z4955,Z1101,Z1101⟩,⟨(R u36 Z1825 36),(R Z6398 u128 128),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7643,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z386,Z4210,Z386,Z386⟩,⟨(R u120 Z1236 120),Z5252,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2030,(R Z6817 u128 128),Z2030,Z2030⟩,(R u63 Z3017 63)⟩,⟨⟨Z562,(R Z4443 u106 106),Z562,Z562⟩,⟨Z1389,Z5459,Z1389,Z1389⟩,⟨(R u45 Z2297 45),Z6994,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,Z4814,Z967,Z967⟩,⟨(R u93 Z1580 93),Z6050,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z4014,Z292,Z292⟩,⟨Z1132,Z4985,Z1132,Z1132⟩,⟨Z1871,Z6554,Z1871,Z1871⟩,⟨(R u126 Z2778 126),Z7699,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4270 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),(R (R Z5320 u20 20) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6849,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3094 124)⟩,⟨⟨Z593,Z4520,Z593,Z593⟩,⟨Z1425,Z5526,Z1425,Z1425⟩,⟨(R u109 Z2326 109),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1022,Z4844,Z1022,Z1022⟩,⟨(R Z1654 u128 128),Z6146,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2586 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z331,Z4063,Z331,Z331⟩,⟨Z1167,Z5042,Z1167,Z1167⟩,⟨Z1947,(R (R Z6716 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u120 Z2872 120),Z7770,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4335,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1328,(R Z5354 u20 20),Z1328,Z1328⟩,⟨Z2210,(R (R Z6902 u16 16) u80 80),Z2210,Z2210⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4604,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1455 124),Z5599,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7195 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4768 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5718 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7398 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z189 u100 100),Z3861,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u29 Z1051 29),Z4932,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6326 u16 16) u80 80),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2681,(R Z7530 u128 128),Z2681,Z2681⟩⟩,⟨⟨Z365,(R Z4190 u20 20),Z365,Z365⟩,⟨Z1209,Z5226,Z1209,Z1209⟩,⟨(R u103 Z2009 103),(R (R Z6785 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2946⟩,⟨⟨Z542,Z4400,Z542,Z542⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨(R u36 Z2247 36),Z6971,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R (R Z4792 u20 20) u106 106),Z927,Z927⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5994,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2514 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z261 14),(R Z3986 u20 20),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1108,Z4961,Z1108,Z1108⟩,⟨(R u36 Z1829 36),Z6426,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7654,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z398,Z4220,Z398,Z398⟩,⟨Z1241,Z5262,Z1241,Z1241⟩,⟨(R u36 Z2048 36),Z6823,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u124 Z3029 124)⟩,⟨⟨Z567,Z4451,Z567,Z567⟩,⟨Z1403,(R Z5488 u106 106),Z1403,Z1403⟩,⟨(R u45 Z2303 45),Z7009,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z4820,Z979,Z979⟩,⟨(R u93 Z1591 93),Z6074,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4023 u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1143,(R Z4995 u106 106),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6574,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u63 Z2805 63),(R Z7740 u128 128),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4288 u20 20) u106 106),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1293 93),(R Z5328 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z6856,Z2152,Z2152⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z601,Z4531,Z601,Z601⟩,⟨Z1442,Z5536,Z1442,Z1442⟩,⟨(R u45 Z2331 45),(R Z7136 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1027,Z4854,Z1027,Z1027⟩,⟨(R (R Z1658 u80 80) u128 128),Z6206,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2591 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4070,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1177,(R Z5196 u20 20),Z1177,Z1177⟩,⟨Z1960,Z6750,Z1960,Z1960⟩,⟨(R u120 Z2879 120),(R Z7790 u128 128),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4344 u106 106),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1337,(R Z5367 u20 20),Z1337,Z1337⟩,⟨Z2220,Z6907,Z2220,Z2220⟩,(R (R (R Z3290 u56 56) u60 60) u62 62)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4654 u106 106),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u124 Z1459 124),(R Z5618 u106 106),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7199 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4772,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,(R Z5733 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2491 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3880,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u93 Z1077 93),(R Z4940 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2700 49),(R Z7551 u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4195,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5235,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u103 Z2021 103),(R (R Z6789 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z2976 124)⟩,⟨⟨Z548,Z4424,Z548,Z548⟩,⟨Z1376,Z5443,Z1376,Z1376⟩,⟨Z2255,Z6975,Z2255,Z2255⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,Z4800,Z933,Z933⟩,⟨(R u29 Z1556 29),Z6014,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3992,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1116,Z4970,Z1116,Z1116⟩,⟨(R u36 Z1833 36),Z6462,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2770,Z7667,Z2770,Z2770⟩⟩,⟨⟨(R Z403 u80 80),Z4231,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u120 Z1245 120),Z5280,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6833,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R Z3051 u127 127)⟩,⟨⟨Z575,Z4478,Z575,Z575⟩,⟨Z1409,Z5510,Z1409,Z1409⟩,⟨(R u109 Z2314 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z986,Z4829,Z986,Z986⟩,⟨Z1624,Z6094,Z1624,Z1624⟩,⟨(R u113 Z2555 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,Z4028,Z302,Z302⟩,⟨Z1147,(R Z5005 u106 106),Z1147,Z1147⟩,⟨Z1925,Z6606,Z1925,Z1925⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7748,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z475,Z4314,Z475,Z475⟩,⟨Z1310,(R Z5334 u20 20),Z1310,Z1310⟩,⟨Z2159,Z6864,Z2159,Z2159⟩,(R u126 Z3204 126)⟩,⟨⟨Z611,Z4536,Z611,Z611⟩,⟨(R u124 Z1446 124),Z5554,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7179,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1033,(R Z4883 u106 106),Z1033,Z1033⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6262,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,Z4077,Z343,Z343⟩,⟨Z1184,(R Z5203 u20 20),Z1184,Z1184⟩,⟨Z1966,Z6756,Z1966,Z1966⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7802 u128 128),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z518,Z4351,Z518,Z518⟩,⟨Z1352,(R Z5385 u20 20),Z1352,Z1352⟩,⟨Z2232,(R (R Z6935 u16 16) u80 80),Z2232,Z2232⟩,Z3320⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4676,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),(R Z5633 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7256 u128 128),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z771 u80 80),Z4738,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),Z5658,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2458 u16 16),(R (R Z7298 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z173,Z3821,Z173,Z173⟩,⟨Z1038,Z4923,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6298 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2626,(R (R Z7486 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z353,Z4088,Z353,Z353⟩,⟨Z1197,Z5213,Z1197,Z1197⟩,⟨Z1972,(R (R Z6764 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u49 Z2895 49),(R Z7847 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z525,Z4376,Z525,Z525⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨Z2239,(R (R Z6940 u16 16) u80 80),Z2239,Z2239⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z906 u20 20),Z4779,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5954,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2507 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z4952,Z1095,Z1095⟩,⟨(R u36 Z1822 36),Z6378,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2734,(R Z7617 u128 128),Z2734,Z2734⟩⟩,⟨⟨Z382,Z4204,Z382,Z382⟩,⟨Z1233,Z5247,Z1233,Z1233⟩,⟨(R u103 Z2027 103),Z6797,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u126 Z2990 126)⟩,⟨⟨Z559,Z4435,Z559,Z559⟩,⟨Z1384,Z5455,Z1384,Z1384⟩,⟨(R u124 Z2278 124),(R Z6991 u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z4807,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1567 29),Z6038,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z285,Z4006,Z285,Z285⟩,⟨Z1121,Z4980,Z1121,Z1121⟩,⟨(R u36 Z1838 36),Z6538,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7688,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4258 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1255 29),(R Z5314 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2076 120),Z6843,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z587 u16 16),Z4495,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1414,Z5521,Z1414,Z1414⟩,⟨(R u109 Z2321 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,Z4840,Z1019,Z1019⟩,⟨(R Z1631 u16 16),Z6130,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2577 49),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4058 u20 20),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1155,Z5024,Z1155,Z1155⟩,⟨Z1943,Z6630,Z1943,Z1943⟩,⟨(R u120 Z2867 120),(R Z7765 u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z488,Z4327,Z488,Z488⟩,⟨Z1322,(R (R Z5345 u20 20) u106 106),Z1322,Z1322⟩,⟨Z2198,(R Z6880 u128 128),Z2198,Z2198⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R Z616 u80 80),Z4600,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1451,(R Z5591 u106 106),Z1451,Z1451⟩,⟨(R u45 Z2383 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R Z4744 u106 106),Z776,Z776⟩,⟨(R u93 Z1489 93),(R Z5687 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2466,Z7343,Z2466,Z2466⟩⟩,⟨⟨Z181,Z3852,Z181,Z181⟩,⟨Z1042,Z4928,Z1042,Z1042⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z6314 u16 16) u80 80),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z7511 u128 128),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z359,Z4102,Z359,Z359⟩,⟨Z1201,Z5222,Z1201,Z1201⟩,⟨Z1976,(R (R Z6782 u16 16) u80 80),Z1976,Z1976⟩,(R u113 Z2928 113)⟩,⟨⟨Z536,Z4388,Z536,Z536⟩,⟨Z1363,Z5425,Z1363,Z1363⟩,⟨Z2243,(R (R Z6944 u16 16) u80 80),Z2243,Z2243⟩,Z3339⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z921,(R Z4787 u20 20),Z921,Z921⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5974,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2511 113),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3954,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1102,Z4957,Z1102,Z1102⟩,⟨(R u36 Z1826 36),Z6410,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2757 u56 56),Z7645,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z389,Z4211,Z389,Z389⟩,⟨(R u120 Z1237 120),Z5253,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u36 Z2041 36),Z6819,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u63 Z3018 63)⟩,⟨⟨Z563,(R Z4444 u106 106),Z563,Z563⟩,⟨Z1391,(R Z5474 u106 106),Z1391,Z1391⟩,⟨(R u45 Z2298 45),(R Z7000 u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z968,Z4815,Z968,Z968⟩,⟨(R u93 Z1581 93),Z6062,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4015,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1134,Z4986,Z1134,Z1134⟩,⟨(R Z1894 u39 39),Z6562,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u126 Z2780 126),(R Z7711 u128 128),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4272 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R Z5321 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2133 u106 106),Z6850,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u124 Z3098 124)⟩,⟨⟨Z595,(R Z4526 u106 106),Z595,Z595⟩,⟨(R (R Z1437 u20 20) u60 60),Z5527,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7099,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,Z4850,Z1023,Z1023⟩,⟨(R (R Z1655 u80 80) u128 128),Z6154,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2587 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4064,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1169,(R Z5193 u20 20),Z1169,Z1169⟩,⟨Z1948,(R (R Z6733 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u120 Z2873 120),(R Z7775 u128 128),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4336,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1330,(R Z5358 u20 20),Z1330,Z1330⟩,⟨Z2211,Z6903,Z2211,Z2211⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4650 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1456,(R Z5601 u106 106),Z1456,Z1456⟩,⟨(R u45 Z2395 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4769,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1494 93),Z5719,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7399 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z190 u100 100),Z3866,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u29 Z1056 29),(R Z4937 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1765,(R (R Z6330 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2682 49),Z7532,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,(R Z4191 u20 20),Z366,Z366⟩,⟨Z1215,(R Z5228 u106 106),Z1215,Z1215⟩,⟨(R u103 Z2010 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2956⟩,⟨⟨Z543,Z4402,Z543,Z543⟩,⟨Z1370,Z5434,Z1370,Z1370⟩,⟨Z2249,Z6972,Z2249,Z2249⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,(R Z4793 u20 20),Z930,Z930⟩,⟨Z1553,Z5998,Z1553,Z1553⟩,⟨(R u113 Z2516 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z262 14),(R Z3987 u20 20),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1111,Z4966,Z1111,Z1111⟩,⟨(R u36 Z1830 36),Z6434,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u120 Z2763 120),(R Z7659 u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4226 u106 106),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u120 Z1242 120),Z5263,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2058 103),(R Z6828 u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u124 Z3033 124)⟩,⟨⟨Z568,Z4452,Z568,Z568⟩,⟨Z1406,(R Z5489 u106 106),Z1406,Z1406⟩,⟨(R u45 Z2306 45),(R Z7021 u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,Z4821,Z980,Z980⟩,⟨(R u93 Z1593 93),Z6078,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4024 u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1144,Z4996,Z1144,Z1144⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6578,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7741,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4290 u20 20),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1304,(R Z5329 u20 20),Z1304,Z1304⟩,⟨Z2156,Z6857,Z2156,Z2156⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z605,Z4533,Z605,Z605⟩,⟨(R u124 Z1443 124),Z5537,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7157 u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1029,(R Z4869 u106 106),Z1029,Z1029⟩,⟨Z1659,Z6210,Z1659,Z1659⟩,⟨(R u113 Z2603 113),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z340,Z4071,Z340,Z340⟩,⟨Z1179,(R Z5197 u20 20),Z1179,Z1179⟩,⟨Z1962,Z6753,Z1962,Z1962⟩,⟨(R u120 Z2882 120),(R Z7793 u128 128),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z512,Z4346,Z512,Z512⟩,⟨Z1342,(R Z5368 u20 20),Z1342,Z1342⟩,⟨Z2223,(R (R Z6932 u16 16) u80 80),Z2223,Z2223⟩,Z3317⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4655 u106 106),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1460,Z5619,Z1460,Z1460⟩,⟨(R u109 Z2412 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4773,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),Z5738,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨(R u93 Z1082 93),(R Z4943 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1815 u100 100),Z6350,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2708 113),(R Z7577 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4196,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1229,Z5236,Z1229,Z1229⟩,⟨(R u103 Z2022 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u126 Z2979 126)⟩,⟨⟨Z550,Z4426,Z550,Z550⟩,⟨Z1380,Z5445,Z1380,Z1380⟩,⟨(R u36 Z2257 36),Z6976,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z4801,Z934,Z934⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6022,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2523 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3994,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1117,(R Z4972 u106 106),Z1117,Z1117⟩,⟨(R u36 Z1834 36),Z6470,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7668,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R Z404 u80 80),Z4232,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u120 Z1246 120),(R Z5292 u106 106),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u103 Z2065 103),Z6839,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u124 Z3080 124)⟩,⟨⟨Z579,Z4480,Z579,Z579⟩,⟨Z1410,Z5512,Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R (R Z7070 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,(R Z4831 u106 106),Z988,Z988⟩,⟨(R Z1627 u16 16),(R Z6098 u128 128),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2556 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z4029,Z308,Z308⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨Z1931,Z6614,Z1931,Z1931⟩,⟨(R u120 Z2820 120),Z7749,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u14 Z476 14),Z4316,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1311,(R Z5335 u20 20),Z1311,Z1311⟩,⟨Z2161,Z6865,Z2161,Z2161⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨(R Z612 u80 80),(R Z4594 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1447,(R Z5566 u106 106),Z1447,Z1447⟩,⟨(R u109 Z2357 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1034,(R Z4884 u106 106),Z1034,Z1034⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6266,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4078,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1186,Z5208,Z1186,Z1186⟩,⟨Z1967,Z6757,Z1967,Z1967⟩,⟨(R u120 Z2889 120),(R Z7816 u128 128),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z519,Z4352,Z519,Z519⟩,⟨Z1354,(R (R Z5397 u20 20) u106 106),Z1354,Z1354⟩,⟨Z2235,(R (R Z6936 u16 16) u80 80),Z2235,Z2235⟩,Z3321⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4734,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1473 29),Z5638,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,Z7274,Z2435,Z2435⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z772 u80 80),Z4739,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5673 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2459 u16 16),(R (R Z7305 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z175,Z3823,Z175,Z175⟩,⟨Z1039,Z4924,Z1039,Z1039⟩,⟨Z1712,(R (R Z6302 u16 16) u80 80),Z1712,Z1712⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z7487 u16 16) u80 80) u128 128),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z354,(R Z4094 u106 106),Z354,Z354⟩,⟨Z1198,(R Z5215 u106 106),Z1198,Z1198⟩,⟨Z1973,(R Z6778 u128 128),Z1973,Z1973⟩,(R u49 Z2907 49)⟩,⟨⟨Z531,Z4378,Z531,Z531⟩,⟨Z1359,Z5420,Z1359,Z1359⟩,⟨Z2240,(R (R Z6941 u16 16) u80 80),Z2240,Z2240⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z907 u20 20),(R Z4784 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5958,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2508 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3887,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,Z4953,Z1096,Z1096⟩,⟨(R u36 Z1823 36),Z6386,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2753,Z7633,Z2753,Z2753⟩⟩,⟨⟨Z383,Z4207,Z383,Z383⟩,⟨(R u120 Z1234 120),Z5249,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u103 Z2028 103),Z6799,(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2999⟩,⟨⟨Z560,(R Z4441 u106 106),Z560,Z560⟩,⟨Z1385,(R Z5457 u106 106),Z1385,Z1385⟩,⟨(R u124 Z2287 124),Z6992,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4808,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6042 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2528 49),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z4007,Z286,Z286⟩,⟨Z1122,Z4982,Z1122,Z1122⟩,⟨(R u36 Z1839 36),Z6542,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u120 Z2776 120),Z7691,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4262 u20 20),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1260 29),(R Z5316 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),(R Z6847 u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3092 124)⟩,⟨⟨(R Z588 u16 16),Z4496,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1416,Z5523,Z1416,Z1416⟩,⟨(R u109 Z2322 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1020,(R Z4842 u106 106),Z1020,Z1020⟩,⟨(R Z1632 u16 16),Z6134,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2578 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z328,(R Z4060 u20 20),Z328,Z328⟩,⟨Z1158,(R Z5036 u106 106),Z1158,Z1158⟩,⟨Z1945,Z6638,Z1945,Z1945⟩,⟨(R u120 Z2869 120),(R Z7767 u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z499,Z4328,Z499,Z499⟩,⟨Z1323,(R Z5347 u20 20),Z1323,Z1323⟩,⟨Z2199,(R Z6882 u128 128),Z2199,Z2199⟩,(R u63 Z3216 63)⟩,⟨⟨(R Z617 u80 80),Z4602,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 Z1452 124),Z5592,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7193 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4745,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),(R Z5688 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2472,(R Z7376 u128 128),Z2472,Z2472⟩⟩,⟨⟨Z184,Z3854,Z184,Z184⟩,⟨(R u29 Z1044 29),(R Z4930 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z6318 u16 16) u80 80),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u120 Z2667 120),Z7522,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z360,Z4103,Z360,Z360⟩,⟨Z1203,Z5223,Z1203,Z1203⟩,⟨(R u103 Z2004 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z539,(R Z4394 u106 106),Z539,Z539⟩,⟨Z1364,Z5426,Z1364,Z1364⟩,⟨(R u36 Z2244 36),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z4788 u20 20),Z922,Z922⟩,⟨(R u93 Z1531 93),Z5986,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3976,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1106,(R Z4959 u106 106),Z1106,Z1106⟩,⟨(R u36 Z1827 36),Z6414,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2758 u56 56) u62 62),Z7646,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z391,Z4212,Z391,Z391⟩,⟨Z1238,Z5259,Z1238,Z1238⟩,⟨(R u36 Z2043 36),Z6820,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R Z3023 u60 60)⟩,⟨⟨Z564,Z4448,Z564,Z564⟩,⟨Z1394,Z5475,Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z7002,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z4817,Z969,Z969⟩,⟨(R u93 Z1582 93),Z6066,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4016,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1140,Z4991,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6566 u128 128),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2787,Z7733,Z2787,Z2787⟩⟩,⟨⟨Z455,(R Z4278 u20 20),Z455,Z455⟩,⟨(R u93 Z1287 93),(R Z5322 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z6851,Z2150,Z2150⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z599,(R Z4527 u106 106),Z599,Z599⟩,⟨(R (R Z1438 u20 20) u60 60),Z5533,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2329,(R Z7106 u128 128),Z2329,Z2329⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1024,(R Z4852 u106 106),Z1024,Z1024⟩,⟨(R (R Z1656 u80 80) u128 128),Z6194,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2588 49),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z334,Z4065,Z334,Z334⟩,⟨Z1170,(R Z5194 u20 20),Z1170,Z1170⟩,⟨Z1949,(R Z6747 u128 128),Z1949,Z1949⟩,⟨(R u120 Z2876 120),(R Z7781 u128 128),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4342 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1332,(R Z5364 u20 20),Z1332,Z1332⟩,⟨Z2212,Z6905,Z2212,Z2212⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4651 u106 106),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u124 Z1457 124),Z5602,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7197 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4770,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),Z5720,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7400 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z191 u100 100),Z3868,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u29 Z1057 29),(R Z4938 u20 20),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1791 u39 39),(R (R Z6334 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2693 49),(R Z7538 u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z369,(R Z4192 u20 20),Z369,Z369⟩,⟨(R (R Z1224 u20 20) u56 56),Z5229,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2013 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2966⟩,⟨⟨Z544,Z4404,Z544,Z544⟩,⟨Z1374,(R Z5436 u106 106),Z1374,Z1374⟩,⟨(R u36 Z2251 36),Z6973,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,(R Z4794 u20 20),Z931,Z931⟩,⟨(R u29 Z1554 29),Z6002,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z263,Z3990,Z263,Z263⟩,⟨Z1113,Z4967,Z1113,Z1113⟩,⟨(R u36 Z1831 36),Z6454,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u120 Z2764 120),Z7660,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4227 u106 106),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u120 Z1243 120),(R Z5278 u106 106),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6829,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u124 Z3034 124)⟩,⟨⟨Z569,Z4470,Z569,Z569⟩,⟨Z1407,Z5494,Z1407,Z1407⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7038 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3430⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨Z983,Z4826,Z983,Z983⟩,⟨(R Z1604 u127 127),Z6086,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2553 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4025,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1145,Z4997,Z1145,Z1145⟩,⟨(R u109 Z1917 109),Z6586,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7742,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4294 u20 20),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1307,(R Z5331 u20 20),Z1307,Z1307⟩,⟨Z2157,(R Z6862 u128 128),Z2157,Z2157⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z606,Z4534,Z606,Z606⟩,⟨Z1444,(R Z5552 u106 106),Z1444,Z1444⟩,⟨(R u45 Z2334 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,Z4870,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6218,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4072,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1180,(R (R Z5201 u20 20) u106 106),Z1180,Z1180⟩,⟨Z1963,Z6754,Z1963,Z1963⟩,⟨(R u120 Z2885 120),(R Z7795 u128 128),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z513,Z4349,Z513,Z513⟩,⟨Z1344,(R (R Z5383 u20 20) u106 106),Z1344,Z1344⟩,⟨Z2224,(R (R Z6933 u16 16) u80 80),Z2224,Z2224⟩,Z3318⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4656 u106 106),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1468 29),Z5620,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4775,Z883,Z883⟩,⟨(R u29 Z1502 29),(R Z5796 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R (R Z4945 u20 20) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u36 Z1819 36),Z6362,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2714 113),(R Z7596 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4200,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1230,Z5238,Z1230,Z1230⟩,⟨(R u103 Z2024 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z551,Z4427,Z551,Z551⟩,⟨Z1381,(R Z5447 u106 106),Z1381,Z1381⟩,⟨(R u36 Z2260 36),Z6977,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z4802,Z936,Z936⟩,⟨(R u29 Z1564 29),(R Z6026 u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z3998,Z270,Z270⟩,⟨Z1118,Z4973,Z1118,Z1118⟩,⟨(R u36 Z1835 36),Z6502,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u120 Z2772 120),(R Z7672 u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4235,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u120 Z1247 120),(R Z5293 u106 106),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6840,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u124 Z3081 124)⟩,⟨⟨Z580,(R Z4486 u106 106),Z580,Z580⟩,⟨Z1411,(R Z5514 u106 106),Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1016,Z4832,Z1016,Z1016⟩,⟨Z1628,(R (R Z6110 u16 16) u80 80),Z1628,Z1628⟩,⟨(R u113 Z2557 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z4030,Z314,Z314⟩,⟨Z1149,Z5007,Z1149,Z1149⟩,⟨Z1936,Z6618,Z1936,Z1936⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z7753 u128 128),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u14 Z477 14),Z4318,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1315,(R Z5340 u20 20),Z1315,Z1315⟩,⟨Z2162,(R Z6868 u128 128),Z2162,Z2162⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩,⟨⟨(R Z613 u80 80),(R Z4595 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1448 124),(R Z5567 u106 106),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7189 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨Z1035,Z4889,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6270,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4079,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨Z1969,Z6758,Z1969,Z1969⟩,⟨(R (R u120 Z2890 120) u128 128),Z7818,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z520,Z4369,Z520,Z520⟩,⟨Z1355,(R (R Z5398 u20 20) u106 106),Z1355,Z1355⟩,⟨Z2236,(R (R Z6937 u16 16) u80 80),Z2236,Z2236⟩,Z3323⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4735 u20 20),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),Z5654,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2452,Z7276,Z2452,Z2452⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29323 ok29323)
