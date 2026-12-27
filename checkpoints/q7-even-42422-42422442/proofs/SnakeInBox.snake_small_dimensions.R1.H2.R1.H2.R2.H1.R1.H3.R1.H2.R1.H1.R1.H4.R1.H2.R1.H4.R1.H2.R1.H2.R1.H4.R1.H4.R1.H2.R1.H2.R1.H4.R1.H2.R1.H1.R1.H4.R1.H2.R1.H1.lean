import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s39397 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 1044949469739221000) (lf 57349)) (node (lf 8781505959783715651750) (lf 13087260736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 8855401018067335692328) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 1117010363385823296) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9597722763) (lf 3506557) (lf 936857579513495574) (lf 9597722763)) (node (lf 31339772813353) (lf 131948912312387) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353237) (lf 8855392013067104190508) (lf 16980353237) (lf 16980353237)) (node (lf 2023543) (lf 1117009264277127252) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 900827139132686376) (lf 1044949474571255888) (lf 417827)) (node (lf 97926681115943859833552900) (lf 900818886352863248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 954858786970566702) (lf 7449944167) (lf 7449944167)) (node (lf 1720444884832141422) (lf 138001863180308) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10920940896786378424328) (lf 1135002771930857507) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 59928551661581) (lf 7527046293573482151976) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 918834384642506806) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 1130517868967493702) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3375457) (lf 1153051256375050252) (lf 1597575)) (node (lf 7717953587) (lf 954875282128011340) (lf 7717953587) (lf 7717953587)) (node (lf 65426781003799) (lf 7822203208151649861676) (lf 65426781003799) (lf 65426781003799)) (node (lf 132506789224625) (lf 8855355999663247949896) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13758734477) (lf 94568939094032) (lf 936845490522816548) (lf 13758734477)) (node (lf 1564861) (lf 131952335110256) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 1135001672554086444) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775308983) (lf 136347898544224) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 95119098552453) (lf 92367432998952) (lf 1044942872669356088) (lf 95119098552453)) (node (lf 15503794375) (lf 1135007169977434128) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 819754092523339828) (lf 16040911015) (lf 16040911015)) (node (lf 3260675) (lf 138004682096662) (lf 3260675) (lf 3260675))) (node (node (lf 11611234443) (lf 1116999922052169780) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 6715425583125804515368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016382146554406048989228) (lf 7896125297933001785398) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457325) (lf 1130538761970434152) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 96766553161742) (lf 4630814725)) (node (lf 93091568025198314593337380) (lf 1135019264605519939) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711852233) (lf 810742499382820908) (lf 16711852233) (lf 16711852233)) (node (lf 9224480056519836713138) (lf 8855392030659290234956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 116553870237712) (lf 9076734923155465437220) (lf 44531361882121)) (node (lf 8389107757) (lf 954855485616750608) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 819750796135940142) (lf 1925351) (lf 1925351)) (node (lf 1693419988130267192) (lf 138002668584968) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 88859811120682653817520134) (lf 94564442988588) (lf 1153030369411907652) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 954875276826345488) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 1116991671687970868) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326217) (lf 1130533259983028262) (lf 3326217) (lf 3326217))) (node (node (lf 97318390292645) (lf 1116992771199516707) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040648847) (lf 9150404808059149271080) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368016167084) (lf 1116992771199860790) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391803) (lf 108856348950536) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 936856480001851412) (lf 11208351879)) (node (lf 65424633258023) (lf 116556688949315) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056413) (lf 1116987273641459756) (lf 2056413) (lf 2056413)) (node (lf 134706483601589) (lf 9298276018015710412876) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3691175955) (lf 136352529055760) (lf 107763951239224) (lf 3691175955)) (node (lf 581699) (lf 1116987273641295888) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 900815589428756526) (lf 7315693637) (lf 7315693637)) (node (lf 2056427) (lf 1130533258238197772) (lf 2056427) (lf 2056427))) (node (node (lf 8486322024707295297670) (lf 107214061174830) (lf 1153055660595642472) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1135024762163740688) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 9150539922645040398388) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326229) (lf 138001997414456) (lf 3326229) (lf 3326229))) (node (node (lf 1360147563759878182) (lf 117660831105088) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 53331750363153) (lf 9298059825442386935848) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192058031) (lf 109959619084352) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342661) (lf 114361021104136) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286727) (lf 3375445) (lf 1108015258624950280) (lf 286727)) (node (lf 8781505959233624260750) (lf 963880277192015939) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 1080956277062631464) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074417) (lf 136347495694400) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 909820592747806859) (lf 3408255) (lf 140750776483862) (lf 909820592747806859)) (node (lf 66524279136297) (lf 136347495694403) (lf 66524279136297) (lf 66524279136297)) (node (lf 2072797) (lf 963864884700430380) (lf 2072797) (lf 2072797)) (node (lf 69827109511255) (lf 1135024762163822678) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1466531) (lf 954870334661230632) (lf 1071984266475061352) (lf 1466531)) (node (lf 125908377247941) (lf 98962489376784) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986864231) (lf 9298122879135705120814) (lf 7986864231) (lf 7986864231)) (node (lf 141304224751857) (lf 138004547862548) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 128104984289445) (lf 819754091852234787) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947084) (lf 9150359772062875484200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564993069) (lf 1080963973643763766) (lf 59930564993069) (lf 59930564993069)) (node (lf 3260711) (lf 1130537660177088582) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3490145) (lf 78069083848718) (lf 1335443)) (node (lf 16308936883) (lf 963882476215304259) (lf 16308936883) (lf 16308936883)) (node (lf 12617996332616565440534) (lf 9150368781461153497132) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8892402629997261095088) (lf 9150548940839411433544) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1140973575) (lf 98966985670672) (lf 140749300858916) (lf 1140973575)) (node (lf 1564851) (lf 136350381621368) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 7822230230848925761582) (lf 942181) (lf 942181)) (node (lf 1117028513516011702) (lf 1135039055949430896) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 99517413499013) (lf 878301994438541356) (lf 1098987168514752568) (lf 99517413499013)) (node (lf 15503777927) (lf 116553870213136) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 7896026217641687826484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 1130494776941264932) (lf 3350935) (lf 3350935))) (node (node (lf 15771984011) (lf 100066497396790) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898083468) (lf 7822230227550390878248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 9298077847537477845046) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506479) (lf 1130538762238869612) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 1107963581578018830) (lf 13221798021)) (node (lf 103366241173668) (lf 112163273293900) (lf 103366241173668) (lf 103366241173668)) (node (lf 136353804878024) (lf 7896026213243641315372) (lf 136353804878024) (lf 136353804878024)) (node (lf 68727597867109) (lf 963882476886474828) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 117653516083216) (lf 9076861023945032040484) (lf 1204243)) (node (lf 1548461) (lf 1116985074618007568) (lf 1548461) (lf 1548461)) (node (lf 1990891) (lf 819750798149206062) (lf 1990891) (lf 1990891)) (node (lf 141303956300009) (lf 138005084798984) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 127005338443943) (lf 1116999921515298860) (lf 9076861041537218084932) (lf 127005338443943)) (node (lf 12101532530700077023240) (lf 1117004865827602448) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136905372803303) (lf 7896107282434980642868) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244303) (lf 140754334040102) (lf 3244303) (lf 3244303))) (node (node (lf 130304007577741) (lf 100066497904694) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074081079438) (lf 918826688061112360) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9298240007367613317292) (lf 9298239977124063477814) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3375425) (lf 936838887815544840) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541129293831) (lf 3277175) (lf 891802890870751254) (lf 22541129293831)) (node (lf 11437512781245968695318) (lf 117654187327555) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1728715) (lf 900814489917128748) (lf 1728715) (lf 1728715)) (node (lf 136905641205941) (lf 8855401042256591503444) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10256777044238822162438) (lf 138551552344080) (lf 129754184122424) (lf 10256777044238822162438)) (node (lf 1630403) (lf 819750793317302288) (lf 1630403) (lf 1630403)) (node (lf 107598678076773038304034852) (lf 7822338317239982850094) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 14020088513050675347516) (lf 738668412469018638) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57727112241189) (lf 918841538044854318) (lf 1153056760375722092) (lf 57727112241189)) (node (lf 1679563) (lf 138546787385360) (lf 1679563) (lf 1679563)) (node (lf 9150634525732254580904) (lf 9298122882434240004148) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293463) (lf 138004682096696) (lf 3293463) (lf 3293463))) (node (node (lf 97318524510351) (lf 13087014976) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 918826689403387944) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1080995317913796782) (lf 1080976068271767616) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3260743) (lf 17181310984) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 7231871351402665394188) (lf 1106053)) (node (lf 132503030833321) (lf 1080973874818842696) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308438262509879316) (lf 9150666016837537234984) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419347177) (lf 1135039055815114816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 42332338626565) (lf 3539327) (lf 1108015258624950294) (lf 42332338626565)) (node (lf 66524816023593) (lf 138551552344160) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 963864886713696300) (lf 794719) (lf 794719)) (node (lf 69826975260727) (lf 1080981566769725526) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 55528894308389) (lf 92365419733032) (lf 1108015262517346412) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 98964502642704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 1135002771931267118) (lf 7986798631) (lf 7986798631)) (node (lf 17249042672) (lf 17181925396) (lf 17249042672) (lf 17249042672))) (node (node (lf 127555161366694) (lf 918833290969448500) (lf 127555161366694) (lf 127555161366694)) (node (lf 114912724082829) (lf 783718698434543656) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 7527172402059630149686) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457321) (lf 1130533262801600592) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3195235) (lf 1044913185855029262) (lf 872488965)) (node (lf 31339638579221) (lf 112163273048140) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650887) (lf 810742495222071340) (lf 16577650887) (lf 16577650887)) (node (lf 1990771) (lf 109959619280968) (lf 1990771) (lf 1990771))) (node (node (lf 3154239495) (lf 4496818192) (lf 1062939679261130788) (lf 3154239495)) (node (lf 2056371) (lf 138551552360572) (lf 2056371) (lf 2056371)) (node (lf 876611) (lf 9150395804158429397038) (lf 876611) (lf 876611)) (node (lf 2039929) (lf 16844488712) (lf 2039929) (lf 2039929))) (node (node (lf 8412490009117514285188) (lf 900827139401121836) (lf 1062977062656868408) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 136347495432208) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 9297978767246163886132) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 1130537657895387172) (lf 3482023) (lf 3482023))) (node (node (lf 59926403964965) (lf 918834384642531382) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027382927) (lf 9297969753449839362088) (lf 14027382927) (lf 14027382927)) (node (lf 132507057823917) (lf 9150539923744552026166) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391797) (lf 140754334629998) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3309935) (lf 114354578178068) (lf 2617319431)) (node (lf 1098981675319574692) (lf 116561319559252) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778323) (lf 9297978762848117375020) (lf 778323) (lf 778323)) (node (lf 68727329300533) (lf 963882478899740748) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14094319763) (lf 6442999824) (lf 1044931881714122790) (lf 14094319763)) (node (lf 12819284142) (lf 819749693805658128) (lf 12819284142) (lf 12819284142)) (node (lf 1990819) (lf 963865983540789294) (lf 1990819) (lf 1990819)) (node (lf 17249018101) (lf 137998104690700) (lf 17249018101) (lf 17249018101))) (node (node (lf 100617059360903) (lf 94568939765804) (lf 1153049061244076102) (lf 100617059360903)) (node (lf 14027399367) (lf 116554675683344) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915945) (lf 7896125296833490157620) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457297) (lf 138002669371472) (lf 3457297) (lf 3457297))) (node (node (lf 8707655931444491223180) (lf 112155286831139) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1116985074618204200) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 1135007170112225334) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506497) (lf 96768163627016) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 936839987327189014) (lf 9740061023700435124228)) (node (lf 135802505322663) (lf 1135024762163740707) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 7822338316140471222316) (lf 1810525) (lf 1810525)) (node (lf 139104664330421) (lf 1080980466318442580) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 19193315342) (lf 13087260688) (lf 17181311032) (lf 19193315342)) (node (lf 46734412161093) (lf 963865983540641808) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 9150503890549486485550) (lf 15638241445) (lf 15638241445)) (node (lf 141304224719085) (lf 1130531059349127182) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338833158153) (lf 95663954444323) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663115) (lf 131949851967504) (lf 1663115) (lf 1663115)) (node (lf 7315742763) (lf 1135006070466150452) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 1130512371275055172) (lf 3440927) (lf 3440927))) (node (node (lf 105015240155279) (lf 136347495432227) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579145) (lf 918826691416653864) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 963886874261880896) (lf 62129856913489) (lf 62129856913489)) (node (lf 3195211) (lf 127550328602632) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 140746884055052) (lf 1597573)) (node (lf 131953275011240) (lf 109959619084323) (lf 131953275011240) (lf 131953275011240)) (node (lf 14832804037) (lf 6641611587432091074604) (lf 14832804037) (lf 14832804037)) (node (lf 141303419347121) (lf 138546921832512) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11610988683) (lf 13087014947) (lf 8560036937906308562980) (lf 11610988683)) (node (lf 499755) (lf 13087260768) (lf 499755) (lf 499755)) (node (lf 1827031) (lf 94566456492076) (lf 1827031) (lf 1827031)) (node (lf 113038991888536552793096246) (lf 1117024657037197408) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88253503491431971867082756) (lf 1116999921246863400) (lf 140753864360052) (lf 88253503491431971867082756)) (node (lf 12027736542807803314182) (lf 963870381587218448) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 1080959576537169966) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 138001863180310) (lf 3187075) (lf 3187075))) (node (node (lf 3020251147) (lf 98966986031156) (lf 3020251147) (lf 3020251147)) (node (lf 114912724033677) (lf 783718700582027304) (lf 114912724033677) (lf 114912724033677)) (node (lf 59930162339885) (lf 9150485880549023481910) (lf 59930162339885) (lf 59930162339885)) (node (lf 3309867) (lf 140754334384208) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1107963581577740302) (lf 1409392645)) (node (lf 64325255864341) (lf 1080976073842098252) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761493) (lf 7896017206044386557996) (lf 1761493) (lf 1761493)) (node (lf 16577896691) (lf 1117002667207360584) (lf 16577896691) (lf 16577896691))) (node (node (lf 95667109314694) (lf 112161125400592) (lf 8560226089090658467876) (lf 95667109314694)) (node (lf 4362575917) (lf 819747494782369808) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 7379517380278345973806) (lf 1925349) (lf 1925349)) (node (lf 66528306077753) (lf 16845766664) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 30239724216359) (lf 963864889196724268) (lf 140753461166136) (lf 30239724216359)) (node (lf 44535120453641) (lf 109957605818384) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 954862082686713908) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178761) (lf 1130511269750145062) (lf 3178761) (lf 3178761))) (node (node (lf 11068532865973856059428) (lf 100066497658934) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13624729743) (lf 7822239234749645635624) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590605) (lf 8855401025763917086774) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211577) (lf 78066802081800) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 130853695766548) (lf 4764852231)) (node (lf 31339772698647) (lf 1117009268907638868) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844770111562) (lf 954857684640202796) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028083) (lf 112158642536524) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243039678052057092) (lf 131954482479120) (lf 140748628885542) (lf 1243039678052057092)) (node (lf 21475369020) (lf 954857684640038928) (lf 21475369020) (lf 21475369020)) (node (lf 7852597349) (lf 1135002771931004974) (lf 7852597349) (lf 7852597349)) (node (lf 1024123) (lf 1130511268005314572) (lf 1024123) (lf 1024123))) (node (node (lf 6715398561535624495238) (lf 810743601377476654) (lf 1153051260938453072) (lf 6715398561535624495238)) (node (lf 128107132035269) (lf 116556688949264) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 9298077846437966217268) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195157) (lf 138005085290612) (lf 3195157) (lf 3195157))) (node (node (lf 1433647) (lf 116561319460928) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 7822320299542938452008) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541540398) (lf 109957605818432) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3195205) (lf 140748628738056) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205152083120300038) (lf 3391869) (lf 17181310998) (lf 9740205152083120300038)) (node (lf 135252212596902) (lf 117656200593475) (lf 135252212596902) (lf 135252212596902)) (node (lf 6241820749) (lf 9298077842039919706156) (lf 6241820749) (lf 6241820749)) (node (lf 9298276040563618382004) (lf 9150666041026793046100) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1335331) (lf 819747502097350696) (lf 140750643134532) (lf 1335331)) (node (lf 55530505150469) (lf 1135002771930857488) (lf 55530505150469) (lf 55530505150469)) (node (lf 16443547845) (lf 954858784957300782) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513900345131196) (lf 137999715434516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10920724715757726105608) (lf 1080959579020197934) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59928820162629) (lf 6641602578033813061672) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 9298276004821570879540) (lf 15906726091) (lf 15906726091)) (node (lf 3178789) (lf 1130534361507938372) (lf 3178789) (lf 3178789))) (node (node (lf 105015105872015) (lf 138546787123235) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430150867) (lf 9150539916047970631720) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662138960) (lf 1135023662652096576) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3375437) (lf 936856480001851400) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 140751447654408) (lf 90117)) (node (lf 8781442908838841073806) (lf 918844288233209928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8929188018558074372242) (lf 9150548923247225389096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107185) (lf 1135024762163740736) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11476770955) (lf 3539325) (lf 1044943972181000214) (lf 11476770955)) (node (lf 66524279136309) (lf 131954482479200) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810645) (lf 9150539918246993887276) (lf 1810645) (lf 1810645)) (node (lf 69827109511283) (lf 1135023662786642004) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1351843) (lf 918826688060915747) (lf 1107999869354557520) (lf 1351843)) (node (lf 117111747322053) (lf 918833285130780688) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 963865984212058158) (lf 7986815079) (lf 7986815079)) (node (lf 1720444884832141406) (lf 138001997414420) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 97318121824421) (lf 1135002774548742190) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114947140) (lf 7822194198753371848744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930667) (lf 954863182198341686) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 1130531063107223622) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3408225) (lf 738668406630432782) (lf 1204363)) (node (lf 92487031301390908245950482) (lf 954875276826345539) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65427317907479) (lf 7895990184446622285868) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419117745) (lf 918844283602698312) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 918828891447050372) (lf 94562496643088) (lf 1044931881579905060) (lf 918828891447050372)) (node (lf 1548467) (lf 131949851967555) (lf 1548467) (lf 1548467)) (node (lf 193520556818512) (lf 810743594733699118) (lf 193520556818512) (lf 193520556818512)) (node (lf 135805189939383) (lf 138546921832544) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125905692598437) (lf 107213659029544) (lf 1098986069003108408) (lf 125905692598437)) (node (lf 13490512007) (lf 100064014286864) (lf 13490512007) (lf 13490512007)) (node (lf 16577781959) (lf 7379517383576880857140) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 138005084798998) (lf 3293443) (lf 3293443))) (node (node (lf 15772000427) (lf 98966986276916) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 810740296198815784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 918834385984782390) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506477) (lf 140754334580840) (lf 3506477) (lf 3506477)))) (node (node (node (lf 78582687194285503361908741) (lf 3342697) (lf 936845489046421518) (lf 78582687194285503361908741)) (node (lf 93091568025198314593337364) (lf 1135019269370642508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1745097) (lf 819749694476828716) (lf 1745097) (lf 1745097)) (node (lf 2007157) (lf 9150539935839179931724) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 116561319460880) (lf 1153035864822644772) (lf 1224988445433233416)) (node (lf 12685058221) (lf 963862685005709328) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 8855256906177794457646) (lf 1990887) (lf 1990887)) (node (lf 141303956300021) (lf 138004279394312) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 88859811120685952352403462) (lf 107213927219244) (lf 8560226106682844512324) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 963882476215304208) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 1135006070465888308) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195149) (lf 1130534359494672422) (lf 3195149) (lf 3195149))) (node (node (lf 95119232770189) (lf 1116999922186387510) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845455) (lf 9297978760649094119464) (lf 16040845455) (lf 16040845455)) (node (lf 8855504637150434525356) (lf 1135007169977778230) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506491) (lf 747687700647411720) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 140751447654420) (lf 13355835527)) (node (lf 65424633258007) (lf 116561319805012) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 1135001672419377196) (lf 1827027) (lf 1827027)) (node (lf 139104933028069) (lf 1117004866230616140) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659603) (lf 138546786885648) (lf 108863462883384) (lf 5838659603)) (node (lf 614467) (lf 1135001672419213328) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 9150485876150976970798) (lf 7852564549) (lf 7852564549)) (node (lf 2072701) (lf 1130537656284774412) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 900827139535339566) (lf 1153056760107286632) (lf 1384489)) (node (lf 7181279307) (lf 117656200593424) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063176) (lf 954862085505450036) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162391) (lf 138002668585016) (lf 3162391) (lf 3162391))) (node (node (lf 1360147563759878158) (lf 6442975267) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 62127843385361) (lf 900812292907139112) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194287) (lf 954875276826345536) (lf 16175194287) (lf 16175194287)) (node (lf 3162439) (lf 127555160834056) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3391829) (lf 140753863868424) (lf 548871)) (node (lf 97318524526761) (lf 963880284506996808) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327135043605) (lf 1116985074618466344) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 138546787385408) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1155085) (lf 3441023) (lf 1044949469739221014) (lf 1155085)) (node (lf 35737953542185) (lf 136352529055840) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 8855401020266358947884) (lf 1826911) (lf 1826911)) (node (lf 69827109511223) (lf 117656200675414) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351717) (lf 963862690173468712) (lf 1099005864239333480) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1080962874132037648) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 963865986225324078) (lf 7449927751) (lf 7449927751)) (node (lf 141304157634800) (lf 138004682096660) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 96768366002340) (lf 819754099167117364) (lf 96768366002340) (lf 96768366002340)) (node (lf 100344827939107644646129676) (lf 9297933724652820332584) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722662989) (lf 1116992771199598646) (lf 62129722662989) (lf 62129722662989)) (node (lf 3309863) (lf 1130538759688732742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3514795) (lf 882783596853772302) (lf 1597587)) (node (lf 12282388627) (lf 963882483530252364) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 9297942734051098345516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445818464107209818288) (lf 963880279876485192) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 25839664226311) (lf 100066497314832) (lf 882795691481956388) (lf 25839664226311)) (node (lf 1564843) (lf 136352529105016) (lf 1564843) (lf 1564843)) (node (lf 876647) (lf 7896017207143898185774) (lf 876647) (lf 876647)) (node (lf 9150697582724241866934) (lf 1135043453995942008) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 125906229502117) (lf 94568939257900) (lf 140750776483896) (lf 125906229502117)) (node (lf 127008023044231) (lf 117653516058640) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 819754094670823476) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 138000521789476) (lf 3416479) (lf 3416479))) (node (node (lf 8633859947400709554314) (lf 107214598045750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027415751) (lf 7896017203845363302440) (lf 14027415751) (lf 14027415751)) (node (lf 139104127639725) (lf 918834387998048310) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195187) (lf 140754334613612) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 3211631) (lf 140747018272782) (lf 1105927)) (node (lf 1098981675319574692) (lf 963886874261880899) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778333) (lf 819749696624312364) (lf 778333) (lf 778333)) (node (lf 68727597867093) (lf 8855401037858544992332) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 117660831105040) (lf 1153055656032239652) (lf 1543675923)) (node (lf 16980091053) (lf 1134999473395925008) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 900815587818078254) (lf 1925315) (lf 1925315)) (node (lf 17249018103) (lf 138005219033096) (lf 17249018103) (lf 17249018103))) (node (node (lf 100616656707719) (lf 1135001675037114412) (lf 1153055658179723332) (lf 100616656707719)) (node (lf 114912455614661) (lf 1135019264605519888) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 900818887963639860) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326223) (lf 16845766712) (lf 3326223) (lf 3326223))) (node (node (lf 130303739076749) (lf 107214598553654) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159822) (lf 954855485616947240) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1957999) (lf 1080963974583681078) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 1044925280483049480) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133315338247) (lf 3342711) (lf 936838887815544854) (lf 40133315338247)) (node (lf 11437512781245968597014) (lf 117660831187030) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2056403) (lf 9150485875051465343020) (lf 2056403) (lf 2056403)) (node (lf 136905641074869) (lf 9150548947436481200212) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1548429) (lf 8456003600) (lf 130853695766584) (lf 1548429)) (node (lf 1663171) (lf 95661806960656) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 7896125293534955274286) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050675216444) (lf 1130494775464869902) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833174537) (lf 954858784151683107) (lf 1153056760912593012) (lf 31338833174537)) (node (lf 15772262603) (lf 8456503312) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579047833768) (lf 963869284760207412) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326231) (lf 138005084799032) (lf 3326231) (lf 3326231))) (node (node (lf 105015240155303) (lf 131948912050211) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432137) (lf 8855355982071061905448) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 1117004865827602496) (lf 1974385) (lf 1974385)) (node (lf 3293511) (lf 107756703383560) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8707610877302113878028) (lf 1138821)) (node (lf 97318457409704) (lf 1117002671837872200) (lf 97318457409704) (lf 97318457409704)) (node (lf 12544308434414017740820) (lf 9298275998224501112872) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057856721) (lf 131949851967552) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 42334217707533) (lf 13086515216) (lf 792724804888477732) (lf 42334217707533)) (node (lf 11511308765289750364200) (lf 8456503331) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8523604055) (lf 1080958476085887020) (lf 8523604055) (lf 8523604055)) (node (lf 65428660084791) (lf 9298276023513268551766) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 29140078338053) (lf 107213658783784) (lf 140753327489132) (lf 29140078338053)) (node (lf 8412670172895966150788) (lf 100059853537296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 95665968119854) (lf 6912794663) (lf 6912794663)) (node (lf 17249009904) (lf 137999849668630) (lf 17249009904) (lf 17249009904))) (node (node (lf 127555161366692) (lf 918833285130903604) (lf 127555161366692) (lf 127555161366692)) (node (lf 112713566560397) (lf 7379481348182792060968) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 7896107283534492270646) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522857) (lf 1130534362313244752) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1062927584632946702) (lf 1409359877)) (node (lf 64324987412501) (lf 1080976068271767587) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951430) (lf 7379508371979579588652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986913395) (lf 9150666034429723279432) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961448974183116652550) (lf 13086752784) (lf 140748494667812) (lf 9961448974183116652550)) (node (lf 2056363) (lf 774711497837576208) (lf 2056363) (lf 2056363)) (node (lf 942147) (lf 9297969756748374245422) (lf 942147) (lf 942147)) (node (lf 66528440393833) (lf 16844505096) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8412526037914533249156) (lf 918828887084204067) (lf 140753058463800) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 138546787123216) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 819754096684089396) (lf 57731139051561) (lf 57731139051561)) (node (lf 3514795) (lf 140754334023716) (lf 3514795) (lf 3514795))) (node (node (lf 59926403964941) (lf 954870335600754742) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845521) (lf 810740300359565352) (lf 16040845521) (lf 16040845521)) (node (lf 139104396091597) (lf 9298113876334496874550) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408183) (lf 1130538762775740532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 936838887815544852) (lf 4764803079)) (node (lf 134153036538020) (lf 1080980466318344259) (lf 134153036538020) (lf 134153036538020)) (node (lf 778315) (lf 819749698637578284) (lf 778315) (lf 778315)) (node (lf 68727329169461) (lf 1080976068271931468) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801122323) (lf 13087014928) (lf 140749300875302) (lf 46732801122323)) (node (lf 175926223011896) (lf 94562295316496) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 95663954591790) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16712114409) (lf 1130494775330652172) (lf 16712114409) (lf 16712114409))) (node (node (lf 127005875364007) (lf 94566456254508) (lf 9076861042636729712710) (lf 127005875364007)) (node (lf 128107132035271) (lf 1080980466318344208) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 918833286473154612) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490065) (lf 138004279984232) (lf 3490065) (lf 3490065))) (node (node (lf 8707709976289488486540) (lf 112161125400640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 1134999473396121640) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324271) (lf 918844280247222336) (lf 69826438324271) (lf 69826438324271)) (node (lf 3522881) (lf 91263223513096) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 107763951239190) (lf 9740205138888510980100)) (node (lf 104465887019174) (lf 1135024764781297750) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510321749) (lf 7896125292435443646508) (lf 6510321749) (lf 6510321749)) (node (lf 134705544077493) (lf 1117009263874277460) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 19193905174) (lf 774711497837576227) (lf 891820490170613828) (lf 19193905174)) (node (lf 46734143692805) (lf 95663954444304) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 9298077843139431333934) (lf 16443613413) (lf 16443613413)) (node (lf 141304224719069) (lf 1130533258372415502) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 57728185999397) (lf 95668451147822) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772246155) (lf 1135043453861691408) (lf 15772246155) (lf 15772246155)) (node (lf 7449960523) (lf 98964503003188) (lf 7449960523) (lf 7449960523)) (node (lf 3473695) (lf 1130517868833275972) (lf 3473695) (lf 3473695))) (node (node (lf 131404458762415) (lf 136350381572160) (lf 131404458762415) (lf 131404458762415)) (node (lf 131955422757064) (lf 7896161319033439420456) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722695761) (lf 116554675683392) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244363) (lf 129749620293640) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1153035863212032012) (lf 1138823)) (node (lf 1466419) (lf 109959619084355) (lf 1466419) (lf 1466419)) (node (lf 16443416773) (lf 6715398563727063498796) (lf 16443416773) (lf 16443416773)) (node (lf 132507057660081) (lf 7822338331533634011208) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13758472331) (lf 131952334995523) (lf 1153012775078117412) (lf 13758472331)) (node (lf 1007677) (lf 1117024657037197379) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348688) (lf 1080958477025542188) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775538359) (lf 1135039055815114848) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88255274378863047984037892) (lf 1134999476013858856) (lf 140753998577782) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 100062001020944) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 9298276001523035996206) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 138001997414422) (lf 3195139) (lf 3195139))) (node (node (lf 7181017131) (lf 98962489499700) (lf 7181017131) (lf 7181017131)) (node (lf 130306155323533) (lf 8855220874082240544808) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 9298059833138968330294) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326251) (lf 1130533264412213352) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 792723703900438542) (lf 4630618117)) (node (lf 64325524299797) (lf 1117004868713644108) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711868617) (lf 810742497369554988) (lf 16711868617) (lf 16711868617)) (node (lf 16443662547) (lf 1135017065716875336) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 112155286855696) (lf 8707800041680603316260) (lf 9346855575561)) (node (lf 8389140541) (lf 92363272028176) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 7527091332868290822190) (lf 1990885) (lf 1990885)) (node (lf 1693419988264583272) (lf 16844783624) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88858040197222780681601030) (lf 963864884029186092) (lf 140753863868472) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 1080973869248479248) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 963869282075672628) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211529) (lf 1130512369261789222) (lf 3211529) (lf 3211529))) (node (node (lf 11068532857727317475340) (lf 100062001127478) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040681615) (lf 7896026211044618059816) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 9298122883533751631926) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277113) (lf 96766552817672) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 17181310996) (lf 2617434119)) (node (lf 65424767508519) (lf 1135023662652096579) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 963864884029161516) (lf 1827037) (lf 1827037)) (node (lf 136905641320629) (lf 9150666036628746534988) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243039680132456466) (lf 136347495194640) (lf 1153035864956862502) (lf 1243039680132456466)) (node (lf 21475369016) (lf 963864884028997648) (lf 21475369016) (lf 21475369016)) (node (lf 7047258181) (lf 95665967857710) (lf 7047258181) (lf 7047258181)) (node (lf 1040507) (lf 1130512367516958732) (lf 1040507) (lf 1040507))) (node (node (lf 8486322024707362447522) (lf 819750794189783086) (lf 1153055658985029712) (lf 8486322024707362447522)) (node (lf 15638012101) (lf 117654187327504) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 918833288486420532) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227925) (lf 138005219508342) (lf 3227925) (lf 3227925))) (node (node (lf 61026049810447) (lf 117653516058659) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 900812290893873192) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194347) (lf 1080973869248479296) (lf 16175194347) (lf 16175194347)) (node (lf 3227973) (lf 11811618824) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205152083120300036) (lf 3416479) (lf 114354578456598) (lf 9740205152083120300036)) (node (lf 135252682399910) (lf 117660831432790) (lf 135252682399910) (lf 135252682399910)) (node (lf 8389369941) (lf 918828890439909420) (lf 8389369941) (lf 8389369941)) (node (lf 9150688575524852891828) (lf 9298239993616737894484) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 303139) (lf 92369916002344) (lf 936857585956028486) (lf 303139)) (node (lf 55531042021381) (lf 95665967710224) (lf 55531042021381) (lf 55531042021381)) (node (lf 16443547813) (lf 8855392014166615818286) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513900345000124) (lf 137999849668628) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10920940896786378440740) (lf 1116988373152940067) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535388872717) (lf 6715389554328785485864) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1116991672091082804) (lf 15906726059) (lf 15906726059)) (node (lf 3195173) (lf 1130537660042870852) (lf 3195173) (lf 3195173))) (node (node (lf 131404458746023) (lf 138549404860480) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309199059) (lf 9298113868637915480104) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792527921232) (lf 116556688949312) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3391821) (lf 140750642249736) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 1062977062656868360) (lf 155653)) (node (lf 8781505959783715651726) (lf 954873077803057219) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1744981) (lf 9298122875837170237480) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 117656200593472) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13624254603) (lf 3359103) (lf 1062958370958917654) (lf 13624254603)) (node (lf 35737953558569) (lf 136347495694371) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353229) (lf 9298113870836938735660) (lf 16980353229) (lf 16980353229)) (node (lf 66528440377399) (lf 1080981565830070358) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1368227) (lf 918841537642201128) (lf 140751448440912) (lf 1368227)) (node (lf 125907840344261) (lf 954862082686615568) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 8855401021365870575662) (lf 7047274567) (lf 7047274567)) (node (lf 1720444884832075870) (lf 138002668584980) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 128104447402149) (lf 1135014320159031342) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344237589254090412032012) (lf 7895981175048344272936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 963870381587300406) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211559) (lf 1130533262130511942) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3440993) (lf 747675606019391502) (lf 1335435)) (node (lf 12282405043) (lf 954875284275494988) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 783720899605282860) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464107210014928) (lf 8855392028460266979400) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1171471) (lf 107213926793232) (lf 1071953479344177188) (lf 1171471)) (node (lf 1548459) (lf 131954482593904) (lf 1548459) (lf 1548459)) (node (lf 193520556802128) (lf 7379508373079091216430) (lf 193520556802128) (lf 193520556802128)) (node (lf 1117028513516142806) (lf 9298276037806919712880) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 99517145063557) (lf 878297596391964716) (lf 140750642249784) (lf 99517145063557)) (node (lf 15503909063) (lf 109955995140112) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 7527091336166825705524) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 138005219033110) (lf 3318163) (lf 3318163))) (node (node (lf 11745452171) (lf 107214464335924) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 7379508369780556333096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 8855355989767643299894) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359023) (lf 1130534364192292972) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 1044931880103510030) (lf 11074117765)) (node (lf 134702322573477) (lf 112161125810252) (lf 134702322573477) (lf 134702322573477)) (node (lf 2040021) (lf 7527091331768779194412) (lf 2040021) (lf 2040021)) (node (lf 68727597867123) (lf 9298113888429124780108) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1225023080250851340) (lf 117653515821072) (lf 8707908128071660404772) (lf 1225023080250851340)) (node (lf 1548469) (lf 92365419511824) (lf 1548469) (lf 1548469)) (node (lf 1892547) (lf 9150404811357684154414) (lf 1892547) (lf 1892547)) (node (lf 136905775554793) (lf 138004547862536) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059377319) (lf 1080971124496269356) (lf 1153035866970128452) (lf 100617059377319)) (node (lf 12101532530700077023300) (lf 112156629106704) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807751488355205487591464) (lf 98964502741044) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162383) (lf 1130537658029604902) (lf 3162383) (lf 3162383))) (node (node (lf 97318390243469) (lf 1135007169977434147) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065159878) (lf 819747499614322728) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007368015970476) (lf 100064014630966) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3522875) (lf 96768029392904) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3211639) (lf 1108015258624950292) (lf 13356032135)) (node (lf 65424633159703) (lf 117654187327523) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 94566456229932) (lf 1827019) (lf 1827019)) (node (lf 139104933028053) (lf 1135019264740130892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838659591) (lf 138549404860432) (lf 114361021104184) (lf 5838659591)) (node (lf 680003) (lf 94566456066064) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 9298059828740921819182) (lf 7852564517) (lf 7852564517)) (node (lf 68727329366077) (lf 140754333827084) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31338833174565) (lf 918829992434565166) (lf 9076870070726705397868) (lf 31338833174565)) (node (lf 5167996939) (lf 131948912312336) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052579048063144) (lf 963869282746941492) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211543) (lf 138004279394360) (lf 3211543) (lf 3211543))) (node (node (lf 1360147563759845390) (lf 10939531328) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 62128917192721) (lf 7822338313941447966760) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 963882476215304256) (lf 16040943791) (lf 16040943791)) (node (lf 3211591) (lf 129754184122376) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 792723703766220812) (lf 286739)) (node (lf 132503030849709) (lf 109957605818435) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308438262509879364) (lf 1134999473396383784) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363505) (lf 8456503360) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 24740152582155) (lf 3473791) (lf 140751447654422) (lf 24740152582155)) (node (lf 66524816023605) (lf 138549404860512) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338135) (lf 9150548925446248644652) (lf 6510338135) (lf 6510338135)) (node (lf 66528440148023) (lf 9150666042126304673878) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29140078370853) (lf 963877533915988008) (lf 1108013063494090856) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 1116991671687872528) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 1080959575597514798) (lf 7449927719) (lf 7449927719)) (node (lf 141304157634800) (lf 138005084798996) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1044931881915957412) (lf 98966985769012) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114897932) (lf 774711503340535848) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722662957) (lf 1135007169977516086) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326247) (lf 140754334302278) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 891790796242731022) (lf 7158066364012550996100)) (node (lf 16308953267) (lf 112161125564492) (lf 16308953267) (lf 16308953267)) (node (lf 14430134471) (lf 783720901618548780) (lf 14430134471) (lf 14430134471)) (node (lf 9445818464106941382832) (lf 1117002666804510792) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3154255887) (lf 4295254032) (lf 936838887815708708) (lf 3154255887)) (node (lf 2056383) (lf 138549404876924) (lf 2056383) (lf 2056383)) (node (lf 942183) (lf 810743596881182766) (lf 942183) (lf 942183)) (node (lf 1117028512710705334) (lf 137998104625160) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6641602578041397330052) (lf 107213926957100) (lf 1062963868517138488) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 6442975248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 8855256909476329340980) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424517) (lf 137999715598372) (lf 3424517) (lf 3424517))) (node (node (lf 1417261) (lf 900827140072210486) (lf 1417261) (lf 1417261)) (node (lf 14966988999) (lf 810740298346299432) (lf 14966988999) (lf 14966988999)) (node (lf 139104396091621) (lf 954863183003811894) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326259) (lf 1130537662861443182) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 7674728318260832927758) (lf 1006706695)) (node (lf 134153036538034) (lf 963886881576763476) (lf 134153036538034) (lf 134153036538034)) (node (lf 761939) (lf 8855256905078282829868) (lf 761939) (lf 761939)) (node (lf 68727597867061) (lf 9150548943038434689100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422740499) (lf 6442737680) (lf 96768163774502) (lf 3422740499)) (node (lf 2072765) (lf 92367432777744) (lf 2072765) (lf 2072765)) (node (lf 1925283) (lf 918829986595995694) (lf 1925283) (lf 1925283)) (node (lf 16712130793) (lf 17181925384) (lf 16712130793) (lf 16712130793))) (node (node (lf 127005875314855) (lf 1135001672419401772) (lf 8560226107782356140102) (lf 127005875314855)) (node (lf 13490512069) (lf 112158642372624) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 9150485879449511854132) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375377) (lf 138001864065092) (lf 3375377) (lf 3375377))) (node (node (lf 6936768500368374268044) (lf 109955995140131) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978771065127054) (lf 963862685005905960) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826572574827) (lf 9298276005921082507318) (lf 69826572574827) (lf 69826572574827)) (node (lf 3440961) (lf 1062939679260966920) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133315338245) (lf 3424633) (lf 96768163627030) (lf 40133315338245)) (node (lf 11437512780695877238806) (lf 1080981571400237142) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056395) (lf 9298059827641410191404) (lf 2056395) (lf 2056395)) (node (lf 139104664461525) (lf 9298122900026426048596) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1810573) (lf 10939777040) (lf 134152230699064) (lf 1810573)) (node (lf 1728707) (lf 918829986595848208) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 918829987938271278) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050138345532) (lf 138000521609230) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57728185999399) (lf 954870335063883822) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 1117024657037197328) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 1080962874132398132) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359007) (lf 138005219033144) (lf 3359007) (lf 3359007))) (node (node (lf 97318524477583) (lf 131952334995520) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948557) (lf 9150503887250951602216) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 1135019264605519936) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342663) (lf 108856349229064) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1062946278478807052) (lf 1204357)) (node (lf 131953275027628) (lf 1135017068199903304) (lf 131953275027628) (lf 131953275027628)) (node (lf 12544308438262509764628) (lf 1116985075021316136) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507057856689) (lf 1135043453861691456) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9887652990688889487364) (lf 112161125400643) (lf 747687701855387684) (lf 9887652990688889487364)) (node (lf 11511308769138242404392) (lf 10939777120) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 778327) (lf 1116987273641721900) (lf 778327) (lf 778327)) (node (lf 69826975162455) (lf 1117010363788755030) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 55528894341157) (lf 1080956280485314600) (lf 140753461706862) (lf 55528894341157)) (node (lf 1630279) (lf 918834384642424848) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 9150666020136072118318) (lf 16040927463) (lf 16040927463)) (node (lf 141304157634800) (lf 16845766678) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1400875) (lf 954870335466537012) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 7822203205952626606120) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792429645) (lf 900819987475267638) (lf 68726792429645) (lf 68726792429645)) (node (lf 3195179) (lf 1130537660848177232) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 1071934784021905422) (lf 2483101701)) (node (lf 31339638464533) (lf 1080976071694614604) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150857) (lf 7527082324569524437036) (lf 14430150857) (lf 14430150857)) (node (lf 7852679219) (lf 1080973870188331080) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 109955995164688) (lf 7674728330355460833316) (lf 11745222795)) (node (lf 1126004373065187498) (lf 783718697226534928) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 106994141370981130044981282) (lf 810743598894448686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440393785) (lf 137999715434504) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8412526040113556504708) (lf 918841537910636588) (lf 1108015258624950328) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 8456241168) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 900818886352961588) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 138000521805862) (lf 3547567) (lf 3547567))) (node (node (lf 59926403915789) (lf 963877534855512118) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730767) (lf 7379517376979811090472) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091565) (lf 954863185017077814) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424567) (lf 140754334679156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543626759) (lf 3375473) (lf 11811618836) (lf 1543626759)) (node (lf 1499191) (lf 1080980471888609364) (lf 1499191) (lf 1499191)) (node (lf 1007711) (lf 900814488306450476) (lf 1007711) (lf 1007711)) (node (lf 64328208916533) (lf 1117004865827766348) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 46732801122309) (lf 131948911812624) (lf 1044926379994841126) (lf 46732801122309)) (node (lf 175926223011896) (lf 900814488306286608) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876069) (lf 1080959575597252654) (lf 1876069) (lf 1876069)) (node (lf 17249018089) (lf 138000521592844) (lf 17249018089) (lf 17249018089))) (node (node (lf 127005338427527) (lf 107213927465004) (lf 1153049061915164752) (lf 127005338427527)) (node (lf 15638012103) (lf 1117009263874179088) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803301) (lf 8855355988668131672116) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522833) (lf 138004548419692) (lf 3522833) (lf 3522833))) (node (node (lf 8707709974640019669132) (lf 112155286855744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 92367432974376) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995246) (lf 954873077803057216) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3547567) (lf 891803990382395400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 108863462883350) (lf 79791760605864921497911300)) (node (lf 1107989974220161190) (lf 1135024766928781398) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321741) (lf 918828888426643500) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513108) (lf 1135023662652194900) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 19193905166) (lf 774711505823563816) (lf 936856486444400708) (lf 19193905166)) (node (lf 55531042086981) (lf 1080959575597105168) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 918829989951537198) (lf 15906676933) (lf 15906676933)) (node (lf 141304224653533) (lf 140754333843470) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 57727112224777) (lf 95663954616366) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 136347898544144) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 9298239976024551850036) (lf 7449960491) (lf 7449960491)) (node (lf 3490079) (lf 1130531062973005892) (lf 3490079) (lf 3490079))) (node (node (lf 131403519221903) (lf 136347495456832) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 954855486422417448) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171752) (lf 1080980466318344256) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293515) (lf 134148203675656) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 8707908114877520871436) (lf 1204359)) (node (lf 3691421747) (lf 109964250038344) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 783720897457799212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419314385) (lf 7896125307828606435400) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11610988677) (lf 136352529055779) (lf 96768029556772) (lf 11610988677)) (node (lf 417835) (lf 1117024662070427760) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 9298276000423524368428) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775440087) (lf 131949851967584) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 88255274414891845003001860) (lf 1135014319756378152) (lf 891820483057057848) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 1080963973643681808) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 1116988373556199470) (lf 16577847527) (lf 16577847527)) (node (lf 3219847) (lf 138004279394326) (lf 3219847) (lf 3219847))) (node (node (lf 90068884478223274941366282) (lf 107214464090164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 9150368779262130241576) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630988) (lf 900819989488533558) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3375405) (lf 1130534363923857512) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 7674584203072756809742) (lf 2483200005)) (node (lf 64324987297813) (lf 1117004865827602499) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761481) (lf 9150395803058917769260) (lf 1761481) (lf 1761481)) (node (lf 16443662515) (lf 7896161338824648720460) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898509) (lf 112163272884240) (lf 8781587017975575740452) (lf 44531361898509)) (node (lf 4094074925) (lf 900812289282998288) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 7822239238048180518958) (lf 1876163) (lf 1876163)) (node (lf 13872496543863466164280) (lf 138001863180296) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88859811120685952419553314) (lf 963877534184423468) (lf 140753998102584) (lf 88859811120685952419553314)) (node (lf 57729796874309) (lf 1117002666804314128) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 98962489475124) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260681) (lf 1130517866820010022) (lf 3260681) (lf 3260681))) (node (node (lf 11068532865973856059404) (lf 107214598307894) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040845511) (lf 819747497601056808) (lf 16040845511) (lf 16040845511)) (node (lf 139104127393965) (lf 963870384271835190) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309881) (lf 78069083783176) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4764917767) (lf 3178869) (lf 134148203675668) (lf 4764917767)) (node (lf 65424767508503) (lf 1135023667417153620) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 94564442964012) (lf 1810643) (lf 1810643)) (node (lf 139104664576213) (lf 9298239989218691383372) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981059645083369476) (lf 136350381572112) (lf 1153049059096592422) (lf 10182981059645083369476)) (node (lf 1597507) (lf 94564442800144) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 7527172397661583638574) (lf 7047258149) (lf 7047258149)) (node (lf 2072827) (lf 1130517865075179532) (lf 2072827) (lf 2072827))) (node (node (lf 8486285992611741450374) (lf 95661806960675) (lf 1153056758496673872) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1080981565829988368) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803241) (lf 954862083492184116) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277077) (lf 17181925552) (lf 3277077) (lf 3277077))) (node (node (lf 61026049777679) (lf 117658683621440) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 8855337967672552390696) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090799) (lf 1117002666804314176) (lf 132507192090799) (lf 132507192090799)) (node (lf 3260741) (lf 107763951239176) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006739467) (lf 3441021) (lf 134148203675670) (lf 1006739467)) (node (lf 1107989974220161190) (lf 131948912312355) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369933) (lf 7896161321232462676012) (lf 8389369933) (lf 8389369933)) (node (lf 9298262528114529304756) (lf 1080980467258097748) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 319523) (lf 107213658521640) (lf 1044943977013116998) (lf 319523)) (node (lf 97926681079912863791333380) (lf 819754091852234768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 9150539919346505515054) (lf 15369543845) (lf 15369543845)) (node (lf 9445872513899808129212) (lf 16845766676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10920940888539839889416) (lf 1116988373153112110) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928820162573) (lf 774711499179786280) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1135006070600597556) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 1130538759554515012) (lf 3260709) (lf 3260709))) (node (node (lf 131403384938639) (lf 10939777088) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 954855488435683368) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 117654187327552) (lf 132507192107241) (lf 132507192107241)) (node (lf 3440973) (lf 936857579513495560) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 140753058463752) (lf 155655)) (node (lf 8781505959783715618958) (lf 954873085252239432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 963862687690440744) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074449) (lf 131948912312384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476787339) (lf 3383707) (lf 1071965570347876374) (lf 11476787339)) (node (lf 66524816023607) (lf 136350381572192) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810637) (lf 954857687458938924) (lf 1810637) (lf 1810637)) (node (lf 69827109511271) (lf 1117010363385905238) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1400995) (lf 954855490918711336) (lf 1062977067220303976) (lf 1400995)) (node (lf 112713432342661) (lf 963869282075574288) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 9150548926545760272430) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544902529118) (lf 138004279394324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128104984289447) (lf 107214061682734) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827885064449117683724) (lf 774711501327269928) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 100062001102902) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227943) (lf 1130534361642156102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3473761) (lf 96766552883214) (lf 1597579)) (node (lf 12148170899) (lf 963882481382768716) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 8855220876281263800364) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445818464107210014896) (lf 963880277863219272) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1140973579) (lf 95660598910992) (lf 1098975077108449316) (lf 1140973579)) (node (lf 2056381) (lf 1135043453861691459) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 7527082325669036064814) (lf 843877) (lf 843877)) (node (lf 1117028513516142774) (lf 1117024657439916144) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 125906229469349) (lf 819749701120606252) (lf 1044943972181000248) (lf 125906229469349)) (node (lf 14430036103) (lf 112155286831120) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 7822239241346715402292) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 17181925398) (lf 3326211) (lf 3326211))) (node (node (lf 15772016811) (lf 100059853537315) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 7527082322370501181480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 9150503894947532996662) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457327) (lf 1130537662727225452) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 140749300678670) (lf 13221601413)) (node (lf 134702859460773) (lf 112158642372675) (lf 134702859460773) (lf 134702859460773)) (node (lf 2040009) (lf 7822239236948668891180) (lf 2040009) (lf 2040009)) (node (lf 68727329415221) (lf 954875279644983372) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1225023080250834952) (lf 117658683621392) (lf 1153049058962374692) (lf 1225023080250834952)) (node (lf 16980091061) (lf 1080956277062172688) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 9297978763947629002798) (lf 1892515) (lf 1892515)) (node (lf 16712130805) (lf 138004682096648) (lf 16712130805) (lf 16712130805))) (node (node (lf 96218610196615) (lf 1116987273641484332) (lf 1153049061109858372) (lf 96218610196615)) (node (lf 12101424440460528091144) (lf 1080976068271767568) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807751488355205353373736) (lf 7527172400960118521908) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211535) (lf 1130538757541249062) (lf 3211535) (lf 3211535))) (node (node (lf 130304007577765) (lf 1135007172595253302) (lf 130304007577765) (lf 130304007577765)) (node (lf 999913480043151502) (lf 900812289283194920) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9298226494919463764140) (lf 9150666024534118629430) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3350935) (lf 90163711868936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 108862792384647) (lf 3252619) (lf 140753863868436) (lf 108862792384647)) (node (lf 11437512781245968695334) (lf 117658683703382) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 2056415) (lf 7896107278036934131756) (lf 2056415) (lf 2056415)) (node (lf 139104933028021) (lf 963886874932985940) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838921751) (lf 138546787147792) (lf 127555160834104) (lf 5838921751)) (node (lf 1614019) (lf 810743593928343568) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 900815591442022446) (lf 6778560549) (lf 6778560549)) (node (lf 14020088513050675347548) (lf 137998238924814) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 22542605918217) (lf 918829986596020270) (lf 9076897092324469669996) (lf 22542605918217)) (node (lf 12175328511995280900106) (lf 136347495694352) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8855486620552901755048) (lf 8855401024664405458996) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277079) (lf 138004547862584) (lf 3277079) (lf 3277079))) (node (node (lf 97318524510375) (lf 6442999872) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716473473078755400) (lf 7896125290236420390952) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040911023) (lf 112156629106752) (lf 16040911023) (lf 16040911023)) (node (lf 3227975) (lf 130853695766536) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 8707601870102859120652) (lf 77978150488493595035746308)) (node (lf 132503030849705) (lf 109964249792584) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544200348022960848916) (lf 92367433236520) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507191877809) (lf 1117024657037197376) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 24740152582149) (lf 3506559) (lf 140753058463766) (lf 24740152582149)) (node (lf 66524279119913) (lf 138546787385411) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523620447) (lf 9298122878036193493036) (lf 8523620447) (lf 8523620447)) (node (lf 69826975260759) (lf 9298239994716249522262) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 55528357437477) (lf 92369916264488) (lf 140753059053672) (lf 55528357437477)) (node (lf 8412634141899923931268) (lf 1135006070465789968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 1116988373153349678) (lf 7986798663) (lf 7986798663)) (node (lf 17249042680) (lf 138005219033108) (lf 17249042680) (lf 17249042680))) (node (node (lf 127554691580068) (lf 900827139937992756) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724082885) (lf 6715398561528040243240) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 100064014368822) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424553) (lf 1130531063778312272) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3162467) (lf 936826793187524622) (lf 1089541)) (node (lf 1482805) (lf 112156629106755) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 6715425585324827770924) (lf 14967038151) (lf 14967038151)) (node (lf 9445818463007429755056) (lf 1135017065582428232) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3154239499) (lf 10939269136) (lf 1044925280483213348) (lf 3154239499)) (node (lf 1466539) (lf 138546921832515) (lf 1466539) (lf 1466539)) (node (lf 843811) (lf 8855247898978539700270) (lf 843811) (lf 843811)) (node (lf 1112522164304265398) (lf 137998238859272) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526040113757855906) (lf 900814488306475052) (lf 140751447654456) (lf 8412526040113757855906)) (node (lf 1646665) (lf 131948912050192) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 9150404814656219037748) (lf 62129454227497) (lf 62129454227497)) (node (lf 3449251) (lf 1130531060825522212) (lf 3449251) (lf 3449251))) (node (node (lf 24741897609229) (lf 918834390481076278) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730823) (lf 9150395800859894513704) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823949) (lf 8855392018564662329398) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375413) (lf 1130538762373087342) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 9076861011850404134926) (lf 1543577607)) (node (lf 134152566751396) (lf 116554675683395) (lf 134152566751396) (lf 134152566751396)) (node (lf 761931) (lf 9150404810258172526636) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 9298122895628379537484) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570224147) (lf 10939531280) (lf 936845490657034278) (lf 5570224147)) (node (lf 12819292335) (lf 810742494416699408) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 954858784151830574) (lf 1990851) (lf 1990851)) (node (lf 141303956283625) (lf 1130481581190922252) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 127004935774343) (lf 1135014320024813612) (lf 1153035867104346182) (lf 127004935774343)) (node (lf 128106595147973) (lf 963886874261880848) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 7822338320538517733428) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408145) (lf 138001998282822) (lf 3408145) (lf 3408145))) (node (node (lf 8707709976289488486564) (lf 109964249595968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978770662473870) (lf 92365419708456) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826572574823) (lf 1116992771602710582) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473729) (lf 140748494503944) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 891803990382395414) (lf 40134926016521)) (node (lf 135801968418983) (lf 1117010368419266646) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967398977738) (lf 900814491930394668) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 139104664461493) (lf 963886876946251860) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14765490316) (lf 8456265744) (lf 135251742343224) (lf 14765490316)) (node (lf 1613893) (lf 954858784151683088) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 8855355985369596788782) (lf 15638241477) (lf 15638241477)) (node (lf 114852565098911132447113276) (lf 1130511268139532302) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57727112241161) (lf 963877534318641198) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925323) (lf 1135039055815114768) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 1116991671688233012) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 17181925432) (lf 3408159) (lf 3408159))) (node (node (lf 131403519221927) (lf 131948912074816) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948553) (lf 9298077839840896450600) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 112158642372672) (lf 62129856946257) (lf 62129856946257)) (node (lf 3457353) (lf 114354578456584) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 140749300662284) (lf 1335429)) (node (lf 131953275027624) (lf 1135017070347386952) (lf 131953275027624) (lf 131953275027624)) (node (lf 14295916741) (lf 1134999473530830888) (lf 14295916741) (lf 14295916741)) (node (lf 141303419347153) (lf 136347898544192) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 81000834017446539126980612) (lf 117660831105059) (lf 7674593222366639472676) (lf 81000834017446539126980612)) (node (lf 499763) (lf 8456503363) (lf 499763) (lf 499763)) (node (lf 1040479) (lf 1135001672419639340) (lf 1040479) (lf 1040479)) (node (lf 69826975031351) (lf 1135024762298269782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 55528357404677) (lf 1080971124227833896) (lf 1108019660563857524) (lf 55528357404677)) (node (lf 12027664485213765386246) (lf 954863182198259728) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 9298239972726016966702) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 16844783638) (lf 3162371) (lf 3162371))) (node (node (lf 3154485291) (lf 98962489376803) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 7895990182247599030312) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429613) (lf 8855337975369133785142) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244331) (lf 1130538760359821392) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 1098956382188781582) (lf 4630585349)) (node (lf 64325255864357) (lf 1080976068271767619) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711868629) (lf 7822230229749414133804) (lf 16711868629) (lf 16711868629)) (node (lf 7986896947) (lf 9298276015816687157320) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 109964249595920) (lf 7674737337554715590692) (lf 11745222791)) (node (lf 4362575925) (lf 810740295393411088) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 819750793988456494) (lf 1892581) (lf 1892581)) (node (lf 66528440295481) (lf 137999849668616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1368103) (lf 954857684640227372) (lf 140753326932024) (lf 1368103)) (node (lf 57729796874311) (lf 918844280247222288) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 918833285130879028) (lf 66528037642281) (lf 66528037642281)) (node (lf 3383707) (lf 137999849816102) (lf 3383707) (lf 3383707))) (node (node (lf 11068316684945203691532) (lf 100062001020963) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040681671) (lf 7527091329569755938856) (lf 16040681671) (lf 16040681671)) (node (lf 132507057627309) (lf 963870382258569270) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178809) (lf 140754334695542) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617368583) (lf 3408241) (lf 127555160834068) (lf 2617368583)) (node (lf 31339772796967) (lf 1117009263874179139) (lf 31339772796967) (lf 31339772796967)) (node (lf 680011) (lf 918828887084367916) (lf 680011) (lf 680011)) (node (lf 112434528969722038816768052) (lf 1135019264605683788) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1243022085866012676) (lf 131952334995472) (lf 1098969576328593446) (lf 1243022085866012676)) (node (lf 175926223011896) (lf 918828887084204048) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 1116988373153087534) (lf 7315726437) (lf 7315726437)) (node (lf 1153058410315284712) (lf 137998104985612) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 127005875298439) (lf 810743593928343587) (lf 9076861048134287851600) (lf 127005875298439)) (node (lf 14027399365) (lf 1135023662652096528) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388457) (lf 9150503893848021368884) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178773) (lf 138004682637422) (lf 3178773) (lf 3178773))) (node (node (lf 8707709976289488437388) (lf 116553870237760) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388905489) (lf 7527172394363048755240) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584177088541573166) (lf 963880277192015936) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3178821) (lf 1044926379994693640) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 114361021104150) (lf 9740205152082650513412)) (node (lf 135252682399922) (lf 117658683949142) (lf 135252682399922) (lf 135252682399922)) (node (lf 8389402717) (lf 9150503889449974857772) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040563618513076) (lf 116556689047636) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 157236471185422) (lf 783718705078321192) (lf 1044942877501489220) (lf 157236471185422)) (node (lf 46734412128261) (lf 1116988373152940048) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 7896161322331974303790) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513900345131228) (lf 16844505108) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57728185999369) (lf 107214061436974) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 138546921832464) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1080962875072053300) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 1130533261996294212) (lf 3522847) (lf 3522847))) (node (node (lf 131403384971407) (lf 136352529055808) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933395) (lf 8855392010868080934952) (lf 5704933395) (lf 5704933395)) (node (lf 1657386792662171728) (lf 1117009263874179136) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3342667) (lf 17180327944) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 9076861010750892507148) (lf 1335431)) (node (lf 3557187603) (lf 954875276826345507) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 7527055302971760164908) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 918844281589432392) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13758472325) (lf 92369915805712) (lf 891809494249029668) (lf 13758472325)) (node (lf 1414197357230571562) (lf 1135039058432458864) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 193520556818524) (lf 1116987274044571692) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775440055) (lf 1135043453861691488) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517413531813) (lf 92369916510248) (lf 936856480001851448) (lf 99517413531813)) (node (lf 14430052551) (lf 1116992771199516688) (lf 14430052551) (lf 14430052551)) (node (lf 16040911047) (lf 1135002772065714222) (lf 16040911047) (lf 16040911047)) (node (lf 3227907) (lf 138004547862550) (lf 3227907) (lf 3227907))) (node (node (lf 11745468587) (lf 1116991674574110772) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 783718702595293224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630956) (lf 7822338321638029361206) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391789) (lf 1130537662458789992) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3260777) (lf 792724803412082702) (lf 4630683653)) (node (lf 93089501971846011145191444) (lf 1135019267223158860) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2040023) (lf 9297969755648862617644) (lf 2040023) (lf 2040023)) (node (lf 16577880275) (lf 954875277631717452) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 116559171977232) (lf 9002947946860493013028) (lf 44531361898505)) (node (lf 8389107765) (lf 918826688060915728) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 7896026214343152943150) (lf 1876131) (lf 1876131)) (node (lf 1693419988264583224) (lf 138001997414408) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 88859811084653856798556166) (lf 94568939520044) (lf 7674737355146901635140) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 109959619084304) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 1080962874132135988) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293449) (lf 1130531060959739942) (lf 3293449) (lf 3293449))) (node (node (lf 11068532865973856010252) (lf 1080963977066709046) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14966907023) (lf 8855256902879259574312) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368016167116) (lf 1080963973644025910) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359035) (lf 91262015422472) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3228021) (lf 17180327956) (lf 4765048839)) (node (lf 30239992635415) (lf 116559172321364) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810635) (lf 1080958476085624876) (lf 1810635) (lf 1810635)) (node (lf 139104664576181) (lf 1080976069211586636) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1243039680132456452) (lf 136347495456784) (lf 9076861025044543668262) (lf 1243039680132456452)) (node (lf 565315) (lf 1080958476085461008) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 7896107279136445759534) (lf 7852630117) (lf 7852630117)) (node (lf 2056435) (lf 1130531059214909452) (lf 2056435) (lf 2056435))) (node (node (lf 8486322021408760414342) (lf 95668450885678) (lf 9076861061328427384936) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 1117010363385823248) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789159081) (lf 8855392017465150701620) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293461) (lf 138001863180344) (lf 3293461) (lf 3293461))) (node (node (lf 1360112928808026126) (lf 117653516083264) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 62128917192777) (lf 9150485872852442087464) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 1135017065582231616) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 108863462883336) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033287691) (lf 3473789) (lf 17180327958) (lf 5033287691)) (node (lf 35737953558581) (lf 131952334995552) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804045) (lf 954857685445673004) (lf 14832804045) (lf 14832804045)) (node (lf 9298276040562678857908) (lf 9298276022413756923988) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 352291) (lf 900812289282998307) (lf 140750777352262) (lf 352291)) (node (lf 97926681115941660810297348) (lf 98960341893136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 9298113871936450363438) (lf 1892455) (lf 1892455)) (node (lf 9335178535360133824700) (lf 16844783636) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10920940896786378440712) (lf 1116999921649516590) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625468997) (lf 7379472340983537303592) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 900819985864589366) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 140754334285892) (lf 3309861) (lf 3309861))) (node (node (lf 7010555477762724118670) (lf 8456265792) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 963862685677174824) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 1080981565829988416) (lf 141303419363565) (lf 141303419363565)) (node (lf 3457357) (lf 140750776483848) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p39397 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a40028076a44f00dc03b522584ca4832911c7c7108614fa910c32f069a150c26d90b48fd31d9c3f4521f8a1e109418d521da406014c420921b80ee09ee40f873e84f309e4154827aa43313b436985688f6f03ec3db52178cea08a42e4520d81fa483290ac0fd04b605b40a090850a89484e4338748a42303f40b5813f241f422c03b520d8a0e016c0a0520b81fa032c12c814101d21e243b3c84f0ecd094e092824f84a60a8c12751b380ca46ca61fc2bb056e0ae461f520982060114096467f892240b233cc369078d172633f84bb0cf117162e484b90b89481e43f87a190b61e82902c64d0c9e37e2901c5050a85480627e8134a3ff18e433b51fd859e09ca8fdc7c7108547e604080b8a3ef020405146ad8dba1c3a354c6a909861ab23e2c891053e1f543e251f584d247ce44587b590de1ed28f8c3fb0c81068608381a10059420e0299082a3df096c0a051ed803e134a8f5c51323d30b8418c51e785c2017c18d4861909e21828f2c2250569478e082852109a5422e8c08738a1134224587864b16094226326864f16ad421e43a873aa10b460441d508385c20c6403a90818fc621cc39c507b86860cdc75f50779ed608d4786480d90de203231fc4d30dbe18fc23750758a2a159243cc29f0f92221c3df472b90f21cac43ec823093d21b643e86bf0e5f1cbc436507185761ba2834c4770dcd0bf616f82fca0a321cc3f1411b81f6046a374c6d90dd11b9e36c86e68c771b7c31d503985be136c19e82fc8c7718ec23747b7846a137401e811c8f070a4c3c188730f6d40d60cf8087017140ce33886faa05f0f6c062502d889e127a813c66d0cba134a812c2c10b361bb2811c2bb08ee12343c0c4a1089f0b641c6c82910561f421c3c387089e0e323bdc47309351d7e36e84810cca1bfa215c42b23561dc237ec4850df91c7636e86fb0dfa18e427984d28e371cec1c8c00f0e3a1c6a042c0850722028a394c4a10e0a1c968b88820836b13bc185406b89e206142b3400989ba046a003c0c1009e014c0268007210240b400483b5210d0026027800700a641d4060908100121ac484486230e250026027800700a6012c028906f20ea013481681ed23be420c28080c1210200248448623042d0026027800700a6012c028906f20ea013481681ed23be420c060908100d201ac0048001030641a426e8543107a1c743bd811b035a06d410a861b2109001e0608069009e0144026804b0e5241dc838902f020a149c8ef815d2116060c835907b09ba41440048007000208d408e877f01ae1c943af4729809e014402690250e52013c02683b1075e40d2394c527009e013402590270e52477c3c083b120711e06813804b020a149c394815d0306477c034806b009e01340048001076240c4811850109ba150c41e871d0ef6046c0d681b5042a186c8194729a04e149c027804d009607b439486b10f0205148f09039a06240e481451e18c420d4c2b5503985d21adc81c83511dcf10c419647818d62149c082815f030e40c43c090288e53409c0f6852700d201ac0258729028a0ba41a8832d087e2f7a394d0270a4e0414034806b009e01340258ee702be061c0c190310e52408a8efc1050a36061c0ae44a98d3212a42a151dd845a0ad28edc22504e9474e15d82d88f7340dc3dc51c9847242fa815c1ad04291eee42787ba9dcf0ba40278053009a012c0828527237a057c815834b065a0eac1d883ad23923b9c10791d320e710b4237502ba05641ca8ecc2e7020601240164247848a091c15a51d788fe11ba8eac8750eb1474e1ca83f2a34f13f4024830e8fbf207c3ef50258762409281bc8750ef51e0635b86b9207240dc31c84310d551ca628084db001200048d385430126210c08d87290f0147460f581e7056946b623782a701dd1db68d6876ca05f40bc0f69070a39f147c2938200a38b0ec48e251c1a3821db28e6c5cb0409472e07784610569409e027804d204e472a39bc76d0e6e208425051cb809e014c83a51c9a0ea409e1d89026a38f1db439b8821094547161d78204a05707b48154161820a05828e1c19f041608128e0c887104146fe8d784a0a37b04142938160a34f14048d3475d8eba03728ddc4db09c217ea8dcc84f0eb921264338848a36f1b7437e51b590ea1f628d9c52702bd46c6410880f910e203a3cfc87b0f3d46be8bd8822a35b221c43b48139056204a8d5c72f102146a624283a6a34f002c00084db05fa150c8d2c7d910ea20f2442c64d057e1baa42cc8590bed1ebe44288870f5d468e0cf82008adb12dc353456b8ad612dc2b651a18a3a1a9a42cc885110e2152398c73110b1467e8b88876a33b09f48cdc2af0411466608381090569465e0cf81d2a32b029410451938dba0b2c2de86fe8bf314dc2fc51858e621d440624753a30a0b52399c7d1018a1ccc3a95191823e0b0c0e64c6d85760ae4636518f8f961ec643d87b0a31b0bac176846e90af215c2fd518b844a46260cf82c30569461e36c828d0c9a0b543749185a2f61f2a8c1c11f042d46064398782a2ff45b416d482f91221f4e16a87358e6a1f4a38cc719105e12d23d3c85b0f4d1e9644387a4a2fb04940c7485790ae45ee43d8878a2f30b6407a91778f9245d6443876ca2e7223c3bac82b0ee945c64438884a2df0b648b6c885110e1f22252c49101e5128e252844b0945) (ReplayFast.packedGroup 6 0x428692c8523250a1cfc40f87bd0e821f1c42182e9214201a4032832d2442140485e81ef237a0954149923924c2494a942c0690d6e43042919284a5130b1c15a5259a4b242da942c0690d621ae493090bea4b33f2402992850f8e1d0492c5287817601d2942c7ed00d24a0e28291e8a503141c07e81410f1a1f1c254c84310d612a293fc7c70e821dac914527d806601da92bc0b50059493e85682e900d241ac922832d0a46149c86082790d6e09745e0524580d2019491f9097241a42fa408c42708b22044437881aa4731b2c861522b8a0a48ca907d1a5240547ee3a091fb0a8147268fd8740a177421c03b50b98f1a12d43e38836a07b1ce40384ee7877e11ba001c00300e120c628487598ade0f362ea84b5109621d4418427180b6482a034d0b924ae09c484b90ad1f92014485c806909da42fc1e690c1108e414a1e6d0b909760f3428c874988621a92034d0ad1f920f343a4906b04e2425c12c8063207a05ac02880fd21721464034832f0ad2158c0c585eb0c12185485e90bb0a1a07742b7875902811d261389097215a3f2485c83cd0a320ba4034832f065a107c9278749217e1f6477390c08fb305ac02885110d6a1f623a4c3cd00d20cbc85c851904e213b42b485630e92062a394c48f0e5109c68e48fc921720f3403290ad0a3201a419782e9065a107c77390c120d6097402790a104e2061c920925b0ad6486485e90b50c2a42fc16f90bb0c661ad4006c5090019211e11c86b50f051aae43a8846879b472435543c9879211941e651c9a4ae42e23c1c16b04b61e0c03d484d81661d1643987448ebb219c42646ab8d563f223acc5d50f1a1f1c42946aba16e483c84b906b217201a419a90b5215a05ac922851300be46cc3c288750eb21d74829920b0196107c21290c10a2e1aac8e480d690c71e3432b87c710c5483e85c851b00d20cbc85081870ad213bc85a83351f911efe44387bf053d00362b7869910ca21ac43a87c710621dac25a800d01d11d8612e841b0eba42fc3b086330d6a1f1c43586988ebb101420d9053217e032c9154069a17201a43ae8065212e3f2402590ad241e05ac92286cd00ee430439f923900f5483e84b90ad20d6428490785110a1a430485e86090a320d54218856309761a92907c16b04b203f490781408ebb01a43ae90b8a4eb0b0c12852618c721a92926c4a723d148be3a087c70fda0c5a3f4c0ad21051d767e490b720d648bc856804b248a0d6c223843d088642d49309245215a0b84025851b20a6032c3ae90c1084a09743f4475da0a642b492686ab0fba42fc427823908161d72926d0530d5642fc271840b05fd1aae27686390cf619d43558225058e0922917d06b1f9242dc91790ad009649149269261a12e05ac03b908b23654936856851b243242fc8509053049e08e492686cd087e43042128d48a45f058c8358fc9215a012c92280770e7e207c3c5922f23670964924406980d23f223f3c10523651f6603d86330d3249843c6431185ce0c423b1c7d910ea017c3f3431990e61d8a034d0b900d20c62138c51909aa061c138925b24e949ee12c8140a4db0b9c023926ca4eb49d485d527983b2175293ac4e1216949961b483ca80d3495c034407b81fa01ea92cc05324d1483e922920ea49f096483547e38ade1682034c7e324b21f8c03481632142493c1aa924ca49f490485e851b020a058c0ae81d9216e493c932850b24ea42ea3f1c7e300a2013493c9096a49b1d242b547e3a48a1f8c92690b6a4f3428493b903ca49b493403b527783da477a3f1d2450fc549c61708265243e4924921d2390fd51f8e92190c100a61f8c93852758fd615bc40f88510baa17ac38990c2a4e7014c03b52718a1e47a2937c05100ed49b61ce830ea4d7013c03b5243a48649aa933c49908dd490e933909700a2490c934523ba3d61f8e91d87e2a4cf499c935d0b71dcf0ba428b83551dcd499e029926724d3491403b526780a61d043e387ed2142499692090bd24c7142c8f452478c7a0ad2138c1870c2a1592137c26f04e20ad2917d22f212d0c6685c8319248d49863e3886aa4bf21d441884b4a4bb1bc438a524f89d6058c927415f820a057a18cd2570631496e28c834f09de15a218cc31902c60d542b587492141496684b816b2159000e00180b2a4af1b548614319863242b23f3c7e523d51d2630f90c2863342dc02982e102c605ac84b90a1020a146c0ae924103da076485e903d0a160c643f187e710e6219c39c87490166000c03951ef81fa014403dc51123dd01e603c800100f5495616f803705fd494e85f823920a5493e2b286112185491e85c924f248d49460d382b4a10f421c3ec524fa0d6013c03c924d8e7221cc3b1851905d20d541968431218241ac926825d2159493628c82e906aa0cb4835804f083e03a40659052a49714242ea5247a16e491c85c524981fa144c0a05247a48a491c860850f2105491e36692470a1642f486186050e25491e84192458066414a921c7410f8e1fb48f5524183de477a911d2230f19483612c86b904721e0c906523f8022008427c841b062148f69168076a47721cc39c8076a473207c3c5523789ae150a91ac543246747a4918d051107548be0c390a0a45b1d043e387ed23d148ae11c80dc862f0b8418b46318a0605dc34c82930c6208bc33d47e9a43e1fa40745229809e)) (q (ReplayFast.packedGroup 6 0x4324197816320123ea489a816b2222437c947806b00ca18848a9833922ad4a969529008a103402492d91e122920cfc8ab4097a01200c48409153255a413c02680bb00e61cec39c87430e8a4acc80480bb00fa013404b90c902ce437c88880650952477a04bc519201200c40b184f1026206b404b8375256a45241bd915706a6159c3109110a56b0d3c18752ada0124ad4956915ea56b018c0b1900902de437c88881ed255f149c0ae5081a012420482792af2567457c958c17722694abe80492ada2224304955d0df255305ac89a5081806202ec84052a3a0124a8c953d0c9254b05c489a5291a0120cbc19c8335252142060269080a54744d4950c163201205dc888915f253f07149495081a37a4204039529d807e08d408e529b80b60964421529989f604ca94bc225059e09da94ac2c3232d4a4e2788130a4cf0fe49335291a2ae45242778828a51f146c278928d82be05740998fc902614a2e27e8132a50b13f4098527f838a04c293dc49924c949de3069168a4e346e43be526d87320fca934c32f069a0d448a491570be221d23d9c50702de04fa1d4c7b304d10e8e1d1845f0751483e26d920f10dd07f60fe852102c1213e0fe884e910b221443752638cb2134a401c03b06f6200a819c49f0f82208a401c3e9100a200c8da9051206549661128248a49f14940ae524d8d32201c41f5249834e134a922c46308d20f2a91ac50509b648d2921c51509d617f42b2522186f240e290fc369073d487626b85f30a7921ae02d886aa0d7136c835521581c60e42318d1e90be218c2908c4d70be61502906c4d90d72150a437c03b10dd482e27182fea403178c1e451b38daa46ca439c25910e547c68f882088d8b145c3629260a3e30abc13951eb86d20e822a3c7f70fb515162a384a70a8938a671480e71b3120d635b8834a367187c2b5436d86da02228cec2cf233942d61bd82fca067493417e50258da61072443c3d917b922168d2887490f721d426d803f107a46d417f487589b61502439d0c32486469a437c37b2071219e43390c28ab3156436686d30c82134a434c46308d20f1a433c7ed0f1a04fa42dc1ef109f14840ae48398a4e0cb241bc519065920d6283921490670144908482b867648723b4c5070ed11e0e028878290530b9c85a47d984b61f6240fc05f24e12076170921e9037017c8d9400981f6002240cc6d92049205e36e90328ddf1b64377411981f6046208ec0fb02390c0616f8300828703f40a1413b81fa04ea18dc2e1063504fe07e813e827b03f409e47018db61c02383c6db0e0d1c0e36d87028fab1b6444246eb8db21baa18ec2e106391bb636c86ec8e0b1b6c38247938faa1e4a3bbc7d50eed1d563ea87548f8f20ac41447978f8e1e5a390c7c70e411c9e3e387268e971f1c3a547418f8e1d023cdc81f0f351c8e40f87228fd7207c3f544e990b613a23ffc85b0ffd1fbe42d87ee8f23216c3c8475190b61d42021c86f00851e3e437878e8f8321ec3e0479990f61e623fdc87b0ff51f0e44387c2900f213c43447ad90ce1eb23cac8670f291fde43388068f5721d43d5422390ea088a396c8750e591d0e43a87428e2f21cc38b44e9907213a225ac83709691fd641a84b48fe720cc25a4459903a11623f8c81b08b11f0e40b84588f83206422c43678fee0d9a3d6c7f306cd1eae3f883668f371fd41b3429f8f860a7a3ccc7c1053d088e3d582228f2f1eb4111419d8f3206723cac79703391cb63ca819c8e431e6c0ce40438e5a010a007c721001d1c7e38f800e8e2f1c5c00747238e46003a393c727001d46f602c9262a34f017c9245193820648028c5c6df23e1430e02f91ea8dfb1b7437e47b782e61eda0dac2e7036901ae28d806a8c831b7c32041ab820e06aa0aec10502b9056e082815a826b040c09a4133820604ca097c103025d04c6081813082b304140ac430d85ce0c32189c2e7062515fe370857e8df71b7437d46f98dba1be237bc6dd0ded0cb6174832c88070bb4201412d820604b237fc6dd0dfd0c3e173830e86170b9c18550c180c249da85fc065237942f617391a6a16f12148c950b587320c3a856c2af055609d23b0c02d098a05720ebc7130cca1c420a0c50701fa1d840a041d183a20a940eb50a188be0f2a84bc5e30c5142162f6853ca0d7140c3b09224a0a713d49364fc9859e462a3c6c7c70f1921ae0b690bc908f0da41d247bda10a15023b5c16d24191da60b686b700f61d8684285428c6348c42a0442388d210ca034c0691f92108c0bb90ac8953076405944239f9242848568fc920a600cc254832f00d20d0485a833b216e488483580cb0846107c21890c10a0609743b080e90ed61da43e3881f10d61ef434c8633217e13e486186d10c61108e254832f00d23f2419d90b7215a414c1a090b520d64914173852b065a13fc2918527218209e484b818f04ba211c905924f0842108c2228bbd177211cc24e9253881a48e6411880b90f6202a910c2e700d21ae435b90bf218248fc218852306591cfe0e4821889533f2403492590e7e107c21890c120d642b435b825d24fe140c25442ff85be0bfa39fc73f21423f2239fd0ad0e7e49a47e4473f9f921cfc850c04f20d5210e07e81408e7f1cfc40f878b0e821f1c421925905d201a48359285217a425c032852721420cb48608503244142f607e850724f5) (q (ReplayFast.packedGroup 6 0x1cec81b91350f6e419204bc4c9097219ea03cc15d00ca454c19d92828007000c8484009806201349434007800e01e2001c30d2012032480f8031012e013c03b800921924024027830d0192407c8b2800322be140404b873b04f646d4420838f22ae420c06e886f22a6135426c914922ce0124934841b06210e3e1c791108747106c1cac04906210e3e39c874520a2460400490c92012013c18680c9203e025c8b2838f209e46f403e80bb0746454c86f8ee70a4e060c254815c871f1ce4828830d22ca000c8af8501076247a48a94009a012013c18680c9203e4594001915f0a02025c26e80dd22ae00248a9922d012e0c3480480c9203e013c018807681bb00c428080c10be247ec03a4009a012032480f80dd0006457c26e9009009e0c34064901f00624594280809700ea1cec39c827b206e1d1442080090a8206b488885eb0762413c03e80b303b20852186c00322be42441c790c909ba0c321c7d009065e000c8af834322ae0cec8a9834122923ea427e90bd00920e3c1ca8311082e0eb4237430d8192407c001915f20120d0c8ab833b22a60c340188097009e01c4804800322be0d048a4833b22a60d0c8ab832f0192407c01880971f521cec39c9037230204747739073083242d61d5842e88330e5420c830b09f2422e832823d22cd3b9e001915f22ca402403280631dcd41ce804800322be0cec8a9834322ae0cbc8b2883907623b9e86f9213209d10be2179072861b402406ec0bb23bd0326001915f012e4024064832f06860cec1a0915722a64524023839923c242f418684d509f243242029167006a4194848823d0196037408e40c9a012032402790908193000c8af80c9219213748458097201201dc39d9037023a44d411a90648193422c04b90090192413c02680770192413c85a911081930114773915305d2040c0318081005a0324832908b012e40241d883b9222207148fb8487073e464c1179091009e01dc06b923da3721cf285ad009009a0114001915f22ca1ce413d9181108242d486f921383ba1eca8f0c34b105142d68b2800322be140404b81c5030604c426a84fb226a150c35c9166a11742048044ee7a0123b9c840c03320c918c628086309dcf000c8af900900a645942808ee68007000c8884ee7812e48f2414c047105121360c2928e8bb30ee47734359846e0d622ebc5d7095617621a7c0712011000e04b91650006407c1a78189030e432489a90df0a1a419411a92ad201200c43ab80d701964242272c4e705f90e8e28680310176422a1acc4e502390d3e1a7884c86a70cd48f4434f86b243241a9832f2012000c80f80312426025c8b280c100ea1cec8da83a3069e45221d1c4e721690d668048003203e00c404b908106b213fc28c9153242648f4804435989e20d648ab86210ace0d641a9d15721024024001901f0062484c04b916506a6454c285923c86b30d648a490090006407c04b83d107450d6684084f10006407c04b9165201247841ac915701822af41a7c34f22a649c6285908286b318841ac8566a3c34204001901f012e402427f85190a36454c86f908322ae0d649525083806203048415081865e21321b5c36b0afd20de112827687470e8c060837b157d000e8049081000600bc01a929f2191000e89a800321021884909809722ca40248f090df0a1a49c439c8077065e40ac8a985190762159c82784f103ba432441b813ea4e3459428680032426025c8c09051027e077482783b122a640ac8f451e1a26a000c84086212426025c8b290090a364304827927100ee1ce439e90510f7646f48a9835323c21f9c03585670d62095486484ed052608dc8b352718a360cbc815856b00d6159c8a986b12192135427687e722ce095411b811d0f731ee41495213a012014402690df2182413a06ed27101b942068b2818721be143480480510312432401a91350006188404b8837027e077482783b122a640ac91d4837a01200d43c2878b206e09ec03b832f106d40ae8049291066a011c8a4483787e60e648a484e7253a4192001c09722ca40248ab80030312061c864913521be00d42868837065e0cfc8a4804709de0c4483284052122032c11a929b01ba46e43c44837a2ca000c0c390df0a1a40240288189219200d489a809725611e1e81581188007455c804800321be430482780bf0f0e4024860904f009a146c04b9165106e452401b80750e7241448de915306aa213241bc04709de0d6c18884450ad11e1e804832f067e0ce48a49153008e13bc188925b00ca20da001c09722ca4024028850d2102413c05f81dd027e1e1c3c5921304f6000a840d1650a1a40240289135012e420495292ab22a60d3c8a48037256301dc39c92ada3024a6c84852ab812e21cc84852a783b220ca952c137226a424413c92a384b22ed2840d009065e0cfc19c914922a6011c27783112102018c41bc437106d47662779148a2d3143402880bf2117077403a908b027d21368d99168812f402404b92a322be4764426901f008a4a9a8ecc011002a004c804911123b2452419f92a50c42455a8ecd00923b24a9a952c32f02c6402419a91530a32159c89a84f102e24322426d1112546457c01780112012213495551df8762413a426d0092182477c82781d9009a01f405d8073109a1ce2951d2b12011025e8b290092546407c04b92b3254a) (ReplayFast.packedGroup 6 0x6fe8e0849e837706fc14c81baa5e3083c9785265a2e245d496180f50b9602941e744238932108c1e7514387da4992800d14320020cd48a652f786620cfc7f652f5867e0cf480352f3a28a3fec1a19146a5e3051410152ef829609e2976c2cd0df54bae23e841725214ba6244928ea53b0ae494e52e789e61704264867ca5cb13ec09a52e3828e062a103c14b0315080e10382ab0405206623a91bf10314b862d9839ea5bf051413c4d4d8c76100a691d2df1a9a0a1c69152df851a09fc6cc52dd8b92446296dc14520cb42b410047458e061d141469064a5b31cd422c52d785aa4b568b68702a5a71e940ef52d189f604c2967c52502b54b3623b87d4a597100406852c980c20562963c7e707914b162e892c3892e1c12960c28f25514afe87486f121d94af61b88088a577022c0db52b989ee04c204ac4f3012a170a95bc47d0dd91f1636d868b043a1f1438152b58d7e1d1438151cd814a4732959c66704954aae95581e2a56342a488992ad89ee04ba955c7750f514aa608681b9254b0a7412052a189f613dc37f529f891e12ba94ec19703794a462cd847d0ddd4a3e16691b6a51311f440c526d8f3e1ec4936528786520f2293bc5c9227549b60de829d048549a609b9148a48311e42fb8389070e17342e7836505ee0bd491dc7230fe948b62d885a709a548562499072a4170afc32986eaa3f7089c12451f385160b528f0c22523bf047c12451d98ba21c128cfc11f0315459e112824ca2cb11941d2515fa33e1ba28abc53721cd454e3a986eaa2931a0413c5135892e12ba888d1f30e05437e3da87708d7b1a2c38187450d79432623e86eaa18345c4382509184560ff4068508b82ce4342841c73510e142068bd86eaa0e71a24381506f8a6e17ea7e0c3dd1f81419632786bea09f0c94269502f80c200b2815c5d110b1407e2c786e6a01316d48db4fd58f8e126a7e0c58f10b321643824fbf8e0645cc07a4fa98a3a1a92773c63b0cf51d0e3a187d49d1b1a2c34b8e8c909f0abc0e7481388f6192c37547b988a60e223d9d19f0dd51e1e35f87458e5e222a3a1d19f095d15f6406840c89731a5c38144af8d161c0a254c813111d106627d812e882f21fc3ff838887831a0413b43ad828a07fa1d1c4f1025d0e5604980ad01ea40bc3a88772819303241ca805f00ba3efa1cac0c91faa016c7e040c9809e0144029906e80130d6411b87b880074024840800300120f048a99009076a455c19c80c8869f19ec33a82252511032688883950012430486f834f0192000c80483c12476454a1a7c00300120d3c80443958012000c8048395069f014c1a743958012000c1a79009210240248af833b0a0a48b41ca41fd80c207f21cac0c900ee4022003c00700ed0e3e3038566869f0f048a943178816482a123c013010e091c09940c98012000c0b181ab0192437a0d5c061109d03269549008812b132433d407d8f7e1e740de404d808a04c2004d065201244d400490df02d600cc827804d0356129c0649157017e01c439d8739206e460409f911103b2025410a81ad00fa04648644095a4ee000a03ed00920ca00cc00490df226a05ac827804d017e01c439d8743035a071480f807d012903260d584a720ca402489a800921be05ac019904f009a0e3c88880c900ee20cc39d81d90e8640dc10a81ad02320d3c864430d8f920b6208cc235023103268889065071e06ac26a9009226a002486f816b0066413c001832f061a457c28a80c90ace1cec39c8189206e46048648395046a07643c3430d865e135426d84dd09b2452486483a322cd06ae8329009226a002486f816b0066413c026830d22ae0e3c18b915f075a01c403b80bb0682407c0d59148875b002486f831722be0c348ab911120ca0e3c80491350066413c026873b0e721d0c81b91810f6e1ecc86481d9042a06b41a7c1c5203e01f405d8094862f0c348ab911120ca0e3c80491350012437c0b58033209e032439d8739206e460418b81d907290326804804d00060d3c03b80bb203e40ac06443958012437c804816b209e0134001813f0a2603221c7c0030c1e4442186d065201244d400490df02d600cc827804d000602fc038827b10820c342f591110c12457c28383430a810c36888830d22be402483280330012437c89a816b209e013405f80710e72460439d9037062e076409d825921210c5e10b8215031206b408d90c8861b402483280330012437c89a816b209e013405f807104f6210439c91810e7640dc28387b706861ecc42190c92222150c0ec8217042a0a0c143811f15fd06ae1ab926c81bb13f41ca400980124442039c4fd00920c4a004c003209e402400480730c124aca03cc57d035501ce00181ef0a42058c0ae806500224024959915305c242440b19009009a037489a817121924a8480f803100fa02ec039873b0e7241448f48317095e4852004c0030a42413c03c915f2482061c304806522a60374004873b206e0e3c186844720e90c3680484d509e213b418690c8871f000c29081870c124024035856721921354276830d806a422c08e40dda0120cbc19a91d90acd01e6001904f201201e400483430676455c064c3af22a50026804804d0012407c06490c9006a01da064d00903060714022813109fa489c8a44079800607bc2909009209e013439c9051019243240c180788193)))) (q (q (ReplayFast.packedGroup 6 0x51061618211274b047ca2052d38dd203bc321808b274a093a12fc0f1032e097c9695451850e43c20f2c7a703c9513e68692b719d951360509366a897190c1275449a84243c29ffc12b27fd511e3219386a5770924243810b257603baa22d1850ee5510e2ae821284bf097c3df54418492093c9b586430b021ba2a1fc0e7092a50f6169917701e5505e3349416a87715749cc418180de14ec0c05439889603d2a1bc21126d550d610d87bea8670b043cf81bd2792022c6f382c526cd495e05b9256a313089c8c454318552092214ec1df053a09b2a17c129049d423686d908d04b244baa16c76f0f3e1e640db821b021609229e2c0ad27894d8e154824d0492190c0e2936288cb11949dd5421a8565084605542b85220a146e05429a3f200448fb50158b36024c80a5427858650960e18248a5a7474c0cb92d30f91508e33a824ca52b08349c89294a8430a1c5de541f88fe4f42a0ed17705b1506e2af85af841e16ba968c2c5270e03bc124809f25a1506672a93691c7d505e161824ca82b0aec9c394138c8619ac37486eb0b0211ec9e08e3ea7d7312c9f58c88a8230abc1529248a81f051c0c7531785d64c5aa06c2af054a0932a05c2290c81502639887cea80f29fc54184d2a80b164463a54039ca64efc64954018586120c07781cb049d4ffe334824ea7fb3a1495b8e48a7f70dbc2bf5295833e0b0c8d18205252a073c082808100c2047c094928d231213149fcc22700594fde4de828512254fd61619189233208a426953f383be097c07853f1811603ba9f7c0ef27db4cec12853e584024f9410253eb81ce03ca924d19924920ad29f4c21b055e099c09b8208a7cf011494953e580c2057a9f1c19503a94f8611482b4a7bf11f451653dd815a03d29edc0ad1a1d4d8e9b186eaa7b3120c07753d7907641448de53d5808e0c4a9e9c08b018d4f46181839ea79f11ec2c886eca79b083c0c853cba7021bb29e4c59b27414f1e2af820f0c514f1624a80f4a7870fac42353c1859202840e953bf85764a249dec8830e6a0b629ddc1a30afd4ede7518e0d088e3a849db87cb23a54ee62af9398a76f383415d917b1026110c73b53b581164e9293fc04524fd4ece073849501e5215e2c783dd10ae4ada9d8c22526f94ebe16180a101dd4ade2c792b6a75b049c0c953ab89a64e8c0a98274a753049c269539d8c8619ac9ce86eaa74f09249d2c10b03754e8e34d869f09a54e8604981bca73f176c2ef84d2a73b11ec73b539b858a03ba9ccc21127294e5e1f7862ca72b047c0c9539389320f2a9c8c2c3041a04ac9c7c19f039d4e362ee85e109a5200e19888028e531b6c394525d8da2497202fc33700bd4cce2839332a71711cc208520f866e483a442c33d110948d61999234a71319ac8b352fd89f24bf2842c501210918c626c863086a7014c1a95387858a093208cc03d0231484e02892128f2f04043cb42238202088a0cec0ff03391c8607f87208f2b03fc3ca472d81fe1cb23d6c2e30f591eae17187aa86cf0b8c1b3479b85c61e6a9c2c4970e054db6163936c89cb0104272528f89124a3a905c47b24150c5e01f8316a5230b04948481d80ba20728c3c2bb230d4d6e27b935aa50b012494252ed89124bb241cc0651071464e0249192a70711d41ec84a0a54b4a940db538191061cd48e9537f858e19c4126537d828a47f225cc49309714dee15c82d2a5fb0c2c24392fca6f3125c8ba917101e609743815377891e127a9bac227205d460e11282c31f92460c124442b885603ca130d1710e0209843df5373850a0b6a9b8c49f26df1c9438143ad859e0eb29b6c6670df14dae15782a3023e073a817c201040a0204817484f8586213c12553698576204a3dcc3dd01891d3e062874d0e9e45d43fd87b901e94d7e9af83caa6cf121c07753658b7a1bf29b1c47101dd1cde39b80f4a6c30fb4423535fa3f2018c1e2535d8b0218aa12bc19705a60a7c12b81dea6b701140e58134a6b301941a6843110714d5e2798356a6ab00d426e882aa10b135c842535388fe0da4933503fa07640fc0b38fba8c63140c359854280bf017c3185351864238c23dec7bd027d4d3e1f58678a69b09640a0534b8cca1bea1cbc3970b7d4d2613b90be90cf017c43351ed804247b290dd21b0efd219e2898866a68f18e42695345a46648329a0c4db05f90d2e1a59340a68746fc3765341872e42f299dc04526754cfe986824ca573012495c533d8a4e1f9c032931906594cee27b81cb02614ae60e392b8a67302941e35337888601ca99ac49701e94cce26b816f0a814cc629e91a510dd4cbe8bb82d6a55f0194957532d8f421f3a938c33924e13efe24b8fbea657040c01653298992171a003c031000d0d5e2bb91e2861f13d41ab8397061d4c9e1af8a02a64b05c403b53238982171a990c4eb0c260d742b1531f84b62e8298ec04f00e14c6e1c0834105f94be624892f8a63310c413b531785d20f3a40bc481058e205a2d7c145032116962d285af09a54a3e384928ea62b1c24166848925da46dc32c930ea6270694102531185ce0bac1cf530f8b5a168c269530d8cbe19bc269530b891e4a7c392849ea61312342478e04a60f130c25b867aa60b083c0a291fd03220abc3028200a6070da497e839ea603128c06287558eaa20b297fc06f018d4bf627c831125f7027c07752f981ea) (q (ReplayFast.packedGroup 6 0x16cc1f683690dfe0e7c33892fd278e037aa39c2c5091203bc2f581d9035a513410685b5013a4e4437f86430ce20c4c87592bf21c2175c2b784e110961aac2cf474f87ba11e43a75471842a43c2a37c29903bd4e96162848901de022c2c093a4a4970014a378ea11b8a344c64c8287249551be1628ea3091203bc045944d1d4237146898e59050e02b416d87c90f9e45d43a893c5018a5176745945b87ae10f4718524b8572065c9bd87c922ea02b4925845501e91bce379918d261951660928248a74b06ec37893a4a8a3343ca288cc0a89336fc1438e98a88f1bc41275419823e093a9fbc6dd1d454d7616c87c922ea4f12969c5b30df943260529142927f4fc4063425f815a2e62002c005044a4e1c162824909f6190c12f90c9127d001616290c9000a0aec96982d90f921f2c8b8879f22f64d749fb85910dda5184a1c53f7989651b4a25535d85760b643e491711b7e12e489a8e85087e3a62969c6e3276e0b14864800505760b643e5879f0ff645ec7188e9d193251242c892d2800b432412f82c5000a08949c382490c8613ec49fd37d057604c416c80450f9603bc8bd84710dd500169ae90c904be0aec002820f2832157449f93bf05b21f243e591710f3e45ec9fb82c5090e0fb4077909701161604a1c493f841e178c15d8943127e312ca2c944718ea11f43758643270e093c15482af044e049492b8204a88f178c162848707da03bc84b809f0b024dd4a2386e8a833097c8648005041e178c9ae82c505761b8c387945b277e0b643e487cb22e21e7c8bd945d01de022ca1c85810c560fb4a0c54398dd250e40dd545b8576312c64a944b25ef0a1c4174005800a097c9ae90c905760b643e4917128b651bc9df92f727ef368c25c843f1c914bde2f1848707da4b4406f82a9055e13149fb931127ca186497b546f989651b625c843f1911516e15d90c926ba0b643e5917b0f9245c4002825f0dc61c3ca10944b277e517497b94199b4644d472a52f78bc60fb406f912f05ce0ba450792f72249001612f85e30dc60fbc002820f0abe18b482fc4470e1d0016223800481bf4b4408480de900b0c7c1e44005857643249ae82d90f9645ec3e4917107de0cbc12f85e30bd61b8c117870f2842417c897944b277e0f9c40291d5000a10149b4941915162a1c06f544ba8b6312a9aec2c52192097c37193b726ba08949c382490c8613ec7188c99289651ae0779457808a4df4098544b890e512472c87ff10fe4a42a24c4870906396473b859b012651061eb939d85e20e1a9aec25f21921b8c16282bb152a2a6464c93bf05b239643e5848722f603bc04f85e307da037c1079375270e190c9ce86e90e1e4d729bac2a9055e4dd206fc2c5090e03bc04f92d105520abc113925701b70f243f38208800b037c00280daa873042ca2554158bc60fb43165413a2e603ca1e0c3c127094f4e2ae8626a74b042c12753638f960b628d6c10927f1432612f86e327a6432438882c305760b643e5917b274a4d8c1128fc9049211ac230846708da3d740e291aca74b0b0c10593a4a6c70aec16c87cb22f61f248b89175058651340cf9335258602942e594130fce08249b18202a8271f2c8bd82bb0f9245d48b893850d024b0c2e59335014a504c95b8dbf0972108c7425413a2e2368c21184b91c914a569bc8bbca39b4b0c8e69334a193097c10693d3033e0aec16c87cb22f643241128fc9270e3d7432186ad0dd611f4a0950c985760b643e5917b28821f248b89175041a067c371944921920aa41589294a1930aec9c394150c86432294ad2952577172c9615295841a067c1029295014a160495d53d38586097c15d86e3276e4f4c71887111d3a0f8ca2683f31cb2441442b820b0a72303a8b2c45b22c94f4e37193b704be067c1068e310586513472c83d708fa0aec16c82c30f961f3c8bd87510dda51042c08c0f03a601bc9e952bba8721bb212fc2bb0dc6097c3889457042a43c495d8d131a1a30942c882d90f921f2c8bd93790dd233043219469844a4e1a95dd45723a61f248ba945505761b6464c92bb032e50d2a2bc25f05760b0c16c87cb22f6515c68692b7289a33b2a2bc2bb28ca0b0c12f82bb1d3a474c3e5917b256e513472c425f84be515c11282bb25760b643e487cb22ea45c48bd9467184a4efc6768487270e190c9619385266a1bac37485cb0d02029423d858122860fb41b48cf904f212641e4839f060620e2a33c2bb28cb0b643e49463a2ea5152a30c47127e14aee15d8d131932474c9df81970f9639643cf82c52575515e12f8225270e190c161944d0576515c16c87cb22f61bac23e8ced015a50e29f9c6e103460ad2925d1750f4a4fcc3df425fa4960aec16c87c922ea45c412f8d13184a33049df84b919da340c96193350b960294a2fc4992285097e92580ad05760b643e49175266a097aa2ec48709065062a2dd1351929097e15d82d90f9245d436c8dc504be3262a2ac49727b9098613081e0a8931c3ca24524b857651546898cc12496516643b88830fa74de43e9524b892e515c07a80a705865134676847d035a17ac15d86d90dda1bac2c28643270e0b6410d87c90f7e45c439092c3270a214c925545785765072a2ac0ad0576474c3e5917b28821f3c3c887c922ea1b8ca1c86eb0c86093c0859335276e37147188c0f050a04e4a29c06f02f1) (ReplayFast.packedGroup 6 0xa641bf866f0cbe19c43e787310f961fec3cf87c922e245d4163848901de022c36e944b0572101c38992e90b0206ec0de810b01f6065412481090552125c99a80a9270a4b0c07980a50b9608241028219029215c45458a891ce6370474c91fb0d22038472a83dd248115c63409171242a1a2c4de8db709a6108c2bc842e880f1f248b89175058e4cd49c292c3014a1a042e5857115162a1c6e084b9080e3a1a2b8c68122e20b1c90a868b137a26e46db840788460c9498785d686ff0b1c24480ef270e093c97686ff05520abc02287130b6618642ff91f704090a6608c800509120b1c06f837f0cce4bb437f8709080e0b6414c82b9184a097c64980ad08b3174495544078f921f2c8ba879f274a097a1bfc119000a0b1c24480ef0116037c22c87c90f96101c8ba879f0e2651e412f92e906fe160411293a688b30b6434282990572309412f80ad1f7e1dcc34087a72875101e2f58119000a0b1c24480ef0116037c3e487cb22ea45c43cf947904be48541bf82b9044a092408581bb036e03fc0cb857112ea340c99a93852586029434386830b9612642ea9143109633b42cc925e86ff037c8ba947c84bf51546124119800a0b1c24480ef013a51340d686dd01be08bc9ed86430cce19c4337831304be3f241bf871325d207240e5905b21e242a401e942b02321df48dc80d7019641e21bfc6dd1f92067c163944d0db616d410692e9039e047ca1082db257e415487087cb0f9a1cd4397845923c23954739837706fe101c24b87c088b31b6c6d68da308f2101c1bb849708b1097e00293db0cce037c12f9114a7b70b1ca185115858e1224077871325d216ac0e481cb21e20924112944928a250842e891150bd214540c9425f800a0b1c24480ef013a513404580df0b6a461497486ff0c8619c4337831328fe0894124811f038a521416c82db0532521c3b987750ea21e9c447825f1a1e302c9ed80c302d6077a12fc2911732097c9c2926903bd521ea439478a90b1f243e6917522e21cbca3c9485290f0a44a2a8b98a90b4afc82a90e105be138401f86bf0d0e1a0c24b9455266a4b0c05480a701e625c42b79483819648eaa3fc005230a0b1c24480ef0dba037c168940f23065084a3f94818f920b6aa3fd17528f251f6a3e9455198151f63459436a8f351546875437a2e24e12a07d42705694e863408fbea6db065c9d051e18d161afa8c2c5b50e124db2864c5cb2191460e2da9436800b037c0028a8d15220b148c18c9705724614a0791e1044a4e1c12486690cb6042ca3c8d11059e4eac37084c1249151e60cb94630f3a06da8f0c00501be460c64b82c5230a503c15c8dc323c20b62a07cc971d3e1c3c15c82d90f9245c43e5879f058a44d46e182250492042c0db8195032e3444167937d056a30341488f6ea307460c9ff800515222a3406f940f044a4e1c32d947b28f23442a3dc2251f920b3c37093aaa8f35154056877322ea3efc3d387c90d020b6414c943b83be04dc13c540fa3060014162944d1cae2a4454680df28763a6c38883dd28f2047c12482af044e51ec688820b220a46441f98099013a1584a07802ca8f7513472b83dd0ba2518c3a688550bee16040ea808b015a0312a3cc2c5289a395ca1d8e9b07ba370c606828528ef44bca3ac44707e550eea1d8dc3181a4dcc8f0c7c922e212e421f8e88a307001406f8e9f0e1e0b148f08f6f21e20b6c3e4917128ea4e148c1868b1b8547861488287181a47846e154759d3e45d48b89455266a4e149618d11014a1a2c2e5819f041a370c1678204a8e7126441c546ba50a093a9a8c6810b961c1a078c0bb1fed037e06f80f10cce0b1ca358c990572122497686ff26a24e92a35c0f1058e037c33394318912093c07781cb0dfd4fae3339386a30b022c04980ef090e395a06fc00527ee0b1406f8225270e092427d91851f923a8c244946aa30b037c11282c504920014751848901de022c8c292e90b02072c6898c9926c74a7415c93518f3e4d8a8c2c00501be3a8c162848901de022c112937f0492042c9c386431d42344c05691851932492e15c819705b24cb40db5185858a1224077808b289a047c0e28e5900e6303c14892bf05b643843e783792309037e1628005045e492c06f80f1091203bc0459351102e4ba42c08a95153237147508e9d1cee0a1c16d87cb0f9e1e7c3fd87510e624fac64c81bb021647ec72c83dd0e9e0e1c83780c70152139c02082f12437486c08e51fba5d24bb4162848901de027c04d839b0b524c348fd92878bce00b492b9286a7d707248785351800a492c06f87128d0b0b6434282b9192943be1ee8e489527322424a93ea8d0b0b6c16c82870572312a2ebc6ff28ba4c32078c0051d45037e16280df1d46122497692d325d203bc32f866f0b0216d40458a95153237147508c991cb24e34987828705724dec3e487cb0f9e45d43cf8751037a06ec0788195021602942eb94310409175e107861b26a1037e75082c51d4612240778dc501160a1c16d87c90f961f3c8ba879f0ea2178ca398c9901be396407880a50bc60b1424480ef01162a6454b8a93152a17ac0ec93a50dfe517498684ff28ea080c87590e90a4a175c2c4859921de212c342925ea8eb178c107862326a3303c1e493c726a151760d393faa78f0f5c97f40f181e20314073945c81bf178c54c82c50912))) (q (ReplayFast.packedGroup 6 0x1b747e481c127b600145e781c1027209aca3789e513d21b748c4819f0586197c2449243281e03bc81785b526ae455a135c13903820b0c15482cf000a12249c389e913ca2f3c6c38e0d0492199c32f866f282e382497482890d161c4c7df9385271a029444582030f6a04dc3f385d704d6149407393e8a81f0b0c0ae940f28430abc12281ce82bb0b0c0774139a84207040028bcf19a60574a2b8d87027243341448e0928df199c9ed5447a556381aa10c2ab05520704161800509124dac9c389e913ca334c7068de701de0924333865f0cde02b4a2a808b03961dcc3ba92e90ea2223c38980c525860f441eb85cb0c5237642a58fbca82f0b0c0e580eea827511c0e753f5a3da05829f9cfc502d23f42921c2c302522a4a8abc19f23464fcc92191731d42455c74e5243858641d4921812b039d4fce8b98ea10512371288ac2c309124ba47e0c1c901dd07ee29085e883f3146c2b241eb838e093a0e0c1c105520b0c8ef81c1222a3f040fc82cf0fce07ec0f580051b0e3834154946d05864dac9c38de70492190c23e93f51c0e1c442c793f321e14fd66f38bcf07920fbc6ec90bd00de4fd4704870f05123fda9facdd90cd6504c6f94fc1a22a0014a3681c1059e361c9b58de705860aa412493870c864fd47068fc1266a1dd444791351c1219ac03982a9270e19ac6f98bcf088e3764037941385e23f727e0ce0d092e02947e08202a7eb11f4706820d038e381c388858f226e4fce373937910ed3f0670685cb0bc63f047035115a22a04dc0028e0d19a60704154946d000a02b4a2a936b270e1dbc3b98de70c8645ec3d3847d28de1baa9f4c4231bf94e863448fbea6430f441f79487018d4b2619083c8a22b00147068cd303820b4405693a104f141061f6862aa03f196ca054fbda45a17e69fd84d2848f0da4a4641c18bf200144f289e9048e07041128153028a3f249908bcf0256445482087112825070600289e513d2091c7de9421048e07040028d87203e3832836c3f50855407e24b819f040a029407a8775111e44d470484b929113ef60028e0d092e07042fc89e9048e067ca3682c31c0e3ef410285210bca4b2425d812b039e4d5c1274fbd93ca27a40528061016a03d43b7917b26d6407a0e0cfbd000a091c70685f903da07bc6c3906d1c12082c5e78289226a1a2c44587b527d20702836c5f9048e082c3f381ef03da0f24106936b28e917e600282470bf241b29b5c2c3289941b68b98e0c8bf30014a4c93f326d600142e58247041a381c1058bcf1c1a4b0c44687310bca179c8368e09051214dc2fc913307a20f74921947ea0db27a40e082b120d94fce123819f04120014106946d014a381c4f289e90586383499a876f016a02dc8bd944d203f52446f3864308fa407a9b5c247041a1c429a3cdc10d1236da990cfc90dbe1b8426952c9a82e478a7fec3331ff941b69ff93f4853b21dc8b884b8848f0a7400282c320da057408f9259000a0a74836815d023e334c4f289e9058602b4127944d0492064c6f3822926d6146c91681611c0e01841ee90430da64c820aeccd313ca27a41618bcf25920894056938727e60924095815d02ae4d1c13b415d82ba146ca4b82471f754b266698bcf02b64b2428d80ad1f7541b6002906d2933515c6c3506d853a467c0028cd3053a2f3c09c90cd05123824a45906ca8fb116c22f83cea08b187430283c8a0830b0ca3e4fbb9f76411482054979d723d2c0bb8f52a08b05dc82254958a9a134aa49d4931e95091e12380b8a9273cd40b58eb8a06b40d48fc81d2a9230b0c127824d02524fe2a47c68b1f7d523618f8499078951fe5438de68d0b1a147ec53af89064ebaa3ec12b09da092aa09cf6f1f4605cc79953b79ede3e8c0bb8ecca59f172c1e440f181e240628e5c5170d4d4126201846ea06333046818d13205312547dcc4b901ce504a14ed47d000a0a747dc8fbd844a07061618249038a07048e54fb999a602b45e78d8702b64b3c964851b1f7a3824a458fb9205205dc8184fbd85123ef4824806f0d164edc6ec429d800a334c056829d1b0e089413a86811f7e1dc60028e0c853b0014a3e8bcf19a604e405680051c1a51fca2a87730ee21e9c3da948b053a1a5ca44548b81ce522621f8dfca90f01bc6ec5485a1b23f640b8909aa8ff3824387828921b151f6002821128f7381c66992ab1c1951e62b0818ea74f02749d341e5815a51542e881e50ee551b60028e0aa8af08941395173833e07fc8d180a50b9645cc99a54518d163efca24c0a50bc60812a18c51b040150ae9558e9aa84344542ee85e1271a505e36f93f4a74f0b0c04c93f904914e9686f826ca7231b3c12752ab8ba251548b9d173258547ee2c085faa3c3124c8ec51158b624e42549c09d03992a1e050877d890e211a342cfcf02d2401a2ccc225282e3f2436f947a8ae30aec375437f8cce0a6638492ec8233302c89a8bbc81bf083c0a4854d0321001614c8119000a037c1bf82d9057215c43339387044a312c2cc8775111e51b22ccc43f152515c616c82b905b61a1464a822505224df45c3437f8532046400282c7091203bc06f87c90f9645c43cf837f0cce4e1c12792ed0dfe042415482af044e01149d2933b12864b0c92b85cb080f08240c1820486ff0a6408c8005058e1224077837f0cde101c11294570491101e00280df0232) (q (ReplayFast.packedGroup 6 0x4ba497686670cbe19bc704808702724ec46c34139827227944f487712952383434590291f7e37f40528499209e0e6c1f985c3063e15e41e7408781be4c3a00dc1af2736006c0438489058e4d5ca5c86fe810f006c0028139035e0b1c9cd948b1b0e2f3c04587710e123824706868b2052178c7df93851bfa029444684991fb21d446f393c72642201200dc005027206bc163939b2916361c5e792ed0c86199c704801b0512381c29b826b1c19006e00281af25da04e49cd82c725d2197c4f489e5261e19bc3b8938d009a089c09c81af058e4b4c00d8de7179e022c4f289e90ee2383404380a524ae4cd4023877328721d449e38dd8810f0abc15480db0c36021aa5fc2c7049952f61b485c2a67f0b1c00c933ea9734cec127401b8036004405154b7a95219a2a56c49701e5522e112804ca8c30b1c33884810dfd515e03784471c6150e61f7854b06420d7a9e7c47f074e11a420e501585824de43e4887705b237cc9e78e069fb3178c8a141e782da3f620d7c771035e0b3c1129015000a0b144f489e5288e515c11282cf24a2054c0f3854709a550ce2cd8e5286db0f7404980c6834b069404d836c9f7313c4276824e835f04e40028c5d1c16361c7dc8e092916381c2c881af226a38320d7c2c50272001462e82c1111245c43cf917b286651840d79438a91700146c38fb91c12382c09c8c5d0ee2383489a868b092e178c444888f1f7e45ec3ba80a5251203cc6f380e706d20fb49c98dfc9f7300146c38e0d092e10fc7dc8dfca8db0e6c2e254518b96029410152d18bc6080a963d2c704054056a36800528a21dc409c8c5d058a0b3c11292512762511c12492d1295e171c6f3804520295146a28946ca8f71c448785451a8a252e416287710272001462e8d872916093c0858e070b220b04706947b28c1522e09c800518ba381c2c882c11b0e1dc43218e0d0dd251ec43b5451a8da001409c8c5d295a089c157810929721dc470694510bc627a4162948b0ede45ec9448de7090e51d481780eea8a300147068d87295a0abca5c877128a23822a56d46d0ee2178c9c38771297252cca5b82c524a204e40028c5d13d2361c7068e09288e0b04a3d8877102637cc33094ad296152ee4178704a96f04e400294b71c1952e6162813905520aac0028c5d1c16361c7068249021652e470387110b2243c49bc9460a9730014705813918ba0b041629447270e190c7068d8713ca27a43b894b71c1244d4444917b10264a443748df31bce16042f1866129620daca5654b798ba0b049c386430cd637cc23d948b210342043b7548b892e361ca4580f2a5a3121c96854b5834a4af2a59c107020a0802989d257262552c6162804d27b152be1249447026152b606f84d2a8c30b043ce88770376518437653ab89ee1702334c1490405196e11286690cb64eaa928c6e124a152ae321824ca95317942f384d2a8f745c495d86db22ea45c499a8263014a1efc0ca8204a627080c989815100594f860a2945684c7125c9c2826301e5151e36f93e08a4301141274087840a07fc290815e80f3021c03c43e78a8e0f9a402c8051bb151d624382c525f54e5e2af93968adb18e42b68674a88712a4213543b880211ba903d3531bcd1dc63b8800528f51dc6a3a9443032e481c3b887092875529e15c82d8a87700147068e09015a51547df87730d021a2c3d3943b1b0d1d3e049874ea94b0934a23863b0ce9528e04987b8a09f0f2c1e4836f209d28b65168a31005952863359386809b511c0268248a6bf12649af43c1a2e20f029cdc4892735511e12484fb04991dc63b89207000a511aa4fc6810865511e669944719a604e462e89e513d24bb432f92e90b020b14969930f1bce024c0cb80ad28aa1dbc3b9879f0ea21e9c0dd80c303be042c0b38137179e15340c7542d8ff6202c1c28457081907061b483ed0796176c0e05207827251d4a169207293d18960cb876f0ee61e7c3a887a7018a078c1e885cb0c4a16040de929d0582382aa4fc197000a4e1c7058e0d04361b64160829f853e5152903c643240d50b662e8c9719320aec16c917704bd481e1628139000a382c6698c5d1c1a1b641608197240e379c24380ef011650b4a2a53a9a70e093c11493a888b302b422c94549fa73f4c612429f8eea0a7aa4ec5cb0c59526e2439360a93312142d986fea92302b43a75487826e09d2130c7a504c151fe67c935319d951d60028cd2a88704e40028c5c8c4b18aca218624a8570de4272541788fe0e7aa07c5350bf5481e1609291240e4f229f9c5250d4d1c6e38d80769faf50ac7514fd399324aac6494fc39fa63f0c0b98fd683830fb41e585df09a6169427c839e82730704a0c81388aa707240c941c183820b0c09c811f27e6462437885bd0b5616d436e8fc90cde197c3338005041627a44f28e091bce381c6c384d307ba0524706818d0d16154c28b83f322b94fce0e086710cce122409c811f058600146f98cd326d609240778de7015a460c0458e070e9e16049f4c71325d14f6e34683f5085712542155189833e082c0e751158a56063a845d1152146422c7f15115a7e605bc0ba909284d7125c35e41398272070488a822504d544560e08139231208349ed911526af199c3895189800a361c0e08139042e334c8c28e0922af02b4a478e0c84d70b0c24480ef038a092209cc1390382) (ReplayFast.packedGroup 6 0x4aea312ccd31c1a001469e9015059a4ba496985810b6a379c62e8093057a065c312501599a638240028d3d1c1a382c15f864d28aa1dbc3ba917b111e1ba437592c30b0211c423e85cb26be379a312c1bd0b5f518c3ce45a783ca27944f485a7262a1a7ca7545a783ca15742d785a68b6315742d745a7800a079469e8e0b057e15744f289e91c1a334c312843f1bfa02b4a2a876f0ee61dd43cf880b22f61e9c44785b12866379c23e85a713c7124c313862f0b960fbc3838dd90d021b5c32184451be61f161fa82f1081916c66698c5d032e4f240f187c51bcd169e2c085a70b62099c9d194ce8f8b0fb4a4e462583ca334c0028d3d1c160afc70686db13ca27a41088c5d032e1f1415080ad28aa1894a43808b01261a7c34d8de70b4a526a3e2c1e519a6084462e8e0d015a5154312808b01264d9c6f347b5832e0af43cc474f9b82370c15f874d8c9a1ba2134c5b72781099e15f86ee83cb001480a8489059a4bb497484f31c1a34f470381e51c124aac6698269041654a46c39509043a1a2c7df9385014a222c3da8267223604dc31c91a1040509a67038e092556125c4f389e3000a34f43218c5d057a1d346c39509043a1a2c35e90290f8a3efc9c2952d1bfa06640548889111637643d887b5063e090c120826904ce00f407088670e363ffa3a6d2ab19a627944f48145059e4df4157822d045653e4a54874d041203bc05292572946027c6f341e593ca27a470692e925da13cc32c81e50e9e16ac105954189a61544836c14903211d3e70692e925da13cc32c81e52a82361c166934b1be6125c703858118ba551c6f385c30e9e15dc2bc80a5035e37f434b80e720d9551e4f289e925d20b34244926302921544002954581de4d6c0c75543814a0f22aa0c2cd269637cc976865913ca27a497484f3028a0b3ca7b95412952548aaa0cde71c0e160462e85c3240f1d3c8cac57708b3069c8ca41e59c0e27944f48cd308b207940cb813718ba16ac2698551240d4d5e933935306de170a0d7c499035e4e4a973c0051876550465648698d3a0c94219886908760fca903c191038e063a8afc551029a064280ac0051c1a34f470392ab19a6405410595291b0e38348148dfd1c160afc7038f5d28f64de443b92b72416481a80ace071c16001469e82bf18ba16449ab8d87202a3824326915f226940568148dfd1c163174973843720294b9e7058e0718ba164469e8f6f226e17149a98df325ce194c89d53579c16381c62e85912556334c0028d3d057e05149ab8e090c9a1ba443b917522e24cd49c292c329f70294a7d53579c0e382c9558cd3059e05140028d3d26fa0abca7c88772503482ca684701800a4d5c65640ab8ba2478438081e103c617dc2fa80ab07c64a02aa0c19708b1521e3b787730f321e9c10d948703bd50ce164944ca80b50cc2c79404a86750cc649553f85964d92a9ec2cb0cb21beaa9dc27f265d54e616582b4aa6f13e433d5535851a43c2a99c123031952562ab9494aa6315740c8552f89ee16fa9f1c10b27c554b670385351c1154ae012801f0171542e686858f19d939d63278e748ee31a2c3b85207a40e37caa84d5091a7a542c6955509aa56542ca84552b9c120a0c6c35529841605141679172aa4f08741205525a7663a22850c45b2141548e1058145059e468aa90c2f1068947368ba91712399547e6d18dbf256e370aa8ecdc3241636b2a8dc2b72a1d4d7e704921506d24d841f6935f1bf9463e10e827f231d5466222843f1ce2478473355178d021a8438184931a054d2e240934aaa2b08ac13b55138e061c0424985d11d0954462c085f6aa1f0a3416b550d81e609949c2550b84fe0a1c6b75509851a3702a83ce9d09723a12a82c00529fa35caa7cd17522e24cd496180a529f11cce39982daa22b042c88a55038d024672a78c48529e1540613f8dbea5a3029496854ff9c1a0a3475054fd892e45e416c80a50f9245c49c292c329f71a042e5919ca9f3172c10454f7a6fa4b7c151869f24c553d66e08e7320524d4c74354f38c721a9aa78c5b90cc61bda931c4850dfa1bec2d485b924c553be35b85faa9db45c49c293790d023304a75c14d04f153a624b917522e203cc90a93850d1603a2a73c51909a5539622591d8a9c712142d99360a9c3199437b54df8c724c1c35354dda2ee4ecaa6dc1452339535ea6b83aca89345d4a2454d98402535e157937ca9ab312c13f8c5ca9a7194ca68c4451be507de115937c80f307dc03c51f58d2e47d425c54cf8c861b5aa66c04509e204caa65d017241242a2a64c59125615126a249334a98f45d48b883c1055e4732a62d3c528aa3a2c21c8e76a083178c82054c3896e19daa60c17522654a2e024928aa1bf039c24a826921be03ca8c7c2d3231e0902a1bc4ed0ced4e6e9cd8d2b0516361a9cdc281050a34f29abc0051ae64d1e9558d6ca643074c0e78045253122360228248900b20149a38dc4900b2014750868d1d15201634586971d0d1e1e33894b928c11dc6a1b87c883730ae40dc426b8d161e1a0d7c3cf010f0c7c1f9401b857206f2002c00504d6021c00d81af273627944f4877126ae4e1c129824f05520abc114822724ae049ca5493750513060c104426b810e006c00289e513d206bc24482c70ee2178c06f85d702731bc49878229270d021e00d800513ca27a40d7939b0ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x172c340868b29b636fa12fc07d032a097ca3d82db04ce1f2c8bd82c9000a0a7c6b882bb0af34adca268d52853f0b6c3e4917104ce1f2c8bd820b056e0b2414f92b7289a395467694e50fa9099e1058fd684bf51ec03e819505b61f2c8bd87c922e2001461f821503b2099c89b8579133635c46b78c3b256e164490a93691aa61ba43768d651aba1914324844b26a612bc38187051e921a1c2e6825e8af301f40ca821504ce44dc16d87cb22f61f248b89175000a30fc2bc944b0bea4adc9058591230e1d3c3768e55089653d49c280f304ca3d222facdc3226a3a7a2bcc07d13c6085222cc591230d099e10a82db0f9645ec3e49171000a35b474d8e990faa112c25789e31b7d065603e8005032a35cc54c8a9504ce09fc6e2845925da4ba433186590af216ac26993a329d515e6166934b1cee4ba42c08e9d152a2a6464c85791a2608548af92631cb2024ca48457999320b349a58e7725d2160497686631d3a2a5454c8145059e53dc2e192071cb1116675180051ae60adc9de85f484cf01f40ca86a121e20b3497686590cc64ba474e80051ae60adc54a8a9904ce082c64c84591b8a0b4c3e487cf22ea1d449d98e8b29521c0493184d31cb215e4a5180a5035d1c0697482cd091244e222cc0051d3a099c16781450416326497686590cc64ba46b982b7152a2a6416987cf0ea253dc2e18e5929521162350c005032a35cc03e8ea305b61f2c8bd85f5a416111473b45778a0e14342fa419580fa00140ca86a121724bb497486630cb215dc380820b0b56125c968899d13325502968c2b704fe45e44de89b9014a52dc2694701800a1c046958c3b26f21f24a534701800a122416692ed25d2198c32c8701092e0adc13f94d505b245e44de89b90f921f2c3e780a50152029ca5491750f3e1fec3a8873101e644e44dc89b7137626f4974858125da196433182cd24c6134c6d1857907ba024c1b681af0bf60e1c0dd80351b6e0d04071871aa27315440a495448aef42e4350819500fa43c497692e9059a198c10592d105b61f248b8848926b612e4077935f0b8615dc89c86d3088e44cc1f985f1225d4d7e1cd912f07c6111c21f8e26a6b726f44dc92c326b6368c1ee9476a6b74ba4166848924c6154489985f101de0e6c89752d1841636fc649937b0f9245d49d9843f1d0942e6350807d000a42e4968935b056e0aec6b8535b85920b643e487cb26f245eca26951ea5a330fc16c87c90f9645ec9bc8d2b088a547285cd0f100fa1a840ca800505b61f243e5917522e245ec85c913725a234ac25c92eb887e3592968d0d9088a547424b950ca26f082c0f781ed030e44e482591331fee17c405d85ed225e4064a369136a1730b6c3e5917b0f9245c40028d6d1d3636fc9059507086e39c2350c19500fa42e497692d104161a82968c00525a20adc15c8c3aa5a30514a7e445988b2528a350c14525be1a843628190a17306540a2807d000a42e46b882bb2a0942e603e819520db0514818c2b729f9405615794f893c7051400290f1041630fca7e425f81fa42e409e419580fa00140ca901513c6065403e800504be405638092ab195a09fc6604701aa0235b212fc2db1ede1f243e5917b053e1c047eb82bb24164adc12f947f2061097e8b89518832b01f4002819525da4ba4331865913c6099c12f85ab1fae405416c82b7202f4aac65650158f924aac4b9897729da134a7ebc0051ada343453fc2b728c9097e12a915f14fe097c9738fd3856e0b6212fd2e90b020b3435880050f921f3c8ba91710f4a1cc412f80ab12e625dc9318ced07ba024c2fd90170a564d6c0c940ab832e02aa53fca831a1a29fc9748581059a457c64992631ca6024c2d7929c93c743c4133d2e9059a12247e08214832b01f40ca89e30b02099c14f870105760b643e5917b0dd208e482d49e380fa099c88989e3053e0aec16c87c922ea50cca2a950a93c7001461f82d90f9245d414f8fd30b225154686426780fa1c0410a82b705b21f243e5917522f650cc14f920b298a513a0cac07d05b651ec3e487cb042a45c48bd82c9032a1a04a2682670b0207240778471053e169e15d86ec853f3f5c6884267a26e0b2413391330dae111422392fd07e63fdc892912f068617cc1bc8e2084cf061c13c4195a27a1a84a89951680fb00140f285a7032a01f4107800504ce4bb46c38e0d1c121a2c88d86a929e610e4983407d9b0e383469e821d0db6334c03e82679b0e3834704868b2a1234f4705864d227a44eca798639298506560f285a70aba27944f4829f041e06548369314832b0a7c2f180051a7a157470594d3053e083c6c386270b0206542db8de708fa099c43b9175276652220cac55d053e083c31683d10c4e16040028d3d1c16534c15f8d87043a383436d8c5d07da379c049929125d621dc43f83ef06c245d43df87ff1bb24ecc0ca83871bfa512417882ad1be6120c933429f800a34f46c3821d1c1a1b6c669829f00fb0b3497492d30b0216d46f38c5d01260af40cb807c853f334c2ae80051a7a361c10e8e0d0db6382c15f829f28aa1dbc3ba880b22f61ed43cc888f18ba06541348de708fa534c377858113c6522231fc3d705e2447a14fc0051a7a382c15f8cd31b0e087436d821118ba065c14f46258a4618fa2d3c1e50b4e18941678145041e3834968937d266a0abc3ba8201111e) (ReplayFast.packedGroup 6 0x4ba42c0810f20de3a82087c4890596303c9f89457018d03660028d7305160adc16987cb0f621e7c64c92ed25d2190c2c092a8815700f47068e9d00fa303c0028d7305160adc16987cb22f63a8c95b8e59286608646b98c0f1932043474e94c91d4500f603e8005015600f46b68bad255632b406c953f1aa60f7497485811a7a043c6b7829120de502416d410fa5d216ec2d5848913322674a9e84d3021e34ac81492ea821f4e8c09e40d9800a35c41648d3d05760b643e5917b0af100f605581ad0db601f416481b32a7e122497692e90c8606540ec810f056e0b643e487cb0f9e45d48b887b10ff61d4439881e5042e125c0799335270a4b0c05480a70b9a173c08c828b044208748c780e10d221efc12180fb007a04443908795096a1d6c17182e5145e036423c87c284434ba42c092ed0c8612244db89bb1b460f7483785fb1b8214bc12f934b043e08846d684b524820244393411980fa02ac0d9953f09124ba40ca810f056e0b643e491750b5616ec10b9335014a45c4489890f177a0464814953d17fe134c24c8868842f0adc16c87c9033e0b241678fc12399079603e80ab03660b24a9f848925d2065408782b705b21f248b89175033e16ec2d586dd000a4cd49c292c3014a1a042e581e51b7e0a7ca83953d093221a4a0341e5859e467415a8153045a501a087d2e90b0254fc5e78e071bce0f740878d87205237f410b885520de079212fc24102ea24fa10bd0291bfa45c49c2868b03cb10fc704410fa5d21604a9f8de707ba125c42c85cb13ca27a40cf85bb0b561b7416482cf056a08b42698153021e08020cac21703ca065420c825e836701f4055836d03b2139432482b705b21f243e5917522e245ec0d994332a3e1a842fa843f2a491a8625c920b256e44d49fe8e3f086e39520d9c2b705b21f248b89175035a50cc0d98c0d1cae0a2c1ee93352586029c2e682cf03b245c49619175266a1b6c1e0912f04360fcc3df832f0e421fb48de8351225506ce15b82d90f9645ec164920b256e38fca7e8483036605440778099212228b2324c1d909ca2f3c70582bf2866379c42b85370a7238242238dd889cb0b247038a7d15023a6c15b82d90f921f2c8b8917b270a4b0c284944d1ca611f437686eb0b2a161432383cc86db085c0f2819504be0a2ca3d425fa556334a0f2cfd71c0d06ce24182c9013a03ba0cad2ab1731043e974848905963f02055c07d000a079410c80ab1ada2eb461d8f5d294e1f243e791710ea2043c6b88489059a4bb49748195215206cc6b7825f242a35920d9d0f1000a26644ce817102e605941b6910f21a6354c28d9262821f001461d94a70f9645ec3e4917105723d745d6899b132e4efc2c88d5325621bb4374810f089611ec38187051aba18cc2e685cf26a61c646b2885d0d12195a055c07d03ca086400282b71eba0b643e49171015606cc24482cd25da4ba40ca90a90c92043464a921509c91926605921504be2ffa0d9c2b705b21f2c8bd87c922e208647ae86db000a19240d98c95192e48544099187191231fc9a994048157079415b807d05b21f3c39887c90432001438082cd25d2065485486a10e9a16043588219021a02ac5cc90f1252a098616794c681571e948b886db0ba2065c13080aa8e9b30240868c928e030adc16c87cb22f6086436d80050c9206cc350cb8708330a2c87841b38d42303408690a92562532c20c81b32232416c11987988d4345ec2c892b10dd208f482d4649843200146048c931d360434a01920b215239c4322c419255a48248c993ce83cb00140f28d3c8aef192c6ae44e59912097e27984e483cb01f40028bcf0432381c62e810d256216042c892e91c15065620c92ad0df104f60a9827880fb00140b1819500fa35cca7f813d04be058c09e82c903ca0654002807d1ae653fc74e82db0f9e1d443e5917b056e3a8468980ad22f2112c3ea8ea309124d9472c80ef01161ee209ec16303ca0654002807d1ae653fc74e82db0f9645ec3e49175056e3a8464c864927ee3a8c24492ed25d213cc09e8dc527663a2c272c49926ae19ec26494bd0c7504f60b1819503ca001403e8d7329fe3a7475082b705b61f2c8bd8c990c923a8c97692e90b0213cc16684890c8a07643e787310ea21e7c12a82cf028a1a8486c8577027a1e148da93f106ea160480c81bb073a0e6c892912f07c61392350cc991d3a39642e19195294519262c8874c8c8b01f40b18195000a35cca7f947080fb058c0f28195000a01f4a8486a12a52058c0f28005032a01f43228649202d1a8600295090d42051400295090e0230ec15c95048e03001481895088d43001432292e70c930a349558d0e8c8b35b41468e98853f35b474c8dbf04cf0adc3b8950e84bf082c878407d84be01f497482cd09123f04878407da1e2099c03e819505b61f248b8917504be001410a829f1ade4cd49619385014a172c340868b29b634aa14fc2db0f961e7c3e4917122ea4ba42c092ed0c860b3424482b720da512c046829f27e20b6c3e5879f056e02343d887c922e245d4952926d037a03ec0898115033644d44dd8497266a4b0c9c280f30152173c3419482853f0adc5448a851b82463c24b933525864e140798113022a02a42e785cd0d22038491d408d833202340de426780fa06548788e9905b61f248b89175042a4cd49619385014a)) (q (ReplayFast.packedGroup 6 0x18442c08369058a51d424380ef0116020421f86d129724e1c127819105520abc15890490216018486a848b125a253e23b847314b924b624f882d0e6a208c3cf81bb129e474c49652358c5246549c8501981be057491a8709240e0b1480c80b7058a10fc368832d1cd6374a74dce9b1fa2324a80cd42901de406403192a9887e0cb2936c4f70b8d48d606f86d50c51465606e8e52967f2d341e98b3ea2fb014c91a4e6b8a4247da6e9d01901dd07a61f083db1ba6388c63683ac81bf0574735870f01be07a22ebc4012329037e163848901de47dca1480df0032005c12986f10bad07a60ae81e91cd739ac38751778a4e1692735c3ed1cd507a60f483d1014a1c3c888c2c7091203bc04590d18946209c3a880c525f2418e23a8473168107a60ae80a50e1e418c30c861f042607c40f481ed058e1b7424480ef056a1bfc04582450366324c2519301104253e456650638e1e0b1c24480ef009a522c8fb942905520abc290820127ca1bc428d8628992743446498abc861742f4185905f89f2093a735c2c7090a52642d993028deb13b4278824a864311cc985415d82ba157c9cc844706410efe23b84731bf10d6e34586971c0109b6888826c86430fbc0ae855f064210f41ad870f058e186480c86ff0cde0d7c10780a520c64ac418991f906d20f142458e6b25f211cc1df8d831bf6523c6fb43bf877e03d48ba87750f92223ca5386f5188d39ae03080a504f21a0497c84731cd63efc6fd4e6b9f7e0efe64380f522ee529a190c44706410eb6247902c86430c7c19083bf077205741ad820f0c32157c1f7834d05d239ac85f917d075939ae38782c7044a51641d646f5a53e12e4735435b888e0fbc0ae855f0dea0d7c314870f06b649b237ac3ef02ba157c31483b9077e0c7c38782c70dea1bc4954435b824a064a0aec44706b60b0c99583ef20be406438785b50dfe19bc0ae835f150e0c4a0aec70f0b6a0fbc30f854b0586406437f935f02ba2a1c052935aa6bf0b0ca10535b8586509c12493fb02064c3497c935788ea11cc512503585863f2413c806120694ac6163926d0dfe4f0c337831286b74cac1f7905f06b60d7c1f782e7058a1c3c9368629042602dc05a92b086b7184499583ef20be0b1480c80ef23ee0da41ad839ea657417c8315329802e0064991c2c725d74c3437f5063802e00641f79019058a03bc023943906be187c30880130bae418a80cc45b20314b9e2479370a0bf111c82f52d18da2093a958d1ad295d417e162905f0c320c7c19083bf07720ba438784891a9a1bfc014930d0bae15fc0d18212957704c455d52ada0925292954d04904994a56242839ea093089c82444bb89764ca2936c5ad0b660c4a824c2b10452412282fc31f06420efc1dc83ef058a0ba49368629252a417c24485b50b6647dc0775295802e417c162930f09121bc411493eea4db0b14174855b0c22496c6a6801507593f0616291ad0499394e243839e95773f04a5743ad858a1c3c6a684890dfe00a4077930d27760eb255acab51576394c5594d4d8e1e49a42448d4d0dfd49a638786ad091211ba920c103020a063a857c103215d481e25b9322a3eb19cc125518b8cc2462a8e0c47708ea2d2a009c013002202e28dec3db1ba51d6e405840c8e9b1d6c3a64fef867a3fba857c10503154266217844889eb13d49ea509581ce06fa7e5d1c101e506fe24881bf01e53f0e246849e836706cc84a8fcb02d205d47e15095836605dc0b68fc29f973f1c0b7909483673f2c0d9816502e23f0a7e5d0af213205ac7e550d187c20f4c55f50cd8a0215027e8d1bd219a43440bb8fd0a37b46f47f1816d1fb546f60b7816b21cd465611380d0a30f0ae415d894aa2bf4ecc65b513988ee15c289bcab927662b0a0e1c099058a070c154824901a24caa0e1c099058a466486a81c3274d440e23b84751bd94356162919927f20ad2856d4a7215942e660e8cd910323332856c2bb185541b616281930322049485f83cf08be02140775063911a148490b84f309da18a2825c4c3096e19d2818c5b707da2a1a80cc45f0789405e15d93bd0ae13f5e29d86c09f83485c1274e9ba2063f84867910121ca1adc3c14e99a6d20aec3a94e7589221cda738ca851caf029497c4e538572065ca53902d0f9211543df4cdd87c20f6c66e4d6d98a2311c9b48c4e99270f6c5eb4c09905a2a4e39a82da950b11dc23a84731c8929f607a89e3a2ea5202434c469079d215e1268639105f511ca1147ed8f8e128a3dcc48d20591e9615c82bb15c51e5624684268ee330741608cd88eb72f4c1608b7c8e9f0aec5c5474d97a22f2c4098bd28e0f0f54a074701905e4852374c48129c1078624b91710f4a1c1c93481e08d43120481386fa8c93054413c45f5873644122bcd50921e115de15d91788a5f13ec33b44e589ca39d46b844e58c9a15da0cad52b032a134a20cc4d3003204d21d6c0ed073e47da1b6c145215a0eb214fc2b722f1097e1f983c884874e6c5de8bad04fe2f3a110c121152503c6078904a842f44bc11a906282234334088909c83cb0a2c1478e08836743540b38ff0832b47b401380b8827b16ec33186f88233043484e411182ce3f6a087c21d21bd03663a9920a815719ac126407d81ce47d201ec00500fa00f46b98c0f1d3a383415b828b05a61f3c3a8873101560364a9f8e5907ba) (q (ReplayFast.packedGroup 6 0x4c0a2bfc49724c9156615e92c08aab15442ac440388ee4d0a1dbc2cf26090eb62478e6b093d0dc6a53874e86df0ba40829176869b0b04375432988ea11cc51041e9941626b48148a1c82fb111c954415b820a1d8209ccc652616310a06dc9e32669020e7f08167219d01e603c80730c1a188c850861901061b44222844701b63f9c90f40db8106111c039860d00f2188c21f84450da21c2406d90a1150a0b1412780ef008a071405183710796122c24f882322f60ca40f4817c810701cc30680790c460f2430c870f28c2020c1b4929527260d34224408380e61834387861900f2188c850901f0cde0f241749461027217e416380ef111a092408181c52646028c1b780830afd04e61e492c9064a112206dc07900e61834311820d041e0b1485080ef109e522c15482af01b5021623383c680e7021430586050bfe0b1403986d10d961114223824d044a08a409c90490bc6177c0ad822f1d3504e6a9893ad1ce101ce16285db0bbe182c2ff870f0912407c07793290cde197c8f6807301364c448d6905f264501ce2ef85ff0e1e176c2449329058a03bc356860b0c0a01cc24c86f3004a118c05140738e1e1224994946108920edc03940df88360932042c0df00f2021438486d1088a111c21f938705520abc112820502724e54a98883907920f441f6906d09462a14245882322f605f4194c7b916662c9c9448ad282fb05f40e1c0ad25f105f6251882d0e6a42e4856902c827302143689387044e111421f822908060aa403c82af040a0894158821b058a4b4408184470d961c2435880df02723f440be90a10c524cec077417d858a1c241e883ed0c2e2a140be92b127fe074c1d681a303860ca429443ad91fa2474811890c82fb2ad497c80ad1f7904e608580dd0bd604dc41c815b02b20f24a3e84ff096e00441e883ed0c2e03bc09884a3150a022c0d68821104e45d43c88139226e0eb47dd8fdd02f904e625188270ea24be40568fbd25fe0eb2092ccb719b640a4668408581be01e42aa9241272a064c0c88125058a1c3c356848901de43f404283c90c520ba42938138810b0fbc0428449213212641e750fd88725184221861721ef20e41e44fbd972e2e7c8148b8e8aab3ef41e884a3104245c430b83ef07da037c03c870f0d5a0b14a308489089203bc80f8499216a19bc32f9317077610cc2aa8661013a068c0e1852500cd15563408489203e19bca30884f22220aa415785f9040a14947e893850aaa2b327dec0df00f24284314870f058a03bc37894b88aab02b49c28b9e88cb42bc2b440df80f21874822835521421b5430884650e1e0b1407780df28c212642244465858618743089045248a21a433082e90a321554232870e8aab155436486cf1f7921a6233846d0795119630e86052142146430882e922861194991446385860ef6081810904910eee2318868876f0ef41db83ba9f973f2c25050e98a4e134a871cc432052316a427c2c5109d17e608485f89fcf03741274fe5a7260cb227ac39d09e917e615782290bf13f8e23a847317c906a60d4857e9fbf3fac1998fec9f771b940bb8a1986824382372d0f7066a43f22cfd121066a449a1d6d0e31f760eb47f18fe71fca3f7c9eb9084875b05dc883910d21ee442487e910b0c660b7c270856f06a61f94355925f0b3e273450c86e50759438e87390e91fb643ac87090e3210a48d691883529f7b502c0d1c4d303463ef28a1c5b50586187430f85190796198422f836f0de5434694f8d9ea1833f8c7eecfdd06663f7a82fc1030491407e16386fe9fab3f544475019a6de1282738c629212e177c2ed93f49cd7430441047b98f4a0eb43dc8b629a9b123c3814a87891e0ae43c0484f809a03ba379c2c70de50eee38782c7077600a46a646f38de61bfa1e1c48f0f0107f660484a281bf450c30e83cb07920dbc1b885192652028a03cc0df0bfe178c2ef85db0c1a01e416183c303fa213c0958195045209321e1c3c30e12037c03c85ff0c162a1c7384661820648d21ddce6b0e1d09be24486fe80f301e406f85ff088a43420fec6730cc2065203cc0df0c1a176c2ef83bb0bc6182c30285ff07861c242239019058a01e4a148a8501de1174230905f03224eb40fe819504de407a82fc0a503563f446498e7480e70d7c039905f06250f0e06f83c30bb6177c1dd85e30bfe1c3c163952b1cd749a424482ed25d5037e735844501bd39ae06f8e6b05a21c3a8c5c46708da0f12735c0df23160fb430b90d10cd639ac8fc535b88ee11d45f7518b81be111406f935b231618a48fc870f0ce216cc735535b81be1844868532b855e08949f251f9858a4f628c5c61921a3518438750358452462a168c5b528c1057645e83d3116d037e0ae870901be0b0ca268e7082bb037c161815d0e1e16d4168836907da1214a4c9295074a19bc023831085a3037c168820d0422187c38782c302ba029424480ef011607148fc80610366324c86842d181be1c3c2da86ad0586057424486ff01de4d7c04e84490932175ca138249231a4fec15a810324ae4c3416886a320694ac61618129285e4d7c1245235820e073a8cac47508e6378a496c47508e633a206fc15d125a186431180df20930da480cd195058a121c981824e81bf037c3848e70925b037c384892d07da2a1452ec3d1014a39d2496c0df0e12057480c8369246a) (ReplayFast.packedGroup 6 0x1adc281805100f6460441d876b1e423c7c91b85f306820cec34e8f1a8d5f1b8436e86ae8ed7014403d918110761e2c13d86b70a061e0c117876b0ed201dc003923709aa00bc09a81c7038a3b823b5c6b70f0608bc028807b0f1609ec2e0832f06860cec2b0869d1ef2037420d8f0b0ed63eb234ec51f24ca4a922b0c68108ce11ac2198f7101ba101420d880680b706247618eb71d66141c35b869d00b61e24763851f1d7e10942b0405b82c648948c0883b00b61adc28388350a7e0cbc26d84d91d7a3b2420d80dc8f131b8436e85eb0bda3b14357c1c727551a760b19225230220ec28386e10dbe040c9328ebd09b641ac8a1853f067a3afc76082e909a613dc76285ed052b0ebc76340c9863a062415882ad04e6058c36f80c9052a09c476542958dbe0a547a382718a4609c214ac0510aa2148c7d08f2510d61e2c13d85c11efa0a5419780dd0836218a2e0c341244d154602882e90dc21b7c081926509a6135427d85510b8209c47928fb30d724d322e0c6df0b81154636f85510b8309c47d045518dbe0d047be827188621aba064c31d03120ac4156827302c61b7c138926501924bac96891e70d5e497420f856102830cec1a08f708193032436f869d0aa23b0c75b8ecb1d7a096435384db0d6205022a8c69d0b82154234ec6df1e3a3c9478d8f1924ba1abc353841f0d620c6c91891428b8309642e0881b10d63e0a2e0c6df0f121e2c3b3827b245201dc20f80370d5e3df22a8c6df1e7e3cec7a38f390d4e136c01b86b1105509c6064831d03120ac4156827302c613fc1388f3f1d6e3cec7a3833b0aa21ce413d905110820c6c906841f1e8a1b1c3544551867601dc0198efa84e3032418e818902c609c428e8fa11d963c947c5833b10d61e2c13d829580ee00cc787427189fe032418e818905620ab413981630a5209c412c8eb31e3a3c6c19d82950d5248ac2a842959e360cec25b84ff0dbe1b7420f869d06361f943f591b51082483479186750836101478c84db24a909c627f818902c6210c3c587eb052a107c2e08f1b04e23c0a2e0c1630636158419d8f1d04e23c1a2b0c1631d6609c4758429582c613fc421918110761e243dd84b703121b8436e86a90d624a5414a81d90416083c2e08561136a3b0c7638ec51067135c2f6853e8ac313fc0b185611d8648dc7624561896e13fc419856105250a5635486b102c613fc421918110761e2c13d87890f761d9c25b81890aa20a542f5821110e626d47619143066e14fc75e8ec109ae01241878ec4936b058c19d829323ce08bc8c9487382c61514761829300ee1586117802f026915467598f1d0676483479386c31e450a5614a832f10e50a5635486b10dba15842a88ec71f3a0cec91482951b3642646ce45518d5226d42a88d9c936b1aa42e885511b2d15863548cb90aa31b2c7d1833b1d990c7615882ad04e6058c233846b03223bdc2b084ff0aa2153428a851908660c749588fb6863b032415682b104e63d2c7a782b3055a080418e8f131e86097421289ad1b7a17446dc431d80f61e2c3f5831d1e2926b66628cbf0d1233223eccf7f066a3b322b0c10305620ab4139819109e23bdc37086df08ce11ac93284d305d210cc96086d30daa15844d692d125d63e344da83351e323d7c7bd84250fb126d675d8eb304b610944da52c18322119c23582e908660ac41568273258226b496892d525d73b2c7c583351ef94b564e1825b04ca3c5a968ceb71e760cd479c52c185d20ac4156827302c60cbc2af881f25623d24233846b05d210cc7db825b1387272c4da868913854ac636e870a903f3cdc78b8f61103e3db24d6c46708d60ba421982b1055a09cc4d68a0b143a1a5c7b68f4704b23c9277bc6df0a2e1b3435348639e1e1dac7d94807a4ba201c7898f3b1df63d1412e8425047234a2403c6b704b6201c7918ef71e36136411c863310c6469a403c6b710d61e2440392b1084a3e243b58f02a563096c36e82711b7634a434c86471e194aa67b786b71f6d4a961d78f72a52b1b2c7c652698a3e3d5a932c6e10dbe040c17384fd09a5497628285071e75479e7c18f75066a3b0a8ebc4db09b23dea1f3d42b06f20f9a201c3d90b1e100a8bbd17716de166c5a351778b2616445a5514389b60ccc90151378a0e150a18ec05d084a0c723dec5070f79417e23b905ea24f11cc9bb51218ba21ca2888c3e5015a1cda886c4910f01442e160859108051cde24884770e6d44262488402a20f0a1c16950fd86d2475a879c0cb007e035a867d48502d605947e750b9838a4f9a856c51323cd426624992d523a541b641c8272967741b459d83d3168d41b61f083db1c4140662479018966f0f7c1f28b36a0bf0aec9bb92e7104620b48bd8735209315c435a82d690db21b42b843778c9611f436c83f5091a1dec4108823101645ec20686e706ee1f0a817c22929524dd280fc667203d3f9e2fb8731104d1ba62d986e89fcb0a340fe4fe18836487a7eed21f08361bfa7ded4a70fdb1fb43e84fbb821a01a274dc54d0c5139c6251838d2a1d39ae96187258e4a128a374c7090dd12ad615b828d0e010dae2d4836a93c716e433686fe923b3f941e446e58dca0d0419d90f2909f185c92e47b982ea4d5209ec2cb02791ea616293888ec302d4a5a45e58bca517212bc7a904ad1d3ea59902e8de70af495245f9890e)))) (q (q (ReplayFast.packedGroup 6 0x136c16f8ec51d923abc76384311d663b2c02a86b30c66003412e8eba872f129c1cb8ec2894f040c278881a872f0cfc01b8f8f065e09c67b280070dbe0ab436e82b11e3a013c99e8f3f04e605ac12c8bc500be3e848f7878b04f601c43dd82710d621ad43448f9f177613ec21c867484e305ac36e800717862f043c18445045e2ee494c86531f3d017e36f8270800f0acc15682b1000e06140c1805f065e351c293883924ca129c2568ec3067e0e5c7c744ad865e20e415982ad05620d0419e83971d81129e197883905660ab41588ebd1eea0d0c7b98397a38a10c49a440c98c163e3202fc0c910c212b42538397000e060c0c28163020612ac27b84fb1ea6167402f4cb9809e170202fcf4b1eb23c5435c804f00be15122cecf551ea217b41d78f56895b12b465c456187623bba256c0c9000e060c081859c894f032400381830206129c27d84ac894f0e5c0038183030a058c08184a70ac2351c29384ab24ca13547a985f30a8220f48da882b1e99351e0648861800e060c7a7482b806e48822cec4fd0959158600381830ac213dc7aa45618192001c0c18103095b3d3c255c6e10dbe0ba487444a7872e03240038183030a1b8436f810309fe499425384ab1f063e6c17484f709a512ae0038185030603241cb84ff24ca040c25385030192001c0c186e108da119c23081031e9e3d6c7aa82e909ee1892253c4a70be63d4a253c46d07a211842c0839f09fe058c37086df1e9a0de425393ad09a60ba499344a788da0f442308581073e129c255803706f20bf43ed87dd236a2124430883d0b3a3d4c28185450d6212b47c48fb3086226d2256c64b0c9a12b425386571ab6353c6a386b10d0e10d44da8fa10d723db21cbc00703063ae2064c00703063ae40038183030a03247a94293a45e01da064c0070306058c37086df0a0a0cec06482e709fa49948f185251056158490683970d6e0a4c7d94397a46e15142f58efb0dc21b747aa83971ea13bee2f88f569057001c0c18f4a81930324003818319723d6426d803700a6058c36f86dd09f61704415873b0d6246d433a840510c532e600381831e99032619d850500a6058c06493451ebd03260b1833b0a0a014c91980c8936b1b7c4da40c989b214149018875241a1ac42f580c8936b149435247498a461d22431c4db0682495241fd1a5226d1abe30186ae906b1b2c7d1481f8fb23e3240dc6e10dbe0ba4a73476b808a07148fb45618676014c915452f8c361aba18ec6e108da119c2308f7d1ee20ba4312430fa1764952149c4fd0dbe1b7420d86750da23eda0c4c6b7244647ba064d2b11edd012636e86b10e1500c637085e903b2219a003c163055a0ac4139831d0312001c75d8f371eca014428380311eda0a4c0248f5f00be136c36f88750a8617ac35886af234203247b3405f908209ec2e040499d7606247b2829300a21b84236846708c2040c17384fd0c4a3d8491592650a3a3da4233810305ce1184370846d09fa18947b080491d7606247b282930a0e058c36f86dd00be3dac2b0811f038e14bc7b386b1246d017e28384d900be15047b185ed061e3d9a2b0d193054e1b7415886c70836215a149c34106763d7c7b0852324c900c60038ebb1e6e014478b831d03123d940b182a7056248943c5827b00620a4c19783411ebe464c288c0df01b90a4e93e8efe80630c740c480071eca3cdc0b18f17244a460441d85071d76071c0188f6706864842018c31d0312001c7b28f3702c63c5c912918110761e148da85071d76071c0e28f671dae00c47af8293065e0cec06e8f6108361a747b58f690d6620ca149c4d71e6e3c5c912918110761a04283881f0a821a74064c5ed1ed100c601884d72635016e1c082fc800f0c740c481630dc21b7c08180c90d02016c0038f3f00a247bc3c2878b04f615847ba82df006e01dc03891e7067e0ba47c7876b045e1eec28881230526134a288c51101fa4b9409a8f9f09aa13dc3198f9b24be15bc1d78f9c8f77011476f80bb07623bc23b5c6dd0f061ac47d186230e1915860b181891e7e47bc3c5827b0d021b7c36e84fd24ca0a4c8c9822f0f061ac435a8f9f0833106c33a429383123cfc0288163038a3b7c0188071017603047788f8f07620ed42944007863a032402d82b1055a09cc35b841905261abc0038f131e82097426b85ed1036371c19783411e72111406e400785261abc2e586b70a06016c340816300a247bc3c5918104f620ec4198783045e001c2e08f76800f1abc0c4816324ca14a48c981c51dc200c40038071068602ec7c883b11de50a4e35b850300b6058c2f582110526151429f834306820cec26b876b0ac23dcc3118f7e8ac315848c9476b9e7a3ce479d834b1e810a4e35b883b107e21048c087bb04f647bc789804f04ba0a4c2e0822f23263ce220cc0c9063a016c15882ad04e6058c3b582110832201e7a1860d1e91106640386b70a0601448f7883523020cbc1a0833b107614fc26a84190ac308bc3c144198dc21b7c08185612326106428f8f788ed7201c357886309ae3c7c3b58f4090c71adc281853f1076460440d834323de218c7a1481b8d6e206c439c0510ed1206e789825d1b8e111c6cb48078d6e140c2f586af100e3d047898f4309ae17cc02788630a8620ec420905104f620742e0881a90c70d0419d881b8d3a3cea403c5eb0d5e) (q (ReplayFast.packedGroup 6 0x2fbc3298ba680030174000800b05260c6c7668f6f0a0a483441d905100a63dfa18dc29306624eda149c00100ba0ed4198800b06361ac43658f7d052645f4765431b89b21b7438585eb0c46525c2828541107641447a680531d710a4e7b681771d9501761da83311f4220d41da83311f423dd400086df055a0ac41a984b709ee1a943538f9b083e3c741398ec300ba002c01b831b292e0a4a18dc31b1f3a142e3078532863700dc02e84e30c86002c00382b10a160c6c3f291b505fa0e0476f81c5270e48221a9c3b506623e840008f651eea190c00386e10dbe0a9c23082b108d6040c126841d1e0e04cc11c840b00322ea42698ec30a4a05ac79f433d8c4614b2000c00106623e7c27d8007054e11847a9927f01dd000600084db09ae0cf2000c59d107a20ec42091b520a209ec0008f7b1d92014e2828352800341441da800b0f1200047808ebd00a649f22e0d0510dc21b7c48084d30a4a430c79c400189f6002c36f86dd0b8219d420282ff00024a0a2e0c6d10d8e3eda2cec50500161b7c36e859d09f61e242a085430bd61ac49588675080a3dfc788803f05fe1f843a08ecd00a617023c4c4fb0a0a0ed400586df0dba1d247b68f5f1dfe1b1c01f8675080a0bfc3eb90510f1226d478b841f00ba0c6a3c4cf3702de3aea3a4c17702da3adc27d86df0dba3b2c3638675087226d22cec00b1ed616740bb8ec88b3b15042a185eb0d624ac47da4531a0a20c6a287cbe117b2194c5d243b58a1e0cc400383b50a623d94340831508ce0ab4158846b1e3a10cc13b842504ba2eea298c331292e188c1988fa28a1f14c41da83310a1e1d240bb859d292d1d267b786231e95143e005850f0bd621d441d90510e920d4c76647498016188c75c850f0bd648d443a45319efe0ed43118f4c876b14c41da4657888e4ac22d0cf3f0d020ab41588f6504ea05ac12d8bbe8a671b840f781fa82830504762434b89b6135c1a543b58a660cc47d18fb11efe3d7432b8fab09b6002c37085a1096e17a41da81ef1dea3d2402c87691edd168600580070e9249fc7728381268216843eb4749800e00bc01d81310d57071477246578a5e3d72299c5330a62195c2f68f5d0a5e3eaa32bc3310a6614c4003865700924edc60846578d6214cc298850f00163dfc26d853d10761686828881d1e4d15867b381771d8914ce1988fa30a631b74388452d8da24ac2024c68100924aa227ec2b1049912ce7cd852f1ea50cc61ae8330874b05ac8f7438f89662412198c3a506620e3a259c58f10ce3d021c7c00709e20e3c00582b3055a12cc035820129262f8c5ee85d1172512ce30e8f5c874b001c278838f1eae0cc631083a507e505062978eb881bf153c269400b865e050406f90bd00160cc41cb87d886630cc419c83351ee50cc676083311d79002e19780df217a002c0a08ebf1ee20cfc7c084b1872e3e321c7c515071d0e961cf800708da118429790b9074d037e0a0800b065e037c06e839f103e0e5e36e8396873f001c236846107424cec1cf43978daa187438540df82820cbc00382a705620e942b58397299a037c0a08007065e0e942b583972676002c2368461073e187440f4397800e11b42308397250a0e8430983a6874b0504003846108d60e949459024874b0a9c15880aa872f0acc23682a708c216dc1d2862103a505060a0800b065e001c15382b1072e479a0a0c00b065e001c0a0928b01ba12c40a0c1411d7e0ccc75e4057a0f63b0419d8f808017002c27e84a700ae3dd419784b289fb015c19783430a220c740bb816f1ebe040c27e84ab1e6d144625684b381ba001c94584b1854e0ac406f44ad8d621b7c25687491ef912b635b8f5e863b001c15382b1063a0e5e288928a863b001c7b9831d1ef612b479c87e7107209541d7841f08623de47be8501072e18cc92644ad8a0e0ebc7bc8397107646049098560872f20cc1a5cf770a5e3d3218ec2e9062a001c370846d08ce0ab423082b1020613ec2558625063a09d47af8f3904b62f043688f7e867b475c7bb884f1efd04fe12d8bc08017015c253832f000e3b0c75e9285251642f406e800b0a66135c26c852d0a623b1476485b70cd63042005c0571d7a499428f8ec708ce0ba408184610dc211b427e86251d960cbc06e8405217a0dd4003928b045e4a140d684a71d860e5c25884b300163b042f8841b1d921acc32b885f1092168419e400b872e015c75e92650a3e3b1c23382e902061184370846d09fa189476584ab1d6e0cbc27f8007250a129c76182b3054e0d2c414813f03a621143558789230220f43c1800b108614fc3458920872f040c02b8ebd09fa12ac75b92650a3e3b1c23382e908c21b8423686251d96129c76180fd065e0374202926509fe001c945822f08363b2435986330cae217438c856f067b3b1495c8eb8827f499428f8ec7217a0dd40039285035a13f42538ec305660a9c1a5882903a63b143c487e280af040c36f86e105d212b4269851f09fe12ac1cb833d06823b0475b8ec707623abc0ee80571d721e242978ec50ade1754429878d027e1e0e0b68eba8b3b188c76644ad872e0cf41a0832f1d82050e27d84f709b60b7c15682b1076212b402580651d663adc7628ec91d5e141c1d78ec70ade07740a18ecb04e6017a0a1c0fd0c66099425a878d028512b625b832d083e0ebc1d884fb09ee) (ReplayFast.packedGroup 6 0xd4e1498059063614cc000839f025600c42f983319e8205bc762431b80020fa41494059852600041cf800700b20c6c99d805d1dbe0cc41a98ece86370a4c18d860d1ea60a4c18d860d00020fa618a846d08ce0f1c1a9c00703563cd41a9803086370164149803100020e7c18a800708da119c31780fd06360cc41f4876b1da605bc75643e99dd605bc7574331862a11b4233933886370c5423684671dbe01140e291f7078d01662f5829300a600c400083150016001c23684670636016407e83311f363cfc27083b58ec6016a198c46708da001c18a8001052603f4029800b10de0cc43eb90510d62002c36f8f49215a107c7d492a880b317ac02c80070c1a3d4c77681ab1e6a0d4e0b78eb886370a4c2ff831a8663141426d9330863700041cf805d1eb9016602c80bd100504ae37086dd2a5d014e000839f062a1b8436e80531eea13c4095831b1eed04ae0298f7500023dcc18a86e108da119c09585eb0bde3de47a685150bd207d41e3412b82560a4e18a8001231504ae2c080531eea13c40008f73073e001c37082b30dbe0a9c081851509a60064098812b1db2074c1be8609147104ae00380531eea13c41a94085862a11b404240df86fa02f41f4405d8dc21b7427b81c70b8d014e0188f5f02ee3af2018c00100a60e7c37086dd00623ddc27b85bf00ba17fc7bf40318002014c7b9839f0016001c37086df0dba040c2c080311eea141426b85f30a8220ec149890117c22f5c5ee859b06fa2dfc76c81c50c5204ac2e091e31efa037c79c412b8016001c23086dd08d613ec095841d0a1e3dea149c03100020c541af40fd83560f1a06fd05123020b8407e91a7215a1a4c34b8719182e16145f840318002002c003810309e200c418a86e10dbe24042698515231500c6278800100a63dcc00580070dc21b7c08183310526037c2f78f791e9a145429980311e710a4e08180070002014c2788f73073e0a4c1be8ed906a749fc7a64331862a3dfc302918a81bf0cc448b80df18210cc62ad854b1232134a149c6b10dc21b7c36e890509a614b47bf405380020e7c170800b000e1b8436f86dd0206014c01f829309c20cc4278835306f22f5c5f7890512062fc417e84d30fae13fc2a785150a2e152c5f68beb0bde160c7d786830e310d4e19884f105261384029803f00020e7c005800702060d4c1da840505fe1f843a092731d810ed636f86dd0da619d21a9c6e10dbe118436e846b083a3e541a9840b076a2fec484858f09a6152c5fb43318526014c01f8001073e002c00384610dba11ac19884fb083a167428286af1f2a102c5fd8be50b1e21ea357d221234a1e222cecf8f1f3e0de42058be486630a4c2708053007e00041cf82e10016001c37086df0dba040c2ce83311f1e0de45f7890512062fc417e8beb0b06134c3eb85ef09fe46047ce871923c6147479f8fa10d22469a198c59d052600041cf800706620de42f98bea8663141414984e100a600fc000839f05c2002c00386e10dbe1b7408186af24fe0cc476e85ed0702016c7c98bef120a240c5f887d7236a160c269883d0e3214748a186831f2d1abe0008f508b3b0a4c270858100a600fc000800b000e1b7c36e85eb0b3a14142a0833110f620f493f8405081646d431792211f2a1b4433a459d852600041cf83150016001c7c7837906be2f5a198c4e10a0a150441e91b52442016c76e429380a600041cf800b0dc21b7c36e82931f2213dc2df85eb06623e3c282887b080a102c7ca86750da23e62149c05300020e7c00580070d8a1e3435787bb0b3a102c5ec89090fca0a4c7cd47e5800e1b8436f86dd02064cec27b8edf09a6152c2df47bb854e11849f846af80020e7c362878d00a6001c28287bb06f622145f285f108163d647d686af1f4d1eee02980010d8a1e3429583150016001c2ce840b06be2f623c6c6df0dba13ec33a86b10da21b4c7d1920f1f56001c99d8ee48d8b014c000839f062a002c00386e108da1b7c233846108d6040c20e84fb0f1a1f943dd86c517ae11045f646c588ce11b418a83c50206119c36f846d0dc2001c005831509f61f943dd83c703561b14220881c8d8b001c15682b10d8a300c60a86810d2e09d45e0481d92022f6c9cf88868fcb10d44808bd717b6134c1ec8bdd0bbe0f123ddc4fb062a001c370846d0dbe119c15682b10d8a1a043dd890d180e1a2c5dd827523c60f123ddc6810dc21b7c15682b10d121a344918bc504ea478c8c546c589f61b8436e87bb0b8e071c7ad86c51ea51eee7cd86c500051e3620286e10dba141443d85eb0b7e3eac368870c8f1314142f988748b3b001c7d3933b1dc514b62a5870a876b2fbc4828be509a6192c2a78bec86a71b745ec8be10c962f7c36a8f9880b700ec02d43318c223e6218dc5bf0bfa462a149c4f1000e3b8493f8f5480bb0c548c5405380a60004782831b073e002c003846108d6107427d829300ba3c1a18dc00706f20dec784933b1da10a4e3698bd717da2fc421a8be70d8a1a24787405d8dc21b74282805d1da222142f585f30b7e3c2202ec00724fe3bf2029c001073e3c1402986df0dba017433a86d11e2101760008f05062a002c00386e10dbe0a9c36e82b102063c34126850f0266006402284d31d620d7c76892710a2a3c2a029c007054e118436e82b108d613dc27d94471e123c3420e837917ca))) (q (ReplayFast.packedGroup 6 0x21d428088068077000425382e90062000c1e8839f00161b8436f8103007601247bb8f9b006e0dec77080531f4a147c26984fb1f4e01747a0816f00a23d543b58ef3017e01d439d91b5062e3c2202ec0490002014c7d2800700ca216c7aa405380923d540248003000201747a08007255e172c1e8805280bb0124001803b1eee0dec7708001094e3e6c018803707a20e7c005816f22d23bcc3b58f54809300ec00183d1073e001c99d805d00920dec76a404980060f441cf80de8077000c1e8839f01fa0004253800307a20e7c0648031006e000400183d1073e002c26d90390fc246d43a0883d0076012409581310bd64332024c03b009200c201dc03100060f441cf803b02ee01747b3403b8002129c01881031ea63d540b784f709563cd2000c00307a20e7c000803b02823e1201dc0011ee200ec7c1800307a200c41af839f0016001c1bc8bd702ee3d8201dc03100023dc401b800307a20e7c0058007020613c401d8f8509c20de417e87db109206ac0d681f51f0e050c2f590750daa3e320fac5ef0fc506ae0008f71000600ec7c28379006200dc00584e105fa1f5c8c084f1000e1b8436f81032526006426985170a363e2c79d83a51ec1050e37086df0a2a134c51c86051f1900ee00084a700060f441cf812b0c223e32018c031000200ea018c00100623afa0a0c05d1e9d00c600183d1073e00c4762805d1d7104c6174800307a20e7c37086df020613dc02e926909a503f67bb80df80ba3d32064cf9b00ba3d4a02dc85b00a707b4434403180621604174800307a20e7c00580070dc21b7c0818ec31d8e3af42f9851f06f2134c27d8ec900a6016c90e883d236a0c5c758405b9d86141c2818eb71d96019442d949717d62fb4365862e80a71ae475d40318006002c00385ef1d863af42808eb900623ab4442886f0fb61fdc0298eaf0f063adc0f692ae80a717bc06f40318006172c1e8839f0ed621a2001c001000600c4761803b894e3afa018c0030062000401d8f83000212c201dc003094e3dd401884a7006e0d441384003800200ec0018f710d3a3de2001c03b0062000c00082951d7d000e01d80310002014c7c3800300023d840bb8f8701923e3400580070cae2f72001c0370006135c000800b0dc217ac7a7850b1e7649740288f610ed23e2c28e92a70bd101660b780510f79014e01d80310006135c1d783510a56002c00382ad05623da40bb8053267a09cc7908f43176a09742a840538a4e148c7a188731f5d00ee018800309ae14ac00585ed0a0200ec7a68eb9292e1504420827b19723c5201dc03100b2140400185ed09ae002c00386dd007603f48da835100a605dc5f08bdd0c4604c401b805b2682166c3558b7e8263144418e40538006135c0058007054e0ac47af805b00a63b5a07ec5010bda15bc26b800b000e20f44258541266605dc07e8f368077000c26b800b1d7600ec41e85410a7a1ae435b87491d9100ee75e800309ae002c00391b500b63ab401d927e81fb49e49574085a6663cd202cc00300023dc47a78ebf0a0217b426b800b000e0a9c1588f6102ee21d441e91b500b63b6c029c1c5009a482201dc3510285000e00080031f0a14bc7a74003894e12cc1d7800b000e0ab4158803b0a5e0d2c7bb8fa505be014c1a880591f4e0214001843120da017a042cbe311fe1404318863310761c647d585cd0c462f7202cc52f067a3eaa029c52f0ac100ee00382b3055a00ec0298f3502de050201dc03b1e99012665c8f1e807700ec26d82e900161b84236846708c2040c7ab8f550a0213dc2a188750c4a17ac0248f5a8077002c003883d236a3d5499d8ed500764d041ba812b0c2e3d72029d1c5255d00c61cf803103ea3e42018c0311ee600047c084a71f1e136c00580591f2a014c0428f9301fa4212042cf6300023e042538f8f00b23e5402980311ee6136c00586e10a3e021409885eb0bd23d440e281ef1dba3cf441f805a826300047c084a71f1e3d8c04280591f2a014c7b9800b0a8a20f48da83171e0903f641e91b500b606ac76e405980023e042538f8f05d23dcc370846d0dbe119c230810309f612ac31284d309fe147c7c985ed1f2e3cf426d8f6302da062476040319ee600047c084a71f1e136c1cf800b000e1b7408180311dba04c47c8838100b646d441e80591f2a13ec07e84ab17de2e0479e859126663b0202ccf7309b6016c8da883d07020b7c0298f63210a3e4c28f8293010a0162149c6dd010a2fba098c6e10dba49b202cc6df1f3201647cb84310d961a9202cc6310c66140c41d8059170223cc2c2871880b3161c2cd89030e31014e35c8f628063001c022813124120a9c158944680030004018805300b203f47c741f580ba3d420d5c1c51ea103f67b1808582ee3b0202cc001062a462c0298001062a01643028f9880b31b8428a846d08ce17a41e381f51ea1014e0298001073e0c5400386e108da1b7c233810305260164278851509a60064949808501fa17a41e381ab03ea3d54156837922e6292207ec6090c0a3d72042c6e10dba17f42df405980a6001c02c837906f602147cd933b1dbd021618d829300a601641bc803100020e7c18a800708da119c02e80fd06623e6a02cc29300a600041cf805906a63d4c0958f9b09c2002c2998f3f010a1dac1da8ede86a70164000839f062a002c1a9835f1c41) (q (ReplayFast.packedGroup 6 0x45148a7833520050c76095831d0a1601d429e80df0da61b54976453d87be0f4c51c450b898a0c74197812b097a0b9c389856301be0ece97a92f2863b0c7424c848b08b604ac2e5807507661c4c22382ff140611d42a143b38a160b3437d934b0d8e4d5c1d9450b898a133c35283b308ea11cc5018461888628921d9c2e9093e20848ba917125862a94524838f07b2453a1c7caa5149229ec25283d9084a4572095c12b076611841f5807507660f442e584a31042209c8b88731063a01d428583d10a7a0e3c299c48f0e090e3e5528a490b1e17da095c07507660f4426284cb0bd207642e584bd05d2008436e82a7056600043888f8d1e66151429983f30a1616fc1ae853d1f563b347d1812b02ea073c8c4891710b60e3a2a2c2e91f1a0b9c3ec45438e522872285c50b0dba129a29ec729156114ce18e83d107d6285c50e852f88ee1ca2296c2db26e60b6414589cb05762694558851d8cce51a217fc2ff11b20f6c51c451785d20bb421942ff87b20bfa28ac2bb256d144615d902c8a1f09fc15b943e8a1711c48c6450388ee13f615d867e88c311841f944f189e223641f08a1089e30f941ef88b689c32cec1ec8b3681bf0ba417380df20020ccc19d8ff881bf0ba4173913f01be4532260c49d09671ffc413438d871a0b5a258c28705b512b62d992e8894f11dc23a8a4288c3121c8c6440ba5da186437f437b8b6a4a3a1a9c5b3251d0a5616585b50df10216165900880eb27a403a8085063a0a541a98a8a828712140a14295810a0dec38482cd251e4b4c2da82cd0912006401380a301dd021604284bd099e2a444f48295122601d4117828b08161114528867d0ca64172205c075045e27a454884bd099e0b9c1768a8b0cee1024238847b083a294214ac29500e90e7e09d859f1fe10a5654889e906f60e7c108829508122a2c2ae82e905ce111c0208a0e852b0bac173847108fa28c42db829488130a3415d87530fa90fa63e5937a873f250c4f4822f152212f426782e705da4efc5188487294e1f2c8bd920b14a2111433b841c86f70e7c541837b12860c7424589e91532529c3e4849922ea45c453580f5270a4b0c8ec84b9014a1a042e58977137a0ed616794db074f0864a63439f91a60df6388803c86f70dec223844514a2234c5418a0f07c60214015802100320b9c0139433145a0fcc178906086f70d44469433d8b6a4e3a118c2cd01dd04ee7ef833b06824472042c8d313d212f40108019004e01d4002833d06fa250c09a8085051a08d4145823104fe2a2c48989bd087e29ac09d897701724f14056876f1dd21ed209dc14525be1b340c7408593d2234c03a833d06fa250c00284bd003204d415b889905ba0b9c16987c90f9645d43cf87b122f60dec21f844514d6294424a93c52766034c06a83f501ea02a405387270e461e2c1cf8a91059a1224077808b0276102c042413b937a25dc379810d122604ec0a292df0d8e435a1cfc6d908f6194c37792910f86161c1b3437b86f627a219ec00513d212f417484cf05ce111c21e8443151629ac528867b051a034c06a864f20fa44a4891842508120cf44368a9086fb01d446989e9141e50cc518837b087e11145358a51092a0bc41fa847906fa0a2c11c827f122610344de880922ea03d49e280a512ee0e0610594d686fb283c4698a3107ae0ba41738feb223a447c19d859f00de0fcc2ae891286f7283c469800500ea12f417484cf05ce2a2c1468353063a2a4433b864d1fea448c19a912886a712645358ab515310d46389803c86970874141868d21bd0cf615b831d0916226416e8a8b051a0b5c3e4917501ea02a4053800f0ece53a454c43318576454a06cc2bf01b10c7636e848923190c6e1ed83178fda474a180d1450702406a17fc3e511790bf61f284a0852b02841d34293904645ec905427187b61e020d5c3db0941050e17582e725c10506524928912a904c60568986825704ac51c859b128904ae2c785911269032617482e7019103f62488fca81bf0d047fe40dd8586477a064d12b224a0ccc89940c181fe04043cc4085847208f4855407591a600144ce405d88160c0202dc4b70982170a029c04f00a5016626e854080a700d49924049820a134c8f680192519010637290c0807719c48b340318582164423b86ec8017010417f4007856252aa001c3db1cb5000600584470002002c0018007251611b4153846708c21b740188303255900c6000933700170a9c00080dd0836001c27e928a8007000421e843901b90006003800307a2000402492af00ca016c00084a71ea6040c0008049095613ec01d84a70062000c00585f31e9a20ac8da883d1eb2525c2a286b91e9501260248f4d000600ec00580310002129c0248f530be620ac8da883d0109012601d8001094e00c4001800b00923dd479f803709c20de402882fd0fc21d04029807502d63d92029c001094e00c400183d1073e02fc0608ef10ed63b7a024c03b0062000c1e8839f0016001c37085f309ae012479c850702de01449998059107607648c0884300a60df476c927f0ed612dc77792131ef217a43068f7e80a70954000800307a20e7c005800717ae2fc402f84ad1efa2fb434b843b17cd0126001803b0be600c4005882b236a20f4999804902ee3cda024c00b006200ec00185f3105646d441e933306f20f441cf800717d6) (ReplayFast.packedGroup 6 0xba417584cf088610f41ae830125f2029416e8a4d14de29b49b494a70ba20f3ca3e8a75127a25bc23382cb059e067c1a786fa85bb01d406492f9037e01546a6850900421c4c36d849105d20b7417390730d1e038c2128421113a2a748a091511ffe40cc2e684db006e01fc91d41e980ea4be400c82e92a85008622381e91042008403a8491088a281c176c473093d07a622382ed00ea03248ba843f092200840f48445140e11cc24f882d0e6a22dca2a814312c624c4106826085db150c03a80c922e23534340843f09221c14010844703d2284422285d1140e258c2399297131e097e15b902c8263199c12740cf856e47ca010c07501920cbc01084f109462084416873522ea10fc248801905d203d405280cf026250cc12f4131828645d4a2a81308287529c2a1413180ea45c46a68681127a24948148929059e4b7c1d340cf8a8601d4197802109e2128c4109175092203d40528445105a1cd400c82e9118611cc1e48511294e0fcc47488a52a7e1b4485b4021888a0cbc03a801905d2033c1e880210286253c72b83c8819f01d406484a3104245c48ba8445087e124407a84a5014a04c4a2a80a705da11cc06742ed8a8601d40648d4d0d02111421f801905d22934199896d084a4bc494b8909132a01bc1458fec819f015405280c900ea10fc251882122e24b0c6a685091046202c3fd85eb0db6124400c82e905ba0bb444b83c907da28ac178848b0f860e0c1c280cf0ade02442ea875d0e3d122e28484570ae6103c20685d5019618cc425925f0722137c01c838685db032403a84a3104245c49618d4d0a12209c3f785eb0db6124417482e707ea109481985730baa212c3d582f1228244fc1a387090ac6188c372413180ea0324251882122ea124407a84a500aa02948b892c31a9a142441387ef1046202c36d801905d20b7444988c3119611cc1fa868f01c610941e4903307da15cc03f88bd05e20d141a3840f081a1364019923a819301d42a180c902622ac423b8447088615848d7848a826303242a180750dba23c41768a6308e614b453d81bf25f2122c0738131105a272c39a94a705b2255415b8fc9134914b603a801905d20bac24c948d14ba0f3a176c4430193287403a854311e20f840648317156103262a1807505da1114531847325f223c4098843f091620b439a8a7b037e039c4e580c925da1b2c96f852d124503261768a1d087e29ec03a8543088a298c23981bf01ce272c36886670da61b1c4d280c925be0a2c49142ed80ea124417692f901ea11dc8ba8ab11042128c2e088f085db287403a8019098a12f417482eb099e0b9c17680a5079e51f41e4849907a229ec352844909461074410882722ea1d449d989cb11e204c494b92df0cee248c16686068c0320343fe45438c0210fc03a8601088a27642398a01092222cc00c82e913c2127c8148821104e26ac97c92e70ea202940568681079251f44b092df07a20b3c47e83c10546150c303c06f127d180603a88b313ee280430089d9088610e44e789e107c2180e39292148c0301d4239801905d24be497380a50d021a2421189e08be70f940fe45ed87ca1fb22e0c3d107ca0f6c55281431491167e24784770a21167640b82d10e25122e00c82e905d6127c251848b07a20f122c1c3e50945158e36a870e8ac32aac53193691561156e24c896e8a2f126428b455187ca44822a7c48f035515167ea929e8a7b192c1a644a788ee0d32230c68502ce05d486e435f82ee05cc7e7433394c6293425c89b2863b11dc8df87d48603020c97342ff85d20b9c2af835e82bb11dc97c415b814a4c020a0c72b0dd9037e15982fe81070c744e18aab0d2e29ba013c08300d1006603a80270032172c735402b88ea11cc23040278b960064013853d117a11d41d640278032123c29e80df0b960f6c2f189690e0a223c3ba9454804305741ed83e11405006650080df094e14f452480190c0a183417482e700420d7c50e402185d20b9c1e9910121ea0ccc87d40198a7a292400c83db11e1006625391050922037c29e8a4908ea12844168735104645ec253802b0042006417380270c060b6c8ac81410602083410881c51246056c86744a781be0ba417386070c1e129c1f78041143905060a092e91561129e29e80df0c16180425383d10b961ca2253d2e9094d150e22389ce8a7b14f406f82eb05ce150c72985ff0c0644122a1c3ed01bd04ae7fd812b1ffd14f617582e707a2394c06f85b70b020f440a1853d156223c423b85e302624be229ec0df2576223c3ba853d11d251542f189848a7b4aec4478775111245ec06f84770dda0b0445294550bc62492285c50b0a7a458c35a91328a7b1acc35c913c8a1744ec8b586b722c104ae199900681bf04ac06f8aa50b9639ac03a412b80ea037c55285cb09e20eb4239844314a9037e28580df0256172c17582e700ea0f9472985811fce128a285c5cb11e24b0c24b888f0f8e01d4251849f09e211cc22188c2863b270c345868d14f50bfe00081ce81bf0c7409585cb01be142c17f838f8daa1c2a17fc075094e131417484cf05fe453c251882122ea45c42a192c3088e10f4352838e8a1701d417f80df063a132c26285e902561c440ec82e9229e455428590db10ce05b4897450b83de441206fc0750a7a142c09580de8a170cbc09584c5097a0ba417385630daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55e0ab805f001204740ac85cb00be000415882a70da2092c004852b0dba525c0ae8ba517622ecc5d6907b0a5d0576368805082b30024295805f0da20acc1568205292e02940ab800105620a9c12586dd00a22ec40ae8bac82af055c004411d856220e421882ad0a4e09dc85f933d00ca1b740be811d05620ab499e81578a5600040c9411d841e1c3208dd24f04ee0562041c03524d501ee23d901680e3000403d80711e5901ee000817302da3ca202bc00105620a9c1258057174101c60b981691e6d018e76580011d6a3aec15682b11d6e09d40b2931e8013002402f80630c3e020a031c00900be1b8436f86dd00c6014c1cb86d5256201ec0008f4b1e56015c75c8f5102e201c203dc019215e5252038cba5067e0ce47a6925b1e9d018e00c80010dc21b7c15382b104961bd436780711036134c28d8063031615aa031c54d00c501c6263846480af00047a58f2b046e3d62029c6cf286d014600080511e5a3cc411c8ef880a341dc11b823d1dfd00267a9801900023cbc7b2805f0dc20acc36f82ad05623b0c0b8803500a6063c79f805100e2015c0048fa104ea096c03d88f9178a1e1481b83591f3e046c269851f1f3a04747c786230b4217445c783b10411047619f8f750da2047208dc6dd17860004797803509aa13e4279811b1eea3e6c19f85911f1e188c5df40099e7e000479780351eca05c436f82ad0562148c78e827304b21a9c35886c300123e7a038c05f00a63cfc000818f1eca3cbc7618171055a0ac478e82732545014e00c80011e5e3b0c01a8f6502e21b8436f86dd020a3c74027807100a61cec39c91b5206e41440a783591f1e3e7c0ab84ab09a63e0c27f91e882af000479784f909e63dd4a158f9a80e33b0c36e805700e23dd419f818680e304142558f651e3a013c0008f2f006a05c415682b109f23e7c1ac877f04f601c40ab8f8f017e3bc49ac81ed2691015e36e814f00ad061e0a78f8e82af1b740a7c6230e2104fe43c82d4823b1b7c36e84f9083103ee00084dd09b23cc202bc0571f1e3b0c19c8f8280c715ac302861d2315017e76680fb023a055c7d1806300be00043dc8f3280c7000479981571f4603ec08e8ecd027e018c3dc8f8c827f055c7db8fa31ede00047998ecd1e920e943c290370f6e3c42031cfb7027e018c293817c827f055c7d180fb023a3b340008f330f723e340a7811d1ede00047998ecd02e23d240c7813e829f04140a781571f4603ec08e8ecd1ede12ac27c8f271efe09741a08d98829f03ec08e8f6f00023ccc15382b11f6a092c11b814e82af03ec0ab8ef71f6d055e00c80fb00c63dbc0008f331d9a05c401a86e1056211ac0ab86d31f6a0d643bc9181074a3d24082851b0aaa057a0abcf6f060203ec08e8001054e0ac417f824b029f34bc12e8f26823b3dbc358811d05d63edc35a82ff1f6904763588f6f00021b7c15386dd05623e8c35c92a91f6a1a9c25b82e881f70cbc07d8f8d10720ab4158931881f7006419781050dc21b7c08e8fa30a36134c07d81871eb904767b780011e663b340b880350676137479380530e7640dc173811c80c70ab4158806304e6018c7b780011e663b340b880350dc21b7c030814b00ca055c0a88ef51f1a47b407d8fa3067614143f48b9281f73dbc0008f331d9a05c415382b109da13bc37a8fb50fb208dc5d240639ede00047998ecd02e21b8436f846708d6018c0328f8d1e4e03ec7db843304ba10945dd8d93029e1f6419d91ed09de3e8a07dc0651f1a3b340008f330dbe149435386cd0d621ee47d1406380c63edc07d805f80be3e3207dcf491ede00047998ecd02e2144c07d878b03b903ee7a4851300c63edc7b780011e663b340b880350fbe03ec7da83590ef246040eed29b1e4d03ee36e86c70ada48fc17584051efe218c7d140639ede00047998ecd02e200d47a4804b00f61e1481b83591f6a1e2c13d825b1e4e014c03880fb1f1a0c9c03140fba47e1f62031cf271e92012c0008f33006a03ec15982ad00c63bd405f8f99075e3ec410481dd12b632fc07180a70e450cbe15682b104e50bfe00086df054e1b7415882fe8603000479986df0dba08bc11b8fb50da650da17fc249286d0bae36f91ca85d309248ff42e780023ccc11a8f10854b0f943c04143864a108a064c2af054a0922041c6dd071d01d608681ba805713d4a9b86fe8043006427b83568033008400c86810a2d006600c80c88043032401080199f7e0294064807509221c0c44787c700320ba425183d10791008626284cf00421a940158543019201d400c82e905d6020c0a18a0b14de232c1f084a3104215fc8ba933528aa02942ad94db121a0b761488c088287008404180c90d12238401580211426150c064807505d20bac1f084a3104220b48ba857f0e6a5154233814305ce25fa015c0210a86032400c84cb098a12f417482eb099e00ac1f7948d0792462c05282dd032a4cd47df917501061a243e4814305cf252416c8fc9056e268216ec2e9003200ac1f783c9014a0baca4682ff0042150c0648a6f121a0a4406d41e985220b6a015c2dd0eea223c0f4802b00ea11cc01080c90922006417583eb291a110c526907314b10b760f4802b019200641749335014a0fac1e4402b805601d20f4c54300ea032424881e907a212844109171105a1cd4411917b0e5200843898019097a) (ReplayFast.packedGroup 6 0x87403e4329aa764eca13ec2cb0679009e01384da8057123c8154027804e0b2c08184ef067a0b3c0158a9513720d44814843f14cd00ae013810305960cf401585a50652274c4fe89a908ea40a480c89dd04fa10fc4f94329804e00ac08182cb067a169419484630bd10ca6013802b08ea0ca421c860a8bd31244250882d0e6a20843c082db056e268c9bc898a89df009c01582cb020e040c27785b503aa022c23185d112e6257c4b285c112b1174628f85d113a60f6c2d045d1892216841b582b70c5d147e4cc89e514fe2a52277c4cd098e12fc268860709de25cc54a92ab280d13be013802b017208c2076c0ad1ce902e62d2808b08c616844b2897912b2124423a8073856e0a92015c2cb020e040c2de80a103a9009e00b80250462028c1b480ed01d6131c25f84d1004e4b4c2d9870907da487c05c90af09de425c2b483f1005601cc00244ef8462005c01280a3004e02e407592d301da13bc30290af020a040c845865a89df133426384bf09a2065427740b9802e009411880a301d64b4c26d80ed003e183427781f1017113be2d983ed243e4b4c3848369098e007c268891d07e200ac269c0790009009e00b80250462028c1b484db01da03ac263801f004e08540f981f109a613bc1cd891d06aa0f22277c6fd0dfe1b3c38944d3a4820862013c017004a08c426d80a30dba041408190af004e0b3c269908b121e23ec47a891511f2247c24882b9054a40a4239890b26a6241a269d0af098e12fc2b284470acd009e8578017004a08c405184cd098e12fc08281032a5617a432d908b0ace0fac3128027207e13bc26983e50a3e25cc2e88a948cb7243c47d88f511ee195e248863185720daa205c2cd0912102a317c99907b626421cac49107290a06140898d050a262a291c64f0a45189616383bc84fb041408486810d1626a4167827c8c1726bc5229029144d133e0828107099d181e4af88af13da4aac4fe45c1856e0f1a2d2c3db07ca28d22d0c3a5015a51122ccc109020649d22b6c7c922ea45c42a1456188ee44e42afd1af1f85156e24882ec8aab039c9ed4543a66a5144961453f88ee127a297c6bf21060b6a296c477202d149600493528a471a2c88b451fa14a416411a90ea87e30fc49e845178e0a17bc25045138d9209d2288c10d1f8a42740b590928a0f271c49393bf135d04460828103022113c613f82da89df235c056897889cf01bc342428185020a2c4d4433d841a0cf226dc6dd059a466226cc4c7020a1344352827889ab0414081818b031e157c10a44d3815a2562267c2cf0411043e13f810e80430b3c0cf820505920ad4115822d0042026404e802c89972d9c5b5868b163513168bb8ad715be163c57144bd840a05b40ff44ab85620004124448b89320c7c9a7446b8db211ec3e04467870a115c207436ba83a4f720d3c1a706d50e3e58e84671b920e3c118c4890461119e6c48dbf071e0aec23b831707420f1c1e885810efa36921c7cdbf1b120e3c2818dc8871f2c746df80eb01da36244df838f189a50cc04e8da508ea0f6c1e38e75056e02b46968cc30832119680f93e8883316ec0e481cb003209221e7c671280251821c7cb1d1b1236fc15c94a70fa21f1c1e38da5071e110c6cb83cb87c2128a1e3c47507b644321d7c2f108f210521d3c12d1f75008e24682ec803b008c00e82fe874b12449ee43a185764f2a1cbc2cd09124bea1c7cdaf07060d74626438386d20b3424485bd216e02849e192fd23510d762398359857219fa1abc48f08e61cac905433987ea1274199d239082100860cf81ff232e00840e640b5833e026405a92bc865f16043af4083807a233a005c4e70106421c0054301860e027c1d0407780ee47243184047808e13d418984f90dfd006600c902e85ff00647e041a38032068a175c01926450ba600c91ac85cf006486a42ad80321a8213dc01924c509ce00c931284b7006432d4259803252a20e0c0190381092e00c93a8847b0064827423980324e7a11bc01924ad07ee00c928683bb006492441a1803250420c4c0190b31061e00c874e82db00641ab4165803248b20aec0192719056600c93a282af006498a414180324c3a08dc0190b4903ee00c930c80e300640d040638032478a02fc019204d015e00c871c80a30064269402d803200b2004c05f00121b2c35640098282002408d805f00c6014475c83431ea1014608d80090282014402b8eb706760ec479d405780be046c004814100a2018c15882ad04ea01c402b8ebb06760ec47b0407180120504765833b07623e2a02bc0010a56063403886b704b62f04368805680c71b740a780631e7a0d0c75b40638d5a1b4407d86b100e21b7428387110bd614fc41d918100c63db44358f2480c701c49128f170dba1c442f5850701f6000415882a7049601c42958189031e018c76482371d69014602f86ad0012046c038852b00be000415682b10d961b4413a8157031a3cd47a5800105620a9c125815900a22e820acc25b1eb5055e23684670dba053c388860d07950506004811b00e214ac00086dd031e2f845f18bdb0b3e2f1a08ec477091e050208dc159001214ac000819302ae017c08e86e108da119c15682b1023601841e783c70c1607ea0acc05f00121b7408e846d08ce053c388860d0789055e02f86ad02ae07bc02f8009023a1b7438886232315)) (q (ReplayFast.packedGroup 6 0x65400f85e3041a083c082810729f20b3c0f8939304a240a40f9893884a3167c4dc41f3a3a61f248b89385092e45d407993350fa21f1c3e7879105761b649bc902904c60994533890b0f7e11dc25084d9036202fc0bc41958106007c2f180b9041a041408388ed1142474c3e487cb22f64a2445c836907da53e416781f111564e4c81488c681730074556801d151a007c041801d13f608344a594a70f92041408394f9003e020c00e89fb041a252ca5387c922e2123c38285cb230e239416781f1138e0f1c8148a3f28be29ca041c01f003a131c25f81050206020c12888e5153e27ec26a820b12362ab438880b9032a0b3c4e381f3142a159c27340b9820a02e20cac8e5032a13564fd894b053f0f947de425184a222bc26a808304a211dc1f2829f0922086416484a1104645ec277858f2866274a26ac25113d902e62f480b91e910a7e00f820b125627f424786aa84a3020c00f81d9057611dc12888ed15421244152425185760b643e4917108ee0e8480b84df01f2123c1e187051a9a15bc2f785090c66226c1e640838106007438840b982ce3b32014c0ad053d007e00f8029003a1c443038083286602e447288d71172163c35040b9899a12fc2df80b90d49065616491988053007c00e802913fa23b455691d30f9645ec26a8a4508fa405c32185991346482c3ea8a5f155210dc53b8a9507b6408a014c01d003e00a44fd84d513a611f426a89d312be22bca2a91751042153c4f24029803a007c0ca8029151a135451f84750a9e20848ba86ae8053474c3e887c70f9645ec00f81950212040c16484d50052022c28f90170c8609442e889730a9e259228fc47727bd00a626a86a50b0200a226ac0a10b6e1a920cac01d11ca167c467401f89a212fc26684c7032a0074109851f0d7213544fd892b12be12440568477032e0e541d289d30ee645d43d3882103c612842e583d1003d135600e851f0d72461c36284d513051b1628f8477003a461c33f46bfa3a61f248ba83a48d73239445088af0d6311dc160867e8a3f233c4b980050a3d1356248836a803f0da4263801f09aa2472357c8e528aa260a355c3e522151a9e3d992148777172ca4641f3892e0414083828526e640a453e87c914e602948b894f909320c7c38181f30776527a352c10702060b240ea46a1919e136623b83a0803b007426c4625a2e245249c2401d804e22bc00e88a9056e233c16c87c922e218944558329087e231a312c10504f21a046a688ec89b3009c45788cf0922136445f8473205a0adc31288a889b3009c46e810926fe22a414682db0f9245d421c84d9118e4ecc455469d8246462234dc147016e080a174c4850dfd04a609482e88abb15749e646938196015438b446384564b2a032c06508c519f634d822d04ed0fee1fd90fc8ccb199414c4675841a465a137c2cd04dd0c3e01b830e8cb7032c12e80e88c830a341c6433788ea016455f805908e62b04a1985a5088a1b7402c83370ce22b2455b8acd156a4d4c561447f856e463a139c2cf04e50fc623f83f08603121c180462f891e41ca02ec03f00b91406280883288c70004426401d858e118a00ac015003900ee163803a854f12144f141a18556068206fc2a701bd17a60008f3284af1f4412b45e7858a0132139d4b304e5096e167825a847b126411e41a38472068a2a0c2a9265511c600b933e83f7131c0fd42b381264f1a0d0c2b303410cde02c833708e2529c559447180b21f443e3844309460f7c55e43378b4a0b34a4c8059158d09ee116864080b311d402c827b066e10e45f3433784f611c419b450587c23f92238c5a50dba4d4a19bc27b0b4a0cdc2d994610dd20164013844b08e2300c5e68bab059a0adc1b5828d13c652645cb82d70cba301c3e4815d01b645c40d380a5270a4a7c1f6805f07921a045dd852723390cde02c8337180250cc1f28bcd1f7a2e1219bc43904f701642398bf3179611cc22585a51fc609ec5fb83e528663ef45c1427b97962ff413d8383170509eea5382b90f920dac8ba8b95266a02940fec4991fb1016623a805917e211d47f18bc90b4a0b348148bb700762e9c55a844517d901662d2802708e601641668bfd20522ee419b8bf903fa54fc969827b17ee1a7c9558b950bce0b3c0a9821920c90cde23985a5242a224439a83831706529c5e541fd97fa1c245fb92ab172a0e0c5c185eb17fa2f2c10c94a704c21f2202cc4450b4a009c22584710bd216cca3082cd072e50cca4c89e32532190c32e805917a22e245d78c1505720ca41b594a717822e743e4815d0bca45d48b8805f01ea4e140a980a52a0501662d285b328c217ac226847103fa1a2490a8fbf1116223c05491ab0e5e1f1c3ca86bb09460cdc9418505017e1fac42080590a82135c7e641fd97aa2ecc14681fd07c20da41f88be28bd350cc22285a5059a17a43f6862f094620848ba91712766196c90a8bd48cb7529c16c8b7b056e00ec5bc462f97a2529c5c445e987c20f942218bdc8b4b11cc23b844b26b62fec2d28c05182e50cc5e98b8b05720b643e4917120e6111460945a588ee11cc5fd935b0a4b10d42924269833e09a21c6c38d093d09d6084810504e915b636e953889df042408186ed0dce0afc3218251131900a600b801f005200942d3847708fa28b226dc56d05ad0cb619683c888c7042408192b2867b) (q (ReplayFast.packedGroup 6 0xece2ba88d1145e133c0028495088a0eca267c9e70db22a240028495099e0a344cd45c78116024c07782c9128115d64738a41151e11d424683db05be0b8c2e3849d10461fec1c28093129a0b2407784830ae9171e5478475091a0f6c16f82e3098115f623b847d145d147e2728a4f08f228ba272c47308ea288a1d9ca4f0766266a1c1c38309ca123428f857d155e12fc2228aa68b6f1b6428b457d89ca15f42baca5b0aea1b6c557457588e615d22bec48d0a3f0b8c17286d908ee1f04411853e89cb2344547849509ca293c1d9851e89cb1254547841f05ca0b84a1989e712820aec1b594a7000a25d43e4899b22ea203c28780f5084e26ec052868106fa0fb42f1844321ee46721d9c6d905be0b94171847b0ca60eca1c1c4e511a2279c54b8493097e2a2422283530706250415c902906d6529c4dd89750acf1f24289c2610c4a13be0a2821889cb139445884ef13ae11144fa84bf13fd13be23989ff09de27d4289835313dd144e24683e50936144441044e5891a13942b385b7154615f42898a608b6f123436d84bf0afa1664529457d859a0b7c17284ad29321c243218a5708e6494c24f456789ca1234a1984450ace12fc46f894715360ae4a53836b0f921f444be87c708860f2c11e456791de50cc4a994a708861f4450d87c7079513962b394330b6e0f9422184a3105a1cd441387ef2866529c2be84e5125d16de45194a70fa21f1c25183df088622d22b3c5b70b8d144e24682df05ca11cc17685130ace208c35a875a8b8f23bc24682e505c60f942518821105a1cd416c829b0f8611cc53045b7897e12342db83e511be11141c188c1114611cc2dfc2b9205916de25f857d07061b6c24684a3105a1cd4a5389370b3311cc28b457da86611147de89468aeb123428b456785ca0b8c24f838d10420a6c3e1455f88ee157c3ea4565859a122402382308a3f00144cd451785ca0b8c81944c1811613041c2451385ca0b843ca91b10045144617282e30db6124c3e145078a6a1aea277c6db05ca0b8417184930d122042273c3850c02103a272c2df05c214d41a244d58ce242da268c64d051a11f419844cf85ca0b8c23e92d9085513362c0864304dd131e321840c897f0b9417084930d12510c90a44a98b0209ba230c735294d10ae15d82d68853192c80b441985ca0b840738429102a1ddc9d944158d1a039c215441384b212a490a43bd857641221d9c57d0fe10cee209844d08290cd60028b2c862747e4162942529610c460028b6885d7518433893ec827f1b6c0cb82b9027d05ae899900702d64372151c19f054608ac0e78675008a0092156c2cf028a5362150c2a1228e0cd48a842a186820cec8a04281844a52fa13ac19f041a03ec9e9932084b70b3c96d4259889a112c3448426849713946b78e730ca63a7a11ed17122ea178c1f68369266a52b49c280a50d023f641e4939328e64674714423988ea153a11bc5b500f24ba20e6cfe902d6434a0e0c2a92335068e3e887c70f9245c424784770a2e13620cad1fb04dd020e2c78082802f005c20c4021802e008200cc0170031062600b81a282cb005c175415d802e0ab20acc01704b5055e00b82588283005c0e0411b802e092a088c0170479042600b8238820f005c11b4105802e0622081c01702c903ee00b815c8173005c0ac40a1802e055a02fc0170281015e00b811a80a7005c07d4051802e017a016c01700ad009e00b8050804b005c016401da48e1bea00bc027003a0b1400b401d803a04440124017804e0a8400b801d020a0094081908b01720424148828b0502144c4cf4027803a04140128103211602e436a8053004e1c3c05c40538206041c00e8105004a422c05c84c702c612fc2b28611039e0ef400b88dd115222841488118802f007408280250206422c05c84d1021222bc01389fb002e0a8416482c512562634029810d213a429c14085130329005e0128163002e042405094af003a04140128103014224ac288898c814322bc013801d020a0094081908b0172133425f81070cc2073430880a10b7d094608686f2817302e401241f388ea07c615b83c2804b00748578024832b27cc326898c804b0094013889e804b246c47d890f09220aec00e810505b21f248ba917101ea029444f836b11ee009410141698c3e185497440f988ea03f2075d2f3076645541a090028173041408180a3a19e436485981671fed020e23e83a0804b172c961891e803f1184342909b02de431a00ec01f0106178c07c89fd003a0da41f68025014a07c499a8fbf0eea1a0444780eb13ba12e413a89a8804b133c9c989a92052277200ec01f0106083407c892b041e23ec45780b9003a133425f8105002e040c01285c70146274c2cd8093201e4084809861f02d2407207cc01f0106178c0ca80b90576083400e82d90f9245d407c81f301d629dc24a93b301ea272405284ce81d7020c1f68369003e178c07581f1272503e615d82d90f92041400b8107004a028c12894f9059e03e4283425192a24efc52240f9a2e245d415d86d90bd6076425f8105002e03e499a94ad270a4b0c89a82630152029c13280e10a121a443df85750baa212c39693bf1476225430584370722497c5108313011e0bec80840eb890e0da426384bf002e1344084948d001207749a980eb062247aa0f9c08307da0da405c91d30f92) (ReplayFast.packedGroup 6 0x1fd22a8c04724bd12d602384b48a8f011c3914391808e0e4228fc0df1b090ff692283fd020d09a6106826887e31bb4905858107e237c228bce0519a215446ff451187ca0f6c72544f5857e100a277cc911846448464543cd808e0b0423b84a10e522084411917122f64e141a686ed0c66142426f8587079913b631287c8899f33448888dfe88ab12447018d091d2e0dac1d28455057245d42678c8e89d345c49c2868104f205441e0822b05c1133e4108239098340c472744559a124aac74742a382060a8a120c4550f7e4f8c12044bfa2de476217dc72b0fa9076e40991af05d90336410853e80432d8c24b802115e212fc0668b5d258a223c3e39433099d033625f8b5b165640c45a18475019a2c1c0ccc2b70cfd03360668b61097e0dec5af85b504de2d8c8188b2b092e066417d865f0cde2c64410882d031245c439a870305b61a041488279029a2b0a066c047097e2d8c0108af1092e1b6c4628b2b23a64e0415d87c90f9645d48b894ad266a1c0c382850903b6174c2358799019a18dc8188b4308fa169c2b884df24be12d443287970faa1a6225fcb5b16c600845788adb16560ae4a5387c922e24b145ae84bf16c2122416687d10f8e449c5a784c11686139623a867e89830fb42d98fe1293112fe2cf8b5a88d71b6c8ba917104c61efa17dc2d1097e2d6a156c15302b906661bf82d116b62d7c831930a830f0aec97b84ae81bf067c1678fc922e6151c06f8153020500865ad8b63030e2cac2358b610982125c58382b705b21f248b887050b9645d499a80a50e061f443e387cf0f221f2c3d8879f00422d743899383168650cc0238b0716560adc16c84970f9245c43e5879f0f621f3c3c8870322ea52b499a80a50e0a172c2358b61098200845ae85cd0a121a0402a81d90db6231456d82ad0432536c58c821d01c21a443df844503322d3c05984730e8e0f0c92f83910bde17c432a811505f613a2156cadb160e2cac15b82d90fa21f1c24b87c922e21f2c3cf87b10f9e1e443819175266a029438285cb08d62d84260802116ba150c09b82ad15860a2c086817b0be2128a156c04716560adc16c87c922ea45c499a84970e0a172ca56805503b21b6c46282ad163209fc10e80e10f7e11140cc8b4f01661d1c82a80d50721008616684890dba1a043848b5f051a4a7c58c92f1233a2b0c09b815109b22b6c106802089b304340bd86b327e21bca260c489160e0adc16c87d10f8e125c26080852a7e2d74267cb4327062d6a260c497160e0adc16c87c922e21c142e587030d0245d499a80a50fa21f1c3e587b10f3e2b6c5ad92e90b024bb432182cd09822d7c94f85591632536c56144c1a69612fe1768b4e88d72c1c59581d9118a2d6c0d1c047092e0adc16c87c922e21c1438185090a5a13640d186470ca21d620c3cb5b16c6125c0c38b610dba11ac5ae8b2b097e2b6c7e4936b16322d0c9c18821105a4de454944bf96c6061c5b08b2b08d6529c3e587d10f3e1f1c25f8713224e205c5a744bf89120b1480f858102624ed4077446b830e2d8436e837f16be2cac23582db294e0a1c56d8fc9163111ae162837f16be125c3e487d122ea45c43e393350e0a4a7c89380a50b962c645a792f1044a0bac8fc4187830e2d7459582498346474a0c3c04708ee076424b88c50bd62cac1d0901723a6137c3e491710e061c14319883082db0b2408f9189033e490c8c8824f04920aa4113822909e645cc0b68186886b1adc1a244278c86459a20ec5bb0dfd0fe638a803c8777022c11843b389de09821c9c2cd25fa109c118438b8dba12241b4846f08020c9c172c23105c3026c04f802484b313b4275826e848f4ba4368826e808f091c1c5804704b21b6c4ef82e108ea11cc4ea852513ad091e023838b0db6096417282471192292c1708475145250cc49d82b905b21f443e384a307c2110c504424788721b6c17088c10a3e50cc49b82b9048d0b9624786db0b31091e24782d90f921f448b887c70e0a128c2e583d107c2091c50240478716096402342e3864e108a023ca69008e10fc54482e3051a279a171c3b31335011e21c804685bf0fe424184350ce251848fc90530839011e4f38a4f05be011c54742df892e0b94171842b08d61f2a023ca4f13ce125c16f88d1000a266c15b843f087a08c45448a0d008e1d147f5836b0d021a2c037897513764b7c4884047800a266c15b82cd0912125c27a804704de0e4c1cc92fd077652ea213c4f504dd10662ec843287170e2c54b43b3800a23421c5c38b08e6298421c83b2871727fc17282e309220e2c81943b384b229e21c5c29b0cfd0e0e052848a85c30b941718491206509661c183b3098223441c5851f13ce09643e480051fa6266a12cc44b059a10644dd823111a20b941709175101e4f1421389750d022a5c12c8a890cca1d7c96f873f04c10e2e51784cf09120b7c17187f90b8e0e141c583dd0b022a049748709151212fc54b44cf8a222a5a260c3830766133c2608231011627542ba85a112ce145c246841913620b9417084e50076264c15b84a3104220b440787350f2a0b5c340828b25be01622bac3e5146e145c2728665147a12fc5234517891a127c4108511148d13061c184cf091a0ecc1ed847505be0b8c26044cf899e22ea260c4c10461133e23a848d0a2e1b6c47743b38aea15f41d9848d0b6d)))) (q (q (ReplayFast.packedGroup 6 0x5a267c04928de066c2398475088a38f20cdc0210922012415284a1056e20844168d6b0e6a02d480c82db0d02066c13bc649059e08c413b809d045600920ebc02b09220124a19802108aa38146f2847527061ca480c88211046209c2e685cf22ea1fec3a8873101e603d402a80a703ae38143898e0106b64ba46c285812a52133a0ebc0211bca0124118808b018e091c04589db033e16040e48387239a46ec01b82cf1b0a1a4407080c2832b14ac36781948057012401081d70a2e08542fb81d707ca198431a802b0e264ba4882839b046100ae24883e5059a1804015844508e61a1615c836b19ed145e010804908aa1a1428b8d048d0b008402484550cc250cc31a46618922075c23a93830c02209c4168e750e261cc439a80ad25d20b6c6858d070b0253bc80c46359ca24aac675460189220a9425082b7104220b48ba873505b60e946858cab26f24fac1128cbe8bef322c32b8d048b8339d488680ad0572308a28fcc730c6233aa28bc3bb0b41003e0748767001d13be04e823089830eec260432f85da37c2015cc9109de308c239802b065e31f226bcc8d0572135a288c3e508ea024c2c9850d2706114c1c4846110011436230882c83af37fc70283e519a2145c01584730b0237c497481d704dd06f604985930379136e72585c11acd135e1e38e4c89a716ec2d58026899f41bc5e644c18b42334222ad4330a210fc614684da874f38141ad8d8484cb3a447468db883c7059c648419b9a524de46b5417b892e18c208bc5930bed01260248e8903c6323c0108e03074e3a5c24794a70f921f448ba91710f8e1c0c38282390d02172c7278455266a02941f683c9022e3a4c94f91271b7639b48ce84431071045e74494a70f9245d499a80a5091e45c438285cb0fa21f1c11c8e4f07da0f247ec80a7094a01540ec87cb0e0614243e787910f3e17ac15c8a7106de36ec9bc80e10d2211ac13283f10336175442585510722023c08b81bb0b02135c820817b041e30121b7c2cf0c4a19f4274836f22c90fc674494a70f9245d499a848f22e21c1405384a500aa1f2c38185090f3e17ac15c8a7101c21a44235819b0baa212c2a88391011e045c0dd84df08fe134c6b443a78092078c0108c8f1d12380c14f8e8e83c7078c0248e890042380c1d3819f041a3a5c1f8823904d2393a1f8c491104220b48ba9171239a1cd42528703059e0b6c12e8dba874f01240108e8903c6342426081ab874a45d4410849108ea06aa0f1d43303c50ac6239910c83c701240108e4f1d1211d474783e51c060f1c2488e75056e4e0c0568d69104220b4684873505b6078c6dd82cf044a0f0474b41e3a6f23a5a0e9c28f04a1012601082b103b201240f18a65000a35941be8e8b092e0e848e98e490f921f2c3e7917522e245ec3c894ad266a1c0c382920b014a1a042e58e6707da0f2413484431912389c41c919d0a8636dc107937904ca2ffc086945280cb0b643e4917122ea067c10682c904d2074c0e78e51013a4cd42a185e3212e0294315806520890ac602481e31a0600840028d6505760b641b587cb089645ec204920b1d0e111473341e38a0601220efc491093d05b669d816d18b506de69d8c5b041e188c0b6c3a7179904a63cd85588187151c2ac4049818600846fe80491c0204a40b68c5b058212440ed8df10bd6276c0ec84431bae0f841e68e0482db00840618dfd00923804094816d04d237920b6c3db02da316c248881882db0f6c23b820d09221284410882322e245ec3ea8d3b05923814257851e825338046fe80211bfe04a46fe80211bfe0f946f2858f092244249c186ab057e209c62d8d3b0e6241bc5e68e050277082c0b640499bfa030c0108049027609a40ec849113b617ac62d84771c0a0f342f1836907c2375c1e882c1036e34ec18083f110ee45d499a80a5034a0f249228323004a034415482af045653e4102820f0fcd06de62d82c1092211dc0db86430e561baa0e3c7c7093d06de24382c501de026ca3a8015270e0bfc15482af07da178c08383c904120c8c41c413b809237f40108dff02531244355943318b501266fe80c3004237941ed8049092204a440c8c5a825337f40108de509220f6c23b84a110420b24702917522e24e14a56820d0a86067c1308d8504ba43c4872861d0c2e0fbc87381cf1bae20e485e813a809300846fe8de507b6030c6ff858f092244249c186ab0e6e0afc411882718b6029469d917b0e62067c83485f7016a4ffc32185cb270e093c15482b1045204a408f82050412071c0aa85e50091059e646868b1891030e0108cd11bfa0e948ba88210ee61e9c3a8876f22f61e7c05684910c021b642678c5b0582065c0f181df0f32143424382c108ee276c37586ed0942137c31a85810b0e0f441f084b5108e1d0404581b70186059c01a926e899f133c81886008c6f0844a9945378a6e0a3c36041e782ee079a30ac2c103b5182e6858d070d1626b2303ce511c9a1a2c6d04601804237f46688de508ee17c61ed80ec899f133c01045ef87ca43ba267c4cf1bf90e8624b808308fa0aec1d0901705b216542c287c922e21c0c96185090c6617a62ea875d0ae1176636f91dc8ba3034401245c7811616049b145b7909215c2023c0470d251666023871a801f011c007457d808e1c9a2bac0470e2d0036023800c8ae3011c3f94559808e) (q (ReplayFast.packedGroup 6 0x9f433a9385008a4a6434595291b6d045610f813e81c30da431d814080cb11d4178849d006f12cc1c3402780420124015803700ca038408a81670b6609bc24283ed243e13e49b0809b013e17942f1836906a605b4013946107fa0144a0f81fb0336529c3e49175266a02941e480d10a4e0aa480a419b9872141463340278b6609bc24283ed243e13e49b082cd0bf2066ca5387c922ea009c99a419b98fa11cc97c8027814a009a0b6c08b0bc60fb464694a70f921f3c8ba91710ea24cd405283c9004e08f441c83e125fe150c1078c02804f0f2492292c90646009c170863d01a1059e2d98c910922529c3e887c705da0fb41b48e6f283e0f2c7154115804200dc0708065005601241a98115091e059c2d9848526c2022c0b68473036e110ca3081d71846337c65582b90335075e1b585a1056e0f846a441b78d0a31f20cdc3e11ce105b624781c30b7e308a0b3cc8d0c62341a08acd0b0cae3242070d43300cb00dc015816700ca012424482cd091e00840b685e301c211d408a8c730cca529c26b87c90f961f3c8ba91710f3e1ec43c880f51a9a02943408607252e4bc48ce8d51066e04dc14684d881c3123c07083db0b7e31ca070c48f09422a1c41080e122e20dfc6a68681252e078a0b6c48f0a3e11d41ed85c080cb00ac01b8167009200840b6804900420dec2da826f0bca06dc032819a836f0b2c2da867504fa01141068475022a39341688051253235440a482b707e101962da85e50bc6083413783d107b60f8403286291c3a0adc2a580531aa1066e106848f0786128415b8821105a1cd416d9379046e0984694416d891e05b423a811519d60b441b582b71aa105b60b683db038633aa0b6c5b504de0dec24783c309420adc410882d22ea45c439a8d4d05b651546838cab0c160a44337865f0c4a2e5c0a6818882cf00dc015816700423944648849108ea0ae4138416780920084728847507b60dec74a8491094239d4056882d014a342c39a820d033e178c10282cf096236f208ac47308ea38f2070cc7303e630e201bc02b0092008401b85b306a638041668e05261250cc0709499095a12241f693610bc6179490f809f022a0f846eb83031be211cc176930b05fe208208ac11528c201440db8e9b02d904567008df108e64c2c97392f91b0a1a0405292f1252e05b2070c48919a21304a2a83d107c245d490f8dd710420c0c19740378092122416680211bca0f6c01b8c5b0126381411c88211046209c8ba91710f3e1ec43fd8791072a4cd4961938519a202942e5868101c238041ad8d8525e24a5c8ce8bcd1a7604dc14784d881c319949478df10b020e1c17884471bad00de16685b506f638141378e01047220848ba9171253e361499a945525864e140528cd10b961a0494b94db041a067c990402b805637f401080051aca0adc7428a6506a23a2c16c87c922ea45c401b933525864e1405280a70152172c2e6868101c232242228e67022a0ed46db4115856e0b643e49171270a45d4a5687cb0f62075c32a811508fd03860158dfd004200146b282b71d0a3a2c16c87c922e200dc9c28681258617342e79175295a4cd405480a703b21f3c39887cb0ff6299402481ad286602d472485ef04ee36dc23580e10d2206743908547096a02448dd858b070d01de04e8024806f3a2c0108e852556340a015c049059a0084015819b006e37fc7488c8b091e529c3e487d122ea45c43e38d4d0e0a08e434085cb1c96069c07a80a500ee1c4c13282ed233a0ab47344077806e3a446ff819b1916529c3e887c7091e11141768e68806f00840cd802b00920f9401b82170e2601dc11f829f25d216a49768c8d02ce11cc63e881704620ac461c41678786406415b868102ce30e41678053061f054c8ed423fa5d20f9474a823f102e08c46b582b187360a3489740778092085c38992ed25d213cc010802b033600dc1f2807709ae170c264857b056211cc23a8c731c7a0ae440b8e711aa10ac636e8a87078640640f182b7059e30e440b834e842f0084024802b033600dc1f28445047e085c239829f18f908fe6488e6f05720ac210bc491059a2a1c1e1901909420adc410882d187245d439a866701e60b6c8b3825d189101de64885111ca100de1f28e052612316c01b8de500ee1c4c97692e90b0221642e5823f08e637c41cb8817046234ec972839b042e01a211fce0107ca128480c8821104e1a041ad91750e62361407a906f014a536c5e64077806e37944ed83e5088a37c423984a11042208c8ba91710f3e1ec480c80f301ea4b0c02a80a5014e172c2e681a5034e01dc69d8231011608fc0eb82ff9b0a098e16784e883af45c496185090d2203840eb84b501aa15f211fc58d022a06ea0ebc2bd22e24b0c28491750d224de413180e1047e044e0898115018501de24494750cce407c1189387002a0bfc2dc839b045207ec8f6403793b60f9423a80930b264e0c4108823104e45d43cf87fb10161d4439881bb07120e1c06280c70bf6115c1b291bb068200dc0548175203203cc187859900ee032c208419b8056012436e80212866066c7488e4b047220848b8938503ae3f24a37826483af136c6ff419b809200aca19802108aa075c267871325d2066c23984751c7a393440b82311aa20724a9a419b80420124015943303ae1154267871325d20b340cd8231013a) (ReplayFast.packedGroup 6 0xdaa141ce75015a0c5c68f41d58462022c0ea823702d9075624885a10942347416e8b9e81930b2408f80dd283203243218271242e3ee4279819303aa0844045852d1d52347c13bc3e50b4109c606e811f283208c48c1871325d216ac0e4855300a6146c8cf40cd887e124424f80bb26d603c42488821105a45d439a80f5014a019c38782db0bae033421e815519260f841488e3882ab02d42eb80cd033e0b2421e800906163f2413b85e3041a490c101802502aa1f9c138427787e615ac801912f01d645540bb8be284e3178c10684230a82215a033c0b50bae1b7410f82310cbe19bc7e4809d02ae0094193842327e6019a078c0bb26d603c421c919501764dac078847508e62a141388ce9255608dc720427181764dac0788a850dba11d423985d7019a09dc7e48fe30f924dcc6cf40f1887210fc05d80f1091e4dac24f92f925ce0eb441080a5015a1a042e5917522e209c466b929f084632dc112862501ba4aba138c5d70592033414140f1887e02ec9b582ad05a61c3c9bb82c9083e20844118827105a09c48ba917122f61fbc39a80ef074a4cd49c292c308ba116c05280a90d020a542e584332142346c67f8cf3087a0c541e88ce501e20bc421a42d3817608c49bb82718132175c04e802504e22082156c0bb26d64ddc2eb80cd059220848ba9171266a4e1496180a50d02172c141d297016a108c19387e7004a150c04e820d01de117c0d74277846202642eb809d004a09c68ba9171266a4e1496180a50d02172c17140cd833e082c8c880cd248609da066c20b023e4b8a05dc0bb019a10e4a1981b6819b10e40664265a702482a068c491056e0a941e38e5e819b02ec21f8491019a385c6a28dfb0c9e0bb44108823104a45d48bd872f074a482c66d8e1905fe363c14186c105a6384c29a843d1bc10336a198491019a034415681c3196903466bd80291a39033624880cd055a358c176882322f64da46be82d305fe35dc69982870be503367318d7b1d020f6c15b84a3054a208c753917b05a6482c75540bb887202ec21f80d1286611d4239848f1c86353c54282b72a360dac3e48ce922e20bfc86840bb887250cc068843f019a0994138830301764be432180ad043e417c6594303995217c46a740bb891e0bb497c92e7075a208c41380a5015a1a042e587fb10161fbc653842307b60c5418f80bb194909961328d570be232c2132c48f056e0dac0f9c3c719e10336068843f091e067c0f9827104ca0334106820b06060aec12481db1abd0c0e6ba8bb1052217ca066c48f06060aec0c380cd03b647341678d26860735642a78821261647341678d3084cb09c424782ff05a61c4c97692e929be160497c849f075a4c2c05288270b9634b469284230e621c1c2f9831f1a4507ce20f80d1087e07cc6ab83db0a9e0994410882d1af21cd417f8d2f04bb4de416d41f3833e10fc068848f083e0adc0f982a506063984752854f041a2084416917522e2473439a84a5270a0b3c16b825d1b990c0e068843f05fe0b4c24782b7054a371c13f838c85a708c404e80b50bc616d413e820d05a609bc94c83ff0c7a1a6c2e84271891e0ab210bc3e51aa907ce24782b706d609941ed827083370aec15240d188720344a19919481a350cc21f848f093e4be497383ad104e029405686810b961fbc2118315063e034469c8d411a6e085c6518d3507b654a41788ba30a760d12068c48f087e127c411917b25f202b497380d1199e37dc34587d51b060bfc6fc40d1887e4b9c97c80ad091e127c4118681075a172c0528423063e0c9c18a88270fde202c3fd882106ae066c0f9819f016a0bfc118809d01a107ce66b8ccb199a337432780bb85e20d1c20680bb0605066e0f9819b1bda377ca9483db05e20d1c0378bd2864303bc03bc09900ed0c0e22b838485ff0b240cf82cf0bb20b4c38992ed25d216ec33d42d38b6a09f413784fb0cf50ac62da867481a3009420080d1055253e48e187e6836f11cc0db42ad856e1902115c22b0ad90a561de800c84ef0264012427588ee11d473242718a5a068c3298a1e84cb124439484a11cea2084411882d015245ec39a800da2e24e148ba84a52272169c215863309be4de4006419b950a33646518ccf0336333211fcded1bc6482c69b421fa5da09bc2da8712842f350469c83211a4107ce70a8a8503c74c2c6c641d78b02091a0dbc4751c8d066e90591af0a9d05b621e84e082cf2d241ec8b6c827f190ca4c402b8192504a013c5a90171006e0158049027e009c0108dfd0b6612149b0808b000a35941a9826f2062006c74386431912340c745828d2a36178c24b80db0f921f2c0cd80a522e21ec438186f30d1604340b6413d8e120b2c2da8295027a196413a413f804e39246fe8021000a35940158049059a122409f8c890126006c68185e31d16125c0cd81671d0e0a34a8d80db0f921f2c3e780a522e21ec43c887030d021a2c6db92f1233a2ffc09b84d882cf009c72480211912024c015804901424a3c2c0816683370adc3ce879f22ea1f2c99a82d3014a09fc145816d9b6e4bc45ff41678a9206ec03a810b17fe050610781490319006e09f8c89000a3594056801b1d0e0a349bd87c922ea4cd4745401b827e32240cb928f0b023a2c2d7801a827f122416680051aca0adc2da837b0dfe3a2c74384972a360dac3e48d0322e2))) (q (ReplayFast.packedGroup 6 0x19fa2edd4a71835174616392d28b87335c6678cd90ee2076a10bc3db042d17062c8811c83d741e487f8425223500ae40b82c303d600aa1fec12723e90e9e1ad83a683d719c40f5946087f72084411917122f612e41fe8d8086ef0f6c1bb410987da4d4c084800886130b1c2e041098bbe0da41fd810900ae0c24a0b426b850e09aa2dec4850b7a1192070c48501c252622e0c671102e526438945af8d124b9a2d5c2c700f24b4a22fc43f00350ea615d845e84db125c073869704d905de10e87b5075105d6a1a83c080c301841e4417382ee05d40b88173200905d67f98175226105de85890c502ee3f321a1d131225a0d0c7f945a78b7619b4137458d856e1a2ca9387af0e051206240865d086515fe0c481091d3515ee177921e86db45d48b89335014a4bc49a8836c8aa7039c9d293b28a9f1a0494b45278a86149c6b741b9832e529c99681b8852f0a5c86f4135859a122495081348a974c1c93045479b2a039c71340958e2602522a2c24b25b9150e0f2828d18150f561ea939c812b4ba404a92ec877b086c86f42ab858e0aa4155824d0de20ef229dd0df052e50f2296d4dd294d149e1488bac820303fc08087be8a3f193415f86a68a2f0a443804507a42a1a24445872f0a0d037e16180de89c3485427043e980ea0a2c3cf83e889f30a4474c410f8d2e043a275c3ef00d1138e05292ce89c352b499a9385019602c4345800e89b74d7c9904381859616ec34e422b833e0b3c11540bb870202ec08344d9962a0f946d2433186622bb226bc4770b4d09ce2f1827289a74ecc62144cf85720adc62044c98c8644e2260c0930b2617ec88a81ba86b70d6c3448d8a896b0ae415b8c34885710ac88344b385720adc567447f8576100a236c3db103111ae10785e10cd1063e0a2818e88d30b3c8f2422d800208b222fc2b919411176398906e84d709ac94f445b87b20f6c57a438987a60f6c56a41af8b960e241b081ae87e311d41f84457863e05520b3c315068905568b884990afe4e14234949e80a3176c028408982aa2cfa038c0710111000e001816685d70b1c1754339891a0ce2189c2af06250fee36f83fa85630b2c158413da30a04f222ac00d00350176271805c802f0b1c00b42578572095a21ac2b90ea50ce6239833888670b2c2da86fe885745b494f441d801a2b5a20bc47705760e32208c49110f901462ef805088030b1c02986fa81870bdc17a80c280a301442ff826e87fb36349448c4287e32064944859b08a6105a1e2c14d17210f0e178904c86e7123c2a241a986e606a209ac135008b0114118433b89320cec77343bda7f6014a116c19f045907360e690f0876b05d4854432188ea0c821c2cb6f258a2dda1abcb7107b22d3200ec6dd25d2122400e434f8c5a18ac1e484eb063e0c942b442b586be401a00ec01d09a50a8e05480a70a8d08b60a882b5045a054c151433b8dba120493341e788ea11cc721402b823e00aa0b7c3f309c244120b5c16b03ce3fdc0b790d8801311b4a4680088113009403b8088866f11dc23a8cf286630f941ed8cee865f155c31b4323874a3352190c3d922410c2e1b483ed07890c0e8829047017e3fa217fc3db1cc50b8e8ba917105bf4cd486492c285bb0b2c331841c855b0b241904221850e0cc2001c3e5000503360668d411c2a194c6fb40cda40a350c3258d3880cf0f941ed8de8801b088421b8067019a2cd4006822128662d345ba82df16220a3415b847509220e32110c067019a50cc5a68475166a0034110837b16e20f64248946f162209c615b87808443019c0668b59166a00345ba849105da20b439a951b162209c40f48acc819b10e421f80672866418c15680cd04420b4e0cc8b0c8443418c9bb882d0e6a209c3f783ad0b964b9c340951b160a2c0c97c80a505b6108c35b8315063e08841e99520819b019ca199063075a172c006848905a6126419380cd08d210f41e2823707e50ab621c843f00ce0ab457f8b2928662c9c23a88ad091e003410f8b310c864c2c17692f9037e0eb49738b131046209c05280550b961a0417f880b0fde2bac21180af062a0c7c59283d305e20cec1a2834701aa011c29d903c855b0034a378067165250cc5938475091e003436e821f1662197c337930b05da4be497383ad1626208405286810b963f248b88aeb028606249628b2e854320843e9882c801b10fc006429596522ccc9058afe801b10e414a870f00ce50cc8e0841f09224be424f8821104620b48ba917122f61cd41569385258652b434085cb00aa003415082dd21121724833900b2276032c019865b0eca1d9c8ea873d01ae0a3c98e400da2e24b0c598800d16e50b7694b822504f20374957842285a70b242eb8320855b2cd45bb8b7526d22d62150d30b1626417c5904295814a019ca1991c125f10a0e23b847316ad08865928b012a362cf20f3c1e702d5075633390b683a3186c1f9415587c20f6c711412b89461d540634121854204aa078c3e1237902ee0cf820b01750336219868125cd032604e812103a102ee164822080cf02ec9b580f100ce11dc23a81b705be3992033c439087e02ec07880c926d612446f783db094220848ba83a519b6019c38780f5014a0552033c0f5014a019a064c0bb26d603c424880cd019251bc14140c9819a02ec9b580f1092203240ea828385060f6c67a8e650576) (q (ReplayFast.packedGroup 6 0x70c59340ef88ee11cc73640e98036004c08f80ef0b561244818852501d211dc23982830c623212077c013087216ac1df80e98bae0fb424c82c5090e03bc17083271cae19e2065c2ed1bf101761f6857a8027004c00d404b88ee11cc73d4013887e004a01fc3e501d9004e08f801b001a085401f804b0b8a1c5488984c5015a411c00991f723f22a140b780ec8097003421c8231011650a40b68491001a168483184a11046209c41687fb0e621cd402594a715be4484572404b965e2b4c5938593035e045a01fc2c50036175c24380ef05c2050c292871520f2416c025801b001a00fc0b781c705061e9433f403f8196022c1ba85a1220a0a0c1cc8e7521f202bc01f80d70eae46e418c85750fba03a445688e311b6017411041438922003421c814302de071c14d8ad916a60ae425f8b58853712440068473205a0ae456f83df0922003481692f9057202942458ad4838f2cbc59483df08e62c941c192f882df12449ee83e522ea1f24410814b294e0bb4640414b85da37d20a1c2c5090e03bc38985f508c9047e0278ca3009e050c08f8ae7029632bc1bd8cb3057640c41e38ca68297013c573811f02961114654414b809e0f9418b8cb30296050c248895708e6008c1fa82a51cea06fc4108823053602a405380e322e21fec40594330f8632d4653836307764b0c9c2812b0b9e1a3c09280c305460e1c2c58558829711540a1c04f1946013c0a185031965050e0278c19023e2b9c15c804f09220f1c6538353088a32bc0b78ca8823f013c573811f183232c422a9433194e11d42d78cb4824b0bdc019840e823f013c6588ca3009e1244a5382b90f921f441e391710f8e329c1768ca90a4a32ac3178cb48123116c198404f8122013c08f8503058612440a18ccf0cd6459c21b81248287336c4ae84770db22bac22a800d00460fd409292e7075a06fc97c88232066089434786950ae6039407180a7101650cc9c38ccd027f190c094c0c30819047e02780910a061b8c60e8cdb0ee225742488aeb0d560f341f08ccb0876006c0848443199d042623b849108da1b641fa811d25ce4be481985970b0e1a3c34a80a7025101961e9806481230244222804e8123024422a848d0586013ca37943313022be467f85e519e60fd41ed849d01fa208441180e701c603948ba91711016331c07a91671a3e029c32186db270a0eb420687c30a121a3c2b980c28123013c222804f01220dfc66c8c2b0572179433f4091842a0b140488cff199e052c5778cfb0c16199c118851d0f920f94174839b1a0232f49bc90e481230244615851d185a306c814845e812311cc24880910cce04c4118826f0216022c2c081bb038e1e8a048c49119b22be468b82b90549013e02780910a06335a048c091009e124423b905f093e105c411828722f644e432182c522ce3322048c04f09221b8c23b849f104645ec410917122ea024408f8643069a30740848454823f0b1421c916722be0122048c6e30b86333ca19845515d60ddc666405387ca180a027c04f00a6024468d8cd91a12347c2d79215066e2244a1987350bed024608f8d07012211d42398cf1061233f2048c97b092217ac24f92f9037e208c02a80e301ce1fec4058cc50076347467e86db25ce0eb41fa86950d1e40cc03f85730baa212c42987ab072215443a580c3016610341ed809109be0e1a08fc13f023e11cc23a844d003610540a1921511221cd4155892d26d6052a155c309007632ea0a5d4a71841050e664803b1a01047e09f8491093e20b439a81bf058e006c2d780e7199200ec0f492590286047c5cf413f99ae334409f88211f86008c23a8ccf0612333209fd1710213485466d4053809e014c66c800d15f230ac15c83c70cfe126467981090bc9014e248843900a6335c67e8473093e20b439a800d0c0d014e0298439058e175c2448231001a050c09f82ab044a459c446804d0cbe06a4239892d18420b84a53814b09d906a6248849f075a20842e5862502960534012805f03520592155cc1b06ba32f209fd30b04d604fc4964143985a0d746804053887212446678cdb08e60bb498592e7075a4be44108cb70d02172c3128837044a02941638231270e003492c865f0bce050c15581850306017c313404f809e014c68d8d091a2e2be41f286031a3d014e248801b00a6335468a832b093e06fc41680e70e6a0e3c0f494a7044a2e6c06e8c2686571134239841519f600ec1c740538036014c195839d15ee33c423a8511037e30a407381cb19890e7600d839d03960f3c00d892d0b5e13fa0e5c23109120b1c92c81cb08c913fe00d81bf01ce33221cec39d007613fc5768ae908ea0f642f744ff8be6160c143882d0e6a176a1cec92d0cfe16bc15c8c2c86570cac57b8583105a4dac39a860686571214118936b042a1c4c232905b07360e7488290f91fd241e487883e5007e43cc148923d263905be23982a480a7006c66b8aeb07ca180c66d404f809e345c0068af90bda1802027c713009e003410a843d02dd013e3898439058e175c24285bd0dfa1bec2d4805309fe1c4c24286fb0dfa107c10a843d04624bf482d8fe920f20b841cd90f9009e0cac88290f3067e43fc29887568c17333c5778ce90a223082303d4a71851180666c85f7a94e30aa2edc5db196d17be07380fc8bcb11dc2398cfe8b8712442e145df88e6) (ReplayFast.packedGroup 6 0xc400a83bf0922006400d804b0222086407784911042208c8ba917b276607e4130805282230efc248808701df008c2508df507ca2ca2043c491104245d49d993b100a7363458986ab071d012e00d8c6525ce40a434092971885006621f8030802b1224118866702624fac80f8521002a503427b933b04520aa40ab81070512006201acc830146311a018c04b010e00d4018835908ee11cc07781a102dd00d6043804b091208c4232808b009a006c2c08035028e0d649d8902908e60e3c58b80531b6100d60b1801b045e00d49d890290235021e02581d1009a006c0f593b12052311c23981cc809704440438031048a0d640f6804a848b0d6423b84731d0500c624883bf093e2084411917122f607e49738681252e078c018838f095e383a0f1c1e31c2907e670980311c31021e088804d010e0ae40a393b106b211cc0f6838f085639e20f6d4a70f921f448ba91710f8e4cd496184a30b0602942e583d124f6418a0a3c35908e62d6414f8e7c810f08bc38992ed0cbe122423284f302c61604118808b0bae00d49d8808708e646546fa8b291b060b841cd83e5028e423201ac4911bf62cd47098e1705da0f944118827260204ac3cf8731015206ec2fd84dd006a14d490d4111892204440f681ef04024b9c2a781f8840311dc2398c8483f312440f78503022d07be6438ca1193e0ea40ed41ed98ca0efc09c854f25cd04462448465009a1c4c976864309e6197c0e881eb2762021c2398c8304d6311a043c491093e4be41d68821014a172c24c815502220e2c04341eb9936327c57285f3050e4ec462941d1809a31649d884730271073662985af189d06be6308c650b5e316a09cc13918c106a68718c6483430b3c9f0804c833b134c62d4187892205b20b8cc4318c244d4632416b854606720afc2830cfd056e2968dcc8243140c628411b9b06363c23983a725cd028e0738415089a06fa040c0e72879016e02d82b51fed016e02d94c12165016e0b8835f218d013602680a30462122410c85e705520abc114871308ca4bb433784bd010212f436e80b702ae06bc02d82c70a8252bc9288470809b01340518219023652c4189843908860c642b583548237086438a82c502be10f42b5834d06e2073408d87e706ba04841c4824502b5057e10c871506620cdc0e68fb903f10136112815f058e0134118415f844a0b1494b804d23f2215a0add4af209600440af40a3858a0cac05182310f0e179c11481870816190c33780fb02d2056c21e839300f2174497481d101d606840b587e727e607b421141a1854a324c7f18bc7150e2f8a0c3c0a30462179c11482af05521e1c162832b02b610f41c980790ba24ba42d6805f267603ec8e782010a36046c0908fe3176a2f7c9858be282b7112403c85d125d21594a1c805e81470b14195870f03d607bc8fc94b1062610e4221831901160aa424880490d52056c7dc93e70ad2146c05185a5093e20848ba94f927662f120adc2a90e1e056c0b587e7024206841bb850b048a0c5a0adc70f0b4a061c24f812101d620843f383d10c1e45c4104815b035107be0f582c5065607bc7dc86090c422aeca3a8285087a15a482585190a42374a142ca8506e21244024849f104620b48bd8735050a0fec70c81ff072907be162832b03d60dc4387839902d61f9c1ae81ed03de108a1b8c4910b4a127c411882d22f61cd43a6837105b10e660f5870f058a0cac224833102d61f9c0f681ef07de0f22142c28505b50e561fd8e1683d70b1419581eb29620c4c21c844306320aa411483551f7215a407d943086ab1aa4154870f06aa061c08d824507110d5609091c501d507ae162832b072a3ee40f5843d0ad2130c82585e10a3620bca0682a9040107ae38780490d5211241aa81ea872b1c3c16285e30c5a189c1f684bb240e150441743898a160dde6ee85031c6d0d7642b822927e5061e2488bb517c22f7c5e3818717c50d3697e946a866f1c3c02486a906623f443f381ea8663012424885a5093e208c416917b0e6a1d34a538b83171215545bd432b859e089494b91fd02a6459c92c94470c7200040ee4319883651aa0b6cb3102da2cca142c291050a140c6e6431786be44f483f842522550ba625c862f163d0b9e239802307ea494a155c6fb0c2e1bfa152cb7d171a2dec1358b8885370eb497394fb25f1088624f882122ea208c1d692e7266a52b4060856f0a121a3c2108571206601fc3d641ff98ca14f46fd41c788ba209a0d3c4770e5641a20acd25102b106868b19151084a423a08dd10f076a3fa2031c46b058a06840ff82050bba018c339811a83430abc1fe81a082cb0b1c2d99499090a19bc32f80fb034e18a42a68164835f51d417341a9957212e4566416f9d0640a46d941679b920f9459041439bea47846fd4117993a4c2c628405780ae4d82009c01b087e004a074cb2701da10ec07840138026047c074845508ea17c42488439087a127c4108827105a1fbc39a94a715c22b641c48ae515aa40640aa8c0905e21adc0b340e98026047c07484550872124408b847320c618c4638411783860d6420e4013887203a408f8013232a050c08b85f108aa2cc4248816d95a618545944143a32a045c0a1800d16620e5463041438286070c59941438bae00341188489058a070c59a930b1626089414085e7111a197c0d44117a32a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec36d921505d23534299810109462dcc58690910d2a1a3c1e8823105c2022c04d815d15ee02bc0e6924a83f7124407a80a500364ecc0ff850d02be121c5bb8b2309460b34118909107a2022c04d82e102ba2bec9b185811fb905761cb82cd03f605440ae871300a25264930919c82bb0b3497485a902b9057e0ff82b9090e0054114815f294e1f248ba91710ab62d5c5ac836909320b3416f810882bf20844168735044e055424c838b02bd08a615c801b0bbe2d545ac8ab51609089e5ba951b162107fe22f8445044e529c3e887c700461f248ba93b309220ae41b581ff0a06121c67f8db31d060b3c31284e90cfa144c0a98056844f11140ff82b902bd0886149802283ff07fc22f83690922529c3e4917501ea02943e887c722e20ae41b5844506a64ecc01182211a9a128c2c1868107a20f847128cfb071e0c040d281a0844311141a985831cf907fe22f844506a6124415c94a70f921f448ba87c72766008c58b8b5316b212fc31283b315dd07be329901683db149400d41eb828a083ca6c41d19a8a35049858d20839b174c08941218db6048208cc28b0231071e13f8080804f121436586c729e2009c37b41a18c920b3ca8a8024833710e400d4171821e2ad46d34167891a386418e8e1682cb2ad45a44163988218bc61e415b9666043c590415987b207c20a3cd43047e4a2461841279c7a2ad472141098e261bec8db84f3067501e66f08d7f06e6377201ac59307b2071c24d4015806a08bc00a8013091a013c03c8127088a0422098ce1920523632093c127045e0b1403c8015009e004c24681c3037e127c0738823105a45ec39a94a716662c4c21384a6824f08bc03c8015009e070c5728ad30b3e2b8a090c11d0b2e088203cc035045e0054009804f0cce08c41bf826f0a3a022c222858100f211cc0909363165209dc6fa412195b209dc64041179c8247647234063a12a360a01ac117045e00d400a8013091a013c0318477058a47e40458121024e4964085924b166616841f084431bbd049e246841f009a056c15c80a306d62c82090cae318c60dac2d083e1088631b208dc76d2789045e01a94610b0208bc01d80150026013c8fc808b022e11d403c4117806a47e404594610b0208bc00a8013009e045c9b1811b01462cc42d0844307c2377208dc03b1626168422183e11afd045e01a822f002a004c08b80a3061231da08bc03b0612311203cc48d0386127c0df882301ce1e7c589929d15a100d603c822f002a004c246804f006a042610083bf0c620a0a01ac22f002a013c0098035044a01e4246849f038620b40b68735270e529c321856115c501e6163822f002a004c027803500c611cc03c823124b2022c085924b1bee2ca46fd8087815a4e8203cc06308e608bc00a804f00262b6464193c50eea223c90a8c8680c708bc00a804f0026123424f81c3105a1cd403194a7166216bc59a4063845e00540098079009d00d6246806308e600d40438b170c62360a043c52d014637da031c48d037e127c0e1806301ce20b42308b1280f3070c57085af15c9018e0e181bf01ce2b42026ce0302123852018ce0301ce363200ac015088a00c400a804d2762021c00d811b00c6077c23b811702b6128c0518b2108860f846cd40638236021c00d8015009a4ec403c820f006212444108823105a45d48bd8735276603d405286a9206a018c15493870c8644e4a538c508237021c00d804d276200c4248811b093e113423b8d8d082a385208dc087003601349d8882122ea45c49d98d8b242a363a043c439002901e60268031002a4ec403c8087023610e400d835908ee14b40b384a282370054018804d276201e421c801b1f8611dc08bcc9d01463142043c491010e10e400d81071f8611dc084c0a31b19041e7078b310d563852043cc6315a6317c23b82fc80f32084416873500f2529c4108079002a01340188439010e006a03cd17122ea005402693b10062124403c843900364ecc1c78c5115a211dc0cd4079809a4ec40b8404b80024962018c015088a0054338804d04a64dfc127940d055208a4113812702ae041c2034019a12a363a00ac0150096006400d803106fe03bc03c847708e604c41df4079802a00c4077837f0032006c0258359212a36346c189a71626363c160810880a7014c59a40318032006c00a804d041e00c423b8473022e51d403c8e7f014636cc0fb827280f3083c03c411788ea11cc0f380a32762367a018c04b06b2013400c801b0922127c410917527664ec408d4019887e012c0188015009a045c239847727620ae400c8e7f1b6610ac74140198922529c3e49175003203d208bc04b06b200c621f803080a738642368dee8063012c248804d006205b49d883bf002a1c3c10785eb0922076424f8821104645ec2f18499272e014c0f1928905c6044624880f113a20f32029ce1903fe385a018c04d002a00c42d591948097014c090801b022e03bc088812100a608040254121887e045e029804d03a2080424881ef093e4ec4411811722f60aec1508d6c80f30fb40b24053802a014c23984750b5631c2029c01506fe0134018d2f900330294235807909124ba42d18400802b00c4077801900a6005400d812106b211dc23981318a5a36ca090c031002a014c07780190036044610081bf01ce0482077c2c5044a0b3c0ac916680a7) (q (ReplayFast.packedGroup 6 0xc61108e10804f010c00d8031104202f4013849105da149462c40438062208405e802715a6008c1e58c5908863152018c031017a009c6328ad3092245d48b893dd01ea4b0c60e80a50b960fb417181fd0792006c0d4921506de3182018c0bd004e2b4c62f83e50946009c05e801518622084411917b008614940188c592416318a021c027017a2b4c6328c5f2556307428981a880630b341b48487087e0422013c0270a4a010a013c015017a1244013805100ba00c41e5809b088614fc6ef409b802a02f4013805d0062006c1df8fc2808702f4013801500ba00c424883bf093d00c602885eb09220dd4410882322ea45c404d86db27ba4cd4a5693852586029405385cb0a12032c02184430a4a006c01892151bba27c470a83e1079900c68b892c30b9645d4a569335014a4e1436d801b08421f0423b8cd900620fb4171836f0791010e1df87c10842010a065c5730baa1e6c428409b904645ec6a28e1924164b346fd84451c2d017600a80bd004e0144248805d01960384292809a81c30b34a4c83530036008c0708fc30d12128c2098fbf07a20f8418a80a5015a041c22182a70cba332c07d83c8820f480466740e19bee110c1e58ddc81970bb46fd84430796378202ec027002a02f40288491104245d48b893dd00ba4cd496180a50b96517c8b8938506a6006c1d3868919ae098ca71405d802a02f40138051092220848ba93dd19b601742928015017a009c0288491104245d49ee8cdb00ba026e16694990b660d4c243836907da089c2fc83051ca501761a98e17104e1d44256801b0146363c02e84430462378404583e125fe0edc5ea405d80360b34a4c86430b66121c6fd805d05cd023e086828f030101462488b3500a22ccc23b872b166611dc57f82bd06ea0a5421c8121003501461a984ad1662023c1768b29093e128c1e8852500a2006c34484131f7e0c54aa1408f86a62cc4410917522e24cd49619215014a172c021d45f0035009e05e8491002a009c0218107011e34fc70882bd03b6157c0f68df4811f009c05e84910086041c0ae83e50d563864955860319b2006c29283bf0196078c036c5131041010e0ae80bd0922010c2c1814b09460f842218dda8087009c38992e90b724bb405e8487002a20848b880431c26058c707404382ba02f4248882122ea4f74013871325d216e42c092ed002a04d424383e5008608a48b89385083e48541ad851319ad010e41387310bf614ac410917527ba385c66d906f0a6a2f546f0818f1b1e4ecc07a83830035009e05e8491004e010c036853f1c2101b6021858302b9010e013815d017a124400a8821104645d48bd93dd03f2010c69f89eb1c220f3490583e11bea11046ed4043817a45d4a5693dd0d563364289843f0061009e0ae80bd0922111401385830295009e222815d017a1244410917527ba009c66a8df51c26144c23980e11b11009e22f815d017a1244410917527ba45c4411841f2766009c36d94ad270a038c3478421084a026c02182bd0181010e410917527ba026c8b892c30b9a4e142848681266a02a405386db07ca20942228015026a02f408980690086144c13c821507d620e484f404386ea360c23983eb206635fc1b3857d011e0354179806d0085026e05e8015023e144c6904027904245d49d993dd19b6363c118809f0136009c0d0415faa2a0b920aec0bd0922121c00a8b2f166a057c0ae8b310e264ba497685b90c8607ec44787c705da2ca421c801b0a0e110c59241fb9662058e90a822882bf005457f82bd165e1704599415d817a12442228b2902ba2084176415d817a2cd45978445165211cc8b892c515d6144c58980e1a12a117a05ec0bd01c2058c0af81fb088607fc100815d079631aa100c3cb18dd07fe00a83cb1865057e0af8163817a058c57241fb888a03820b1c0bd002a2b3c070844515c2057655a81ec81c302f40b18201002a02f40b181ff047a057424882cd03f60b643e4917522e203d405280e10932006c0118c87242a320a0fdc4870e264ba497685b903f508f615b84cf224e30da0fdc01503f608a600d822786d20cea0ffc0bd02c607fc100c4910402127a0ffc353017a05740b1843f003607ee01185831901058e0ae815f904220b439a81fb22ea124407a80a522e202f42438015059a057c0ff80e10932058a0ffc01506d204240b1c01b1fa6058a0afc35302bd07ee4168735002a30fc16c415f817a00540af84f104ba31020afd175074a02f400a82d9056e133c6178513023d057605e8ad909220bb400a84b3089d02f635881ff002a057c05e8525002a07fc0af80bd0922529c3e4917501ea02943e887c722e20ae41b5815d0a66172c25183d124f505762c182ed1cfa07f468040bd8922529c3e4917501ea1f443e3917105720dac00d93b3017a057490a858309460f842218ce3047a38ca0aec0a50b06128c1e883e1088638d46738e3b1b3a538c0d2909102ba0b8205ed4a70fa21f1c01187c922ea4ecc24880f5014a1f3c3c887cb0f621e7c8b882b906d602f490a8d4d0a66160c2518d6119fa39e46d886810b9602fc978919d17f2073609b810d051605e205ec023014a3a047418d631a0236d425182cd0b060a3405e8e7d2932178c978864304a22ff20afc15f0a4a0ae4186801503fe006c286815f09220ae48ba9171094a03d407280e3014a) (ReplayFast.packedGroup 6 0xf6c2f8877b183a2084412872f18ca04e414d814502aa2df418f828f1fae3152007c0430016014c0138c5708ea06ba005c00f0872002c01a847500f217c41ed84a310461ec43cf882122e2024c1f8804d001e014c02180150036028c90a806502ce350a032c3db01260b3409a84831b1e351466d808d17aa043403281d2811b083c0a2818a8017003c21c800f008600d403c83db080a013400a84a3104245c400d92151c26002c6a24079809a00d423a800f0086124424f882122e2066c90a8b34809b00d423a800f080a014c021801516623504248846d093e38544108827026a1d440058e0f033645d42488b3108ea17c466b93b301fe362c6ee82b31c2e2f44107836c801711d4248849f104e1cc4411879f07b6024c2c98075006e06ec2fd812b0682002c0df4035801e014c02180271bd600d40cd8b271bde180c34485af07a23efc20980a5015a0c549008ccc806b009c007804300a637ac21c8b2700ce041c251403387e60cb2007c043004e4654029801501d200d40078187019a024c1ed83f1094637e4411942d05e210f46ef400f806a107c0748043004e46540298015011a1244019843d093e209c3a88823104245d404d800f1baa17c41598ccf179637ec107930b06da360a007c3db0126202c078864f009a50b417b82f1139a01e46f08255295a4cd405380a9001d03c62f881d11a6a351408f92f905660eb40528ba30b964bc204dcaff16522c9432783d300b70bc41dd942c8067124424f88270fde1d4441187fb104245d459889f11bee024c1ed8e17075a52b499a80a702aa0c5418f8ddd01e2026c1599441068a0d1c019804710761402026c64f07ee034c9c5403581d2010c013919500a6005400d8491093e208c3cf87b1101645ec944810902da03340a38e151bf2024c1ed85f105ce0ce402682bd01a6016c66c82f71bbe00d4708941b03a62f4a084c043004e4654248849f10461ec43cf882122e245d400d80e900a6005409a8449011a03fc90a8b35012617c46fd8d450032336c327941b03a62f5207fcb311a824ecc1ed85f11b16335ca0d8bd1021a13aa046c015004e014c04a403587b6024c24f88270ea2208c3cf8593006a06f406380c5011a03fc054859881e337dc1788ddc81d3010c0138053002a2c9c0748109087a37ac2488de305da20848ba91950386333400a813509121b7469b80f1012a37bc9858729266a36042e580a502aa4bc485a8fbb179104266f584911bc60bb4083c82122e2006c90a8dee81d3440c69b8deb1bda124417d409b9bee04246ee406da296464c865406580d2190c155405b8c9e1f12029c043004e00540298c57186211d42488ad307b61284411917b00b6318c905844518b1016e02180530922009c62b847515a60f6c250882122ea17c460e8c65020e10fc0ce40538136014c94488810f8e11d40ef405380b6026c23a8043004e2ccc24883db0942208441391750ea201945e980531b1a4ecc22f40658566111c6ef4053892211d459983db0942209c39888230f3e20842f88cd9028a1304708820f06da014a018c0311be9016e22f809b08ea010c246806d0cca0eec02d8b2907b617c42508ccf104237ec083806280b70a640508549251e1604384848d002a04d4021802300ca20848ba93b308ea111c3638b251afe09e402d85f102a60f12036c44500d900de1ec8037270501b6021809b08ea03a45948dfb00c617c411c806d199d03a6011882122ea4ecc41187fb01360eec088859307aa111c0744111a2ea010c5978d891c26144c19140e988ea010c5928d7f1bc217c42898cca80330064702409b8086009c2488b27013637b488186ab024e014c074843b0221049e0218027013637b400a8d371bca08842228de28137010c013809b1b02111421f8043004e379459391951bc6008c0e18821199a041c6f7409b804e010c22f90291bdd010e04d849108ea097c23a81270922010c00a8acf187a0f6c2f884a1023e2084416873503d22de42588c2f028a1894620409b824e010c0138015186a31dc04d819b156a31ea093c043024e009c0ae84750922127c00a8127187e113a0aec01515ae30d44998c790d7e068c63d4127824e0adc272845f0086009c2488127056e2b5c1b58c1f18f6071c622814b861a041e28981070c49049e22f8491002a009c0218c3508ea2b3c1ed84a1104245d425285f1023e31040738c2f0536144c083c1530141026e00a84b5186a31dc6388473020d010e04d80428243123c1c6410988ea0f4c17881091046126c229845109cd04263fd880b08cd041e24886408087010c21c81070086009c00a810906b211cc0f390632a361f240db8155063e141470d41098572177c6a74107887e010a070c48d0c81026e23a835880870ae401380150922010c00d809b294e0dac1e387c90f9e1f448ba91710f221f1c07a93b3014a038408392c31a9a485425185cb0d02355c6788da7017e4b7c8ce81cd17d9041e01394a70fa21f1c1e582b9078e110c71140e1888a026e021801b09220ae40138015294e0dac1e387c90fa245d48b887c701ea4ecc01183cb014a367c6748e47143e353c70d92c30346049c25185cb1c8a144c1e892c90141010e2488027002a006c02184450a1a026c05e8475093d02f60b28b0281372d3402ec4751f8501462b394a68087124401390630b7d))) (q (ReplayFast.packedGroup 6 0xe65ba800b029a50cc0c38b34802b123c039400986160fb42438369001250ec192846f05c20ffc02b4013802a004c222804680530afc36d84911042208c8b8810122f61c14381811d0dd61a54347856f0ca217a2009c14d001600540099433088a00a41d281ab0eea223c01c92151bd6519c73040398356399435f8dee80530b248e080290b5e2cc427e8b7280532ddc59a8b7500721584051864322ce2c8a009c015002619940148047823e002c0b684550092011c02782b7156a07ca027c047199a335c1ed8602808f047c67a8d1d008e336a024cafb15ee2ad45754029802a004c024804f074a1dd444781ab0cca1244005816d08aa0b4490a81650052355a027c049074a45d43e481ab002a004c332800b02da0b447318d5b2a3637ba024c01500260124332800b02da1154168804f08ea02f4593404f801611540b685af05a60592024c015002619945ba800b02da11541688b4d166a2c44023c47502c500560098015008e0124818800a8093059c02480550bd6047c542804f00fe33a44b58ccf19fe0f6c9c084d722721ca480c85950b0a191c28485e880ff047c01f82210212336202aca850385013e54281c3023e347c1108d00808f002c00a80132062011c141804f165213f45ab404f80160b240b3804920521b6c141849100460fd4411903325f206fc97383ad101645ec03f857300aa038c34a868f009e02ac2818b4b11c6024459040ab964e2c4c4568091827e459a027c283052a140c33f82b7161d011e0b3804905062d645bb800b0442008c1648b11104606fc8bd80e71646459c2648b34802b05b400a4037960a2d545ac8ab5165100560b3801b09121244009800b06f610cc32180150db600dc023811f125a16bc67e8cf112f60fd4173819d07b64be480c83ad20660bd417b80d30d2a1a3c2b982a30ab1011e0568fbf25f21a240f34037a0c616bc97c81bf25ce0eb457b8b4916aa236c02a80e30d2a1a3c2e980af0331005624881b7093e20b439a8015038602cc68e4015892206dc0b3849f105a1cd400d81bf01c64be45ac8b4d166a2dd44758afb05ce0674a8d80af05ee011c3ab80d68027124401b8015009e004c04880ab074a06ac8ba87751042223c01180e52052485407693af092206ac1d28775111e45d4410802301ca40a490a80ed002a39e40ea8e7b0d7e050a076c0150586369408b93891cb5039600a8e5f275e39f2055c091006e013c0098015015603949d78b5281cb2dc400a8473004616bc410882d16da45c439a81d5070a474c59740ab80262dc48148b1d044a2354027801505862d1c23a85af039a02ac5a9802307ea208c41692e7075a4be40df880b0e6a1a3c34a85d3016202bc07180c3037a10348e9864305022dba048c037009e06bc0278013002a124404880e520520c848ec888f0f8e4ebc00a80ed23823f0a076c03b09aa2c52072c0910026005424880ed16ee4ebc0728b4c81db005401d84d516462d341ab80e701f10246009804f0922024419091d9111e1f1c0118b4101da2d5c1248b288123004c5ac8023105a1cd404880ed16ee474c59a40ed8b7a0052048c491169a02445bb80e588fe06f2048c01308e606fc0738b230396005201fc6db092211cc1fa92e725f20eb48198695014e032a01bc16d006e00fc048816701ca03b4675860319e233bc08f8491199a01cc222892c81db059c00d8239104245d4a56809108ea39d439490190a121a3c21080ec8333030c17340ed814e02a408f80ed021311d40cc40ed813611d42d78cd7088a11d4248823910421b6c819836322ea52b407188231016047c4ae8ccf0186103c17380d5046608ec02940e599ea346423a811f092201cc66d40b3823e546c66d403f82ce0e940d580ad0ede1dd48bd888f007e1b8c23b9111009203b472f8d5514663efc96182bf01361a3c34a85d30dd61bb432885b703e900fe1d28775111e45d441080ad0356124401f92ab1f7e392c34480231cb6111408b403f874a1dcc3a880ad0356399472f803f07ca002c0db80c5059606a201bc491006e042408f8af509ea2bb201cc4770abe16bc588403782ce0084248810915f6229c57c8af515da024436d800b05964e0c23a8e7520321ca441088230d1e1a542e69175101652b407280e3084240cc1b280b30e8e0e442a8858b05f200dc0458039081e4f645774109837a12440e88b4d160604245a341d1892211d40e8832103322c2a0e8cb1106ae09c20e6cb7516da0c845a440bd817a2d320decb35165e2c9c1908aea82cb059459841af874a0f948e341a981164f620cec02307ea0cca0cdcb3304422ca20c3c48d051a0adc831838c8303190c254838682db50cc005416b88ea03820b3c00d001505960d58dea82c70adc070415da866440a0a6c4550015051e2c082b926d904e623a84731a9d02e60a680b904f104ae1d88528824f08742a94125841a468a088d2cb0049042615b84be820f45d48b8862501ea4b0c41c84e281ff383c27a8e1481e311e409240e9855e136a00ec2c90039033608f8cac813706b40054013845e004a027c22f009d01e624c841880cb11ec2144053a2ea4cd40b587be809b0a3c7eb40438b26024c03a40358d024bba013cb0d242a2c42007c06f0a720d22005c00b0872003a005c043001612440138c5708ea014c630801518623164327800f15a6) (q (ReplayFast.packedGroup 6 0x175442582230e5a1efc15d8d31138a52842a8824d02de0bd42634031802a000c2f5814d002e40a400981d907b60f8401f8d910886367a014c14d2052123400981d9094200a40848da8805f003400c8015029a005c2d790291b4e0c6c6e6400d80320054001814d002e10443fd85af20521b6c246800b06f6369c1ed82390e52406473a88210a121a3c05480a722ea52b407184210f8615cc084800c803300540058013000608342f5814d002e104440585af20521b6c246819f03b2006401789a71b0204c41ed82391cea40643948821005202a405386950d1e45d48e68d21295a0aa4071842129424e1c3e180630c8615cc094402f829a16bc8148d8a80330dec6c540158016004c0258003829a005c20887fb0b5e40a4246800b00260064001838f07ca092400a90190e5239d425086950d1e173405480a71042209c8ba87ef295a038c212802f1b9a34c409d8bc3001e111c6cd402f829a002c006946f1a4a262401784451a4d00360a6800b043e369c4e08d2f0ce200bc6d840038032005c0a685af0016004c018800d0006041410b400d803a004c167814d0b5e002c0cf800d0e52406473a85cb0d020294104815102a6140c94b80271af100c600b8019003a004c0a6848d03b201cc018844503e20f6c01f8e40806316bc00981d91f8600a4752401d803a004a00cc14d002e10443fd9029091a002c006801300320e3c1f29019094239d43948681074e1a5434789a71b02208405280a9014e172c2e69175295a038c0188711026213d42c78d21034e190c9c386d7049e0704223806a80630534017844500c500be06183bb03020b9a00cc017029a16bc24680130016067c00682cf00ce128473a90190e52208405286810b9653e40a88153252e00646a08027888e00ca00cc0130016005c0338e75014a067c167814d091a128441094f902a21b6c80c9175295a10843e1836100321ca42b98681252e038c3478695014e02a4208917b101616bc04d81d9004e1114018823f0782545427a821b00e227e46fc802f0186014c173823b081d009e07f8dea8033122411582ac802f004c005814d0032005c013804b009e01549d980e722ea03f43e483db01124dcc6ad93b917e101566e8831b1b55013e009800b0032005c025814d091a0adc0e383c71b55012e164804e804f005c00c800b059205340098489056209f4219837b013213ec01180270096039c05182ff01f9012e009800b05920ac404c827d091210cc27d8023046e34ca013c48d056e071c0708dce8047067c16785d901f6008a00bc019029a123400b8027212a37446d5847f1b95009e00b80190026002c16480d1004e012c7e440279aee356c0418d7c802f00640a6800b00260074013805528de005a02ac2170bde34ca00bc14d00260074013800b0e264ba40df80e71a6613bc00b8230804f123415b8073038e372a00ec4890016011c16e801c8033002c16480130032009c027c0b50bc6008a013c14d1bde363c1ed85ee804708340cf82cf0bb204940a9822d0206073a00cc019029a123400582c900ce37bc7098e190942163c27a8821104635148ba917b276641a42138d8e803312240a6800b0026006413e843306f613ec70b80470146363a00cc14d0016004c00c85a700ce011c2f78d8e80331b74005800d0026008c6a28fc90031008e244800b001a004c01182dd008e0062011c00b001a05340098fc3104220948ba872f2766008c00e8db51b9e193c29b8dca803b002c0cf82cf008e12dc389801c8047002c0098019008e0e045ea4007800e11140a6804f2052004c005802300aa009c1418057020a13f45904057850613f4587405595fe04148148b12809f009c009800b004605345888b77020a11dc84a8b22804f004c0058023029a122416e946f162240a40238afc8047013c0118027088a0a0c15b86db0026076420880c103460534005801302b654a414182b715960a2c090404f80460534222819a804f008c0a68b77044211145ac40238026002c09e848905ba50cc0118027088a053400580132866008c831810f008e2c540ac838e808f12240cf82c9059e08ac2ec856d055a055c0a880b70381009e00580132866122409e814d164e2cbc23a902907b240645898681045619241564023966a0d5c5a682b708ea4432003c023004e053424680130016001c0b691c10b5e2cc45a48b0d16e640a415d8403163e2db401cc20d01bd001e009800b033e0b240a68b1116ee2cd402380070ac1009e0118013029a076401c816d238216bc59888db03462dca011c023059a1b74009800b029a067ca198047004e2084027859d00ba2c0a027d06326ed009e009917105d23f24013404780262c445ba846901462c8a011c023045e004c0b380470016178c16684890b6a10cc24085a7033e08340248189264215fc354846b0a9a0524095404782da00e438992e90046059c00d848d059a004c00593d90392011c5b68b4920524e0c58f82611041011e55a8b2f164e0f64301403982ce006c1178b75166a05b415b816b0179008e011814c806f1264a2f80b70011008e01c8047045e00dc011882122e2004c2f182cd0912002c17480498b6a10cc0cf820d2a464c82023c039045e122438992ed25d213cc02384550042089c04a4047a5da08bc9838037004620848b8800b0026067c00e82cf05d1) (ReplayFast.packedGroup 6 0x27c13786c3034100c60018e07007a0514a3c8dd907c606540c7400b800600740058ea30006004c15b84950062071c6e2403180062dac0148c99026a00c41a98299251e028472c86630b02168c05c809307d2303a018c00316d60adc0148c99007a3a748bc94a7014a1f3c3988031181e086408c4031800605149be92df28f207043618e310b9609bc1f1951080531224011c2dd008d00760018023007e00a4a84801d156a0cf46e04029800600a409a82cd0926004c018806506a22ad464a804927b2022c00185e300ce000c9bd87c90f9645d43cf87b101ea02949788c0b021a0fa426686f28093107c001804900cf02342a140498006178c9bd87c90f9e45d43c880f5014a4bc4605810d009205e409b919d0406152c2054049800602fc037806907de38b2018c0030052004c596800306a2382434482cf0926178c024803103ca07ac5e740498006178c62e82cd27b2022c00187031f7e2224052879f0f624bc45e78075099a074a018c0031c121a242498df30c9e4ad2014c0030926107c01495090062012415b92d680cb000c55a8b668093000c19e8d86807f000c7058ab51d3d00a600182c900260b3c0cf85d9091215b410f802906a22d9c55a8b2c805316d4106827d009203a409180fa8047000c009801500463a847068ea306a232641468135092a0d2c9bd8dc50f921f3c8ba879101ea02942f192f1181e04340478e3107de01a405f8fc68047000c00a80130592067c7508ea306a2087c2da820d04fa0ac41a59321024602640118dc4803b000c6c3834b1c11004e0018013003a00a201cc29d0dd50076001803f003a004c01c80050006018e58d902916d500e60018b091a5634f40738495015a03dc3ba857700062c240568d711ae61b6c01c825706f630ea01fc003003a004c01f82c50f52459c28e864300ba00140018b2d00f62d4202ec003062100fe0018b091a7a4f148ba87c923a6000c5848d3d278a1dbc3cf8d711ae600e41a9837b251e354c0a38c3a8073000c9a3401d8006004c00e8029819a0014579401d802600a4017801c8053000c009805d007e0b14112916724b2042c014804f000a000c15d8b6716d600e428b80628053000c3218013007e101403282bb000a00a2032c01300650176001803300ba0b14112925900a6042c5b48b6716d608c490a808b1122492c39a8add03d2018e06e8ac480bb000c6b78b09010e35ca00ec003003a00fc02cc04f000a015e00182bb00ab2d9c58d8495050e020200ec003006600740298b6916a200ac11894610b8e2b72029c003000900ae0018b6916ce2c6c5a8802b04620a1c34683bd05d500760018d6f161234aca84868d052e007201cc003058a2b745a8803927b1013e0018334807f000c69e800305764d7458440398116492a01bc00300ca35ba019c003165a001469e402f805e000c0028b670aaa2c6a017c0031ade15546954013805e11140094017a8662b72009c0030026005c019826519f100ce00b8033092a004c15f836a8067000c00b801304ca2d42017c0030026005c15f8495005e00cc5b3402f800612540098017057e00dc1b5802e806f000c55a8b6a80670dac687403180062012014c00316a22dac5b3847b0d4d005e009802900062cb400194d10006005c66940298006334c59680ad1c124e84706401988fa1a9a00bc11b2415004e00180290032005c0098d110062343c1a98299251e02841bd8ced09e616042d18c250126143c1f48cc101722e62018c003005f2ad4689402980060064579401da65e4f1200cc00300260adc00e801300320adc9ae40198006005c009822f16d61b6c55a8b6705324a3c050837b0cc6168c09a8add00322c6c073869704fe05da00cc00315ba02e410981191589005e0018019002e344200ed35d16d10066009801700060adc579849505b245e43e487cb0f9e02a4053917522e21d4407980e31a261c0c34a868f08420eec0018d0d1a2645c457992c30b9a0d443cf82b7003a00642228cf8803b000c4b88c250226075c0dd401980061b6c4058971035a50cc67683dd08f2030c063942d081e03c41198052802f004c00b800309260adc1b584bf16c9005e00982b7092a0dac00ac00316d5004e00580170006382c5968cd328aa1dd44478013002a12b200bc0030016382c6f38b2d19a65154244876f0eea1e7c4478013002a4ba4042858118ba0af49b6401580061c2490a8e088027000c9628e06801b000c01e8b2c8017000c70640078bc600da000d259000211a2001c00b286605340058007000611d42398477001a40a40098d9f1b52360400a866505a205c46924015829a0034814800308ea360423b8da90016136430187ed1b4e0b64a3782b71a49004e003800d000611dc23a80130016067c16482cf2a52176402c8015002e083401c91cd22e61f240a981e91fa6040c6ac81390ebe355a00bc003001a002c009847708ea053400e8e5d07ca180c3f68e611fa604146ac40158026002c003800302ba46542d38046801b000c23a800b029a004c13a81b70b4e37bc0068dab2766028c8ba8e630f9251bc2788d5a801b011c0054003829a1234009800b033e0b2404d81d9002e1b6c81484111016000c2f5820d002a0064006802f00621ca480c8e75094200a42e585090d1e02940538821040a45d415494ad01c610843e185730196)))) (q (q (ReplayFast.packedGroup 6 0x1ccc72c83d700220c7c71840138006334c70491571b0d003e002800f0002006c118800308c6027404c8025064e022c0098d6f1caa00447e940138006022c04e809908c6009419380130f9200440aa8e588027000c0f4951b019a35cc5d680ad006a3efa008c0030f921f3c0aa87511a2602b4a2d80c4801f000c00280010036334c6f3821f1c1a190ca2a876f087237cc23c843d1bb20f5c02d40058006000400d8b09165a2d9c146800516d2102474c847d16a214945a24005800650cc0028b448017000c21e86c10a6a2ce2002c003165a2c245b3828d15e60adc46680010036087c5b582d70c861f243e5917522e2115c21c880b266a2ce45a880af075e035427040018006002c00280030016004c00080ef00c50006001800b000a000c005800f00ba00040098b2d16ce004411293b129622b1427c8b508003000c007800b058a004c0cf800100b2017200cc00307f1004600180571659003e005822f00261b8c36e82310066003c00882252762179a008c00300161b8c02986dd001e2b7415c8054801f002c029822f00263f24017802a8017000c0058013001e00640088003083e00fc6b88d731a7a125400e8c3b294e4efc3e480391aa50076001899703b209a41d08d528033002c00c80031a56039c24a8d6f0d1a34f4a84853a8033000c0058d3d0006002c6b780191876529c3e49171242a35ca00cc0130096003e001800b001e00466958003205235ca007c003001634f40078b09002635cc1be802900a230ea007c00300160d44584400b8006004c005800f002200740118019004e09a415f8495038e312ca5387cb22f6482c2228dac804f000c15f81d9092a071c4db8da30742371200cc0030031008e00e800f0016000c58d82bf06510076009800f00160074011841f092a009ca5387c90f9645d48bd80f52416029400182cf0bc60fb401c83c91cee110c41c91f0804f000c1348c991fa600e43e4402380260044007801d0016012c222800300464efc1328e3e8047000c63a8c7f08fa07ba00ec0030022003c00586e3003a0df40018b6528662b740118653088a2d42011c59120e21184441401d8006003c00586e306fa000c0098b65168a14544418735019e2b140fb80bb294e2b72008c003001e002c15f80112a120b543e491710652000c6e092151b8900460018013003a008c134800f00161b8c20f80110c9a092c64a8443092a529c3e483ed020e3a82008c003002600740118269001e002c37180270062010c2a1870f01b200446058e73021a1914859401180062ad46078e770022110c71840318006325455a8c98804f000c5b3828d092a2dac34492b48047000c00e800f00161b8c011864d0496395401393bf1929009e001909100260b3c164820d27b23a8403b815122e5008e0018023003a003c00586e30026009c01880430a86011472a8be90022387c001800f001603642218e3e808b10d49444043841e0514387911903224df431e85570ced00c600182bf192a31d4146847d22a5009e0018013059e0074007800b057e0b240cf85d9004e150c8a9847d1caa2ad472c4027aa46051419780fa8047000c00582bf16ce2d14326847d00061a9c5b5401d801e002c00e801780061b8c38a803d16ce2d9422c8016803b000c3718715007a2d945b38b450a2a21dc8b88003242a2daa007c01d0026003c01180031b0e0874706800300fa09b412181370ab90076001801300162cb4007801d18ba008c0138de71c1a124c20f803110ee00e616791710e061a04a8a864905c2121c1f6876123d6068418381068063000c00792810015009e013887f2511009e00180930b361e8403a85b1179d008e0018b2d0032002a00ec003001e002c009801d04d238346f3847d0046361ca6982bf0071008e009800b009600760018b2d00331b8c1be400f80062cb400582bf0dc6004c704864d001e383438786890032317400e8de70d4e4e1423d888b1be61e3c39784431bb2023c35d8bcf0a56083ca0a401d88fa147a00cc00304d200646f34011811e01343c98870801f1c54006400b8006004c00e800b0062003c5b4837d0022043c6e140118006012c64b85b1181a0a2c7e987c90022043408c8493083e42cc0a78447020d00460019193025e04b41d184b70022111c0be839f1c5d003e018800b003a004c011800f026a01240138353251e02842c08549008a000c0218c4b1b462ef404983e8808b15240a040278006012415b8493038e26dc6258dbf294e45e43e487cb0152029c8ba91710f3e52b49c292c301c61a5434785cd0226111c0018dbf004e368c6ca83e300d208c41cd8246804f024c2c981ba801f000c00e8013027a002c0188023009200f4a1982b70926107c0e38dbf1b4645e41ee82d9014a1f243e7917522e21fbc39894ad270a4b0c0ca84250b96009c0228bbd001e111c2a340458416064a013c013027a122416e841f008a082c101869b0292009a024c003021e2c6a011c00b00620adc00e80130296004c24480230039011602281328087000c34b833d024e090c09b820f031900c600180311b0e40a400540318006382c005801d002600a409a8031007f02840a9869f04f100c60098003005231745968e07007a0b3c289879d10aa00c410c8bcf021a010c6f3803f1f7e40ec34080b702bd00fe05281a50776043403a900d0b02) (q (ReplayFast.packedGroup 5 0xc9485a92c7212e1bc413d805e8027000c6ec8c691a9604645ed40118c22096413793070ad1003600280090426000400d84390462002c1668011001a190c13794990bfe50a41e48431255e09e47e88012801b001400482130002006c21c843d072604d4118800b091217ac008800d0b6650a401540118006001400482130462022c000801b087210f41c9800b09121ab41f690b50082376459c802700490026387800b0012187c000801b000a10e430c8623041e10f42448231072609bc321800d8116487ca148003001a00a400f8031019a35cc0bd8c3a801b000c006801f004a004467c863f19d90096001801119c1007e0018df319a637646f380ad07ae0f0a006c003161223345968b6715ba2ce45798b6b168a14bc08a80db0686492c05786870d0602c42c481128013002c000801b087a10e40028009076e006c003800d0326187430881b50e1e000ca8485eb04de190c0124009801617ac000801b087a10e40028499001a062c0c9851b0c3a1844302801f040e158c0048231072609bca1486430057000c0128027005200bc01880cd0056354a018c003051a0adc68794651d4100be0018cd31bce00ae05683d7208500a60018b09165a0a345b34027800637646a5828d1c59009600192bf213a43948708fdb067e0f9a00fd0bf00c20582006c1350e1d002e0018001003610e40028713001a00f45848b6715ba2d445b2828d0c9e529c841800a803b000c87390a320ae149c11a8d3c8033000c6058c0f0d162ef2009c0031816303c5de8bad0a462fd2002c001003610fc002400f800603ac00f8bda800b000c007870f000a000400d80130032012ca8480178872092c93b40138006003c0028b0916ce2da45b58497002609a40258b45163611f43a140138006003c5b48b0916ce2cb400b84d11689003e0098003001d004e001801316122d9c1468005043e2dac3218497003a09f4025810b0b1a2c6a00ec003000a2dac24b821f0c862d9c000801b0e262d94974843d0b762ce402385350d7a2c6a009c003165a003e00280010036067c16480b506a2087c10685b504fa178c99080c909f61a6c21c867b0c7a0442002c005001e00648188003000a003c009801d019a343c67684d11a2100760018005001e004c38780190002006c056801d0a4e084421c80238006151200ec00301b629f46b98ea31d42112c20440138006334c69e8e0b1bce382470682bf0c9a11f48409454801f50cc007800100360014164821f0c86004c00183510b6a542400e80ad05b6036c53e87c90f9635cc6e287b1056e0874120808b0021007600180cd1a1e344c1338cc08023000c05682db01b6) (ReplayFast.packedGroup 4 0x6c21e8439000a1224166823107264bb497484ad02d2025c98385fd0c2600b490c800d04b615e2006d429001a0c0c014400d8006449489783031fee0cfc59c40098006001c000801b087a10e400485c904960034177800304961724002800fa276419c03682351a7a357401b8d70801b44ec013914b22c20d048054009800e002c000801b087a10e400286dd09120b34118813507264bb497484ad012e4c1c02f802d07fe18f4004800d0022186c8e8800e8023004c020842f0bc60eac03c834e801b0064109801d1fb6286400940098116064c107861b001203ac0134009800603ac6ec80251671001e001800b0002006c21e84390012006400391b30022172412590ec800f1c3c00486ad0016000400d843d087200142448231026a0e4c006808b003e186430686230816190c00340198006149c7048d3d051e2f3a003c00700060064293802f004d0066001802b073e0d0c218842f077200bc16d87c90f961f3c3e6879f0f621e44397803100661f9c0d98c0b003214ba019c2cf233a04dc019806f02fe3fbc7f5403380062e1c6078bad057a1b6c37981b102e900c60018b0916ce0134562402f800631745968d3d179e379c08683d700d100ae0018c691a962f6c70f810d02e601a41bc90aa803f1ab40098041085e10b421885e30772))) (q (ReplayFast.packedGroup 3 0x14011828700a6007a002c005004e0894029800d002a0a4400782c501ba4ec492c8011003a042c15c94a7032e06e492584970f92160404584bf0c4a0784118801b030606142e5870f0c4d009e0278006804b0b3c351830e8007000c26540238006542200fc003163500760018af28037000c5b2401980062cb200bc0031689004e0018b508023000c56e400f80062b12006c00316cd002e0018b688013000c59c40078002006c21f800580060014000801b0872002c0038009001a1724125801105de003a008c0030872092c2e4843d0022009c8a5900b067e456c31080228023000c00b400d80060024003800b0002) (q (ReplayFast.packedGroup 2 0x16003800d001608c404580030076004c16292590216003c00080050032007492580112866071421e80170aca43841788008801b00040078019000a003474c84390025000e000843f0005003e21f800180020082004c00900a6001a001c003002a001400c917f270900160028023001e014c006400f804e) (ReplayFast.packedGroup 1 0xe014c00382c50006089400093870956511c006800b0cbe0014167802503b9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39397 : (runProg 6 (evenMask 217) (s39397,get4 s39397 0) p39397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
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
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h31 h64 h76 h78 h80 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39397 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R Z6857 u68 68),(R u1 Z3 1)⟩,⟨Z1196,(R (R Z4552 u96 96) u127 127),Z1196,Z1196⟩,⟨(R u109 Z2122 109),Z5404,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,(R Z5740 u96 96),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R Z7362 u75 75),(R u65 Z221 65)⟩,⟨Z1415,(R Z4695 u112 112),Z1415,Z1415⟩,⟨(R u109 Z2361 109),Z5490,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2999,(R Z5851 u127 127),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4276,(R Z7661 u24 24),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,(R Z4828 u72 72),Z1737,Z1737⟩,⟨(R u49 Z2576 49),(R Z5571 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6196 u74 74),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z1015 u24 24),Z4413,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1943,Z5318,Z1943,Z1943⟩,⟨Z2734,(R Z5654 u96 96),Z2734,Z2734⟩,⟨Z3496,Z6572,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,(R Z7030 u64 64),(R u65 Z27 65)⟩,⟨(R u29 Z1261 29),Z4594,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2205,Z5424,Z2205,Z2205⟩,⟨Z2885,Z5757,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z293 78),(R Z3990 u72 72),(R Z7504 u24 24),(R u78 Z293 78)⟩,⟨(R u93 Z1484 93),(R Z4718 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5508 u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3035,(R (R Z5867 u112 112) u127 127),Z3035,Z3035⟩⟩,⟨⟨Z921,(R Z4311 u127 127),(R Z7691 u92 92),Z921⟩,⟨(R u103 Z1797 103),(R Z4847 u72 72),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2614 113),(R Z5587 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3323,(R Z6280 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R u93 Z1076 93),Z4460,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,Z5340,Z1972,Z1972⟩,⟨Z2757,Z5674,Z2757,Z2757⟩,⟨Z3531,Z6668,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R (R Z7107 u24 24) u92 92),(R u1 Z45 1)⟩,⟨Z1329,Z4615,Z1329,Z1329⟩,⟨(R u108 Z2282 108),(R Z5442 u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2942,Z5798,Z2942,Z2942⟩⟩,⟨⟨Z366,(R Z4023 u72 72),Z7544,Z366⟩,⟨(R u29 Z1509 29),(R Z4792 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),(R Z5527 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6000 u68 68),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z960,(R Z4351 u112 112),(R Z7740 u64 64),Z960⟩,⟨Z1834,(R Z4869 u72 72),Z1834,Z1834⟩,⟨Z2651,(R Z5605 u96 96),Z2651,Z2651⟩,⟨Z3359,Z6432,Z3359,Z3359⟩⟩,⟨⟨Z1122,Z4501,Z1122,Z1122⟩,⟨(R u103 Z2022 103),Z5360,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2782,(R Z5699 u112 112),Z2782,Z2782⟩,⟨Z3591,(R (R Z6770 u68 68) u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R Z7249 u74 74),(R u65 Z126 65)⟩,⟨Z1375,(R Z4671 u127 127),Z1375,Z1375⟩,⟨(R u109 Z2316 109),(R Z5461 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2982,Z5814,Z2982,Z2982⟩⟩,⟨⟨(R u15 Z524 15),(R Z4040 u72 72),(R (R Z7633 u24 24) u92 92),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4810 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R Z5546 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6084,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z988,(R Z4380 u96 96),(R Z7841 u64 64),Z988⟩,⟨Z1871,(R Z4892 u72 72),Z1871,Z1871⟩,⟨Z2674,Z5635,Z2674,Z2674⟩,⟨Z3420,(R Z6500 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R (R Z1170 u24 24) u31 31),(R Z4532 u96 96),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2048,Z5380,Z2048,Z2048⟩,⟨Z2820,(R (R Z5716 u96 96) u127 127),Z2820,Z2820⟩,⟨Z3641,(R (R Z6821 u24 24) u68 68),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3707,(R Z6876 u68 68),(R u1 Z10 1)⟩,⟨Z1200,Z4567,Z1200,Z1200⟩,⟨Z2154,(R Z5408 u112 112),Z2154,Z2154⟩,⟨Z2873,(R (R Z5744 u96 96) u112 112),Z2873,Z2873⟩⟩,⟨⟨(R Z244 u77 77),Z3882,(R (R Z7369 u64 64) u75 75),(R Z244 u77 77)⟩,⟨Z1422,(R Z4699 u112 112),Z1422,Z1422⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5494 u112 112),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3005,(R Z5855 u112 112),Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4288,(R Z7674 u24 24),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R (R Z4833 u72 72) u112 112),Z1755,Z1755⟩,⟨(R u49 Z2586 49),Z5575,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3301,(R Z6216 u74 74),Z3301,Z3301⟩⟩,⟨⟨Z1028,Z4421,Z1028,Z1028⟩,⟨Z1948,Z5324,Z1948,Z1948⟩,⟨Z2744,(R Z5659 u96 96),Z2744,Z2744⟩,⟨Z3503,Z6592,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R (R Z7057 u75 75) u92 92),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),Z4599,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u44 44),Z5428,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2889,Z5776,Z2889,Z2889⟩⟩,⟨⟨(R u15 Z305 15),(R Z3998 u72 72),(R (R Z7511 u24 24) u64 64),(R u15 Z305 15)⟩,⟨(R u93 Z1489 93),(R Z4726 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),Z5514,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3048 u127 127),(R Z5871 u127 127),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z926,Z4324,(R Z7702 u92 92),Z926⟩,⟨(R u103 Z1810 103),(R (R Z4852 u72 72) u96 96),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2626,Z5592,Z2626,Z2626⟩,⟨Z3328,Z6352,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4470 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1976,Z5345,Z1976,Z1976⟩,⟨Z2768,Z5678,Z2768,Z2768⟩,⟨Z3542,Z6684,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R Z7126 u92 92),(R u65 Z71 65)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4620 u127 127),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R (R u108 Z2289 108) u112 112),Z5448,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z2957,(R Z5802 u112 112),Z2957,Z2957⟩⟩,⟨⟨Z406,(R Z4027 u72 72),Z7559,Z406⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z4796 u72 72),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2515 113),(R Z5531 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3083,(R Z6020 u68 68),Z3083,Z3083⟩⟩,⟨⟨Z969,Z4360,Z7761,Z969⟩,⟨(R Z1843 u44 44),(R Z4873 u72 72),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2659,Z5611,Z2659,Z2659⟩,⟨Z3385,(R Z6448 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z1137,(R Z4510 u127 127),Z1137,Z1137⟩,⟨(R u103 Z2026 103),(R Z5364 u96 96),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2786,Z5703,Z2786,Z2786⟩,⟨Z3614,(R Z6798 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z147,Z3855,(R Z7311 u75 75),Z147⟩,⟨(R Z1383 u31 31),(R Z4675 u112 112),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2322 109),(R Z5468 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2987,Z5839,Z2987,Z2987⟩⟩,⟨⟨(R Z536 u12 12),(R Z4044 u72 72),(R (R Z7638 u24 24) u92 92),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4814 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2548,Z5552,Z2548,Z2548⟩,⟨(R Z3180 u64 64),Z6115,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z993,Z4388,(R Z7848 u64 64),Z993⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z4896 u72 72) u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2678,Z5641,Z2678,Z2678⟩,⟨Z3428,(R Z6520 u92 92),Z3428,Z3428⟩⟩,⟨⟨Z1177,(R (R Z4536 u96 96) u112 112),Z1177,Z1177⟩,⟨(R Z2053 u39 39),(R Z5385 u112 112),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2835 u127 127),(R Z5721 u96 96),(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3647,(R (R (R Z6828 u24 24) u64 64) u68 68),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z6961,(R u65 Z19 65)⟩,⟨Z1240,Z4576,Z1240,Z1240⟩,⟨(R Z2159 u44 44),Z5412,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2877,(R Z5748 u96 96),Z2877,Z2877⟩⟩,⟨⟨Z260,Z3886,(R Z7390 u75 75),Z260⟩,⟨Z1431,(R Z4704 u112 112),Z1431,Z1431⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z5498 u127 127),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3012,(R Z5859 u127 127),Z3012,Z3012⟩⟩,⟨⟨Z898,(R Z4295 u112 112),(R Z7680 u24 24),Z898⟩,⟨Z1762,(R (R Z4837 u72 72) u127 127),Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R Z5579 u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R Z6232 u64 64) u74 74),(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R (R Z3314 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4434,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1954,(R Z5329 u96 96),Z1954,Z1954⟩,⟨Z2749,Z5663,Z2749,Z2749⟩,⟨Z3512,Z6612,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R Z7062 u75 75),(R u1 Z36 1)⟩,⟨Z1310,(R Z4604 u112 112),Z1310,Z1310⟩,⟨(R u108 Z2223 108),(R Z5432 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2893,(R (R Z5782 u112 112) u127 127),Z2893,Z2893⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4007 u72 72) u96 96),(R Z7517 u92 92),(R u15 Z317 15)⟩,⟨(R u93 Z1495 93),(R Z4732 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2500 49),Z5518,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3052,(R (R Z5964 u68 68) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z932,Z4332,(R Z7718 u92 92),Z932⟩,⟨Z1819,(R (R Z4856 u72 72) u96 96),Z1819,Z1819⟩,⟨Z2642,Z5596,Z2642,Z2642⟩,⟨Z3335,Z6392,Z3335,Z3335⟩⟩,⟨⟨Z1102,Z4479,Z1102,Z1102⟩,⟨(R u103 Z2010 103),Z5350,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2773,Z5690,Z2773,Z2773⟩,⟨Z3564,(R Z6700 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R (R Z7180 u74 74) u75 75),(R u1 Z91 1)⟩,⟨(R Z1358 u74 74),(R Z4656 u112 112),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2302 45),Z5452,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2964,(R Z5806 u127 127),Z2964,Z2964⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),(R (R Z4031 u72 72) u112 112),(R Z7572 u24 24),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z4801 u72 72),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u113 Z2519 113),(R Z5536 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u108 Z3090 108),(R Z6036 u74 74),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z979,(R Z4366 u127 127),(R Z7786 u64 64),Z979⟩,⟨(R u108 Z1849 108),(R (R Z4884 u72 72) u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2663,Z5619,Z2663,Z2663⟩,⟨Z3395,(R Z6464 u24 24),Z3395,Z3395⟩⟩,⟨⟨Z1144,(R Z4517 u96 96),Z1144,Z1144⟩,⟨Z2030,(R Z5370 u96 96),Z2030,Z2030⟩,⟨Z2796,(R Z5707 u127 127),Z2796,Z2796⟩,⟨Z3618,(R (R Z6806 u24 24) u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3864,(R Z7324 u75 75),(R Z162 u12 12)⟩,⟨Z1404,Z4685,Z1404,Z1404⟩,⟨Z2329,Z5474,Z2329,Z2329⟩,⟨Z2991,(R Z5843 u112 112),Z2991,Z2991⟩⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R Z4048 u72 72) u127 127),(R (R (R Z7642 u24 24) u64 64) u92 92),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨Z1723,(R Z4820 u72 72),Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z5556,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3195,Z6148,Z3195,Z3195⟩⟩,⟨⟨Z1003,(R Z4401 u112 112),Z1003,Z1003⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4900 u72 72) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2688 49),(R Z5645 u112 112),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3463,Z6536,Z3463,Z3463⟩⟩,⟨⟨Z1182,(R Z4541 u96 96),Z1182,Z1182⟩,⟨Z2068,(R Z5389 u127 127),Z2068,Z2068⟩,⟨Z2846,(R Z5732 u96 96),Z2846,Z2846⟩,⟨Z3663,(R (R Z6833 u68 68) u92 92),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R Z6991 u64 64) u92 92),(R u65 Z23 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z4585 u127 127),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u108 Z2173 108),Z5418,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2881,(R (R Z5752 u96 96) u127 127),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z281 78),(R Z3954 u112 112),Z7495,(R u78 Z281 78)⟩,⟨(R u29 Z1470 29),(R (R Z4708 u112 112) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5502 u112 112) u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3023,(R Z5863 u112 112),Z3023,Z3023⟩⟩,⟨⟨Z904,Z4304,(R (R Z7686 u24 24) u64 64),Z904⟩,⟨(R Z1788 u39 39),(R Z4843 u72 72),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),(R Z5583 u127 127),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3318,(R Z6256 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4450 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1963,(R Z5335 u112 112),Z1963,Z1963⟩,⟨Z2753,Z5669,Z2753,Z2753⟩,⟨Z3524,(R Z6628 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R Z7066 u75 75),(R u1 Z40 1)⟩,⟨Z1323,Z4608,Z1323,Z1323⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5437,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u113 Z2921 113),(R Z5787 u127 127),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4014 u72 72),Z7540,(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1502 29),(R Z4787 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),Z5522,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3067,(R (R Z5984 u24 24) u68 68),Z3067,Z3067⟩⟩,⟨⟨Z941,Z4346,(R (R Z7729 u64 64) u92 92),Z941⟩,⟨Z1825,(R (R Z4863 u72 72) u112 112),Z1825,Z1825⟩,⟨Z2647,(R Z5601 u96 96),Z2647,Z2647⟩,⟨Z3351,Z6412,Z3351,Z3351⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4494 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2016 103),Z5356,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2777,Z5694,Z2777,Z2777⟩,⟨Z3582,(R (R Z6732 u68 68) u75 75),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R (R Z7234 u24 24) u74 74),(R u1 Z101 1)⟩,⟨Z1368,Z4664,Z1368,Z1368⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5457 u96 96),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2973,(R (R Z5810 u112 112) u127 127),Z2973,Z2973⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4036 u72 72),(R (R Z7587 u64 64) u92 92),(R (R Z481 u12 12) u14 14)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R Z4806 u72 72),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2524 49),(R Z5540 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6064,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z983,Z4370,(R Z7811 u64 64),Z983⟩,⟨Z1856,(R (R Z4888 u72 72) u127 127),Z1856,Z1856⟩,⟨Z2669,Z5623,Z2669,Z2669⟩,⟨Z3413,(R Z6484 u24 24),Z3413,Z3413⟩⟩,⟨⟨Z1148,(R Z4528 u96 96),Z1148,Z1148⟩,⟨Z2044,Z5375,Z2044,Z2044⟩,⟨(R Z2812 u39 39),(R (R Z5712 u96 96) u112 112),(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3633,(R (R Z6817 u64 64) u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3874,(R (R (R Z7342 u24 24) u64 64) u75 75),(R Z166 u12 12)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z4691 u127 127),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2334 45),Z5479,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2995,Z5847,Z2995,Z2995⟩⟩,⟨⟨Z830,Z4266,(R (R Z7651 u24 24) u64 64),Z830⟩,⟨Z1731,(R Z4824 u72 72),Z1731,Z1731⟩,⟨(R u113 Z2556 113),(R Z5567 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3206,(R Z6180 u74 74),Z3206,Z3206⟩⟩,⟨⟨(R Z1010 u24 24),Z4406,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1936,Z5314,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z5650,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3488,Z6556,Z3488,Z3488⟩⟩,⟨⟨Z1191,(R Z4545 u96 96),Z1191,Z1191⟩,⟨(R u109 Z2110 109),Z5400,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z5736 u96 96),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3671,(R Z6840 u68 68),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R (R Z6862 u64 64) u68 68),(R u1 Z4 1)⟩,⟨Z1197,Z4556,Z1197,Z1197⟩,⟨Z2133,Z5405,Z2133,Z2133⟩,⟨Z2870,(R Z5741 u96 96),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R Z7364 u75 75),(R u65 Z226 65)⟩,⟨Z1417,(R Z4696 u112 112),Z1417,Z1417⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5491,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3000,(R Z5852 u127 127),Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4277,(R Z7665 u24 24),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,(R Z4829 u72 72),Z1749,Z1749⟩,⟨(R u49 Z2577 49),(R Z5572 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6200 u74 74),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z1016,Z4414,Z1016,Z1016⟩,⟨Z1945,Z5320,Z1945,Z1945⟩,⟨Z2736,(R Z5656 u96 96),Z2736,Z2736⟩,⟨Z3498,Z6580,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R Z7054 u75 75),(R u65 Z28 65)⟩,⟨Z1278,Z4595,Z1278,Z1278⟩,⟨Z2208,Z5425,Z2208,Z2208⟩,⟨Z2886,(R Z5760 u127 127),Z2886,Z2886⟩⟩,⟨⟨(R Z296 u72 72),(R Z3991 u72 72),(R Z7506 u24 24),(R Z296 u72 72)⟩,⟨(R u93 Z1485 93),(R Z4719 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5510 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3045,(R (R Z5868 u112 112) u127 127),Z3045,Z3045⟩⟩,⟨⟨Z922,(R Z4312 u127 127),(R Z7694 u92 92),Z922⟩,⟨(R u103 Z1798 103),(R (R Z4848 u72 72) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2615 113),Z5588,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3325,(R Z6284 u75 75),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4466 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,(R Z5341 u96 96),Z1973,Z1973⟩,⟨Z2762,(R Z5675 u112 112),Z2762,Z2762⟩,⟨Z3533,(R Z6672 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z61,Z3800,(R Z7110 u24 24),Z61⟩,⟨Z1330,Z4616,Z1330,Z1330⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5443 u96 96),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2946,Z5799,Z2946,Z2946⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4024 u72 72),(R Z7545 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1531 93),(R Z4793 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z5528,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3079,(R Z6008 u68 68),Z3079,Z3079⟩⟩,⟨⟨Z962,(R Z4352 u112 112),Z7742,Z962⟩,⟨Z1837,(R Z4870 u72 72),Z1837,Z1837⟩,⟨Z2652,(R Z5606 u96 96),Z2652,Z2652⟩,⟨Z3373,Z6436,Z3373,Z3373⟩⟩,⟨⟨Z1127,Z4504,Z1127,Z1127⟩,⟨(R u103 Z2023 103),Z5361,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2783,(R Z5700 u112 112),Z2783,Z2783⟩,⟨Z3595,(R Z6793 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R (R Z7271 u64 64) u74 74),(R u65 Z127 65)⟩,⟨Z1376,(R Z4672 u127 127),Z1376,Z1376⟩,⟨(R u109 Z2318 109),(R Z5462 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2983,(R Z5815 u127 127),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z525 15),(R Z4041 u72 72),(R (R Z7634 u24 24) u92 92),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4811 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z5548,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3158,Z6092,Z3158,Z3158⟩⟩,⟨⟨Z989,Z4384,(R Z7842 u64 64),Z989⟩,⟨(R u45 Z1879 45),(R (R Z4893 u72 72) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2675,(R Z5637 u127 127),Z2675,Z2675⟩,⟨Z3422,(R Z6504 u92 92),Z3422,Z3422⟩⟩,⟨⟨(R (R Z1172 u24 24) u31 31),(R (R Z4533 u96 96) u112 112),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2049,(R Z5381 u127 127),Z2049,Z2049⟩,⟨(R u103 Z2823 103),(R Z5718 u96 96),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3642,(R (R Z6823 u24 24) u68 68),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R (R Z6882 u64 64) u68 68),(R u1 Z11 1)⟩,⟨Z1228,Z4568,Z1228,Z1228⟩,⟨Z2156,(R Z5409 u112 112),Z2156,Z2156⟩,⟨Z2874,(R (R Z5745 u96 96) u112 112),Z2874,Z2874⟩⟩,⟨⟨Z247,Z3883,(R Z7371 u75 75),Z247⟩,⟨Z1424,(R Z4700 u112 112),Z1424,Z1424⟩,⟨Z2382,Z5495,Z2382,Z2382⟩,⟨Z3006,(R (R Z5856 u112 112) u127 127),Z3006,Z3006⟩⟩,⟨⟨Z883,Z4290,(R Z7675 u24 24),Z883⟩,⟨Z1759,(R Z4834 u72 72),Z1759,Z1759⟩,⟨(R u49 Z2587 49),(R Z5576 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R Z3311 u112 112) u127 127),(R Z6220 u74 74),(R (R Z3311 u112 112) u127 127),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4422,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1949,Z5325,Z1949,Z1949⟩,⟨Z2746,(R Z5660 u96 96),Z2746,Z2746⟩,⟨Z3505,Z6596,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7058 u75 75),(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),Z4600,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2212 u44 44),Z5429,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2890,(R Z5778 u127 127),Z2890,Z2890⟩⟩,⟨⟨Z306,(R Z4002 u72 72),(R Z7512 u92 92),Z306⟩,⟨(R u93 Z1490 93),(R Z4728 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2495 49),Z5515,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3049,(R Z5872 u127 127),Z3049,Z3049⟩⟩,⟨⟨Z927,(R Z4326 u96 96),(R (R Z7704 u64 64) u92 92),Z927⟩,⟨Z1811,(R (R Z4853 u72 72) u96 96),Z1811,Z1811⟩,⟨Z2628,(R Z5593 u112 112),Z2628,Z2628⟩,⟨Z3331,(R Z6356 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z1091,(R Z4472 u96 96),Z1091,Z1091⟩,⟨(R u103 Z2004 103),Z5346,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2769,(R Z5679 u127 127),Z2769,Z2769⟩,⟨Z3555,(R Z6688 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,Z3820,(R (R Z7127 u64 64) u92 92),Z88⟩,⟨(R Z1355 u92 92),Z4651,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2297 45),(R Z5449 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2958,Z5803,Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),(R Z4028 u72 72),(R Z7565 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),(R Z4797 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),(R Z5532 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u108 Z3084 108),(R Z6024 u68 68),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z970,Z4362,(R Z7767 u64 64),Z970⟩,⟨Z1845,(R Z4874 u72 72),Z1845,Z1845⟩,⟨Z2660,(R Z5612 u112 112),Z2660,Z2660⟩,⟨Z3390,(R (R Z6452 u24 24) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z1140,(R Z4512 u127 127),Z1140,Z1140⟩,⟨(R u103 Z2027 103),(R Z5366 u96 96),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2787,(R Z5704 u127 127),Z2787,Z2787⟩,⟨Z3615,(R Z6800 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z148,Z3857,(R Z7312 u75 75),Z148⟩,⟨(R Z1385 u31 31),(R Z4676 u112 112),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2323 109),Z5470,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2988,Z5840,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4045 u72 72) u127 127),(R (R Z7639 u24 24) u92 92),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4815 u72 72) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z5553,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3181 u64 64),Z6120,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z997,Z4393,(R Z7852 u64 64),Z997⟩,⟨(R u109 Z1905 109),(R (R (R Z4897 u72 72) u112 112) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2679,(R Z5642 u127 127),Z2679,Z2679⟩,⟨Z3430,(R Z6524 u92 92),Z3430,Z3430⟩⟩,⟨⟨Z1179,(R Z4537 u96 96),Z1179,Z1179⟩,⟨(R u103 Z2057 103),Z5386,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2840,(R Z5722 u96 96),Z2840,Z2840⟩,⟨Z3649,(R (R Z6829 u68 68) u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z6966,(R u65 Z20 65)⟩,⟨(R (R Z1248 u72 72) u96 96),Z4580,(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R Z2160 u44 44),Z5415,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2878,(R (R Z5749 u96 96) u127 127),Z2878,Z2878⟩⟩,⟨⟨Z263,(R Z3894 u72 72),(R Z7489 u24 24),Z263⟩,⟨(R Z1437 u12 12),(R (R Z4705 u112 112) u127 127),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2394 45),(R Z5499 u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3015,Z5860,Z3015,Z3015⟩⟩,⟨⟨Z900,(R Z4296 u112 112),(R (R Z7681 u24 24) u64 64),Z900⟩,⟨Z1763,(R (R Z4838 u72 72) u96 96),Z1763,Z1763⟩,⟨(R u49 Z2591 49),(R (R Z5580 u112 112) u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u127 127),(R Z6244 u75 75),(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R (R Z3315 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4435,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1957,Z5330,Z1957,Z1957⟩,⟨Z2750,Z5666,Z2750,Z2750⟩,⟨Z3515,Z6616,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R Z7063 u75 75),(R u1 Z37 1)⟩,⟨Z1317,Z4605,Z1317,Z1317⟩,⟨(R Z2241 u75 75),Z5433,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u49 Z2895 49),Z5783,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4008 u72 72) u96 96),(R (R Z7521 u64 64) u92 92),(R Z323 u39 39)⟩,⟨(R u93 Z1497 93),(R Z4784 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2502 49),Z5519,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3054,(R (R Z5968 u68 68) u75 75),Z3054,Z3054⟩⟩,⟨⟨Z933,Z4333,(R (R Z7722 u64 64) u92 92),Z933⟩,⟨Z1821,(R (R Z4857 u72 72) u96 96),Z1821,Z1821⟩,⟨Z2644,(R Z5597 u127 127),Z2644,Z2644⟩,⟨Z3337,(R Z6400 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z1105,Z4488,Z1105,Z1105⟩,⟨(R u103 Z2011 103),(R Z5351 u127 127),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2774,Z5691,Z2774,Z2774⟩,⟨Z3574,Z6704,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R Z7207 u74 74),(R u1 Z92 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4659,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2303 45),(R Z5453 u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2965,(R Z5807 u112 112),Z2965,Z2965⟩⟩,⟨⟨Z469,(R (R Z4032 u72 72) u112 112),(R (R Z7577 u24 24) u64 64),Z469⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z4802 u72 72) u96 96),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2521 113),(R (R Z5537 u96 96) u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u108 Z3092 108),Z6052,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z980,(R Z4367 u127 127),Z7789,Z980⟩,⟨Z1850,(R Z4885 u72 72),Z1850,Z1850⟩,⟨Z2664,(R Z5620 u112 112),Z2664,Z2664⟩,⟨Z3397,(R Z6472 u24 24),Z3397,Z3397⟩⟩,⟨⟨Z1145,(R Z4518 u96 96),Z1145,Z1145⟩,⟨Z2041,(R Z5371 u96 96),Z2041,Z2041⟩,⟨Z2802,(R Z5708 u96 96),Z2802,Z2802⟩,⟨Z3619,(R (R Z6807 u68 68) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R (R Z7333 u24 24) u75 75),(R Z163 u12 12)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4686,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2330 45),Z5475,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2992,(R Z5844 u112 112),Z2992,Z2992⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31),Z4253,(R Z7643 u24 24),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31)⟩,⟨Z1727,(R (R Z4821 u72 72) u112 112),Z1727,Z1727⟩,⟨(R u113 Z2553 113),Z5557,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3196,Z6152,Z3196,Z3196⟩⟩,⟨⟨Z1004,(R Z4402 u112 112),Z1004,Z1004⟩,⟨(R u109 Z1917 109),(R Z4901 u72 72),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2693 49),(R (R Z5646 u112 112) u127 127),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3464,Z6540,Z3464,Z3464⟩⟩,⟨⟨Z1183,(R Z4542 u96 96),Z1183,Z1183⟩,⟨(R (R Z2082 u72 72) u112 112),Z5397,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2852,(R (R Z5733 u96 96) u112 112),Z2852,Z2852⟩,⟨Z3665,(R (R Z6834 u68 68) u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R Z7015 u64 64),(R u65 Z24 65)⟩,⟨Z1254,(R Z4587 u127 127),Z1254,Z1254⟩,⟨(R u108 Z2176 108),Z5419,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2882,Z5754,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z282 78),Z3959,(R Z7500 u64 64),(R u78 Z282 78)⟩,⟨(R u29 Z1472 29),Z4711,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5505 u127 127),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3029,(R Z5864 u112 112),Z3029,Z3029⟩⟩,⟨⟨Z906,Z4306,(R (R Z7687 u24 24) u64 64),Z906⟩,⟨Z1789,(R (R Z4844 u72 72) u112 112),Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z5584,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3319,(R Z6260 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4451 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1966,Z5336,Z1966,Z1966⟩,⟨Z2754,Z5670,Z2754,Z2754⟩,⟨Z3525,Z6656,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R Z7083 u24 24),(R u1 Z42 1)⟩,⟨Z1326,Z4610,Z1326,Z1326⟩,⟨(R u108 Z2276 108),(R Z5438 u112 112),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u113 Z2927 113),(R Z5788 u127 127),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,(R Z4015 u72 72),Z7541,Z354⟩,⟨(R u29 Z1504 29),(R (R Z4788 u72 72) u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z5523,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z5988 u68 68) u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z957,Z4347,(R (R Z7731 u64 64) u92 92),Z957⟩,⟨Z1828,(R Z4864 u72 72),Z1828,Z1828⟩,⟨Z2648,(R Z5602 u96 96),Z2648,Z2648⟩,⟨Z3352,Z6416,Z3352,Z3352⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4495 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2019 103),Z5357,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,Z5696,Z2778,Z2778⟩,⟨Z3585,(R (R Z6736 u24 24) u68 68),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R (R (R Z7237 u24 24) u64 64) u74 74),(R u1 Z102 1)⟩,⟨Z1369,Z4667,Z1369,Z1369⟩,⟨(R u109 Z2313 109),(R Z5458 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2976,Z5811,Z2976,Z2976⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4037 u72 72),(R Z7611 u64 64),(R (R Z482 u12 12) u14 14)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R Z4807 u72 72),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z5541 u96 96) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6068,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z984,Z4375,(R Z7816 u64 64),Z984⟩,⟨(R u108 Z1858 108),(R (R Z4889 u72 72) u112 112),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2671,(R Z5624 u127 127),Z2671,Z2671⟩,⟨Z3415,(R Z6488 u24 24),Z3415,Z3415⟩⟩,⟨⟨Z1164,(R Z4529 u96 96),Z1164,Z1164⟩,⟨Z2045,(R Z5377 u112 112),Z2045,Z2045⟩,⟨(R u103 Z2816 103),(R Z5713 u96 96),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3635,(R (R (R Z6818 u24 24) u68 68) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3875,(R (R Z7345 u75 75) u92 92),(R Z167 u12 12)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4692 u127 127),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2335 45),(R Z5480 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2996,Z5848,Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4270 u96 96),(R Z7652 u24 24),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1732,(R (R Z4825 u72 72) u127 127),Z1732,Z1732⟩,⟨(R u113 Z2557 113),Z5568,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3207,(R Z6184 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R Z1011 u24 24),Z4409,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1937,Z5315,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R Z5651 u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3489,Z6560,Z3489,Z3489⟩⟩,⟨⟨Z1192,(R Z4546 u96 96),Z1192,Z1192⟩,⟨(R u109 Z2115 109),Z5401,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z5737 u96 96) u127 127),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3672,(R (R Z6847 u64 64) u68 68),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R Z6869 u68 68),(R u1 Z5 1)⟩,⟨Z1198,Z4563,Z1198,Z1198⟩,⟨Z2136,Z5406,Z2136,Z2136⟩,⟨Z2871,(R (R Z5742 u96 96) u127 127),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R Z7365 u75 75),(R u65 Z227 65)⟩,⟨Z1418,(R Z4697 u112 112),Z1418,Z1418⟩,⟨(R u109 Z2363 109),Z5492,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3003,(R Z5853 u112 112),Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4280,(R (R Z7666 u24 24) u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,(R Z4831 u72 72),Z1750,Z1750⟩,⟨(R u49 Z2578 49),Z5573,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6204 u74 74),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z1019,Z4416,Z1019,Z1019⟩,⟨Z1946,Z5321,Z1946,Z1946⟩,⟨Z2742,(R Z5657 u96 96),Z2742,Z2742⟩,⟨Z3500,Z6584,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R Z7055 u75 75),(R u65 Z29 65)⟩,⟨(R u93 Z1281 93),Z4596,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R Z5426 u112 112),Z2209,Z2209⟩,⟨Z2887,Z5770,Z2887,Z2887⟩⟩,⟨⟨Z300,(R Z3992 u72 72),(R Z7508 u24 24),Z300⟩,⟨(R u93 Z1486 93),(R Z4720 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5511,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3046 u127 127),Z5869,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z923,Z4316,(R (R Z7696 u64 64) u92 92),Z923⟩,⟨(R u103 Z1808 103),(R (R Z4849 u72 72) u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),Z5589,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3326,(R Z6288 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4468 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,Z5342,Z1974,Z1974⟩,⟨Z2763,Z5676,Z2763,Z2763⟩,⟨Z3536,Z6676,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R Z7112 u24 24),(R u65 Z67 65)⟩,⟨Z1342,(R Z4618 u127 127),Z1342,Z1342⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5445,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2947,Z5800,Z2947,Z2947⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4025 u72 72),Z7552,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z4794 u72 72) u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2513 113),Z5529,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3080,(R Z6012 u68 68),Z3080,Z3080⟩⟩,⟨⟨Z967,Z4356,(R Z7747 u64 64),Z967⟩,⟨(R Z1839 u44 44),(R (R Z4871 u72 72) u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2653,(R (R Z5607 u96 96) u127 127),Z2653,Z2653⟩,⟨Z3382,Z6440,Z3382,Z3382⟩⟩,⟨⟨Z1133,Z4505,Z1133,Z1133⟩,⟨(R u103 Z2024 103),(R Z5362 u127 127),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2784,(R (R Z5701 u112 112) u127 127),Z2784,Z2784⟩,⟨Z3596,(R (R Z6794 u24 24) u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3852,(R Z7285 u74 74),(R u65 Z130 65)⟩,⟨Z1380,(R Z4673 u112 112),Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R (R Z5463 u96 96) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2984,(R Z5816 u127 127),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z530 15),(R Z4042 u72 72),(R (R Z7635 u24 24) u92 92),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4812 u72 72) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z5549,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3176,(R Z6100 u64 64),Z3176,Z3176⟩⟩,⟨⟨Z991,Z4386,Z7844,Z991⟩,⟨(R u45 Z1880 45),(R (R Z4894 u72 72) u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2676,(R Z5638 u112 112),Z2676,Z2676⟩,⟨Z3424,(R Z6512 u92 92),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1173 u24 24) u31 31),(R (R Z4534 u96 96) u112 112),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2050,Z5383,Z2050,Z2050⟩,⟨(R u103 Z2829 103),(R Z5719 u96 96),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3644,(R (R Z6824 u24 24) u68 68),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R Z6947 u24 24),(R u1 Z15 1)⟩,⟨Z1231,(R Z4571 u112 112),Z1231,Z1231⟩,⟨(R Z2157 u44 44),(R Z5410 u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2875,(R (R (R Z5746 u96 96) u112 112) u127 127),Z2875,Z2875⟩⟩,⟨⟨Z250,Z3884,(R (R Z7376 u64 64) u75 75),Z250⟩,⟨Z1426,(R Z4702 u112 112),Z1426,Z1426⟩,⟨(R u45 Z2383 45),Z5496,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3009,Z5857,Z3009,Z3009⟩⟩,⟨⟨Z894,Z4292,(R Z7676 u24 24),Z894⟩,⟨Z1760,(R Z4835 u72 72),Z1760,Z1760⟩,⟨(R u49 Z2588 49),(R Z5577 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R (R Z3312 u96 96) u127 127),(R Z6224 u74 74),(R (R Z3312 u96 96) u127 127),(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4426 u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1950,(R Z5326 u127 127),Z1950,Z1950⟩,⟨Z2747,(R Z5661 u96 96),Z2747,Z2747⟩,⟨Z3506,(R Z6600 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R Z7059 u75 75),(R u65 Z34 65)⟩,⟨(R u93 Z1293 93),(R Z4602 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2217 108),(R Z5430 u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2891,(R Z5780 u112 112),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4005 u72 72) u96 96),(R Z7514 u92 92),(R u15 Z308 15)⟩,⟨(R u93 Z1492 93),(R Z4730 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2496 49),(R Z5516 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3050 u127 127),(R Z5956 u68 68),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z930,(R Z4328 u96 96),(R Z7707 u92 92),Z930⟩,⟨Z1815,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1815,Z1815⟩,⟨Z2640,Z5594,Z2640,Z2640⟩,⟨Z3332,(R Z6360 u92 92),Z3332,Z3332⟩⟩,⟨⟨Z1095,Z4476,Z1095,Z1095⟩,⟨(R u103 Z2008 103),(R Z5347 u112 112),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2771,(R Z5688 u112 112),Z2771,Z2771⟩,⟨Z3561,Z6692,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,Z7129,(R u1 Z89 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4652,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2298 45),Z5450,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2959,Z5804,Z2959,Z2959⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4029 u72 72) u112 112),(R (R Z7567 u24 24) u92 92),(R u1 Z420 1)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z4798 u72 72) u127 127),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2517 113),(R Z5533 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u108 Z3086 108),(R (R Z6028 u64 64) u68 68),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z971,Z4363,Z7770,Z971⟩,⟨(R u108 Z1846 108),(R (R Z4875 u72 72) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2661,Z5614,Z2661,Z2661⟩,⟨Z3392,(R Z6456 u24 24),Z3392,Z3392⟩⟩,⟨⟨Z1142,(R Z4513 u96 96),Z1142,Z1142⟩,⟨(R u103 Z2028 103),(R Z5367 u96 96),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2789,Z5705,Z2789,Z2789⟩,⟨Z3616,(R Z6801 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z154,Z3860,(R (R Z7320 u24 24) u75 75),Z154⟩,⟨(R Z1386 u31 31),Z4680,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 Z2325 109),Z5471,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2989,Z5841,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4046 u72 72) u127 127),(R (R Z7640 u24 24) u92 92),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4817 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5554 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3182 u64 64),(R Z6124 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z998,Z4396,Z998,Z998⟩,⟨(R u109 Z1906 109),(R Z4898 u72 72),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2680,(R Z5643 u112 112),Z2680,Z2680⟩,⟨Z3460,(R Z6528 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z1180,(R Z4538 u96 96),Z1180,Z1180⟩,⟨(R u103 Z2059 103),Z5387,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2841,(R Z5723 u96 96),Z2841,Z2841⟩,⟨Z3651,(R (R Z6830 u68 68) u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R Z6977 u24 24),(R u65 Z21 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z4582,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2162 u44 44),(R Z5416 u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2879,(R Z5750 u96 96),Z2879,Z2879⟩⟩,⟨⟨(R Z268 u14 14),Z3939,(R Z7490 u92 92),(R Z268 u14 14)⟩,⟨(R Z1438 u12 12),(R (R Z4706 u112 112) u127 127),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5500 u112 112),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3016,(R Z5861 u127 127),Z3016,Z3016⟩⟩,⟨⟨Z901,Z4298,(R (R Z7684 u24 24) u64 64),Z901⟩,⟨Z1765,(R Z4840 u72 72),Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z5581,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z6248 u24 24) u75 75),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z1042,Z4444,Z1042,Z1042⟩,⟨Z1961,Z5333,Z1961,Z1961⟩,⟨Z2751,(R Z5667 u112 112),Z2751,Z2751⟩,⟨Z3519,Z6620,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R Z7064 u75 75),(R u1 Z38 1)⟩,⟨Z1321,Z4606,Z1321,Z1321⟩,⟨(R u108 Z2270 108),Z5434,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u49 Z2902 49),(R Z5785 u127 127),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4011 u72 72),Z7523,(R u103 Z342 103)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4785 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2505 49),(R Z5520 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3056,(R Z5976 u68 68),Z3056,Z3056⟩⟩,⟨⟨Z934,Z4336,(R Z7725 u92 92),Z934⟩,⟨Z1822,(R (R (R Z4858 u72 72) u96 96) u127 127),Z1822,Z1822⟩,⟨Z2645,(R Z5598 u96 96),Z2645,Z2645⟩,⟨Z3339,(R Z6404 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z1114,Z4492,Z1114,Z1114⟩,⟨(R u103 Z2013 103),Z5353,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2775,(R Z5692 u127 127),Z2775,Z2775⟩,⟨Z3575,(R Z6708 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,(R (R (R Z7227 u24 24) u74 74) u92 92),(R u1 Z99 1)⟩,⟨Z1360,Z4660,Z1360,Z1360⟩,⟨(R u45 Z2304 45),(R Z5454 u96 96),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2966,(R Z5808 u112 112),Z2966,Z2966⟩⟩,⟨⟨Z479,(R Z4033 u72 72),(R Z7582 u92 92),Z479⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z4803 u72 72),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨Z2522,(R Z5538 u96 96),Z2522,Z2522⟩,⟨(R u108 Z3095 108),(R Z6056 u24 24),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z981,(R Z4368 u127 127),(R Z7807 u64 64),Z981⟩,⟨(R u108 Z1852 108),(R Z4886 u72 72),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2665,Z5621,Z2665,Z2665⟩,⟨Z3399,(R Z6476 u24 24),Z3399,Z3399⟩⟩,⟨⟨Z1146,(R Z4519 u96 96),Z1146,Z1146⟩,⟨Z2042,(R (R Z5372 u96 96) u127 127),Z2042,Z2042⟩,⟨(R Z2810 u39 39),(R Z5710 u96 96),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3620,(R Z6809 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z164,Z3868,(R (R Z7334 u24 24) u75 75),Z164⟩,⟨(R Z1408 u92 92),Z4688,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2331 45),(R Z5476 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2993,(R Z5845 u112 112),Z2993,Z2993⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31),Z4254,(R Z7644 u24 24),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31)⟩,⟨Z1729,(R Z4822 u72 72),Z1729,Z1729⟩,⟨(R u113 Z2554 113),(R Z5558 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3198,(R Z6168 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z1005,(R Z4403 u112 112),Z1005,Z1005⟩,⟨Z1924,(R (R Z4902 u72 72) u127 127),Z1924,Z1924⟩,⟨(R u49 Z2694 49),Z5648,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3465,Z6548,Z3465,Z3465⟩⟩,⟨⟨Z1184,(R Z4543 u96 96),Z1184,Z1184⟩,⟨(R u45 Z2084 45),(R Z5398 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z5734 u96 96),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3668,(R (R Z6836 u68 68) u92 92),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z7022,(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),(R Z4588 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2187 u74 74),(R Z5420 u96 96),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2883,Z5755,Z2883,Z2883⟩⟩,⟨⟨(R u78 Z290 78),Z3962,(R (R Z7501 u24 24) u92 92),(R u78 Z290 78)⟩,⟨(R u29 Z1477 29),Z4712,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5506,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3033,(R (R Z5865 u112 112) u127 127),Z3033,Z3033⟩⟩,⟨⟨Z907,Z4308,(R Z7688 u92 92),Z907⟩,⟨(R Z1791 u39 39),(R Z4845 u72 72),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),(R Z5585 u127 127),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3320,(R Z6272 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z1065,(R Z4452 u112 112),Z1065,Z1065⟩,⟨Z1969,Z5337,Z1969,Z1969⟩,⟨Z2755,(R Z5671 u127 127),Z2755,Z2755⟩,⟨Z3527,Z6660,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,Z7087,(R u1 Z43 1)⟩,⟨Z1327,Z4611,Z1327,Z1327⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5440,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u113 Z2928 113),Z5796,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z357,(R Z4016 u72 72),Z7542,Z357⟩,⟨(R u29 Z1505 29),(R Z4789 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),Z5525,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3074 u64 64),(R Z5992 u68 68),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z958,Z4348,(R (R Z7732 u64 64) u92 92),Z958⟩,⟨Z1830,(R Z4865 u72 72),Z1830,Z1830⟩,⟨Z2649,(R (R Z5603 u96 96) u112 112),Z2649,Z2649⟩,⟨Z3355,Z6420,Z3355,Z3355⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4496 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2020 103),(R Z5358 u112 112),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2780,(R Z5697 u127 127),Z2780,Z2780⟩,⟨Z3586,(R (R Z6737 u68 68) u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3842,(R (R Z7245 u74 74) u92 92),(R u1 Z103 1)⟩,⟨Z1370,Z4668,Z1370,Z1370⟩,⟨(R u109 Z2314 109),(R (R Z5459 u96 96) u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2978,Z5812,Z2978,Z2978⟩⟩,⟨⟨(R Z483 u12 12),(R Z4038 u72 72),(R Z7622 u64 64),(R Z483 u12 12)⟩,⟨Z1659,(R (R Z4808 u72 72) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2526 49),Z5542,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6072,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z985,(R Z4377 u96 96),(R Z7817 u64 64),Z985⟩,⟨(R u108 Z1861 108),(R Z4890 u72 72),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2672,(R Z5633 u112 112),Z2672,Z2672⟩,⟨Z3417,(R (R Z6492 u24 24) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z1167,(R Z4530 u96 96),Z1167,Z1167⟩,⟨Z2046,Z5378,Z2046,Z2046⟩,⟨Z2817,(R Z5714 u96 96),Z2817,Z2817⟩,⟨Z3637,(R (R Z6819 u24 24) u68 68),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3876,(R (R Z7350 u75 75) u92 92),(R u1 Z195 1)⟩,⟨(R Z1412 u75 75),(R Z4693 u112 112),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2337 45),Z5488,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2997,(R Z5849 u127 127),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4272 u96 96),(R Z7654 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R Z4826 u72 72),Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z5569,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3208,(R (R Z6188 u24 24) u74 74),Z3208,Z3208⟩⟩,⟨⟨(R Z1012 u24 24),Z4411,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1940,(R Z5316 u96 96),Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R Z5652 u127 127),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3493,Z6564,Z3493,Z3493⟩⟩,⟨⟨Z1193,(R (R Z4550 u96 96) u127 127),Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R Z5402 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,(R (R Z5738 u96 96) u112 112),Z2867,Z2867⟩,⟨Z3674,(R Z6848 u68 68),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R (R Z6873 u64 64) u68 68),(R u1 Z9 1)⟩,⟨Z1199,Z4564,Z1199,Z1199⟩,⟨Z2145,(R Z5407 u127 127),Z2145,Z2145⟩,⟨Z2872,(R (R Z5743 u96 96) u112 112),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7366 u75 75),(R u65 Z232 65)⟩,⟨Z1420,(R Z4698 u112 112),Z1420,Z1420⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5493 u127 127),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3004,(R Z5854 u112 112),Z3004,Z3004⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4286,(R Z7673 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,(R Z4832 u72 72),Z1751,Z1751⟩,⟨(R u49 Z2579 49),Z5574,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3237 u31 31),(R Z6212 u74 74),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z1022,(R Z4420 u127 127),Z1022,Z1022⟩,⟨Z1947,(R Z5322 u112 112),Z1947,Z1947⟩,⟨Z2743,(R (R Z5658 u96 96) u112 112),Z2743,Z2743⟩,⟨Z3501,Z6588,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R (R Z7056 u24 24) u75 75),(R u65 Z30 65)⟩,⟨(R u93 Z1286 93),Z4598,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),Z5427,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2888,(R Z5774 u112 112),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z302 15),(R Z3993 u72 72),(R Z7509 u24 24),(R u15 Z302 15)⟩,⟨(R u93 Z1488 93),Z4723,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),Z5512,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3047 u127 127),(R Z5870 u127 127),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z924,Z4322,(R Z7699 u92 92),Z924⟩,⟨(R u103 Z1809 103),(R (R Z4850 u72 72) u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),Z5591,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3327,(R (R Z6292 u64 64) u75 75),Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4469 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,Z5343,Z1975,Z1975⟩,⟨Z2764,Z5677,Z2764,Z2764⟩,⟨Z3540,Z6680,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R (R Z7117 u24 24) u64 64),(R u65 Z68 65)⟩,⟨Z1351,(R Z4619 u127 127),Z1351,Z1351⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5447,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2953,(R Z5801 u127 127),Z2953,Z2953⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4026 u72 72),(R Z7556 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1533 93),(R Z4795 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z5530,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u108 Z3081 108),(R Z6016 u68 68),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z968,Z4359,(R Z7758 u64 64),Z968⟩,⟨(R Z1840 u44 44),(R Z4872 u72 72),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2654,Z5608,Z2654,Z2654⟩,⟨Z3384,Z6444,Z3384,Z3384⟩⟩,⟨⟨Z1134,Z4506,Z1134,Z1134⟩,⟨(R u103 Z2025 103),(R Z5363 u96 96),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2785,Z5702,Z2785,Z2785⟩,⟨Z3613,(R (R Z6795 u68 68) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3854,(R (R Z7291 u64 64) u74 74),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1382 u31 31),(R Z4674 u112 112),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2320 109),Z5467,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2985,(R Z5838 u112 112),Z2985,Z2985⟩⟩,⟨⟨(R u15 Z531 15),(R Z4043 u72 72),(R (R Z7637 u24 24) u92 92),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4813 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z5550 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3179 u64 64),(R Z6108 u75 75),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z992,Z4387,Z7846,Z992⟩,⟨(R Z1894 u39 39),(R (R Z4895 u72 72) u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2677,Z5639,Z2677,Z2677⟩,⟨Z3427,(R Z6516 u92 92),Z3427,Z3427⟩⟩,⟨⟨Z1175,(R (R Z4535 u96 96) u112 112),Z1175,Z1175⟩,⟨(R Z2051 u39 39),Z5384,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z5720 u96 96) u112 112),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3645,(R (R Z6825 u24 24) u68 68),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z6954,(R u1 Z18 1)⟩,⟨Z1234,(R Z4572 u112 112),Z1234,Z1234⟩,⟨(R Z2158 u44 44),(R (R Z5411 u112 112) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2876,(R Z5747 u96 96),Z2876,Z2876⟩⟩,⟨⟨Z259,Z3885,(R (R Z7387 u64 64) u75 75),Z259⟩,⟨Z1428,(R Z4703 u112 112),Z1428,Z1428⟩,⟨(R u45 Z2385 45),Z5497,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3011,Z5858,Z3011,Z3011⟩⟩,⟨⟨Z896,(R Z4294 u112 112),(R (R Z7677 u24 24) u64 64),Z896⟩,⟨Z1761,(R Z4836 u72 72),Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R Z5578 u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u127 127),(R Z6228 u74 74),(R (R (R Z3313 u96 96) u112 112) u127 127),(R (R (R Z3313 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4432,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1951,Z5328,Z1951,Z1951⟩,⟨Z2748,(R (R Z5662 u96 96) u127 127),Z2748,Z2748⟩,⟨Z3510,Z6608,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7060 u75 75),Z35⟩,⟨Z1307,(R Z4603 u112 112),Z1307,Z1307⟩,⟨(R u108 Z2220 108),Z5431,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2892,(R Z5781 u112 112),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4006 u72 72) u96 96),(R Z7516 u92 92),(R u15 Z314 15)⟩,⟨(R u93 Z1493 93),(R Z4731 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2498 49),Z5517,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3051 u127 127),(R Z5960 u68 68),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z931,Z4331,(R (R Z7711 u64 64) u92 92),Z931⟩,⟨Z1818,(R (R Z4855 u72 72) u96 96),Z1818,Z1818⟩,⟨Z2641,Z5595,Z2641,Z2641⟩,⟨Z3333,Z6380,Z3333,Z3333⟩⟩,⟨⟨Z1101,Z4478,Z1101,Z1101⟩,⟨(R u103 Z2009 103),Z5349,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2772,Z5689,Z2772,Z2772⟩,⟨Z3563,Z6696,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,Z7165,(R u1 Z90 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z4655 u112 112),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2299 45),Z5451,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,Z5805,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4030 u72 72) u112 112),(R Z7570 u24 24),(R u1 Z421 1)⟩,⟨(R u93 Z1590 93),(R Z4800 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z5535 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3089,Z6032,Z3089,Z3089⟩⟩,⟨⟨Z972,Z4364,(R Z7775 u64 64),Z972⟩,⟨Z1847,(R Z4883 u72 72),Z1847,Z1847⟩,⟨Z2662,Z5618,Z2662,Z2662⟩,⟨Z3393,(R Z6460 u24 24),Z3393,Z3393⟩⟩,⟨⟨Z1143,(R Z4516 u96 96),Z1143,Z1143⟩,⟨(R u103 Z2029 103),(R (R Z5368 u96 96) u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2792,(R Z5706 u127 127),Z2792,Z2792⟩,⟨Z3617,(R (R Z6805 u64 64) u68 68),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R Z7323 u75 75),Z160⟩,⟨Z1401,Z4684,Z1401,Z1401⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5472 u127 127),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2990,(R Z5842 u127 127),Z2990,Z2990⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R (R Z4047 u72 72) u127 127),(R (R Z7641 u24 24) u92 92),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1712,(R Z4819 u72 72),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z5555,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3183,Z6132,Z3183,Z3183⟩⟩,⟨⟨Z999,Z4400,Z999,Z999⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z4899 u72 72),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),(R Z5644 u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3462,(R (R Z6532 u64 64) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z1181,(R Z4539 u96 96),Z1181,Z1181⟩,⟨(R u103 Z2062 103),Z5388,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2843,(R (R Z5724 u96 96) u127 127),Z2843,Z2843⟩,⟨Z3656,(R (R Z6831 u68 68) u92 92),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z6981 u24 24) u64 64),(R u65 Z22 65)⟩,⟨(R (R Z1252 u72 72) u96 96),Z4584,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u108 Z2164 108),(R Z5417 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2880,(R (R Z5751 u96 96) u127 127),Z2880,Z2880⟩⟩,⟨⟨Z270,Z3950,Z7493,Z270⟩,⟨(R u29 Z1469 29),(R (R Z4707 u112 112) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5501 u112 112),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3018,(R Z5862 u127 127),Z3018,Z3018⟩⟩,⟨⟨Z902,Z4300,(R Z7685 u24 24),Z902⟩,⟨(R Z1787 u39 39),(R Z4842 u72 72),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),Z5582,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3317,(R (R Z6252 u75 75) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4449 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,Z5334,Z1962,Z1962⟩,⟨Z2752,Z5668,Z2752,Z2752⟩,⟨Z3521,Z6624,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R Z7065 u75 75),(R u1 Z39 1)⟩,⟨Z1322,Z4607,Z1322,Z1322⟩,⟨(R u108 Z2271 108),Z5436,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u49 Z2908 49),Z5786,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4012 u72 72),Z7531,(R u103 Z345 103)⟩,⟨(R u29 Z1501 29),(R Z4786 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R Z5521 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3061,(R Z5980 u68 68),Z3061,Z3061⟩⟩,⟨⟨Z936,Z4343,(R (R Z7726 u64 64) u92 92),Z936⟩,⟨Z1824,(R Z4859 u72 72),Z1824,Z1824⟩,⟨Z2646,(R Z5599 u96 96),Z2646,Z2646⟩,⟨Z3341,(R Z6408 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4493 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2015 103),Z5354,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2776,(R Z5693 u112 112),Z2776,Z2776⟩,⟨Z3581,(R Z6712 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R (R Z7232 u24 24) u74 74),(R u1 Z100 1)⟩,⟨Z1362,Z4663,Z1362,Z1362⟩,⟨(R u45 Z2306 45),(R Z5455 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2970,(R Z5809 u112 112),Z2970,Z2970⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4034 u72 72),(R Z7585 u92 92),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z4804 u72 72),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2523 49),(R Z5539 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3100 u92 92),(R Z6060 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z982,Z4369,Z7810,Z982⟩,⟨(R u108 Z1855 108),(R Z4887 u72 72),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2667,Z5622,Z2667,Z2667⟩,⟨Z3412,(R Z6480 u24 24),Z3412,Z3412⟩⟩,⟨⟨Z1147,(R Z4527 u96 96),Z1147,Z1147⟩,⟨Z2043,Z5373,Z2043,Z2043⟩,⟨(R Z2811 u39 39),(R Z5711 u96 96),(R Z2811 u39 39),(R Z2811 u39 39)⟩,⟨Z3632,(R Z6812 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3873,(R (R Z7335 u24 24) u75 75),(R Z165 u12 12)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z4690 u127 127),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2332 45),Z5478,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2994,(R (R Z5846 u112 112) u127 127),Z2994,Z2994⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u31 31),Z4258,(R Z7646 u24 24),(R (R u15 (R Z750 u13 13) 15) u31 31)⟩,⟨Z1730,(R Z4823 u72 72),Z1730,Z1730⟩,⟨(R u113 Z2555 113),Z5566,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3205,(R (R Z6172 u74 74) u75 75),Z3205,Z3205⟩⟩,⟨⟨Z1009,(R Z4404 u112 112),Z1009,Z1009⟩,⟨Z1930,(R (R Z4903 u72 72) u127 127),Z1930,Z1930⟩,⟨(R u113 Z2708 113),(R Z5649 u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3467,Z6552,Z3467,Z3467⟩⟩,⟨⟨Z1190,(R Z4544 u96 96),Z1190,Z1190⟩,⟨(R u45 Z2090 45),Z5399,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z5735 u96 96),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3670,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z7029,(R u65 Z26 65)⟩,⟨(R u29 Z1260 29),Z4593,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2189,Z5422,Z2189,Z2189⟩,⟨Z2884,(R Z5756 u112 112),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z291 78),(R Z3986 u72 72),(R Z7503 u24 24),(R u78 Z291 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z4714,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5507 u127 127),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3034,(R Z5866 u112 112),Z3034,Z3034⟩⟩,⟨⟨Z920,(R Z4310 u127 127),(R Z7689 u92 92),Z920⟩,⟨(R u103 Z1796 103),(R Z4846 u72 72),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2613 113),(R Z5586 u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3321,(R Z6276 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z1070 93),Z4458,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,(R Z5339 u127 127),Z1971,Z1971⟩,⟨Z2756,Z5673,Z2756,Z2756⟩,⟨Z3528,Z6664,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,(R Z7095 u24 24),(R u1 Z44 1)⟩,⟨Z1328,Z4614,Z1328,Z1328⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5441,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u113 Z2933 113),(R Z5797 u112 112),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z360,(R Z4022 u72 72),Z7543,Z360⟩,⟨(R u29 Z1507 29),(R Z4790 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),Z5526,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z5996 u68 68),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z959,(R Z4350 u112 112),Z7733,Z959⟩,⟨Z1831,(R (R Z4867 u72 72) u127 127),Z1831,Z1831⟩,⟨Z2650,(R Z5604 u96 96),Z2650,Z2650⟩,⟨Z3357,Z6428,Z3357,Z3357⟩⟩,⟨⟨(R Z1121 u24 24),Z4498,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2021 103),Z5359,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2781,(R Z5698 u112 112),Z2781,Z2781⟩,⟨Z3589,(R (R Z6766 u68 68) u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R (R (R Z7247 u64 64) u74 74) u92 92),(R u1 Z104 1)⟩,⟨Z1374,(R Z4670 u127 127),Z1374,Z1374⟩,⟨(R u109 Z2315 109),(R Z5460 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2979,(R Z5813 u127 127),Z2979,Z2979⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4039 u72 72),Z7625,(R (R Z485 u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4809 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z5545,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6080,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z986,(R Z4378 u96 96),Z7835,Z986⟩,⟨(R Z1867 u68 68),(R Z4891 u72 72),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2673,Z5634,Z2673,Z2673⟩,⟨Z3418,(R Z6496 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R (R Z1169 u24 24) u31 31),(R Z4531 u96 96),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2047,Z5379,Z2047,Z2047⟩,⟨(R u103 Z2819 103),(R Z5715 u96 96),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3639,(R (R Z6820 u24 24) u68 68),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3877,(R (R (R Z7352 u64 64) u75 75) u92 92),(R u1 Z207 1)⟩,⟨Z1414,(R Z4694 u112 112),Z1414,Z1414⟩,⟨(R u109 Z2360 109),(R Z5489 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2998,Z5850,Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4273,(R (R Z7659 u24 24) u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,(R (R Z4827 u72 72) u96 96),Z1736,Z1736⟩,⟨Z2575,Z5570,Z2575,Z2575⟩,⟨Z3209,(R (R Z6192 u74 74) u92 92),Z3209,Z3209⟩⟩,⟨⟨(R Z1014 u24 24),Z4412,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1941,Z5317,Z1941,Z1941⟩,⟨Z2731,(R Z5653 u96 96),Z2731,Z2731⟩,⟨Z3495,(R Z6568 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1195,(R (R Z4551 u96 96) u127 127),Z1195,Z1195⟩,⟨(R u109 Z2121 109),(R Z5403 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,(R Z5739 u96 96),Z2868,Z2868⟩,⟨Z3675,(R (R Z6855 u64 64) u68 68),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39397 ok39397)
