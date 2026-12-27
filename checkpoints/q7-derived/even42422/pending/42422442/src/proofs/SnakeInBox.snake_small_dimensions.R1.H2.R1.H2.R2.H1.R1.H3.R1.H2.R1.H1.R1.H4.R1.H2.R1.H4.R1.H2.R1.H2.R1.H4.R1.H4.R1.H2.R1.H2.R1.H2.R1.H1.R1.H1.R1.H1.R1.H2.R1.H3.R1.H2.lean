import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s25892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 711647910458277904) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 864777994974527518) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 8560262110191096102934) (lf 7047028805) (lf 7047028805)) (lf 7315742795)) (node (node (lf 11342520453) (lf 1080959575597277230) (lf 11342520453) (lf 11342520453)) (node (lf 130303739076749) (lf 8855337969871575646252) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 9445831934216913190948) (lf 14295916691) (lf 14295916691)) (lf 16577896691)) (node (node (lf 6420178585566483398790) (lf 16107724912) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577405079) (lf 109964048269376) (lf 16577405079) (lf 16577405079)) (lf 15101272277) (lf 3162371)) (node (node (lf 14429708439) (lf 8264916049926136627228) (lf 14429708439) (lf 14429708439)) (node (lf 1564847) (lf 9002749773083725561864) (lf 1564847) (lf 1564847)) (lf 1990885) (lf 3195205))) (node (node (node (lf 1335435) (lf 1143993478645571600) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 9371909846634584522782) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 1769560) (lf 128106595131529) (lf 128106595131529)) (lf 110016382146554406048989228)) (node (node (lf 909820592747806859) (lf 12885450816) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1071961176664260774) (lf 123156845821996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 130855037943876) (lf 117112149942421) (lf 117112149942421)) (lf 69826975162455)) (node (node (lf 10109185075051545919507) (lf 7822131135164449013776) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1581241) (lf 117661166649416) (lf 1581241) (lf 1581241)) (lf 794717) (lf 3244303)) (node (node (lf 1279055281468375052) (lf 900805692481929244) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1153027620231151800) (lf 8560172030501967134728) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852630117) (lf 3359067))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (node (lf 828755251310133384) (lf 7084360464600666636328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551710733) (lf 134153572876356) (lf 59928551710733) (lf 59928551710733)) (lf 13503584177088541540398)) (node (node (lf 95117487743109) (lf 117653516156995) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 1080959575597350958) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 8707908139066776682552) (lf 48934106488855) (lf 48934106488855)) (lf 1711431637323710524)) (node (node (lf 14295408787) (lf 109960827043856) (lf 14295408787) (lf 14295408787)) (node (lf 1564843) (lf 117661971955796) (lf 1564843) (lf 1564843)) (lf 8523604055) (lf 3359007)) (node (node (lf 122056462221454) (lf 131951865233436) (lf 122056462221454) (lf 122056462221454)) (node (lf 46734412128261) (lf 90169349013516) (lf 46734412128261) (lf 46734412128261)) (lf 7047274535) (lf 3211625))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 7895990184446622285868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583932489) (lf 91270471270436) (lf 7583932489) (lf 7583932489)) (lf 7584211049)) (node (node (lf 87420906365067) (lf 1144030862041055299) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973625493) (lf 900818886621462580) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 9003074085033454960744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 70927023743041)) (node (node (lf 47830836371463) (lf 711654508132024348) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953559197) (lf 90169080578056) (lf 12953559197) (lf 12953559197)) (lf 141302345490649) (lf 3359023)) (node (node (lf 29140078338053) (lf 8855211861385427648542) (lf 29140078338053) (lf 29140078338053)) (node (lf 118210990497927) (lf 108861583835156) (lf 118210990497927) (lf 118210990497927)) (lf 62129453998121) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 900827137522073616) (lf 548883) (lf 548883)) (node (lf 10847144904496058220550) (lf 900806791993557022) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 107763145932836) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787)) (node (node (lf 110512261177481) (lf 1144009971319988270) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 1008900880974053420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 127554489745446) (lf 1744981) (lf 1744981)) (lf 1108019665060905138)) (node (node (lf 1140957193) (lf 17046683715) (lf 1140957193) (lf 1140957193)) (node (lf 855785096216887446) (lf 12885524544) (lf 855785096216887446) (lf 855785096216887446)) (lf 778333) (lf 3260675)) (node (node (lf 14564139159) (lf 8264925057125391384604) (lf 14564139159) (lf 14564139159)) (node (lf 17114325167) (lf 9002758780282980319240) (lf 17114325167) (lf 17114325167)) (lf 1990887) (lf 3293511))) (node (node (node (lf 2483101701) (lf 864776894858919964) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 131951999451166) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044945627757707400) (lf 1998964) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1080994218402152620)) (node (node (lf 15944059559941) (lf 1144021520621748288) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 139649520484396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 130855172161606) (lf 134705007206597) (lf 134705007206597)) (lf 17114783987)) (node (node (lf 14161207443) (lf 6420223621556246741008) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 963886874261880908) (lf 12953526441) (lf 12953526441)) (lf 6241820701) (lf 3178773)) (node (node (lf 10478164998020038557708) (lf 963856087936237596) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140750441906360) (lf 8560181037701221892104) (lf 140750441906360) (lf 140750441906360)) (lf 6778560549) (lf 3539291))) (node (node (node (lf 7231862348606289805445) (lf 864780749256523806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962468488) (lf 7822284270745919422504) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939107644646129676) (lf 129755660517446) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507192058031)) (node (node (lf 702640716170477700) (lf 131948912148547) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987412517) (lf 116559910174766) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151174) (lf 8560262135479863541828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093884494345342271550)) (node (node (lf 12147990677) (lf 9664299024) (lf 12147990677) (lf 12147990677)) (node (lf 4362575925) (lf 123159664394326) (lf 4362575925) (lf 4362575925)) (lf 1843423) (lf 3195173)) (node (node (lf 1335331) (lf 7084306415907579953182) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 7969876222341210996748) (lf 125908377215173) (lf 125908377215173)) (lf 16040927463) (lf 3309933))) (node (node (node (lf 1122313) (lf 810742494416699427) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 810742496027377708) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583932433) (lf 101166076067876) (lf 7583932433) (lf 7583932433)) (lf 132507192107241)) (node (node (lf 96216999387271) (lf 14362894422) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 1080962874132234292) (lf 134702322458773) (lf 134702322458773)) (lf 1777753) (lf 8657838145)) (node (node (lf 10671546515) (lf 86871887822876) (lf 10671546515) (lf 10671546515)) (node (lf 864795044384964764) (lf 107761266884616) (lf 864795044384964764) (lf 864795044384964764)) (lf 1153045214564942040) (lf 3359035)) (node (node (lf 88255274414894044026257412) (lf 7822203200455068467230) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 134150351650836) (lf 1646665) (lf 1646665)) (lf 132506789404841) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 1008895936393117712) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 1008893184392658974) (lf 11342766215) (lf 11342766215)) (node (lf 119310502125765) (lf 1359910) (lf 119310502125765) (lf 119310502125765)) (lf 7315742797)) (node (node (lf 1006739467) (lf 13087703092) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 8265096202707324796972) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 7969885243834116915238) (lf 64327135043605) (lf 64327135043605)) (lf 134705544077493)) (node (node (lf 79724123619464) (lf 8264843985735028801552) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974287171734) (lf 8855446067257749012544) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1810635) (lf 3514795)) (node (node (lf 14564139145) (lf 810733699934355484) (lf 14564139145) (lf 14564139145)) (node (lf 11806492703664705601592) (lf 127552476479496) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925315) (lf 3457357))) (node (node (node (lf 4630683653) (lf 107212853313564) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 774711499985092648) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7181279307) (lf 108863999754296) (lf 7181279307) (lf 7181279307)) (lf 1957999)) (node (node (lf 24740957888517) (lf 1080973869248479299) (lf 24740957888517) (lf 24740957888517)) (node (lf 11289920812058490978322) (lf 7379562416274619760686) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002018649834406084) (lf 129757942218856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783959)) (node (node (lf 29139004465171) (lf 8855211853688846254096) (lf 29139004465171) (lf 29139004465171)) (node (lf 516147) (lf 14362001484) (lf 516147) (lf 516147)) (lf 15101305045) (lf 3277079)) (node (node (lf 120958896808084) (lf 116558702215196) (lf 120958896808084) (lf 120958896808084)) (node (lf 680003) (lf 8707908112678497615880) (lf 680003) (lf 680003)) (lf 15638241445) (lf 3490145))) (node (node (node (lf 4765048839) (lf 107212987531294) (lf 4765048839) (lf 4765048839)) (node (lf 3020251147) (lf 1008898681950797864) (lf 3020251147) (lf 3020251147)) (node (lf 16040648847) (lf 127557845188696) (lf 16040648847) (lf 16040648847)) (lf 17114718443)) (node (node (lf 774704907479523460) (lf 1597516) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 64325255864341) (lf 8855446057362144362542) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881991) (lf 8560262136579375169606) (lf 122610110881991) (lf 122610110881991)) (lf 1153061708849987774)) (node (node (lf 14295670933) (lf 117657408552976) (lf 14295670933) (lf 14295670933)) (node (lf 4094074925) (lf 9372026976508780085344) (lf 4094074925) (lf 4094074925)) (lf 17114587351) (lf 3326247)) (node (node (lf 417827) (lf 92369580261406) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 8560262104693537964044) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577847527) (lf 3309935))) (node (node (node (lf 9740205152083120300036) (lf 11544059948) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11068532865973856059404) (lf 98967589650476) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7584096273) (lf 129753378816036) (lf 7584096273) (lf 7584096273)) (lf 132507124990184)) (node (node (lf 11745239183) (lf 15033172003) (lf 11745239183) (lf 11745239183)) (node (lf 9002839869819446395028) (lf 116560312827956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332287332425) (lf 141304358772929)) (node (node (lf 1302679) (lf 92369446043676) (lf 1302679) (lf 1302679)) (node (lf 8523358271) (lf 129751499767816) (lf 8523358271) (lf 8523358271)) (lf 843877) (lf 3350935)) (node (node (lf 99517145063557) (lf 95668115193886) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 118757322850326) (lf 40136939708425) (lf 40136939708425)) (lf 132506789159081) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 8855392005370522796062) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 140748629475366) (lf 119310502125705) (lf 119310502125705)) (lf 62129722466349)) (node (node (lf 11476770955) (lf 1008911880586788928) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 8855401020266358947884) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726246480931749908) (lf 129754720993336) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1103514964915290292)) (node (node (lf 9731932296) (lf 6346391609265000529936) (lf 9731932296) (lf 9731932296)) (node (lf 12953526453) (lf 139650862661696) (lf 12953526453) (lf 12953526453)) (lf 122060556353738) (lf 3260681)) (node (node (lf 972878684649324680) (lf 98966515908636) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1441222253865304120) (lf 140746616209416) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 8929278100447367282850) (lf 3375445))) (node (node (node (lf 11074084997) (lf 1080949679992627228) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 9371720700947792756776) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 108864805060676) (lf 1663115) (lf 1663115)) (lf 13503584177088541573222)) (node (node (lf 86321394720907) (lf 13423370312) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466515) (lf 900815588086579246) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 140753863966836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711438234930479196)) (node (node (lf 10182836931262867980292) (lf 98965710602256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564861) (lf 1144037459110920268) (lf 1564861) (lf 1564861)) (lf 1826911) (lf 3440925)) (node (node (lf 1288081174635470870) (lf 9371909845535072895004) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1728707) (lf 1146892) (lf 1728707) (lf 1728707)) (lf 16443547845) (lf 3228003))) (node (node (node (lf 13355786375) (lf 1080950779504255006) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 123156577386536) (lf 11611234443) (lf 11611234443)) (node (lf 130856783528078) (lf 140753058660456) (lf 130856783528078) (lf 130856783528078)) (lf 17114718383)) (node (node (lf 25840603766799) (lf 1080980466318344259) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740181) (lf 9372026949020989390894) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 9076843028238220197958) (lf 135804653068487) (lf 135804653068487)) (lf 8658083953)) (node (node (lf 117110136283269) (lf 6346391615862070296604) (lf 117110136283269) (lf 117110136283269)) (node (lf 499757) (lf 7231754255613330292744) (lf 499757) (lf 499757)) (lf 17114587295) (lf 3326251)) (node (node (lf 1466531) (lf 774706002426953758) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 129751902421006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781927) (lf 3211639))) (node (node (node (lf 11342520455) (lf 1144021519279570988) (lf 11342520455) (lf 11342520455)) (node (lf 130303739125925) (lf 7896071249239915102252) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 8707691955289546227748) (lf 1728595) (lf 1728595)) (lf 7986913395)) (node (node (lf 96217938911367) (lf 1144037461594194016) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416606359) (lf 131953475846196) (lf 12416606359) (lf 12416606359)) (lf 123709622509769) (lf 141304291655872)) (node (node (lf 1761431) (lf 7379472334386467536924) (lf 1761431) (lf 1761431)) (node (lf 1581247) (lf 6789140484234552836104) (lf 1581247) (lf 1581247)) (lf 942147) (lf 3506497)) (node (node (lf 125906229436549) (lf 8264952079822667284510) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 7305739397988488773654) (lf 57730333745223) (lf 57730333745223)) (lf 1049465172316979368) (lf 3506559))))) (node (node (node (node (node (lf 548869) (lf 774708755769425936) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 7896071241543333707806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899512329) (lf 9076843001849941131286) (lf 4899512329) (lf 4899512329)) (lf 7315742763)) (node (node (lf 13490004101) (lf 11678277678) (lf 13490004101) (lf 13490004101)) (node (lf 130304812884109) (lf 109962706092076) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 101166210285606) (lf 14430134419) (lf 14430134419)) (lf 16443662515)) (node (node (lf 1187857) (lf 1144046255204073539) (lf 1187857) (lf 1187857)) (node (lf 16577355943) (lf 954868679756578880) (lf 16577355943) (lf 16577355943)) (lf 14564368585) (lf 3195139)) (node (node (lf 14563860629) (lf 8855211860285916020764) (lf 14563860629) (lf 14563860629)) (node (lf 1564831) (lf 6789149491433807593480) (lf 1564831) (lf 1564831)) (lf 1876163) (lf 3260741))) (node (node (node (lf 1597579) (lf 878288799225069596) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 8855446048566051340318) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 1900648) (lf 128107668906121) (lf 128107668906121)) (lf 132507057873069)) (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 9371954890327439704108) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 134153572876356) (lf 134705007239381) (lf 134705007239381)) (lf 13798732086116386390102)) (node (node (lf 10134659219) (lf 8855148803294062952464) (lf 10134659219) (lf 10134659219)) (node (lf 1515689) (lf 123158724870216) (lf 1515689) (lf 1515689)) (lf 6510321693) (lf 3326223)) (node (node (lf 1279072873654419468) (lf 7896107269240841109532) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1153027620231151800) (lf 8707745983091911983112) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315693637) (lf 3391835))) (node (node (node (lf 11074183301) (lf 1144000075715338268) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468516) (lf 7896017203845363302440) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7315497029) (lf 140750642741316) (lf 7315497029) (lf 7315497029)) (lf 16175194347)) (node (node (lf 95118293082253) (lf 123156241842252) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638579221) (lf 11677564974) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 9445831945212029468728) (lf 65426915254295) (lf 65426915254295)) (lf 2089087)) (node (node (lf 99516339626131) (lf 9371846788543219826704) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 123159530176596) (lf 1466539) (lf 1466539)) (lf 6376054815) (lf 3408159)) (node (node (lf 122058542669974) (lf 139648446742556) (lf 122058542669974) (lf 122058542669974)) (node (lf 97926681079912863791333380) (lf 108861046964236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986864231) (lf 3228009))) (node (node (node (lf 13355901063) (lf 1144003926154002462) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 8264925065921484406828) (lf 1417261) (lf 1417261)) (node (lf 5167980561) (lf 6789149506826970382372) (lf 5167980561) (lf 5167980561)) (lf 7584194665)) (node (node (lf 96216999387275) (lf 1080981565829988419) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025317) (lf 109963242962996) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 9445831973799331790956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 70927023611969)) (node (node (lf 1252047977422446610) (lf 7822131141761518780444) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12685058221) (lf 91268592222216) (lf 12685058221) (lf 12685058221)) (lf 141302345474265) (lf 3162419)) (node (node (lf 55528894341157) (lf 94568603549726) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 118757188632596) (lf 15503909063) (lf 15503909063)) (lf 13282160193960349040712) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 79169938022416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 109961766567966) (lf 11745435815) (lf 11745435815)) (node (lf 7047159881) (lf 118758262374436) (lf 7047159881) (lf 7047159881)) (lf 1071986469458493610)) (node (node (lf 13490266249) (lf 12080021539) (lf 13490266249) (lf 13490266249)) (node (lf 1062952877763674252) (lf 1080958476085723180) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610181) (lf 134151559610406) (lf 64327403610181) (lf 64327403610181)) (lf 2007157)) (node (node (lf 1224988445433233416) (lf 17047249022) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974287270054) (lf 1144019866924712000) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1558297154291384394) (lf 3293443)) (node (node (lf 12416360585) (lf 95667980976156) (lf 12416360585) (lf 12416360585)) (node (lf 17114325151) (lf 107761266884616) (lf 17114325151) (lf 17114325151)) (lf 1892547) (lf 3342663))) (node (node (node (lf 1409392645) (lf 900805692213452828) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 9372026940224896368670) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258696) (lf 2015350) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 131957302050988)) (node (node (lf 24740957921293) (lf 109956263641123) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 7896017207143898185774) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 127557845188696) (lf 121510330671253) (lf 121510330671253)) (lf 16577880279)) (node (node (lf 14161436819) (lf 92368640737296) (lf 14161436819) (lf 14161436819)) (node (lf 516157) (lf 1008922871206674508) (lf 516157) (lf 516157)) (lf 761933) (lf 3195157)) (node (node (lf 103914386137229) (lf 1008892084881031196) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 9002902895471056437256) (lf 565315) (lf 565315)) (lf 15906709733) (lf 3318163))) (node (node (node (lf 2617319431) (lf 878307491057238046) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962452104) (lf 105564391079976) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16040681671) (lf 134153707094086) (lf 16040681671) (lf 16040681671)) (lf 17114734831)) (node (node (lf 774698310208405636) (lf 131954482479180) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412501) (lf 8855401021365870575662) (lf 64324987412501) (lf 64324987412501)) (node (lf 103366625961301253300994070) (lf 8707836088069808390212) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304358953199)) (node (node (lf 14295474325) (lf 1143993478645645328) (lf 14295474325) (lf 14295474325)) (node (lf 4362575917) (lf 131955757547606) (lf 4362575917) (lf 4362575917)) (lf 17114603743) (lf 3227941)) (node (node (lf 303139) (lf 756691603917439006) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 8560172032700990390284) (lf 117111478853765) (lf 117111478853765)) (lf 16577798375) (lf 3342701))) (node (node (node (lf 9740205138888510980100) (lf 900814488306286627) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068316684945203691532) (lf 7896017206044386557996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7584096329) (lf 108862657576996) (lf 7584096329) (lf 7584096329)) (lf 141303419363565)) (node (node (lf 9731956871) (lf 1144031961552699459) (lf 9731956871) (lf 9731956871)) (node (lf 6936804533563976614036) (lf 12080218164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53332287348821) (lf 70926084087873)) (node (node (lf 1237139) (lf 7084306414808068325404) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 108860778528776) (lf 1564735) (lf 1564735)) (lf 140752589668572) (lf 3391803)) (node (node (lf 99517413531813) (lf 7895990176750040891422) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 134150351650836) (lf 4899528773) (lf 4899528773)) (lf 132506789388489) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 1080943082922860560) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 1080950779504328734) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147973) (lf 101166210285606) (lf 128106595147973) (lf 128106595147973)) (lf 7315742765)) (node (node (lf 2885787659) (lf 105558217089088) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810447) (lf 8855392013067104190508) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632900) (lf 9003056034351061729318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706416615636)) (node (node (lf 79724123619464) (lf 85771570872336) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989973884518550) (lf 123158187999296) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1827027) (lf 3547567)) (node (node (lf 101165137297544) (lf 7896017197248293535772) (lf 101165137297544) (lf 101165137297544)) (node (lf 11806492703664705601592) (lf 129751499767816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925283) (lf 3178833))) (node (node (node (lf 4630814725) (lf 954848888547205148) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335525) (lf 8264916056523206393896) (lf 101716168335525) (lf 101716168335525)) (node (lf 5167996939) (lf 118759604551736) (lf 5167996939) (lf 5167996939)) (lf 69826572574767)) (node (node (lf 42333143932933) (lf 1080973874818842696) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482931) (lf 864786791067549742) (lf 1482931) (lf 1482931)) (node (lf 8117540287063797563540) (lf 130857453863016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577781975)) (node (node (lf 46732801122323) (lf 94567664025616) (lf 46732801122323) (lf 46732801122323)) (node (lf 516139) (lf 1144031961552699468) (lf 516139) (lf 516139)) (lf 15101304989) (lf 3326231)) (node (node (lf 120958896808076) (lf 8265105201110486532124) (lf 120958896808076) (lf 120958896808076)) (node (lf 1614019) (lf 9003056017858387312648) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3514795))) (node (node (node (lf 9597689991) (lf 954849988058832926) (lf 9597689991) (lf 9597689991)) (node (lf 7181017131) (lf 11274911784) (lf 7181017131) (lf 7181017131)) (node (lf 130856783528134) (lf 134154915053656) (lf 130856783528134) (lf 130856783528134)) (lf 16040943791)) (node (node (lf 1171471) (lf 139646433067043) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 123156980039726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415303) (lf 9002983994349209714758) (lf 135804250415303) (lf 135804250415303)) (lf 1153061708313116862)) (node (node (lf 99516339626117) (lf 123154966773776) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 139653010145376) (lf 4094074909) (lf 4094074909)) (lf 14967038111) (lf 3408169)) (node (node (lf 1351843) (lf 6420241643651337650206) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 8707836057283482812428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911047) (lf 3342703))) (node (node (node (lf 9731907719) (lf 11543273516) (lf 9731907719) (lf 9731907719)) (node (lf 90673421238057828838834188) (lf 9371756731943835041836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513271053890715720) (lf 134151425392676) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 140753663541484)) (node (node (lf 96217938911371) (lf 15033720928) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 117659824472116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709622509781) (lf 141303419248833)) (node (node (lf 14429708439) (lf 9371702679952213475356) (lf 14429708439) (lf 14429708439)) (node (lf 4228243487) (lf 134149546344456) (lf 4228243487) (lf 4228243487)) (lf 827459) (lf 3375425)) (node (node (lf 125906229469349) (lf 9371729702649489375262) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 127553416003606) (lf 5973286983) (lf 5973286983)) (lf 1080992019110461640) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 9664225296) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 116558836432926) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 1507384) (lf 128106595147913) (lf 128106595147913)) (lf 7315693645)) (node (node (lf 13624254603) (lf 1080969471201927232) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 117659287601196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311307530437) (lf 118760409858116) (lf 119311307530437) (lf 119311307530437)) (lf 134705476960436)) (node (node (lf 1543675923) (lf 6420178585559972954128) (lf 1543675923) (lf 1543675923)) (node (lf 12416622761) (lf 954873077803089992) (lf 12416622761) (lf 12416622761)) (lf 1810525) (lf 3326217)) (node (node (lf 118759605059720) (lf 7822284264148849655836) (lf 118759605059720) (lf 118759605059720)) (node (lf 141300197744825) (lf 8560117987306438590472) (lf 141300197744825) (lf 141300197744825)) (lf 7852597349) (lf 3424597))) (node (node (node (lf 13221568645) (lf 1080971123422527516) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160357) (lf 7084333443002902364200) (lf 128105521160357) (lf 128105521160357)) (node (lf 5167996997) (lf 118760409858116) (lf 5167996997) (lf 5167996997)) (lf 110621361578709332567834670)) (node (node (lf 95117487743115) (lf 1144024264971190339) (lf 95117487743115) (lf 95117487743115)) (node (lf 1990835) (lf 109962840309806) (lf 1990835) (lf 1990835)) (node (lf 9003002018649834291348) (lf 7969885253729721565240) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1711438234930479164)) (node (node (lf 10182981059645083369476) (lf 864770298393133072) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 16107044940) (lf 1548467) (lf 1548467)) (lf 6510338135) (lf 3473693)) (node (node (lf 1288081174635470862) (lf 8855446047466539712540) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1613893) (lf 107761535320076) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 3260771))) (node (node (node (lf 10134610055) (lf 10603487262) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 131952670539816) (lf 15772000427) (lf 15772000427)) (node (lf 130856783495310) (lf 134156257230956) (lf 130856783495310) (lf 130856783495310)) (lf 9372026984762366017710)) (node (node (lf 25840603750411) (lf 14227767331) (lf 25840603750411) (lf 25840603750411)) (node (lf 99517816152213) (lf 139649654702126) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 8707908156658962727000) (lf 135804116066455) (lf 135804116066455)) (lf 8658083937)) (node (node (lf 7822230220957683957892) (lf 6420178592157042720796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499741) (lf 7305541231908302716936) (lf 499741) (lf 499741)) (lf 1843297) (lf 3375405)) (node (node (lf 1351717) (lf 7822194193255813709854) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 90169885884436) (lf 14430052551) (lf 14430052551)) (lf 15503777959) (lf 3252619))) (node (node (node (lf 13490004103) (lf 864786796906020910) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125901) (lf 8265006130714777223212) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 8707908128071660404772) (lf 5839167571) (lf 5839167571)) (lf 7852679219)) (node (node (lf 10671480967) (lf 1144037463741677664) (lf 10671480967) (lf 10671480967)) (node (lf 12819308711) (lf 139650057355316) (lf 12819308711) (lf 12819308711)) (lf 15101272279) (lf 1157564758318907584)) (node (node (lf 118208171532435) (lf 774704902915325980) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 7231862342004387381256) (lf 12953575599) (lf 12953575599)) (lf 106994141370981130044981282) (lf 3522881)) (node (node (lf 6641602578041397330052) (lf 8855247890182446678046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166964745) (lf 7969822184643240591382) (lf 48933166964745) (lf 48933166964745)) (lf 1080992019110232232) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 864780748316999696) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 8265006123018195828766) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 91270471270436) (lf 57730333745221) (lf 57730333745221)) (lf 16040960235)) (node (node (lf 11342585993) (lf 11677491246) (lf 11342585993) (lf 11342585993)) (node (lf 846771849111306380) (lf 954857684640301100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309182611) (lf 107763280150566) (lf 16309182611) (lf 16309182611)) (lf 16577880275)) (node (node (lf 1140973581) (lf 1144046259834699888) (lf 1140973581) (lf 1140973581)) (node (lf 16577454247) (lf 1008911876090331200) (lf 16577454247) (lf 16577454247)) (lf 15101272265) (lf 3219847)) (node (node (lf 12416376969) (lf 94568469331996) (lf 12416376969) (lf 12416376969)) (node (lf 2089151) (lf 7231871349203642138632) (lf 2089151) (lf 2089151)) (lf 1876131) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 783712101566103580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 123155906297886) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258756) (lf 1933420) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 132507057823917)) (node (node (lf 24740957888523) (lf 1144019869408149568) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 131952938975276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771141) (lf 127556637229126) (lf 134704738771141) (lf 134704738771141)) (lf 1684411689229664342)) (node (node (lf 12013707411) (lf 86871082516496) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 131954818023496) (lf 12953526453) (lf 12953526453)) (lf 6241820749) (lf 3408145)) (node (node (lf 1279072875734867988) (lf 109961632350236) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 140750441922748) (lf 9002893888271801679880) (lf 140750441922748) (lf 140750441922748)) (lf 7315693605) (lf 3440987))) (node (node (node (lf 13221666949) (lf 1144021518205829148) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 98967321215016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5167947789) (lf 118760544075846) (lf 5167947789) (lf 5167947789)) (lf 132507192090799)) (node (node (lf 95118293049477) (lf 123158389325900) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864371) (lf 1144009971320061998) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 8707755023276515573828) (lf 65426781003799) (lf 65426781003799)) (lf 14093889002893308837950)) (node (node (lf 117110136283283) (lf 1008885487811264528) (lf 117110136283283) (lf 117110136283283)) (node (lf 104466222563498) (lf 131955623329876) (lf 104466222563498) (lf 104466222563498)) (lf 8523603999) (lf 3490079)) (node (node (lf 122058542669966) (lf 6346436652957855711262) (lf 122058542669966) (lf 122058542669966)) (node (lf 97926681115941660810297348) (lf 118756651761676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927719) (lf 3342697))) (node (node (node (lf 13356032135) (lf 11275624488) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 95669054717996) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096333) (lf 8560036937906308562980) (lf 7584096333) (lf 7584096333)) (lf 8657969261)) (node (node (lf 9731956875) (lf 14362632278) (lf 9731956875) (lf 9731956875)) (node (lf 103915996881045) (lf 954862082686812212) (lf 103915996881045) (lf 103915996881045)) (lf 9076798002144061472918) (lf 8657969249)) (node (node (lf 1252047976952643590) (lf 7895918118056491204636) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12685058205) (lf 1114120) (lf 12685058205) (lf 12685058205)) (lf 1153045214564942040) (lf 3277107)) (node (node (lf 88255274378863047984037892) (lf 7379481342685233922078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036103) (lf 127553281785876) (lf 14430036103) (lf 14430036103)) (lf 108807456308923179341512744) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 107212048007184) (lf 1106053) (lf 1106053)) (node (lf 96218610196615) (lf 954849988058906654) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973286921) (lf 127554355527716) (lf 5973286921) (lf 5973286921)) (lf 1941613)) (node (node (lf 7379454313395251101828) (lf 12080930868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709974640019669132) (lf 11543347244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 140748629475366) (lf 48933972254741) (lf 48933972254741)) (lf 7852433461)) (node (node (lf 79724190736521) (lf 7084252365015470014480) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287270038) (lf 116561118134336) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1827037) (lf 3326211)) (node (node (lf 14563844233) (lf 9371729701549977747484) (lf 14563844233) (lf 14563844233)) (node (lf 1581121) (lf 108860778528776) (lf 1581121) (lf 1581121)) (lf 1892515) (lf 3244363))) (node (node (node (lf 2483134469) (lf 900827138327379996) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 139648580960286) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874296242312) (lf 2097280) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 130307833233580)) (node (node (lf 42333143965709) (lf 109964249628744) (lf 42333143965709) (lf 42333143965709)) (node (lf 3557187603) (lf 8264952088618760306734) (lf 3557187603) (lf 3557187603)) (node (lf 134705007206549) (lf 129756868477016) (lf 134705007206549) (lf 134705007206549)) (lf 140204310323415)) (node (node (lf 945853788350218387) (lf 7084324422609508073488) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499763) (lf 14227767372) (lf 499763) (lf 499763)) (lf 6241755165) (lf 3277077)) (node (node (lf 103364630315148) (lf 1080949679992700956) (lf 103364630315148) (lf 103364630315148)) (node (lf 581699) (lf 8560262102494514708488) (lf 581699) (lf 581699)) (lf 16443580645) (lf 3375457))) (node (node (node (lf 1543626759) (lf 900806791725080606) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 135253218738246) (lf 13624729743) (lf 13624729743)) (lf 140203907735727)) (node (node (lf 774704907479523466) (lf 1335372) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 9002983993249698086980) (lf 119311441748167) (lf 119311441748167)) (lf 141304358953151)) (node (node (lf 12147925125) (lf 116557896908816) (lf 12147925125) (lf 12147925125)) (node (lf 4362575901) (lf 139652339056726) (lf 4362575901) (lf 4362575901)) (lf 15101321375) (lf 3309861)) (node (node (lf 319523) (lf 7895963155152276619294) (lf 319523) (lf 319523)) (node (lf 1026937276696404162) (lf 7969885229540465754124) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15638257863) (lf 3244399))) (node (node (node (lf 79791760605864921497911300) (lf 1080958476085649452) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865973856059428) (lf 8264952087519248678956) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510157841) (lf 118758262374436) (lf 6510157841) (lf 6510157841)) (lf 141303419363561)) (node (node (lf 96217938927759) (lf 1080987066810892384) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759972) (lf 1144013269854945332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 48934106603593) (lf 141304358904033)) (node (node (lf 14429642899) (lf 7895963154052764991516) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 118756383326216) (lf 4362592303) (lf 4362592303)) (lf 140752589668568) (lf 3473723)) (node (node (lf 95119098552453) (lf 8264925058224903012382) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 1228822) (lf 48933166964805) (lf 48933166964805)) (lf 132506789388457) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 1080971122617221136) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 10603823134) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 118758396592166) (lf 110514274869385) (lf 110514274869385)) (lf 7584194637)) (node (node (lf 5033287691) (lf 954868679756505152) (lf 5033287691) (lf 5033287691)) (node (lf 61026049777679) (lf 116559775957036) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 107764488110136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134706416615604)) (node (node (lf 9731948684) (lf 9371648630159615164432) (lf 9731948684) (lf 9731948684)) (node (lf 1515577) (lf 9371954901322555981888) (lf 1515577) (lf 1515577)) (lf 1827019) (lf 3178761)) (node (node (lf 118757323341960) (lf 8264952078723155656732) (lf 118757323341960) (lf 118757323341960)) (node (lf 1441222253865320508) (lf 130851011411976) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1990851) (lf 3211601))) (node (node (node (lf 9463472261) (lf 963856087935901724) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 8855211866882985787432) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175328511995280900106) (lf 127555697705016) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 69826438324271)) (node (node (lf 42334217805837) (lf 13422362659) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 8265006131814288850990) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 140753058660456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1144050111280365782)) (node (node (lf 29139004465157) (lf 783705505100316688) (lf 29139004465157) (lf 29139004465157)) (node (lf 417835) (lf 1080987063388209228) (lf 417835) (lf 417835)) (lf 14832803997) (lf 3375389)) (node (node (lf 990895282651824268) (lf 8855401011470265925660) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1630403) (lf 9445795890026731372552) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3539297))) (node (node (node (lf 10134560903) (lf 963857187447791646) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 1144006672785178664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122059348295822) (lf 140751984918616) (lf 122059348295822) (lf 122059348295822)) (lf 17114718439)) (node (node (lf 17043571204107) (lf 139646433067075) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025196665124454420) (lf 9371954891426951331886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 9445705852119044259910) (lf 119311441649815) (lf 119311441649815)) (lf 1148553160883421374)) (node (node (lf 117108525670533) (lf 131951059927056) (lf 117108525670533) (lf 117108525670533)) (node (lf 499765) (lf 139654083887216) (lf 499765) (lf 499765)) (lf 2089183) (lf 3457321)) (node (node (lf 1368227) (lf 6641602572536254922782) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 1163278) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040911015) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 13087637548) (lf 92918464454791) (lf 92918464454791)) (node (lf 11068532865973856010252) (lf 864785691555921964) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1513271052548505616) (lf 140748495257636) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 140753663541480)) (node (node (lf 10671480971) (lf 15033172035) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424645268) (lf 8855446060660679245876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 119311441764553) (lf 141304291786976)) (node (node (lf 1237127) (lf 6641602571436743295004) (lf 1237127) (lf 1237127)) (node (lf 8523341871) (lf 140746616209416) (lf 8523341871) (lf 8523341871)) (lf 876647) (lf 3408193)) (node (node (lf 99517413499013) (lf 810734799445983262) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028807) (lf 134150485868566) (lf 7047028807) (lf 7047028807)) (lf 1080992019110461608) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 8855401012569777553438) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 1605700) (lf 128107668906181) (lf 128107668906181)) (lf 7315693613)) (node (node (lf 11476787339) (lf 1080971125838446656) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 9371909854331165917228) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771155) (lf 127556503011396) (lf 134704738771155) (lf 134704738771155)) (lf 2023543)) (node (node (lf 3422724115) (lf 7084261372214724771856) (lf 3422724115) (lf 3422724115)) (node (lf 1515701) (lf 13422395464) (lf 1515701) (lf 1515701)) (lf 6510321749) (lf 3178765)) (node (node (lf 118759605043336) (lf 8265006121918684200988) (lf 118759605043336) (lf 118759605043336)) (node (lf 141300197728441) (lf 8707691939896383438856) (lf 141300197728441) (lf 141300197728441)) (lf 7047258181) (lf 3539285))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 7895990182247599030312) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315497035) (lf 127556503011396) (lf 7315497035) (lf 7315497035)) (lf 13503521126143666995246)) (node (node (lf 95118293049483) (lf 116553870311491) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308920467) (lf 963865983540887598) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 9076689898154307928120) (lf 1761367) (lf 1761367)) (lf 1711438234930348092)) (node (node (lf 10537312403) (lf 105562780467216) (lf 10537312403) (lf 10537312403)) (node (lf 1548459) (lf 1144046255204073548) (lf 1548459) (lf 1548459)) (lf 8523620447) (lf 3490077)) (node (node (lf 10551960982613777367054) (lf 123155772080156) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 118756651761676) (lf 46734412161093) (lf 46734412161093)) (lf 15369543845) (lf 3309923))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 139649252048936) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770662473870) (lf 140753327095916) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1974385)) (node (node (lf 25840603750407) (lf 14228414548) (lf 25840603750407) (lf 25840603750407)) (node (lf 103916265447589) (lf 864790089602433076) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 9076843038133824847960) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658083905)) (node (node (lf 1237015) (lf 6641539521041959993372) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 7969624018563054534664) (lf 12953559221) (lf 12953559221)) (lf 6510338137) (lf 3391789)) (node (node (lf 29140078370853) (lf 7895981169550786134046) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 1212436) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266164902) (lf 3342711))) (node (node (node (lf 9731907717) (lf 1008901984982138926) (lf 9731907717) (lf 9731907717)) (node (lf 103915460010125) (lf 8855301941074556616748) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 9003056033251550101540) (lf 14430150867) (lf 14430150867)) (lf 7986896947)) (node (node (lf 11745222791) (lf 16107462768) (lf 11745222791) (lf 11745222791)) (node (lf 12416508055) (lf 900825483691229248) (lf 12416508055) (lf 12416508055)) (lf 14564384969) (lf 1157564758318907584)) (node (node (lf 14429642899) (lf 7822194192156302082076) (lf 14429642899) (lf 14429642899)) (node (lf 12953575583) (lf 8560027915313891016712) (lf 12953575583) (lf 12953575583)) (lf 1892581) (lf 3547567)) (node (node (lf 8412526040113757855906) (lf 98966650126366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 9076626829067826954262) (lf 57729259986953) (lf 57729259986953)) (lf 1080992018976014504) (lf 1335363))))) (node (node (node (node (node (lf 286739) (lf 900799095143686160) (lf 286739) (lf 286739)) (node (lf 10847144907794660253730) (lf 105563719991326) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 48933166948361) (lf 1343524) (lf 48933166948361) (lf 48933166948361)) (lf 15906726059)) (node (node (lf 13490069641) (lf 1144009973803499566) (lf 13490069641) (lf 13490069641)) (node (lf 1062952877763674276) (lf 963864884029259820) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8929188018558074372242) (lf 118758396592166) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880243)) (node (node (lf 1140973577) (lf 17046986878) (lf 1140973577) (lf 1140973577)) (node (lf 16577257623) (lf 1080969471202000960) (lf 16577257623) (lf 16577257623)) (lf 1008925627905638600) (lf 3227907)) (node (node (lf 14563860617) (lf 7895990175650529263644) (lf 14563860617) (lf 14563860617)) (node (lf 12819226783) (lf 8560036922513145774088) (lf 12819226783) (lf 12819226783)) (lf 1925351) (lf 3162439))) (node (node (node (lf 872488965) (lf 810733699330375708) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 9371954882630858309662) (lf 31338833158153) (lf 31338833158153)) (node (lf 972888033719779464) (lf 1949806) (lf 972888033719779464) (lf 972888033719779464)) (lf 131957302051044)) (node (node (lf 42333143932939) (lf 1144019866924638272) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664227982) (lf 9372026947921477763116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307415701) (lf 129755660517446) (lf 119311307415701) (lf 119311307415701)) (lf 140204310421719)) (node (node (lf 14161191059) (lf 9371657637358869921808) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 139651399532616) (lf 12416622761) (lf 12416622761)) (lf 761941) (lf 3358995)) (node (node (lf 1279072875734867980) (lf 954848888547278876) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 140750441922744) (lf 7969885227341442498568) (lf 140750441922744) (lf 140750441922744)) (lf 7852564549) (lf 3490139))) (node (node (node (lf 13221798021) (lf 783715955963707422) (lf 13221798021) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 864783492532666408) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7315496973) (lf 127556637229126) (lf 7315496973) (lf 7315496973)) (lf 16175194343)) (node (node (lf 6346382602072256233604) (lf 131948912148515) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 29140480991253) (lf 8265096203806836424750) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 9002902928456405270596) (lf 65426780905495) (lf 65426780905495)) (lf 14093889002892771967038)) (node (node (lf 10537312389) (lf 1080943082922934288) (lf 10537312389) (lf 10537312389)) (node (lf 1548349) (lf 139652204838996) (lf 1548349) (lf 1548349)) (lf 15101321431) (lf 3522847)) (node (node (lf 999903581552427150) (lf 6420223629252828135454) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681115943859833552900) (lf 7305793435686459179020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 6912794663) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 11274838056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 7084360466799689891884) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510190609) (lf 9002758795676143108132) (lf 6510190609) (lf 6510190609)) (lf 8657969257)) (node (node (lf 87420906365063) (lf 14362001475) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702859460757) (lf 963869282075770932) (lf 134702859460757) (lf 134702859460757)) (lf 9076798001593970114710) (lf 8657969217)) (node (node (lf 1252047977422446598) (lf 8264852999531353325596) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12684992669) (lf 101164197019656) (lf 12684992669) (lf 12684992669)) (lf 123709958095064) (lf 3424565)) (node (node (lf 88255274414891845003001860) (lf 783713201681711134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 129752305074196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132506789404873) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 963849490866397200) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 963857187447865374) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028745) (lf 140748495257636) (lf 7047028745) (lf 7047028745)) (lf 7584194667)) (node (node (lf 1138699) (lf 12080144436) (lf 1138699) (lf 1138699)) (node (lf 1062952877763625100) (lf 1144008871808434220) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327403610133) (lf 8560118003799113007142) (lf 64327403610133) (lf 64327403610133)) (lf 134706483601589)) (node (node (lf 79724123619464) (lf 702640711807500304) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107986675349635222) (lf 117660629778496) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1810643) (lf 3416479)) (node (node (lf 14564139157) (lf 7379508363183486566428) (lf 14564139157) (lf 14564139157)) (node (lf 1441187619047702584) (lf 118756383326216) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990891) (lf 3293515))) (node (node (node (lf 4630618117) (lf 85767007789084) (lf 4630618117) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 7379472340983537303592) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663051) (lf 107764488110136) (lf 1663051) (lf 1663051)) (lf 131957302001836)) (node (node (lf 42334217707533) (lf 954873077803057219) (lf 42334217707533) (lf 42334217707533)) (node (lf 7717953587) (lf 98967723868206) (lf 7717953587) (lf 7717953587)) (node (lf 134704470204565) (lf 134154915053656) (lf 134704470204565) (lf 134704470204565)) (lf 17114783975)) (node (node (lf 1220629) (lf 774698305845559312) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 1080981565829988428) (lf 499755) (lf 499755)) (lf 761885) (lf 3162391)) (node (node (lf 120956816359564) (lf 10469605404) (lf 120956816359564) (lf 120956816359564)) (node (lf 614467) (lf 8707836055084459556872) (lf 614467) (lf 614467)) (lf 15638241477) (lf 3408225))) (node (node (node (lf 2617434119) (lf 86866519416862) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 963862685006004264) (lf 3154485291) (lf 3154485291)) (node (lf 14966907023) (lf 140750776959046) (lf 14966907023) (lf 14966907023)) (lf 16175194287)) (node (node (lf 774704907278172292) (lf 622659) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864357) (lf 9371909855430677545006) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 8707908145663846449220) (lf 119311441748119) (lf 119311441748119)) (lf 1153061708850118878)) (node (node (lf 14295408773) (lf 9371900831738748370960) (lf 14295408773) (lf 14295408773)) (node (lf 532541) (lf 131956428636256) (lf 532541) (lf 532541)) (lf 1827031) (lf 3162407)) (node (node (lf 352291) (lf 8264898036627138740254) (lf 352291) (lf 352291)) (node (lf 954873085387358340) (lf 8560181039900245147660) (lf 954873085387358340) (lf 954873085387358340)) (lf 15638257831) (lf 3285391))) (node (node (node (lf 9740205152083120300038) (lf 11543085091) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11068532857727317475340) (lf 8855247897879028072492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7583899665) (lf 127554355527716) (lf 7583899665) (lf 7583899665)) (lf 141303419347177)) (node (node (lf 10671497359) (lf 1080987068958376032) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424759956) (lf 8855392017465150701620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332287348809) (lf 141304358904001)) (node (node (lf 10671546503) (lf 8264898035527627112476) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 127552476479496) (lf 4362592287) (lf 4362592287)) (lf 140752589652184) (lf 3522875)) (node (node (lf 125905692598437) (lf 8855220868584682405918) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 108861718052886) (lf 57729259987013) (lf 57729259987013)) (lf 128108474212521) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 9663963152) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1144001175227039774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906183) (lf 127554489745446) (lf 128107668906183) (lf 128107668906183)) (lf 7584194605)) (node (node (lf 9597722763) (lf 963875879145463872) (lf 9597722763) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 8265105209906579554348) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400632852) (lf 127555697705016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706416484532)) (node (node (lf 9731948680) (lf 6198817656675055681552) (lf 9731948680) (lf 9731948680)) (node (lf 35737953542185) (lf 131954281152576) (lf 35737953542185) (lf 35737953542185)) (lf 1728715) (lf 3211529)) (node (node (lf 118759605059732) (lf 8855247889082935050268) (lf 118759605059732) (lf 118759605059732)) (node (lf 1441222253865320504) (lf 134149546344456) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 1990819) (lf 3293521))) (node (node (node (lf 10000343173) (lf 1008913529384468508) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 94569274638376) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925323) (lf 140749837434936) (lf 1925323) (lf 1925323)) (lf 69826438291503)) (node (node (lf 81000834017446539126980612) (lf 13422362691) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 105564793733166) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 140753327095916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8658002029)) (node (node (lf 46732801187861) (lf 95667175669776) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371881738282) (lf 15033172044) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 123160135106716) (lf 3391773)) (node (node (lf 1288081172555022350) (lf 117658213859356) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1663171) (lf 78074720927756) (lf 1663171) (lf 1663171)) (lf 15906676901) (lf 3195235))) (node (node (node (lf 11208302727) (lf 1008895937332641822) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 116559507521576) (lf 11745468587) (lf 11745468587)) (node (lf 130855441318030) (lf 134155988795496) (lf 130855441318030) (lf 130855441318030)) (lf 16040911023)) (node (node (lf 17043571204103) (lf 139651063988300) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716973740197) (lf 131953073193006) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 8707908146763358076998) (lf 135804116164807) (lf 135804116164807)) (lf 2105473)) (node (node (lf 117110136348821) (lf 139647641436176) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 76974940848136) (lf 4094009373) (lf 4094009373)) (lf 1826975) (lf 3309867)) (node (node (lf 1400995) (lf 7084324430306089467934) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 129751902421006) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16577781959) (lf 3162487))) (node (node (node (lf 110510650499207) (lf 1144008871808360492) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119232770189) (lf 7822284272944942678060) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513271053890715664) (lf 8560118002699601379364) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 140753663525096)) (node (node (lf 11745222795) (lf 15033983072) (lf 11745222795) (lf 11745222795)) (node (lf 12416606375) (lf 123157382692916) (lf 12416606375) (lf 12416606375)) (lf 14564384981) (lf 141304291786944)) (node (node (lf 14429642887) (lf 7084324429206577840156) (lf 14429642887) (lf 14429642887)) (node (lf 8523341855) (lf 6125057697579801018376) (lf 8523341855) (lf 8523341855)) (lf 843843) (lf 3473729)) (node (node (lf 125906229502117) (lf 7896017198347805163550) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528713) (lf 135249997512726) (lf 4899528713) (lf 4899528713)) (lf 8855486620552901755048) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 1144003925214478352) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 117658348077086) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 1622086) (lf 119310502109321) (lf 119310502109321)) (lf 7315497005)) (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 8855446056262632734764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 129755526299716) (lf 134704470319301) (lf 134704470319301)) (lf 69826975260759)) (node (node (lf 3422740499) (lf 711647911062257680) (lf 3422740499) (lf 3422740499)) (node (lf 12953526441) (lf 116561655005256) (lf 12953526441) (lf 12953526441)) (lf 6510321741) (lf 3162383)) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 106115624304824) (lf 7969876220142187741192) (lf 106115624304824) (lf 106115624304824)) (lf 7047258149) (lf 3408215))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160329) (lf 95668786282536) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336231399437) (lf 129755526299716) (lf 42336231399437) (lf 42336231399437)) (lf 13503584177088541573166)) (node (node (lf 86321394720901) (lf 116561319460940) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 1008901980485681198) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 9076770962947600744504) (lf 65426915254343) (lf 65426915254343)) (lf 1711438234393477180)) (node (node (lf 12147925139) (lf 9371810759746200797200) (lf 12147925139) (lf 12147925139)) (node (lf 1564851) (lf 17046683724) (lf 1564851) (lf 1564851)) (lf 6510338079) (lf 3522845)) (node (node (lf 104464276177038) (lf 9371954881531346681884) (lf 104464276177038) (lf 104464276177038)) (node (lf 55531042086981) (lf 129751768203276) (lf 55531042086981) (lf 55531042086981)) (lf 7449944167) (lf 3342691))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 7084333445201925619756) (lf 15772016811) (lf 15772016811)) (node (lf 6510190665) (lf 140753863966836) (lf 6510190665) (lf 6510190665)) (lf 7584211053)) (node (node (lf 9961448974183116652550) (lf 14227767363) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447573) (lf 105565196386356) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 9003074076237361938520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 70927023743073)) (node (node (lf 47830836371475) (lf 7379409283991684235292) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559213) (lf 78074452492296) (lf 12953559213) (lf 12953559213)) (lf 12987084341976450695256) (lf 3457325)) (node (node (lf 55528894308389) (lf 8264916051025648255006) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512007) (lf 107762072190996) (lf 13490512007) (lf 13490512007)) (lf 57731139051561) (lf 3449251))) (node (node (node (lf 110510650499205) (lf 1008913530592428078) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 105564659515436) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309199059) (lf 9003074047650059616292) (lf 16309199059) (lf 16309199059)) (lf 7718199347)) (node (node (lf 11745353871) (lf 16107044931) (lf 11745353871) (lf 11745353871)) (node (lf 16577405095) (lf 8265042170506912530496) (lf 16577405095) (lf 16577405095)) (lf 123709622493385) (lf 141303352131776)) (node (node (lf 10671546503) (lf 7895981168451274506268) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 8707601867903835865096) (lf 17114341567) (lf 17114341567)) (lf 1925349) (lf 3178821)) (node (node (lf 8412490009117514285188) (lf 7379562407478526738462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 8560181045397803286550) (lf 5973286981) (lf 5973286981)) (lf 7449976939) (lf 734173610343907344))))))
set_option maxRecDepth 524288 in
private def p25892 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ee0e981fa9a230d6c68843d187660f421e6c3b307991f662aa87d888b7175c22d4d93870a364a6b3c3b31acd38be1a1834106150a3e0b4802485130a2419e828e9c5b144422c4e2b80760ed42dc83d09c53193c3384e27825e065a712c01f018d388e07881149c4310641da84d30621387e2868e118a221152700c5b505bd347e1c08d1e9bdb143c70842f785ee0d12399c5d11bd91a963528e010e6538761c181be9c37145c2734e199a5a0e3a701c1270a31372e2558dca878b0eac1e24ded8d961ad26bfc5b31a991f8e07b80248fbb181431341e58e3607942f247d98cb235fa3dbc11b02c9136626c8e0289b7018c6f6444f889e146222dc3b500c6136c1f340078b8617fc35287d90fba1f8c3b887b70e6615ec003816488af115c28a845a8e3f1f8438f47cd8fb61f323a8c7510ee21f4a70bc6ed0ed3152c2b547318fea1da419b47198e621f3c38c4dfd8b9a37f270ac37f0dde0e92709c5490ac915c634086b489770b44248813a87af15c41eb44b7896e143c25d4e118a1a1372707c5ad0cda36821e9c3b307a5383629a81ae9c17172c2fa4e098a2e145426e4e0786f20c2419d839e8eff173c11c842100e11cbe018848d02360f140b2877f0fc21cba16fc3b300820f4216cc2df05b20d12702c5ff0c4137b62e683b5082e37b217cc2f9068937f62d78dfc9c07135c28c4d7b876a172c20b8d7a860b05e40cd430386060c141a24e018ee21f723ebc7e10fad37fe2e6841300e316bc2fc406f803e033a000c06f000201c26fec4130be537ee39b87429bf306ac0ad4209839a08240374df7871615640e144e58b1e1a4a271c4e30a2613926fac4f708fa13826f9c6810b7216623bdc3b30ef50c462eb805907cd0c3e187833f062137c62d685f88e431f6c3904def8b2a16246f6c4d507cd37ae3e7873085eb07c40ac82f185ea0cec1784de98a7a0ddc6f3c6c51bcb33f40dc4de38a9e0f6c26e4de18a62151c2b34ddf829614d425a4ddd8a9215aa6edc5550c961b3a6a8c3891aa137661c286d09baf074c01f81fa9bab0dbc29f8d8c8d371a344d846978a6213fc2b3462f8d36160434b462b8c5e15fc3154dd38a5602bc6c7861f04e237463f6875f8faa1d7a6e7c45b08a6027c0804dcd8b7a080a6e5c4a10a31372634085b90d29371e2a681c49b8b03d40124dc387020c223e2c57d0afe196a0f2c7710f8900b60e5802d04d207926e0c097020136fe2a785189b7b025c0654dbb8a1a1444229456f876614c41ea456d8ade14342b6476f866e1df43b74db9850e0a3c12c80c89aa70e1c6a94db78a9a159a6dac097019111fe23f86889b67075c12c80249b630dec1cf4daf81d6045a6d6c01b0b3136ae2e383d7875a0f5a1ecc3ad00a20f623a7c2b306890826104874f0e29133e09484cf090d1d262a484548e2f1d243f187168f2f1eac3cb4da98926369e3f5879b8fbe1e6a6d2c5990d0a14626d1c55b0dfd36862e485f48fcf0db41c8470f8fce1c3c3d7855e9b3f0d341c94d9d869e1aea1e1c3ab07851e1e3f087869b37301c611821f182136660e581e49b2f0eac2ce8401078536562a4856681a315641c586d2819b033400780d09a1b0e0c6864d8d9b1a157a6c9c5510d621b426c8c36d1ae1363e1ac861f0d7d36361ca8d8b8f621ecc3bc4d89969e1b645a94d87944e1b645114d859b0a2c5436c8b109b0b1b9c36e8b508753157c24781a4874f0ea419c83a68e0b01141e7470380161c143814d838d8e36063f987ac9aff0e2436a4d7d8b5e0f326bdc4d307cd35e624f84a90a3135de2d685f49aeb0aec1a24d7385660c2a6b8c34f072935be1cc89af015e26126b6c3b303a6011c0124d6b8b6a0f326b4c5b507a91cae3f1872a9acf16f402383d09a8f1f8c3a447419a8e1d026b2c1ed004935766ae87409ac718c41524cf18a6633c26b0c0ff0549357e1b383969abb1fd43d64d5b8282053c0124d5981fe355e12b82a4872f14d41cb4d55865234e26a9c55701fe07126a8c5550cb21b4a6a7c36107491e0e3c1872d8f9e1cb23e3c7db0f8d353634086928f031f8c3c04d4b8e6e1eba3aec7e90eb9352668387ae9a8f1fd43f2478586c206ca3a6c7850f561d326a2c7810fc61f02558c37106ea2ac26a1c257054135062e585f28bfb16b434a85890be517ee2fd857d0bf934fe38887ee9a7b028c3068d309a430d5c6904d3b8fe61f9269cc35f073d34de194839e99ef0c9467b4d3586260aa61a182a89a67075c0ec83449a63095c1454d2f81a60aa2696c7750e6f1fa439b4d2b9a320e42694c1eb06c60a12693c3b707721462692c12f0d1612d2691c61704e1348629786170d7d347e1598d1d84ae0d8c1a24d1b8a5e069268ccd070ee9345e1b28d15829206c2689c3230335344629786bc9a1f05440ce4d0d82e2070a3bdc5b907a51d3e3f0874e8e271c4c3bd47618fea1d82685c1230049342623e84b49a0f1fa43f34d0586de0e54681c1bb1a031dcc67fc7f50e8133f63fc87458f661d123f9c7f50fe533ee051828a99f30cec1854cf786ba0e7a67ac39519e71fcc3fa877299e30d9c0d94cef86da1cf61a6839501561de40d387118e221cf2392c7370fd21c921ccc399151a02b44994399815602d44a44397829606c2195c39906560e5a676c523069a0692675c53f19d30dbc0dc4ce781160672672c43708a5) (q (ReplayFast.packedGroup 6 0x15b214bc761052d3cf612787a29e7704f479cc48302593cde1bd8d369e6b00dc04643a386ba0c941d14f139e261faa799c6331e5d3cc60bc830c9e5f0ddc2a286c68ad3152c2b44f2d829206b2766c12f1d993cae1bd8cf69d4f0d5c753868d0e7e1fc478c4f298a561afa793c5331b293a1e1278e869e4b14cc37887689ac7034c6b1475b8e621d6c1364f23858e06a2790c5331bb93c7e10582a09e3b13a42b64f1b849e09c278cc61f0a561b026c7c52b1b1d3c5e32780f108b13c5629386bc9e271e6c24b4ef788723bda788c6a90d5e3c3e31286230b313c361b886c49e170c5c3f343c386f20f0a784c0f1053d3c1e1aa868d0d793b5e1b380c3035a04f40a38073010a36cc76b4f058c9619ca77cc0c11df13c0e12b80f10cb20e241524f018dae15b277fc1eb05d53bf62e785f29df718cc3634ef98176009277bc0e501413bd615982ee9de715b42b3854b0ded3bc63b5879b087710ec2494eef9a321af2776c7650fdd3bae34e815d061d3ba61c88ee79a321afa771c5331dc53b96376856c9dc733c40d8803d017a04f40124ee18b720f4276fc53303613b661b38ed89dbb12040964edb842603a414f479d8e7e1e7276cc5331d353b5e06181ad05160a140a38ed58b6e0802769c35b0a5e183435f4ed182920bba767c1eb05d93b3634582ee9d9704bc1784ec989f63652763c15105dd3b162988ec38a023652760c5330de6377275fc54d1a193a8e1c38ea29d7b0ddc3628ebb99fa06ea75cc0a30c1a0a2a75bc2f31d6b0d0c1434eb386fe1bc41d24eb182ae06c2757c37b07493ab61bd82a4893b127428c4eab8a6638fa754c2c904e53a9e1a88525016a3a9609b81a89d4703b46e34ea18a0214c42b44e9f86520e9a74ec5bb03f93a6e06181b29d330a1412d86269d2f01146914e95808607ea749c15d0d3a0c32748c20b053d3a3e2d881fc8f0b14cc3c24e8d8a6606ca745c37906420e8a744c5b1007207fa6f9c41b1be5342e02d8d0a8f0f01743c34e878e621d6c1384e85807e07fa38bc773072907962de81e483cf1c5c0f34641808619026fcc03d1bf139be2de80471cdd3a0e68f82169d031e7c2644e7f80820f3a73ec5bd008e0f52330c37919ed0986130834483cb011c1e94027804e16fc084866103ca01b2268c4d1099a146273dc4a70e0912be02284ae889f11342274641847616c417082008c7f16b42f945758c7e15d43204e7985660c321e2c3e907891c762ed8216816f1c0438e80b69cef14342704e7586c634c2739c16d025939c62d881fe9b7f11f46df4e358a26159a6ccc5c91c691d3601c8288878b16a46cc874d078939be10b82011a3e07fa736c5bd040139ae1a0828a9cd316f40ff4e67807207ea732c05908360232731c03b08420232730c5db01e2085a6cbc95112a613ac4a64787853a1ef22cec59d1b2d1a1e242868702590f0e190839e8133181c04c402f805e11141e143378ebe0cda3c0c55f0ec61eba1e1c4750f2a1e4c3c087870785397e2ec82169cbb097c2cc4e5b8a26145c22c4e598b0e189a72bc3171271026604c82609cab05ac0124e5388761daa728c37f0749393e2988d949c9b16ac2fa4e4b88ca2552724c3850689391e29884b29c8b05140964d97805e365a390c72101bd390e28a856a9c83172c2fc4e3f86c206c271ec37d037d38ee22c8e398136032271bc2b5025938d633685f29c6708e402b808c8ae3172c2b84e31857204b2634c191061d1f3e3e78c688e431c843834e2b8a2a159a3bdc7470a1512be257877a9c2300ec02c83e70afa0f426f9c0590f51374e01d85e49a8b15640e34d35870234d21ebc34306250f0e1eb83c28bef16ac33485f68b3b35142ce45e58b5e0f422cec59d0bc930362e983e6981730342058c0a9b2f11146cb4d238b6a0f42637c6890b313186289851708a91fd63f085fa8fd302e401247e18de60e9a3efc7f71a0e34823edc533035d1f5633685fa8f9f31bc1118c608f7f36542a48e2c8f7b175410b47bb8a6237723dcc557071607123d9c72d00151ec61c1855703891eae2ed83e68f5317341f347a79b2a152470843a98a460ea23d2c4151c55082611082088f470d646e9477d86b2348a1e3c3b31be507a60e581e883cf072c0f3420787560f1a0e6c1cd040d1d1e3be87468e7f1df439f47658f661d923b8c7b30f611c263b887088e1b1dc438647238ee21c8a38dc7710e351d663d587588e171eac38547898f561e223c8c7d50f211d563ea87548ecf1f7c3b347638fd21d8a3abc7e90ead1dae3fa876a82431fd409047278f9e1c9a21ac7db08690ac63f082b08e031f84380457b8f7e15ea3d0c7bd0af51e3e3dd857a8f1b1ee42bd450b8f52142a3b6c7a50a151dae3d0850a8ecb1e9c28547638f46142a21ac78d08691d663c78434866f1db419b47578ed60cda158c76305611c9e3b282b084ab1d5c12a47098eb20952090c7270241002e384800a8e0f1c1c00547018e02002a385c70b00151c36386800a9b6f14cc6db4de189e637826f7c0631bdd0c461da83109b9b074c6e6402d8b4a00b2267c3b9099d36ae0288daa8e0b0ecc3824d3986f634e26b5c3b31ad535a61d98d689afb0ecc6be426183ae098210bc1d5042d080e0e982028403074c10041fd83a607f20ffc1d303fd0f3e1d983ce87ab0ecc1ea43e7876a0f9a243c3b9090d) (ReplayFast.packedGroup 6 0x1b02476c8ed11de166280ec617151135661c48d58a03710dc3054473856a00920abcb1316a62bdc80e847302ae40ea808c5bf0b39055e0ab834f062a192c81990269e23028c0da4b2b8d5e40420abc31502ae406c78841578c9a055c2f890310ce9055e326831502ae19bc6a8415786ca18341a786750dae0cac3ba8d070d7e1aec28d85270d162cac0ab81b51f5a0acc179503b96a62bdc80e84732076192c1a783150ce640ce36b9033065540f628b845296572cac6c78a90a07740c46a850399ff62a82819c7750eba40ca81bc3890d5e1aa472e5035808210b272ecd331cba0d12819cad315422cdc1278ff4a0631b5c817caa120062cda816c1b3036200f46de500b9a5a0caa788c34f06561dd439b898113563fec54449819a0e1cdc6c78fb31301188e3258555070a3c4436a44739626188c23948c38a562cda311c6250c46183418a85550c963e84805845908ae145c1ee902d20520dac19f834f0dae1b341c987751a0e1aec35f868b0a561a244618598a05b0d8c6998f0f056e0d1413d902b977204145ea500ba01640a4069860d069e0c5436b902b06d60e4c3b9877519fe341c3c486bea057192c2aa86d501a60d3c18a902b06561dcc3ba8cff1a0e1afc284852b157e28441b681baa0570bfc6a150298c96409e2aa83850da5402e325900a8fa304245dc47978f2e1f42812c0d90375408635e851b036931be14682f28f13142429581bb14211d2e3e3874a88e740841b1865d0c9619cc33885eb0bce15547d0900b08e60cfc1a086cd050e0a2c0e982e31f62145c21b8c6e88e7155436a82ff07d2309c6128c110bfe171431c87d10f121e5c6d58473183e110c2098c1ca0470d14699825b0b31402e2aa838b20161b527d0c3b71f4140861b1838904ae0a1c16b8d1ca03f01041ea501da0322c4a80dc6d71aa1406637f9017a02630b280ac2d70689404e3738b4e8ab315641c586d4955b354455650118d521662807c20b011609227fac61f1fe940363898392a0170c040e150098a8606ea803c36f037540167fb89bea0070d3c6c787a30fe20ccc3898394a0031d7c7b24fff82ba065a7fec54303713ca630a8f289ff714bc7b84ff99cd207fc01c842c9fef34842978d3f1ee10a361a1828c9feb02bc1384ff38c3e2efa7f8c7610ee5190e32186470b313fbe1b281b09b5b022c6d64fed8a9e11627f5c36303ee192612b82868c8b191432485989daf3f4476b402f87d600ba7f4c5491f8d3e0e1a78f828b3b10042ce4209809608227b0c5b907993bee1ba8efa9e630e147984f5180f23d82768c47d1ea13af62a28ebc9d9f0d947684e6186c63b3a032c0651cc10ac60e882b08e4f07443934255839e0952384c1cf0e1110d61d784348eb30ebc3ac4fe786ae3e327ebc5451fad3ed61ad8fb49e0f149c7834f1986b23c6274dc3671d353ac629a8eb09fcb0df46e34fe386c20e5a734c0471cd13a2611e8e88884310846e947ab80ca1eaa6e6c0471b993f862ac8d0c9fbb0ddc67f87f31fb93f7e1be8f789fbb15147eb81b90d3a05742704f8d8a5a3e327edc52d1c323e320aac15503693f663f887131b213f5e1bb86c49d9b0d6c29787371a0e06947668d109b87082c6e14dd98a9637627eac34b071d3ece2968fb289af175c26b83e69fa71b8c29e855e9dc70d9c7714fd181863cb2107c20f0c92350a7e7c7ad0abd3f3637f8d509f9714ec291855e9f930d0419c82869f8f116428885649f8b0d941cb47b3812200ac3d94fc381a606ea7e0c54d0de615aa7dfc5571f7b03bc0e24d818abe36043624e9187023a427ddc17107060c227dcc64b01a13ede1a1833b03d60a1a75ac3631d6a0bb27dac52f034d3ec67d884589f6702b40d34fb19b82017c2294dad83d6092a6a2c38b1a8918ee2ff863a80df00f40d5806f1bf109fe2db827f03fd007600e8dac9f5b00fc7d64faf82f2065a7d6c5b7050207fa036c21d00d93eae2a281ba9f5309a410e8a309f4f14bc1ad86be8e3b34041c9459f80ca1c72013c40f0b3e08ac0134fa58ebe1dda1ccc39912251ece3d9813a9f4716140124fa1876a114a7cfc32704813e760bc81989f3713dc1f34f998b1e18b22c3c5870c593e5e36e8afa9f2b1e243e84f938a7e0cba7c8c5cf042d11761da845c9f1f0dbc1c94e6f8bb601947374f8d816a069a7c5c20b1f130c8c1244f8789e225027c2c5b50b6612c27c1c6e90a423ba27c0c47d09ea12ca7bfc25d05493df61c18f789ef7148c7b841c18aa605cc0e04f798aa605cc0e1417f870605fc0df4f778416370c12483430cda0a827bac5231ee2352c2af4d5d8a2e1454270432f837609d66ae855e84df09d4197826e9ea313dc7a84f738fe633fc1bb8f2f037618c4069845c9c37153c70d845c9ee30d5c05581a69edf082c1514f6d8afa161c7b5c62d0ce13d563738f5480eb01d408b4f6982920bc27b3c33d1eb93d961a58f1a9ec7021408c42038b76080a106c20d04813d86191821104810b5619a82d4854f1964151c2a706820a8a7afc14b1c193cb61b28f2c9ebb03c432782a49eb7017c1f34f5984160c3a7abc6ed1e9319347a44f559dda1afa798c6b11e613d4e3178cb89ea3052c2594e2f841638bc1504f4f8dae37727a6c5b104053d2e389850a9e930e243694f478a66345a7a2ccf30d893d0e09787da9e83034c3df4f3f8de6))) (q (q (ReplayFast.packedGroup 6 0x2c4c1bc908aa0373c3c80d8598a1431bd41d3509f8dae0e9a6f2c3770a8a37947974fc38a863f0a67ec37719f9427622884e2a1370acc184508ba106422c58950998fe21b0284bc2790689422e18c908aa12b30445ea8295184d424e34982eca12317a42cc508f8b961b52846c3db0a9e114a845d08306c60e7c58946518a9e1942844c5d900ba085a842c3730db24212392c4870a31042e7da87250215301656886d915a92d8e5b18227044230125b1cb6304362d8260bcc17044608845b74c17982e08b45b144ad8d2616642568d2681f70d6c07d4cfd84ae0a7c6a180d30c6233f47d5508780ae397a842c633130233f667e8f2ea1070e340495081891e1af283fc5411df5358612b8d609fd718947f54d61870e358283ec0c5050941be2a783850d6241ba83dc52b088e1afa83ccc6109bd41de15a812305d541d61a182f2a0e70d3c35e50718d621b52837c64b0da941b64ef898114c541ae5698981144935863278d60a0cb1a7431886c8a0c307ac144503d863a3eba12fc25f2035194681e84de8c1710dc328860a9ecb3e947b2505587b6109a829d0491f65413e0f882f0a083076c176502f825e05440d281a10a5202ac54850258c9641a2810c14d05d540161a68fb29fe31be46164093863a024a788c04109653b3e029805b03293ae60c481c2838f071c4ef4967a00a2d420e3ca231fee259a049c1c701261b748174e93a01a1fea6b1c6f90ce91e260bb83e109c5024e0498789038e40ba6accfd71d2606e255fc151056a41aa4d9c36f209126260ec84728f131b5c6a88b5281a3193406846039e5e358c7d5429b9a7e3ed214bc6591ab1071e68f809281f7341c39b83630a5e3b347da86bf06863ae2049c29b0126361437d8c2c81270a6c049878901f62afc1a78371072a1dd4683875d0ee633fc15981031302071c1b281491d9e26cc175868b13be076c35e824f04d6146c78841c786e20d3c1ca877319fe26043ba873720de0d3c1b883950ee61fcc15983831f7605c4102830d0d3a1b1429c81c701a60a5a07dcaa320062ce2049c2b30536024c767868b0f120d3c07d8371072a1dd468386bd0a36345a07dc34f15aa2ce46c8852b1ddd024e32e829b069e03ec56a89890dba0dc4049839481f70a6c3c4836d06c60acc1a783950ee61dd467f87f31a0e3b344df80fb1fe2180a07dc2b307063eec0b8830d0d3a176436285390a12071c35e80fb0d16398410b4abf94c6400c55f4d15a00628424d9c3651e5a3454286851b0d7a1a2c7678f69067e41824c0c54520491e2636e8b528c073eac4b3428f82de0a3a049c52f06c6098c3ba90650e6e341c7da8fb31a221afc04985a10c051b4e029808c85371b4c14d901305663cc41c2834f1fc2410c1ca87730eea33fc3ae8d070f120d940a48ecf068a0bac345824d03b61af428d8509036a028c4c0826b03760364531498194461df44ef47898eea1cdc4c0878910ff298c7fb89888f132a7c7fd89ba85371b4c159838505361e24809904306c60d3c1ca87751a0e3b347f881491d9e0d14175868b04ee40823c4c29b05663cc4809904306c60d3c1ca87730eea33fc6838ecd10fe3b3c3c4905490ff26cc4c4429b870a0acc1b18fbb02e241c46998345040a17546a2863104b2410406980fb03d6404c175829b027e053443f80249fe3259c06c8988952f412468d46d38c961b4a14dc36d05363fc46c846d3a09e0e141598f311fc22a5c8218385069e040c2aa86d30dae0e543ba8d0720a52a5e821834f152e0e543ba89810e6e41b254bc6d720d126063b9877519fe1cdc54b4297869e0a5c6c8877513022a22827c2b31e6241c4827838505662b4c8218363069e155436986d7072a1dcc3ba8cff1d9a26ca838c363070a0acc2ac81711a661abc3548d45208207ac73082eb027e05340a88dc50b061a4a54bd06f1366416c7fd8a96a0df277c7fd8966a0db298c7fd8988a0d705a476e4dc581f63712834c5550da526ce4b3905b1365419e3ba8ddf8e6e3ecc59b47a58f4a12ca3e5c4f708fa377a384c52f0d7d180e30187090f961882832c7750ee63b341558730a0c70dcc0dd5061838a00fc6de47e381fa1f8a82fc52f06b641640d2505d89fa066a818c4e9033503e607c9030a0b703641b99008a0833eec0b89041042d055e0ab8b12a0b334fc688505181563fec80ccf65118b1d7c39d47c38f9a1f0c2f14157918a2d4c57b815720a2406282bcdc1001a36f282ac68b0d7941461a783851fc2410c2aa864b0da61b5c82883950eea341c8269053870a155436986d71f421b54159836502923b3c69982eb0d1616ec35e8b2b0a3610dc7d881b4a0a30e142aa864b0da61b5c159834f06c6413c1ca87751d9a26f2827c363070a0acc0a48ecf068a0bac0f581f704ee06d429a86930b121aa4185830d00c3018410b429786da364412782970ee541365698aa1137a14bc677504b8d260bba68ec14302a60092462cb5302ae2bdc6a886d71a3a1f646a98aa1200623141a78a25137a0dbc7fd90499a5a0e5281bcd010729403e2f8900e918b0acc1b28ecf02920bac2dd88c5206d411e3488b2aa08b17ac5954d1d85660e2468e504386da0dbc4f6504180ba351281fc0a31f6940ee5a78aa11fee26f272ec343067a3972819c343067a0bb2818c0f30049409e09f802488bb0edc22e48ef8a4e) (ReplayFast.packedGroup 6 0x34da138c16716a62b4c13889bd06a62e0c51289811bbe1d0a0b3cad10df2361a0b1c34d20a500160b3800502c537e61ed842a9b0f2b447428c2c9b0b0d547944d45a18a34fc78347fb86b61fea5a8c1ed0102092a3fdc7f70ff6431c8064b1583a607541214ad195a22962588c03501912b46085837d1aa92ad615c830c940b1f9439a83531a360b2c68848c586fa21fe1af83a48407090c10182488efb0e1483843a186f20c7c1d0433786760c32161c2cd05860cdc1354751807a38946fc463b86a24392163cf1b118a3e32138c09315ed0736163826a838f0e1455a410b821626f20abca051d21042e5508a590216055c3be81c70cba0d6c7fd87370eea42ac39d875f01560e1443f82910c9a082c61382a1182209342e282710c761d440e6487f870a071c7fd87370eea410c55a8d588efb0e3481c41c7871a3fec39b8775038e0dbc7b28d5882af29643be815710fe2c4a55ac6d7204928161a18dc290ff0c7c37783a682af3fec39d875f01560d6c43f8b1102ae185c78d8fcd15a121fe18f90dd074d1df67fd873519fe042c52c877d10fe281458a82ab01a6036455a89678c9e3dba43fca5902163fec39a8379063e21fc74f86d716a64344512487f9ff62b4c5c18b508efb1df46c3887f1a8a0c7c4b34d459b0a055a4b3d09f070243444b3410ba1c6296481d89bd1542404c18a903907162c4c0b88d4501a6042c0348eef209a3ddc0685013954240e47fd87370eea2c4c7ea832b06da404c569503986b62d4c58990390eea42aa863c35b218d439e15c8dc2a077438c7b2903a95a32ad43738ad0a1cb1cd439d87310ebe437a871ca59137a2a8474f86d71ff61cfc3f88d8f166d438619e839ea1bb437437a42038072080a86fc335058209aa386c131026a1c3235dc76f0fe21aea86ec6d70dde40ea86dc28521a716dc86950d9850e435e01f85b10401435667f82aaa1a700e410050d199fe1fcc3d183430c05433e12b8d3d0fee1d0c3014b518e6a33fc5a850cd8372130c36250cb8b620a22864c1790a9e37d2863c7371a0e346c1688d10a18b0d4c2948137034940e639b90389a7b0d6c29787371a0e34f2301c3770c05430e8528d3f1e5134f67da8d3d0d7d430616580a30c1a1cc4126828a986b02ac61a8ffa9cdb011c73647398e721d9c16950bf86f60e825c3c52f06b62e1c7da50998042004c0645083820e2d92827d04f0ee540861a5826c9f570d2c1384de7802e00340654d1583e2408257fc54506ee06e2155c3771f55024e1558d530125288e84c803905d5055e53d8ff71621024e18e8661012628140498103057e288c361815715fe118c5824a2381260aac1c082b321062c5468a899d06ca288c1058e851bcd34560498b15210629ec155838105663fec39a8e850f45288e0a48d151e59071e5028a230dce071a85ec6f9186d42ee1ae8db0966b187c59a4ecb8d163b2a85cc5b10b5a0bc285bc3db20f1259e4b38aa2a0f3153c83c5013a0262c4a85ac617158d404e36b80d1202542ce74986c691f3226436e88f8a163075c0ea82a09eff1f8c7bf4dd19ba21aea856cf2f1d770ddc2a28ebaa1330bac2dd81fea0db3744139506b8c623cba7bfc2a31efe084c0125051807a00fc17842ab863a0aaa80bcc2d1ecb404c5894f159eca3562777c6d71f72404a742cb530dba2c4a6acc34b072934562dd8e8505d52d468358b528f4715141bb8b5085570aac36b908315422b4c12787a3166d2d4667f87f31ab10aae68a82ab202d16ee17585bb05dd0aae81482aa94c718ac61249bf8d3a139a155c2ab14c626fc2ab8b5106ca23dc159838305de071469981431b8934561d38b1296a30d940a982f1007e06b256ac4390195298e5a98ad3137e420c1d38a631f8a1a2c1ac8b130dba42ac3ba8b431a0e3c52563c35904e22a466e886c094c71a2c53d8aa30dba0d3c6c887751a0e1af42938fc515210aae84183a715a62e0c56382ab140a289c36e8d148557298c84183a715a62e0c56389bf06ca0d6415580af166d0aae12782ab0e8626045a942ab8eba0aac3ab4a63a1060e9c34589bf1f8a298c5c18ac7049e2d4459b4ac794f62a8c1a790ab1a0241b2531cab514c62b54563834b0dba42ac2938eeea09f1fcc7eb4cef918a09c2602c14d209d26fe4de852f180a2b4c4df909920a233bc35b8c28a1570dc436e8394a0830dfc855502f849e09aa155c2ab208209aa602cb13137e0d745699099049e0acc817487f95a2301443f50978e6a3fea817c0ab06ae420c17682ef03b642b481749bf937e425a857cd1907293fd622d84529a1b34646884b5186b23c646e88ff4937f426434589bd074e1b5c82c49bb8aae34323bed0af1706361c3be89bf210a26ea3bec24f01563fec39a873b19fe1d7c4c0877d16a1361e6c381c6a15f2a8c4ef9085153d416682c8ffaa15b23141355099a1062a82644c22919112e1e39f9098821702ac0854b8386e60dd45134261813e10dc1304b7797062ddc1148b86a1571bbc8124c358e761d7c1374c178e6a0dd467f89809827305c5b38c13044a30d2847c5c9211d42a669683929b8337040068db4a12f024c5894c759732323410e8c7485af0d8c16b9096a0fb0d8c0fa907c9bcf15141bb82b30616426c34e815d1bcd145628a90a7817a0282852c35b1f65428e1ad8d1aa1170f7422b5083a106)) (q (ReplayFast.packedGroup 6 0x395683787aa991f115c193824b08323082632c327048524a634481f71d62192c2cd855b0aaa116421b84571f4219bc2e685f10bda3194647836320c23edc6dc8287213200f44944c8f819a40ac88b8c2098cb41bc283468983ee3ac4325859b0aaa115c7d086890b3e08dc6328c8f1c930d8c33785cd1fd617e2632c64b1d62166c2aa845703ee1a2411b859f08b210dc7d0908b18ca323e3388d9b125640ac63bd0990c452f568418bd498cb0d8c33785eb1b720a241438013007a0d0c494c3410b320bcc34086d48d13192c22b83890fb20a8c10982a505fe449c8198d7f208908de066902b0b3e24d484a8dff1b3624a20fbceb10c96166c2ad855508b210dc28b84571f42074c0fb81eb03e60334316902b0ce2445c2e685f1046e3a2461085990a0e442c15b84d305d21a220fbc1d30c9615542cd8459086e115c7d081f70fb20a8c1099127165616dc82241f78aaa192c2cd8e7d1d62116421c84570b3e24d40fa80c92056445c3258eb10aaa115c2cf893503ee319433881d31f42188a13ac53f04ea06e2632c5cd0bf2105c6104935819a40ac5dc9095126a3072631c36f1a052e6e59586d485bb0b7480a4b7d856639225bcc19505c2066a0fcc1d305660c74595830903f239525bbcb7d17362de410f822b16ed2e6e5be822d04462dda5bccb79044a318a5becb7d1736086c1138b769737323c10e8b9a96fb31dc632822116f944a60a6813f1b8931be1b18041008a31ba83ac05f0d9a175c83a86a707cd449e325855520de0e141f386af0da94496080800f0fa307fc2ce45c18fa22d922cecc11183a366c5dc8c230b82167287dd0fb161d448e1f38589090d41d62cc90b115593fae2d68db905120a1c01e90748f870ad43e14c358b321a4c0e982f08f8704fc09645bf84ae3fac858901a8b373f843258555070a1b54357906f1f42166c2df80fd21620f9c6728b2b186a35fc2db87c2986b42c433885b10b5a1f0e18e82f1027e05347bf45bf8f860c742df47c387ce373a2dfc05b00ba426a2cdceb11fc2192c2aa83850daa1abc354906f0ab614dc3618c35208a19bc6bf829107d219742bacc29184e308c2ba859b0b7e1f0a822c64b070a42c42aa86d51f4219c412f9044986b192c2aa8c35090e146422784371b9e2ab402985eb0ce216d421451218ce210942da862ca23f086c603511d9e7a285288dcd6705c612da88ccd3308e711cc1a251179b2e0f6c7c3cf871299365e2ad8d96a22b0dbc8845113867e1b52888c5890afa1a4a849c1d303b2424a887c05b00a60662857c34f215e41ca886ca1f09d6286a7cfc1eb1f3d424e2cb85852125442e193819d0492136c0c95109869e0e4a883cd071b1d2f165e2826918d924d62228934a20b2c342788b00a20728546c789e2922f272c2338916a1ff0db41a5824f21fe3562880c3731f2543fe3988772a1fb14fc29d8a1ea1f713ac5864eb186ca3ac41c2864b0aaa1b54159836502920c74825432f8a7e0dbc197504b85de1a042dd904aa1f325246c78932a1ef11b487ac467163941de0f590768c07095c1c08602a1e70064006815aa1e33f9c6968d58a1df021408b50ed87063efa513c37106de289a875c0ef0f710b1e05a8619058d3b5614580431da9439e19083a68caf085432b82a2a09b186405a826e8e130d6c39b8d071f6a1c24051904ca1cb3bec69d8f289f7b155c1be8fbca0e3042c4a9501784163c22728cd3b0d7d36266eb8e950359042e80b810b06c239446c44167869e059a768c5351da12ab68598aad0b313c6e6998dc49b4b03140a381ac8217405c08590711b1130d600f801902012bd66938da4955b00740118100953f11442124a6d8486090404585f2932b0c9c0f880810481042e6c48093153e042c536899506b2185c7fd80ab0e761d7c78d8aac82172a840858a9f81262bd454f8b4f0217042c61a89bc9d4b0d4c2948ea48c7705ac87342c38c760b0c0d44c3583ba185c61a50cf86be0dec8674d5d9aba3fb2868c3171625427e1128c8c82ab14d41b380c502a92d0e3468b42a0cf0d7c745498186ea26026c4cd8918591aee1c090d084cb0d4413282cf05821aea829c1dd180d410e2a78fdca03b0d3c35f417f9b8a05fc0124d1b877a124a682c24f06a21d5a360c3550d810b263ae8757059209b259acb350c2a407259acb35153d042e0858a5882cf1b9c682410b82ce346c08586591f193eee10583231f75346e4de90e51a360d1c82986d7213e410c83350e9a18e1d0a829c16720a6346c19c9025202d43967f08166a1c707bc14450dd830e070a68dcd1b137943060f782429a37024c68d8af6a0cf419c1ca4d1b95a6042c0b39053213e346c36b90291ec9346e1b6834d072a1dd468387370ee63ed468d8d1121821c22861c2850c0a16dc31350b38042006c080509fa0a62c4a838c37f10fd414e0b3810b137a0dfc1af8e15074a1b5c5a78271166d41363068288a0771a0c34a50398aaa166459586550da934de3588df484e30d6c861416796a6296408582711a6e059c742900d1449404e15d830aa01b082c1c08cfc9c5b14347164f8d84160e046a14f7786e242ca777c4850d113a7e3fd86c69c4b0af41a24d87803e00440644d3784e2042c69b89bd06be361c7574ddf99fe1fcc3014d878dae0d7c1bd90cf144934de085827104ae03fc7484ad186f2) (ReplayFast.packedGroup 6 0x9c17f904705e1009e6a182a10c5a0d0c19e8fa2801f014c0078dcf08321b4a00ec5550c963e840f38eb1005e007414883890fb203f407b90b1013a19c401382ff03fe339459584730d22054417841ff8c961554361865d089a395424e83e90ae9009e07b80fd1f42350c150860708e60334013409d8c9603f43ec85550cde35ec22985170a220e242aa908f0c9642c47d090450bf237c42d784b902b205147bf401d8aaa192c7588fe1005e003c34284a30ce202746728dcf1b82009c02d864b0aaa16dc13f81ff04f21b542ee833f003a0b5e347847e84f309e436682d7068a0b6c0c9409d8c96128c3428fe1001e1554226805f1f62040404e864b0ce2009c13f8b7c8947192c34281e71fc23ac433784a28d0b017434944a3801e42cc2aa864b1f421a146728dc1094616c4738836305160d045cd468580be105c89341e7805e079c75a81510fb23f843258fa90cde1a1417f8307032d1a161c487d90aaa350c1508343067a181c75b85551f421a147d1862c9f53192c1c490b101ee03f43ec85551f4219c412f8fa905fe2cac01b90b89f530e242aa864b0ce2423c85880f701fa3e846a182a11d120d0c19e90450bf200dc7d1c69105e53e7e25982e909613e5625b8f1b828a009275ac02f03ce03f418080f70fb20e242aa864b1f4219c48588eb5060e0acc78d845319ca145c2888f8516553c6e2aa864b1f42113472a842d0796372c76e80249d6b192c01781e701fa0c0433883890aaa350c15086071d6a3ade22985170a223e143164eb5805e079c07e83010c9619c41c48d430542181c893842d16f30f2431646858b6e3fe483a43018cde192c1c48555211e0c0422983dd208a17e21eec5110a2e1a442d784b08603411489341e786023f8400790b30aaa192c7d08eb1005e19746e081e700a61b4c6e781010d260f740a88415013a12dc348868f203644920f3c64b0aaa079c844864b06023f847588dc10d0a009e6038c231822309c5dc802716c91a163258671001e15547d085b704fe1a140ff43019fc2192c2aa8301001e014c369841b1b9d0c0632585550602079a007c00f001a0402180c66f1fc200bc75890891b82128c5bc83011a1d128e1448c07182230945dc8b65088e3ea224ec4a3093936b62888517096612c40ac814505ce3c6a57ec46715f9009e02580269b570d8c1774c8f86c6408a632c68f09692d8e5b18c1a986b0ce436a41f78e6e2c2453f8fe7133d00be3258c35005e115c0fb8059224d07de017811703ed30d60fb802f1d62192c22b85551f42116421c8117083619c403f811516af033c172c3630d0909864ca8f9f019d00be325855503ce1b3463281f7005e039407585550c963e84130866f224e3394239808516ad0986042864b0ce203ac07885ed1a9a17a42aa864b1f420acc18d91270d5239842298ce5186a098459582e518ef07541204c6583ee00bc0728eb1011217c4193824b1b5a07c45afc0cf02312d5e18d824a8d27155472f81e688e7074c2db81f50c5907e6239831d03f20d8c84d82f10c5a05ac0a68fa28b3b0d8c75b44858b5a16c42c290b916be00dc08c40998026033a017c1f7013204343258555005e12145de8ce50ce235ac07580f10cba1a4c19c83630daa18b472f85b70b391a4e0fb864b0aaa00bc2428bbd08a619c40788fa108e70acc1c2868504c102660fb864b005e19c408c85551d62039404c833906c61b540678d7f063a414204cc1f70c9600bc338811901e211cc04c8b7c88e7192c01786710aaa3e8434241f586c609e40fa84728d0b0e146998622890b07dc043855b1d6207dc017864b0ce214dc08c85cb0852121422745cb8b6a407a242c3db03ee03c42cf864b0aaa1a140f3c3850da900be0fb80e501d603c407785550c963e840818eb10dde1b0c36b865d0cde079c6be8bbd08a6145c2e58485021a00bc2c4858d0afa423c3498037067e0ce4179402f842e17e42c2803721722d5c0c8802e806f00dc81344858aaa192c7d080ef01d603945de84530a2e172c672811918ca15f484785cf06720d04143848498cb192c08c85551f4203bc07580e5177a114c28b85cb0bf216b418e8b5e982b0ad417945cb81a616c42fc908f0b960ce41a0836b182a04341458e88982b074c2ad8119007e009460a850702da139a60ac4dd1842441487e813f033a0c54884877319fe06ec8864b57983e0fcc5ab4bbd81d6449a5afd0511d6a033a0f3c66f03ee039407580f10aaa192c7d08eb10bce17ac10b81e719ca2d7c5de8423023212141b1828706821b546a6831d1d6912160678013070a121481c4bbd810e046480f842696af30946138c1f182217fc2e28b571b552d7e73e80510846046401f8e7106c609dc5be4051810e109a017cc3b182a31145de8051005d12161c2831d0909168e1c284858d52404a0f3c1f701e203ac2f3821707d219bc072855b1d6214dc2aa864b1f42040c15f8dff083604642428c25182230745b28c070b4600cc025806b043a079a242c5eb0bce192c0e9803f004a113c738848504ee406a342c6cd0d0a121c18e816b21352d5e7ca863892530db4878410982121a26082810716ad166e02c8039011904265db810916bd07de34481f71d62192c2cd85551f4224a43388c6518ee192c33883630aaa3e8414281d70c4531963258457019a40ac88b8c65191e)))) (q (q (ReplayFast.packedGroup 6 0x115c007802700f2020401785550c960074045845d08b2054428b85110872027427b818705ce0f9a04cc15d04e9009e325801d001e00bc22b832702a2064c68784d50a06136c3d58248803b009c00780851d6200bc0078027003a02642aa864b1f42039407583270472449c2298ce50a2e051401282e30232033c1b19076828b0c9c11c81f1180a092c348868f212102662aa864b1f42039407580890be219c408c80990852083c25284a707960d8c0f5827a81331554226849d16ae0c6c17a401d804e0394075800f010a3ac4017800f013215543258fa102b20464060912708a6145c28881e70ce2007469181d50966051477c41e783d60d8c33785ed050e0f446d9814509650566758802f001e026432585550232033c0ac8041096e1a443478301002615543258fa10ce217a40f38598813315543258fa1011217c4216867107960b945af4027846a009c007802f0c9615547d0809900a606340fa832709ee061c04081f908a6373c28b838921620b8c3f141f980a615541888c35046d07d61c590dc813308d4013800f005e3ac43258099064e05440c981f5012e370413083070fb107d6017800f004e08d40fc8eb10c9602640a883270326016c11c85551f4207d431d87e283eb192c2aa81f4813315547d0855901ea0c9c27b8abf047237144ca8c0503f21eac2ec8691013108e60e98c7683f30c9c0fc84a5180908d60138503005d083e6728b79085103de0568958803b0074122402781ee15543258fa1001e00bc7588027041e0b94830420f8aaa192c7d080970192056402084b70d1e08d46e08389041e16fa11ac5551f420e2c2ac81c31b5a3fd2013c64b1d6200bc00780f70aaa033419381511a1e443c0cb80811fc2009c11a823905e219c434883018c5a079e8938ce4804f15543258fa1004e0e243ec90b10fc60a8422d82b509020cf422982eb0a22079a013c2190c96155432e8dcf08b61b5419f833905d608f46b3802685d3250422f894883f305640f8804883eb449c6e7401d803a092207bc00f005e0c9c0a88ce6804f308c5dc8c2720223072007c64b0aaa003c01384590a22145c22b802f03ea07e41748671022e04547108fad031a03dc36a42e98b9a37fc6f88151097107e620c811683eb192c2aa800f004e1164288851708ae00bc0fa81f90ce2054404e84b31c02044a0fcc5cd07ba17e20fac02f001e009c325855508b210e421b85110a2e115c7d0908b07be0f6c0fc86711f0a18b474181f5022e105404e84b11b361a3c43284ac83f337cc08b407f93ba187c5074027801e192c03f8671004e03c434280e501d600bc2aa864b1f420acc1c282e5063a449c18582db08a63394595869103f108de2aa844d07ce12742eb911305dd07fe1598385061101fe013800f1d6219bc32580f10d0a039407585550c963e841598385063a0c2c2428e40804f009c00780e501d615543258fa1005e07fc03f841f0832108c2298ce50ce2145c28882e5046d0b9e2c6802505c70ad4722423785b618b40128691028a12e20ffc00f01de1bbc01384e90c9603c434280d30dae04640ff86711f5a366c290860d014615543258fa105ca08dc19882e3065e0dcc51d42e3938a272487f89c6846f3e4c4e289c91e2a271a0ffceb1001e009c08c864b01ca15547d084170bce17ac04ccce505660e1436a86a91656323c04c40278c9615540ff8453005e145c2888ce5046e3e8401341ff83fe2ef400742db8b0a164c3164279856a39ca13bc57d0b0d08de0ff864b001e039407585551f4200bc758866f046e114c28b851107ba079c2fc858d211e0ce41a0828704ee046406781591e2109de2108037096508de2e68dff0bf2161434884b702b23c6a0ffc64b0aaa3e8411b8ce503fe19c4172912083ff192c00783e901e21a1408186c30cba19bc13b842103fd09de2f3802f0c96003c2aa823708a60f7433785110a2e339407280eb1f423ac421383cb0232033c1b18277050e0d040eb8db30daa05141e384b484ef144428b81d31ada09dc80d814518c908de325800f01e21a1407280eb0aaa3e84017865d046e043403f841b082a19c417287d10b0a1a447ca41f583a607d43478f0e846f113400780e501d615543258fa1005e3ac411b842d07960b6c6e5827902323eb4067836304f709ec179833f223107d60e981f51e1e0cfc366847e85b7192c33842798952127c22742378cba1b0c325800f020603c434283e90cde37fc0ffcc27184a304460e85ff0b8a110c31c879708e9079e6b38f9e803b0b8488d400f801e00bc325855508b2115c28b8511003a054404e8e2108321b542cd80f7867e0ce40c882ea813b1e9425a401d801e3ac4017801d013a03dc32584571caa155422c85110a2e05445ea892b1b36359c25c82e3182503de758800f003a02743258457005e10441ef864b0aaa116421c843708ae117433880f703aa167c1c487d9054a0acc595847305fe0cf407ec69105d903de32586710aaa117415182e51269027632584570b9a105c2fc8e550b620a8c7248236803b003c758802f003a192c2aa8459086e144428b845d004f19c47c282e50c590076325855508b2144428b84570cde17346ff83dd096612c42fc815905d20b9c1ef8db9060208da007c1e71fc200bc32585551f4200740298151001e0e243ec80f721623ea47108ce508e6) (q (ReplayFast.packedGroup 6 0x3fc40e88f7106e1bcc83388370b22160c00a8023019e18b442880ff103a23dc3798425074e064436f485181fe207447b86f3084a162c2c18119074e19dc21188fa906f228c42888a9106e30b2428c64b01fd20ee641821f192d20c61908d38903b207469f883b106218c46738d09115a2144476837709d23132684cce708be22e2673c861103a20ec418863106ee2344626c521095123462748050903b207423388d085cb0b94233846d11592f060ee8bc091670804143483b8db620c607f8c4d121520b67288f2e902b1b6c4854607888a110c5df40ff81fe181c64a88f68c0f03fc40a8607116620ec41884610a0a20b2459c8151166339c6848665184922ce2c585830a0a22cc2f98d9e99cf16442c1862697e30dbc6ac490586523d52480c0d311af028c08948a98dae2102422c36d0729208e1af8eb281ff03fc4808bf11b591b7e2e0881c81ff23dc29088a90b16164432d80ff102a13a431883b5076e203407884550a721bd436f837b1a9e208c42283770951232e04381168dbf23dc29086de909711ac22f88ca8dbf1b7c2af87ad0fe6235c2548f2f1095208e684882290970dc442542c786ae0b1a422cd09108903fe1da83b70aae03fc22a48d7920a119446b4815884a23dc7b98ce7101b203440a846711953dce21288f711da39227aac361073d3d161b7834d07291ee607687b8901b11944064f1b869e363278ac521069e3752777c6e920e53ade1c48eb69b17362c1c94ecd801e4092420cd09108131361da83b70aaa31323ced0c50f3a125a763c7751fa92f8e2458be29d6f19341524e5586ba395275ac38b1ef11bf61f88b6e82171bf40854eb186aa34ac7834e739a323c1a738c087033934b669681a49cab0acc18c82ee9c9322b423288b2901b11c44064e458d3a138a6e0c7af18d7341c78349c782ba33aa1d9c53d138d01461da83b300a120de36e890a884b20dc2128dc10ad920de6ca85330ada1b5c41b46078a66181a43cc8d71b1e21e25f8c6d91215109647683b50766109445c4bc3973e2fc23e9cca718d609a45e147238fa61c8c06f48fb847e17e2476c8ed07fe0ed41d988ed07e630e2476c3b311da23ea6e2c50d036123ee1da8c4491db0fac64d489d86be3852272c58b09c91b7e36f889d0dc6241236fc6eb0dbd22a62c8858b0b06165445488ed0db223ea454c6db0dca241236fc6df1151339e2c1858b076a0ecc67348379a1236b441b883b08ca20c26d6cd09076e0ee442085331b5937063368db98a923e826d6c5490a31342668483b51b5a0fac60f4dad876630726cfc3b50766367c61c83f51879367e1f58401188d319663290a29b070acc1b18efe99d3150c674420f863a083a6c0c1cf03a21d5a673c42719ce10926b6c12f2145342668488b89a7f0ed41db85571ad934266848d3f0a0a23da69fcd0909d214bc4688c850f5e157c29e8d3e9adb03bc22a4d3f992a242a684c3b50766109c0438d089a1f0dc41c94d09903a00540cf8023019223441d980ad18de2eea67dc447187d339e04485f4992b0ed41db88d108ca15546268900990b0d6c39b8d0718ef41ec7da4c6f888a110c14d4c659a7e3e9a626c64b08a53016345812f20bd181e2a58d2685370a6c7d342078922081a17dc03520690bde17d82f68c0b181430382a497ef0d847574bdf86b2185c29086be97372e6c62883f518892ef650f84ed14352e7e5cf8bef098631325cfc4c1097e2fda245cb9f17be122c5f44b9f891e12346204b9b88160fcc6234b7d8a62159a5bccc230452306a5afc7710abd178652c8b4f0bc22c8a5abc35b1a563e9a55fc467167528ee710818703220c32386c6150c2e2a322bdc70d0af51e9636e87a4939316e436649c78dc63c324a3c6170c3e251a4d3c3610359265632f85ff04d2188249ac381173522fe3ba87790e6e341c3b8880987523442036c54d06fa070a014c02900d90f662e383d88fa3412467647a586e215047a282608f2f04bc25b472fa1e63cd2392c22718e11b3629884f31a111a4e8518dfb03711a3e159831d1d8d1a161af83c28ca70d3c30b8ee71ab117a62f486708c773c1c3468f128c730d4c0d245e780ba3e422eec37703790f1e1e384568b8b0dd40a245bf8646403a2dbc3230c7516ce1938c04857b0af4777425f8ca6097a2c3c34f1ea915d62a28f728ab30eac39744e58b0617e226dc9a909d6269a240c34d090112be29e8a2c895b03bc08b44a98a7a360c2af44a7973e10045d644a585da12bc17544a386b21af224fc357034d127619c830c890b005c00680ce890342a40d34237827e08da110cb8b190a088464a447f8a7a14fc29d8a2088e716e41ea445d81b2440222dc53d0a7e249a21bcecd1f6a0d0c67d441986de367a20bcbd512550f7e06c906287bb153c26f41b39bce06ca1e3cfed07cd07c60f883ce8663166412d901a860315f41f342f586ae0692173c33f06720bb213cc1d304f10b5e5b28c23044a304215bc2b705ad0b96406845f10110b8e87b82e884f70d340d3427983ae0a1a130c34f215508de2418278846b3f9c39f87f11b1d083e0bc909a83f316cc272862c83eb16bc1e941f1808e31ba0f3c51f0a3a22fa0acc3571fb5054e5a684eb168d051629e8d80813b0d940a980410359007615a801c805f16047cc4027801e156c37c401d856e1c92007c64b003a) (ReplayFast.packedGroup 6 0xd3429681a485d70e2477142db89de3f2a0e4c83d03920b6c18e8de10ca61b5c36e8d93120d0b6e16d858d0b0a07540e98a6d0bea397a16dc2db03920bac41e465391ba351444642eb8ca6076417586dd1e62241a329c36b06de0dc43298f791dfe218a175c52f0b0a165c34a834d072a42bc3ba8c8b0e6e1b3216dcbbf06c60b6c41e41c9839220f417588198dda40a216dc8710026008446682db019e02d47f947fd98de310a329c36f06da3afc42342eb85d63acc47e865306de3afc42e465396ae185446642eb9d660c5447288fd0ca621c4175888d218e1d0c75f8bed10ba057467446538a5e15ec7fb836f06da2064329885c85d70d8c17546539d46220a2bdc6e70ca50bb623d879c85d707640e982ed180a0baa0e4c83d0b1a165c35a890706e21b7447285411e1e150429787fd0dba0dc41a681c91d7e21747c7871d16ae343464784810ee605740b085a119fe1fcc77c81bb1fae3cbc44680910d421a7c2ff857a9e1f07540ec8315061e0c2c0ae833907062efc42e888d21d206e25dfc1d903a62efa77fc54b1ead3be60ea81d903a60c7484d8339177f0bac0a890928b5316a45df855917713bbe2908eee9a1b34341c94ee78a7e148c1c984810ee6028c67f81bb01a6044a771c64d05411b36851812f0d993b5e0ea81d7070e398a759c6e711f9399629090ae91e71ba4479404b86f2012a639c1dd18e5397636c8efa9a97157c6a5849e809721c4025861f1199322e72e888c972f31cc645821d172d398e076829e8097012c6994e5f8dbe2192025c35d009622340e9905310e1397634688dc809721941948593162a0e9c0258c249ca3075c0ec835f068939263f687f10ebe1c4c7d5833307210b3e16682ce8c4f189c13c4e1d810a08e26dcc36f06e2218a167c2cf20bd2fb62c681d50b2e0764184830f070a1ad2065c103002600845f680cb1771318e0098021019530866dc8c1a97db21c405788cc97bb318c19545a9984a15661348c0689431284227404f86720c2200dc1d51822074c60381d51b360864009801b043a2d940c28191011a39947318bed18420fa40c58c1f183a013c2608bdd0b5215626dcc1d503a6447c60849478dd2227a367c6ad0d9d24c632686d480c7016c0318e1e925f251c4978615126136ce00b800d01911c7638e81b89b5b0acc18e82ee9b3f14b405684809ae70dbc81b83de9acb03bc70e4d5b870e03b40df4d4d8c62115a69fc51f06de1ba4696c61f19cd32261c38c889a4f41e422b8d2582ba18c46f24d1d8b5a353221dc43b0ed501b61b085331d1a01b40d84d0f8a762e4a685c6ad0d4e1662679ccf3109534262918fd280db01b46268fe49a0314fc1ef4ce7869e3b9c1ca4c9787b60f7264ac54b0de20dfc36847238e4618f2647c34d1a5a212a212c6dd08491b3e2a886ce991315346e380150385320e39b8d072146349435e45698a6615a23cec529026e1e7203dc08300f60092626c097007a00525e9d00b1ee117de2e485f6972714742af47b3a1461ecc7da46eb8dd609d200ac0151a1524d600a8934965700546474331802a0cc24c4c01513112ab600a9128806f005401b4981802a34720bfc01502fd0a3e00a828e9217005481c48fb802a3dfa321c0150c851f8e00a87e281f3005407c48f7802a3972474c0151655188e00a862291a3005477148b9802a3c3a322c0150c8922b600a8d5a9147005477c4891802a3b5a43ac0151b65166600a8598804b00540124861807610541e842e58a4214f4172483788f618ee293863a8fd300ec1e747cf9cbe0c32371cd3b1fad12ce3178dc9096516562ca8a690c2a29ba2cac61f0c2e2ba2025c5ab0cde18a2014c04b0051164688387748b1715f435a458386de0d342919049034d12c623e84f3096111160208ee0884b36446808980877300541458287012e3592137c1dd04dd0ede00a80bf0fd10ed61da844708862f221dacbd3088a332a0f3cc3f0922316a07fc317065501460a48efe802b109447b8c9500a2228c00a890b084a23dc37180fe80a31a7402883b5077205e43e74051876e014443040ff906e3af2028c8e900a2109447b801512161b8c45c84ef106e14841974051802a242c1b8842511ee1b8c1db80ff0b22162c2c183b50b2a115c0698051155a228c1558cff0ee622b443a83951a3e0d244484051876a03fc22b80d3002a242c21288f70dc60144468850303ce0cbc45148ed898e3112456c01506e2109447b86e31ab122a607687b091470edc43048798a423c6a00ac015114521462a586ce90970d34687480d86f22032420c3191ae520ee1bd8d42802b1a1400a483781a603fc1da84568aaf030c14243b781fe0ed41db855708a5205636d8d8e901b0c6473c47cf8a9e139a392cc990e4a2e4a36fc7cf1076086c64444e5864a3da2151c0f105450cde1bc833707850b9638786be80470d841e14015884a23dc36f8815101a0b941db80ff076a114c2a780150046139445c88ed0a0e3d8c7f180ce902b212c72446df81fe0ed41db84530aae21841da80ff08ae034c1db84530aaa14e436f84e9084a23dc2908814903b021c08c4815902a3e4c2af83770f5e341c43c480d81fe16442c18f6a8dbf0ed421288f701fe16442c1862d1b76115c028880d0ce61b5c4208361205910966dc80ff903a23dc07f85331a4e20742a488f681ff))) (q (q (ReplayFast.packedGroup 6 0x358443b42978dee220414b886c85a3393c0348829105e01b442383710dba1cf41a783b1075e15043b587350ee61f948518fb50726364435e901d01460b44442860d10e639d4447482f80d214bc29388331b6e214a414c85f1b6e20fa412c50f192d01b6036881b104a3ef445044cb8c861e7c26548218fda1e44224406d80da2284378885c80db2284081806d06b6209441485050ada1b5c37988491042150447f84691efa2302414c8250a9a1a5c46f48278de621fa412c06910bd01b6034885f00da20fa3fcc54d0a6615aa3a3c3b1075e142c3a381b88e8b1d4c06981bb1d7a1d1434e87f920d60f6c704908c900b151448447ff95fe06e41b788a68f6314cc2b345398a56185467340698a0a01a429c856d0de6228229cc0690a921ffc29c87b10a0a0ec41d785670d2e146c299876b0ec620bc3f287f7100a20a41aa835b104e20e44218f2b1df62092414c8491e522362402c89b0f7220a23d8c5050ada1b0c2a586f10ace1a5c44a853310920d6c3d845398a0a15b429c85430ace143c28888050a0a14e42b3850f0a86151441e88ea9043208446a48058de2201444b4821920611a4410482f917a20bc1ad884880d31414034856c90930ec41d7852710071dac3f288028bbb021c0ca406980d2177428288479b2a143c2a488e7107b0f6c0bc84de903f028c40e4805a11a1b2c6f1477b869e200a2eec5051b2a14cc28d85490d2e1b5c1a783b1075e150c3b587350fca41cc2ee877b0dda200e47f8f29119d1dee4708843091e428a2eec3af0a0a365428d83b10a861d8c3a187f706de4332034c0690a0a3654299883e80d301a42ee4111810e04422eec8e70a0a3c041ed85490a5e14141d883ad075e335427c87a70a1e36ec0698de309be1b2c0ae89090a8a1dec2ee47ff8a0a3c023f1c08703311ee630a8fa68f6320a437888428ea70f6c69340698a860ec41d683af0fc61d4c3cf84cb0992057434e87b90a161db439f879b0a0a01a43d8883e80d30eac1d88f47111e01a446f868d092501a66af814b072e21cc0cb819506760ce418a832300d20c4c433820503ba08ba3f1c6430f7314ac46747b187560eb46228c3b2146105409781948e9f0d743a746cd9d0a1ba474286db1631192612b833b05720a1c698803f004919165df895c8c870ebc1d887628c530e047174627964213c45a0462380be1ea2303ccfb0c0d166609e83a08b2f2d0c57b41c38a9a0a3c0e140e786960e42070c1710f62064c07080e7018d164e3748ce88b1b130c25f8bf88143097405042a9867e0aa22c2cbf917fa12fc5fd40138026313203dc01300f514260098d0a8773004c644406d802601b21dbc01307710e8600983b6802b004c00a439b802624d2198c01306610da60098af485d7004c5564037802600da167c013130105fe009817e851f004c1474279802623f20ecc0130c85075e00987e281f3004c07c41d5802623a20e9c0130c45072600988b88197004c32240c7802622b2044c0131145012e00988d0805b004c2cc40258026009200dc65f0cc632ca009c0131842006c00981d503a6301c608821d16c9006e009801b002608642c6858503aa074c04385f91b3500862998e168027219400980211ebe357c63183231c3900862c288650026165c43e8695191630a2009c86503aa074c009804b06be09e40108c2d05d60e6c121866f0c4d0086025835f0dae0e82009c6cd113e008400988650b1a16140ea81d30646090c70e8a6d107a22646038c2d0df219b433781d7184e3094016850880433f843248ff0802721940e4804b01960764009880511f200840eb887b06e643ac42440218096032c402808906360da2009c04b019607641b78013108e1ffc0eb83230111004e1b6804b0196076444185930b0a004c0e980210f72075c40180c70c5216a20ecc1d906e236e442b8ed7103d076640288a506ee0dd44248ed710f5072643281d90392227a0ecc36b1aa907261b581c911e620f42c685850b2e07640e98709180e1dd4595832b059e2232303c6071775056618b81589a0702d480c8fe699f7181c67d42398472303a423c36d06de211a47cc3851a65192632488f899d314fc6b94c8f82ba26fa646c527215d30162828d9490fb0d9443e4bed8a421ba4673494799fe1fcc57f8eeb1fad22664a388f31131192637486db114907be0f7864897bf39a402184b68e03046c02687008e4301340488720932b37140e1474b85723ce22d2c4391b9500b622385a5005a1d2c4ca4bbf9e0e258a58ac3710a7a3a7a343c4fb031a1a1c35a4931869a36323a8c551126106ae0d5875091f70e0447d42078062081a498c1791a6d242e1af90be920f0e24498484186f22102258c531096117762a285dc91ef0d0447b42c98dca2f7a134c35105910996134826485870d5c16148fba16223ea0f8cd6b03e10cc6321833091fb0e14485432d865a437a472c6dd1fb123761938d14919b362c2af488787120d1243ec327177d21c62998ec88aaf0d9c2ab48638702405a313c5930b0a189a42ec5050ad908e6646821f196902262c68585162a08e404485f285d739440254105869a0dbc29f8395020a340a0ebc1d503ae0baa3e8c34d0fa113e627c8d9490af0dc41b68886902303645ee4509869a0e543b9877519fe1cdc0d385090a46215c43e83df10211b360e4889e8ca7) (ReplayFast.packedGroup 6 0x46c01580b6899307ec74e8bde89331bcc5fb40038932000c875880287631cd43f28c76875f0e1435881388007000c42f4113810a044a001c00306b6000c26485230a7e0ebc1d884e50eca1fbc7d380030992148c29f83af0762142c39f81a7088e233a24cc499121115ce28187e28abb13a46ae4499899214f427280030a460ec41d787650fde126439f835b1f6a41ec46744e589ca132437288fe89cb139426486db20822422272c4c90dd2228224cc0030992148c1d883af0a7a142a224c47d20850eae1c286a90da907a61b7848082f71ac4483406986da058a001c069000623d209cc55502f5027604085b700f20092001c003107d00261f283dc8007000c46788df1abe3f8c7af80a31142148437488050c3e21ca001c6d10892233c29083b1075e12240f4880f0006002448488a1111e3ad4346885f0a7e1d9423287ef11fe3c6444e8872801312240a4848b1cfa139445040038da2122440784f1119e148427483b1075e1a2c31782bf0f3e000c3a3876a80071b4427584f10912112429083ab0012000c1d887990932119404e813883d3148437481e9025e052444783ab07621a3478383ad9b4e12620f4c6d1119e1194374834f09e214841d883af03d215743f2409d8af20eac2bb85730e521cac3eb87c10d46178c61583ad0d02027468e8c3c813b16e41ea809d0d310eb61d583ad189631044058c568abb15743b541e98912000c2bb8573075a363c35e8f070d16123c2458be11cfa2f6c0f48d470f82178c5f2880b882635f23a3c53f10bd1126368874711ce13ac22488431016224a224c5210d86203c6af8fe31ebe028c2248872901f239c27588de901714f429083b1075e1dac400c77304c11d1e36d853d0a420ec41d78747072e1f2c1a3868b1dda1af23a3c6d111be3df43a347ff812e0654767803500491e7e0e0817302923cb411b8195012e01ec45b47478a7a1484274880b0f3e05243ff8325032e057440083770e8d2006400846710791ffe68b850d0a1e217c36d853d0d8614841d883af06ee1d8c3fb87430d8a1a74270815d0ffd202e27488070f3f1b6c29e852107620ebc3b5879e900f052411b8f2d074205dc03981948f3f1f94783888e8da31b443cf84c88ed314d423e87688f3f14841d883af0db614f43c0476989ea12d2368c90909921b4429f85210ed20ec41d787810dca23fc82088a08da31b4442f90eb10351b463cf84c882f71b4436a864b0dfd050e241817b028638da3b4c53f0ed120161d583af10424072401c4c910361e7e23388ce8f2305ac0ba83a08edb124c6d38f1888930eac1d7861f08921e443f68d8f102a1ba445341bf870e03e40df476987620ebc29086e90f01132e29086e90abd132647a80698992149c265879f0de601a445b88ff08c2233a265c069116e37742b684e909961da42b684e90f3e1db446a8c9520821a7441588051016150c419476d8ed215b4274846108c624243cf8c9506fe410434e88131f7e21642a188048ed31e7c40388eb1182118482088e2899714cc3cf8807099615042a288c110aa118c40744cb8996057441f84c907620eac1d7876d0f36125409b8769100a1a743cf880d111d1da640388e68997201c26588e689931324450880311be242437885310ed120161d883ad10c9200e3cf88031fc6237a401c83f1d7e1e7c36188df100a14c42808e1307620ebc36b86f30a5e0d6c401480f9f7a203a265c541099520ce7de884e9057118c23788c8900f13ec3cf8f271e02233c03488070ada378437986f1106611847de882b115e22ec426835b0a8a2122403c8cf00d2201c42384631e7e22c2423c8cf00d2201c79f881290873f8c45e4805900a217a41ecfdf109d20e6378856c906715b437988fe8f3f132445044cb87620eb4265477ba11e17ca264c4c9119d14962618fd689931dec47f852509923b922b2c6ed0a96192c6ed8fc70aca36ec2eb8f5a8a4b149429884c91b290ee61b38cf1017a06c406283b88a4b3afc29246438d1a36a2292c9090c86237c292853300d222dc2768ec911cd1496264856d0dae217c41f852506e213241d883af0a8a1dac3a388430e6a057418a8e270ca5190e48484c90c86214c3cf8f2710651e7e2a283b1075e14b41a6876b0e6a1f9413d86dd20f5190e292890907560ec41d7885f0a8a1dac39a87990fca124c24a868b025e190c29986dd1e0e3fbc4474643899201a41d5883f218a3f9c4478c3b03e221ca264c8391212211c41f883d10ae3ee4296885709f613a442f83b1075a239c2a186430f3e132434e8dd890cb190c74048578ef61bb447f4847804220f63bd88fe907320e475f885e86030f3c1e6800d060120e636e854506e213a41d583b1075e14044238533107a1dac3b987991072125409781b1068e0e52423c501108e14b42928832908f14042a284e907620ebc3b587350ee61e641d583b1107e237c3298fe710964314249812f10e60c54447868b06c63bd2421c3b1075e14ac7a59114907b149446f48398a02237a417c6150dce14ac673480788c211a44034829827a05fa3bdc06908c222da036c6f70ad901a6034806d10bd0b461ed87a680db43b4282806c852f0acc18e8f3080db01a442f8069105201b440d82d11e02233c80282970e7e1fc43bd8fb912110a5e36b838d08d2400c80287370eea364414b86ed1112)) (q (ReplayFast.packedGroup 6 0x116e22584d087fb244c862893887c30f841fe83ef0df90ff6623840916d50f8661c8c3d07fa2da219fc1e505110b8619c8e6a859f10ac21385af07a9082612b8886836b13a40aa8f8682ff0d9c0d8415587b605fa0a1c79f143503162388abe800f001c2ad83ae80cf2b7c3468b0c800f019c167800680530824768400780ce00a419f8521097a3e1c0e0845b0286157c3d687af19fe341c492895715fe01343f98f2f000e24f2033c02906ce031429a815509ea3b440a587cb0b7206d405e86d100ce372481d87891e72078a033c15506ce14d40a581b5017a1b4427a823705c201ec1f0878900ce0bfc0cc40c580520cfc27e81c1124a255c38d80c507b6255c72285c6818b255c0ae80c515fd1c6e1ed8029067e070427e85c70d3a1e246f682e08b8f24946f4815d09990b861b38149046e1d4a02ec50f1ced00a61b3839701a6156c37c833f0052017417043d992723c1c4a642e18c5e317c0f8c94d0d1a24e207acf811b921da2014c3db067e00a407a81f1059f3b440aa82099dc21f2a0f8c55b0df23e1c62a405d8ab61be419f85211f0e01740a140f581a60cfc29084e901ea050e22d855f0f5a33fc492832f055624fa02ec1f10286310c4a5894f077a250a014c0d306ce13f4014805d1da214d40a581550f9606d46e480bd0da2138a02ec33f1efa116c492805d0d3a138c0ae81b7018b25343a18d070ec9017675e8956805313f41f4855b0df20cfc25e8f2d017a031401482370da21ffa014c2cf189e014c02e8b751832171c1ec82090f1630dc38d82e10052303a0f8cf6103e11fe622783dc8d4711b457e420d84ae34a4106907d0d45083619381eb00f20832368c1770da11d4e0da81e3817a078a19fc5530ff214fc421833f1a2e08dc79685210a1a144405e802507ca1d4c2ba84e91f9d0cfe29087f9067e0ddc29f84bd0ea613a4197855f0952035c3d687af1a0e001a3a9c3770a7e1d1487b46a3817a0092266c4e30d3a3af40699078867f0d9c1cb852110860ddc2ad86f9101634041558aff101e034c0ae82570d461d4c274814509521a743188e1b07ca1334012813d025a0cfc6ab475398aa1d4c88240078fe63f5c67f8ceb1dde407433c85a1000d203e2338ab290171d0c683846710072c0c7838adc8ff33df43f1455388ce2cfa1b5c51d0a3e28320a1c5211ef20dac0e081730aa6210c0a147e388ce28520a1c1431a2e0524796850f017a1ffc01284e900be26fc0a247d78d1a28323cfc68d13f91d96783893882f715440bd46d182da009228ace4b129105fe6e781770ca103d64218f79067e07040b980f502fe20a479c405186ce01420e6c75d06920db412781cd1a09078e062802483c307840f1883a870f37ac00541c5869e431c7c741bf8c9e3e3207cc38704ae0d9c42186d1037e03e4147851503891b460b4813d1329164e02588430032193c47d453986a6069a1c1ceb9074d01fe3b2807f07061bcc3f083250f76202a03fc38312a201fc29c8b0f0b261ecc75f88030ff1164e587838300fe14e43d982911aa6200c2c985331e8e3654280879f107a42ba2c9c83512ca26e431e89a88a73354c5878eff0e022d2c3f1853880ff0e0c4a88593161e01fc40c86d10f661fe203fcb0f0b2601fc1c147c18a022df23cfc5270a562ca22c9c847101e0e0c4a88b0f0b262b2c4da8069165d164e4a885930fae1f043cf47d78fae14e629c8b30901f203c423c701161d203e4a88b0f108e0e0c7a38d5f101718bc41e8c28813b17b404e8f8a8b27203c2c9880b0f9a0a6a368c3710da1211e315880b0f9a3092421c3671b491f1e3e38e04907f34ec783483d95e61a345a047598eb21e3a41dc7030f1d20ce1c48ecc905735246c744378e6e10da410cdfb1ef5206e2cb88158c5e30a2409cc172149203e40780af015a25fa407ca87015626a23e6c6150c2e2a1a17bc64f05ed18f62a2836f0a7214ac1a78ce7215e0e5430d86110ee61fcc7868f2f0b8619e431e87cd0f19202e597900315312016096802490070dc41b78a208ff3058c59847e386de287a1dcc53307711f1e3e3878c8f671b745a647018dce2d2a001c0030e011c8600187208f43000c3d9470780061c1a005c0030015001e00180068f1b000c3c6478f80061e82385c0030f1d1c0e001870a8d33000c381407f900625443f1807f101e2af203fc52b0fae0e344058ce7200601fc40c86988fc7200c4a887e30dae2cc44a8900315351f8e3f187f90dba164a401c8031662254440c90050e6e1dd41308b4c90072b3440187d712a2202c402880f941e109440c8b3290171b5c36e902916992016295895119ce20145a68425143d201630686ed1e09200e0e189b68fc73ee43fc89b88faf0dbc1b689ea8f8309c4598479f8f3e0d3c37383950eea341c7948b308f3f0db44c381c386ce070a17cc37b06be095c17c8d3885ef0d7c485825705ee20ea360c5270d1a1b023b2c951169611a459847479cfe1c143ed42699a0e09a46ce46d186da2b3a351c439214d164e4bf90031351160e1a78592820b04142c14699953a29842128a7887070e0c5a44681846a2cc21c1c95108ce2cc2073cd211a32039a0e1c5331d1a06c401e83830386025c6e34649839219222f1c379120915e630f8d028aef013406d80b78e6e341c05b44e58de2354205bc00306b614bc85181a71e52) (ReplayFast.packedGroup 6 0x23ee0ba816b0111139e2a786d109cd17a619881d90bd123ae04290d29153028c7b1484b83260214511478f8c9e0a8a242c485019e031c78847158676013a329c2b902823b7231bd04f1095182e4548ad282d30ddc67f87f305562bfc069815d1ede41940b4410f9bae399c08745df810e140c0ce41cd810a344a0d0c737039a06821ebc38d052b25fc57b4293849e214c7d2902082d30e041eb40b382d201f4059428f810e4172070c08506460382118c10f04b203ac01241df8f22064a0b7c0f1119505a67df8d65068205a40b7828f01123bda059cd6501de05a40b78089021d029e1a688fa80d70d342a28371072a1d743b987750eee23ac3298cff0fe61d5405380b315fe06ec7978fd70236013400186370c6a0a4c14a870300161c543ab867d0f1e1c9c0ef8317046208bc2ef806a84b7096c30549878b2e3d4a4c0c073004925fe8688a58827f04fc0a6802492cf0c8c0ab425984b23bda0e8c4fd216d073e0e781d10e6113e61ed8dbb09f1018e6b280ef00c6253e7168c0d1c3d1d36044874d0231252e3768e171dca192c6ed8e2d1b7619d40758d7a9287187c6c790010fd924d6319882c80eb03ac03a48c58de62312485c31f0fc124261278896896b14c425a490784ae0e047ae479d8d1a1e72481c35b190523ce673860d11e51d761b8904884df09bc18b875d1d8d23fe165873091fb35ac6be867691f7431418b8e1891cf14ac47348f981a6353247ace931e1923ce1a68c25072a111c3ba873711d714b413d48e9885a173421347a182361e82473c36d1a59238e1b3820891c30dbc41748df8c56185c37b8c5c91b30dc46b846118a56184246ac52111991dbe290901c8e171dc426545c586ea17143b7869f0d421c2a468c7e51de21faa467c25d113d23264298984918324a44f142a781e2082c153470b8e4e1c2a45fc92d1fce243245ec737101d191e323867480ef03ac03b42f985f2356a45dc7731ab122e61a5834d12f522de68382c89133077430b8c708c3318641a590f106662262458c1dd18e101de03b811681d3187c4f040e381c603a401243d784160f5c74848af9b1e29c2456cbf112e9226e08a81170872226a453c34b12b1229607889668aaf095c2ab48a393a207744f1428581860a121d8c35b07612286078864f1ede203244fc115022e226e01a80ce91333f9c05a8cee912f0d6430f8fe7016a1cd439d8b870e621d7c754469382ba1a4a2abc3610186155c76a89a6815b02bc0568984912b093c85a46918d2212da449d041138503de05780f6911f057485b457587b615d2446c35b06aa25723e2c7c51b3115d63f98cff0a9e15d457f8fd70a2e323a444ca1308d62822443c9ad08d6268228ac6d921c90316062851481cf1b9c07344bb8dd23992018c031097518463738610899b189426642f78de60bda028c32700a122162758d0e8e9f0de43a7488380b63d92440c533180921f6003807e8b4f095c74842078b4e081a142cd3904ae0dec1af828490f70d2c7244877869a343238ec36f0e391bae1ad88be8db70dbc37542e58db60b92439cb1d08d62cea436c36d06de279a433c36d06de27c2432c36d06e20dbc4f9485f86da0dbc4f748598a420d3c466483b8a460d34466455d8a7e1fdc3a187af1fae3cbc57f82ab0abe1a74318815d01a6157233cc45f1601186e233893c8c23185480e43c19a2219e47da8fa70166029c308861b10750efe1e083bf1075215e08d872090ab278c396c36d10a90bce396800a851b0bcc306828c90ab187c5f6485386da35623f3c34b0fcd213e0448114909b400c59f48498c2a2a9a423d00314e50b7612b82dc800f1a1400348418f5e10de6838436906b00ec1ea44379da610da414c35f15a1203e59f90a51385203633a867308ae16ac1ed83e30bf1202e36881b481af035c06a87028c930f9470f43458652092216ec213068a0aec10a8648850b0b7414248098d6221023ffd04b10191e2e2d590ca8f130d0c09688748efb15443be47698856109c2d78da08ea7153c3be86b121391d2e0f58f508dcb109c21580410bde0f520bec17d0e9513d612484f504811b3e6368c87043e32aa145d0d9051519562be8e588ca31d0c67f87371a0e1eb440444e397c6314c2488c3a85d73a6414442e989aa387a0e0c5ed218106d627e8c96800f001c36b855b1b261b3202dc6e900b5060632a86ce80b71b9458b402788ce2c2a003c007127a1944003c1811a3e001c3a984fd05d1001e0c0800702a240f2003c4e30d3a009c62a8789000e1d4c0c08f8707b6016c3b481b5062a05cc0e082eb032d016e75a805a89c743240138c550f121d4c7c383db1bb6138c0b981b4804f009c3c4c7530a29009e01381808ed3244c4ab8cf307651d4e3a98d1f03011d962ad8fcc8ea73df43a98105069a1d943a987750e6e3df4082900514291d9642289f08ea7001c38dc467135d142686387ae89eb16c42f941818b8e0b8c28484f50302016c356c55b1fe1060628482e309ea11f40c08c96899b17b433841b58a9e13a44928957036a3494266465188ce2c22284c62f0a12317c0f8800708ce1944596415589fa0552328caeb1a8a26ba284c5c70ab641bc37c405b8c96423421c85170a9e0f6c67284571bc6194435386ad0a12016c0e485eb1c52040237ec7af0f6a1c4c0e245c79b4630b22dcc03b1a45))))) (q (q (q (ReplayFast.packedGroup 6 0x13a427784eb11b62c7c02d90fb064a184a0ffc19f057e081c0f9824f06e61ffc2918007097a156c7e582750f5a1ebc3da815d0ec21cdc38982f510a604bc42a831d0b8a2c641c281ff1d9a081437f90690c620a620cfc2bf040e07cc00384bd033e192443c8a7e833f067c15f8207000e12f432486a70f5e1cdc0f983730a4609d40ae87ff0ab635b442ac325134d1ffe15f8207000e14ec25e89bb0ffe443442a887c8fff148c15f8207000e12f40f9837305660c7445388211b2e3f2c13a87af0f6a057439b871305ea214c097893d06ba1ffa410c82120b5229e29184bd0c921174499487d9376278a42acf751249212646b827a907733fc45d47a18fca1fbc67f87110f4120ce53f8807933e08d458447a1837233fc0dd81cf0f41171e4bb85c712591e3627789a4813306740c984e901311e0e4248a8e86cb0c741b2476f8e6e3f9c50a47299fce186439b8a2b0f5e342238fc76f142d037e082852306de14fc6ac87d10ee61dd467f873719d606ec24f804d023602c4052813b01be1c7c394478186b61cdc683908103491dbe29e8371114d1d161ac8dd48e2f11944d746eb8a7e1bac5f846e992d208d450a46498c922a6a356c985020a29fa353cfcb110a25f2328c235129119262758a948b8f429453a44cb846a2802254c2b31445123e8018924840f0c741c0820719ee171a103d0bb10661ab2018c11b040e1e0c0184145917e24ea04ac55f0f5a33fc3d78377095205141558aff1b0217fc2e1869f098a1e343c08095086905ee4e1817b136d11e61fb8cd08813102461d42b79732427c65a402d856e00b221ec3570a46069221bca190592276a003c661000d0ec62f8842a8753240c3a141d180fa26020dac0130335016e374834d0a7e0db442988bb0eea1bac67f8737086e33aa003c00700fe1a4c02d81b50dd20db40e888f3136d07467e888e7153506d60038b0e80b7001c598400f8e5a2562003c4cb0dd2001c265869306e6016c2ad8651091e074400786f911e6147c29f89c311ca1dbc2ae860d0ce618c46f2815d08be10f44d2876308f206d20e8c2970c9213a40e888e71552261422483b083a30dcc29f83a9037633ac069815d03a2239c53646498a3e0dcc7c9827501a605740e8853f0a3e157c3da871310a619241a6867988be25e2324c51f1ba9123e24782370c92119c4f94651800e132c349837300b60d3c32884f70e2e41bc2248b3e8ca314fc3498373052e3c542748b3f0e8a2cb42788b1c8997016c2ad84cb20de1b32265c4cb09ee001c02d8fc5161241bc4cf83b108922c62265c693000e0dcc29f84cb16122c344cf8651037606e4069815d03a219e2265cb0908ce24f440384fd0cf1123e7e8887c800f26ec56789bb0d26016c4208007091e13dc257884b10fa2af422f8a0a895f26ec50a448f800e14841b6884b095e286c4b4848f215d12be4b481c9001e12ba0e4c83b062a132a007c00f0303192c6ed81810ce61a9c0e44007846e001c324cd171e5a0e840758648800f001c42a8a1495fb1dd46c8465186b6194243cc3730a7e21e21d4c34f0a7e1d0c67f87371a0e1dcc3d688531dde26141d48a9495eb025c0124acf8dd2281a453cd8d1262229a55fcfff19d524d630b83591269016e02d85c68c7f444431f4a738a460dcc29f82751f26157c02680db0f5e341c5394abd88fa153c1ed8087084e0f2c4058439156b039422a4ab388ca2c22539cd21016d212e4f1896912522852420c9bb140d03de07b8a148d2707cc55746139ce2021c09786930335123e24787d089970d8c42084ca86cb0acc1b281491e5a1e444254573869e14842758dd481ab148429f846706ee13ac23d82e5028a3e4c3c0861d0c261a7c35080d50eb107ce33081f2886f1e840dd41f383e626ec4f88ab71566299421b8ac914e6262c2b98abb08be2b0a2b9c151020a24dc1a7836f010e2b0c77383b1062a33fc4e38572886f29cc4c583631e2a0dbc29f84eb09e21bac5668abb222a0c5421b8743037605e406981d0956729cc4c58235158529ce5598a651fa229cc49b4ab395663f145644ab39e2a13a42758acd100e24dc556d00315852a9e56b846515851e8602687a1034907ce3748ab681fb07cc07e4a9d961e13bc5804a9189d626c22e2c375049e0d5c2918fcb09520b943d687af0f6a18d430e87310e6e36042e2811d034929e61a5902e91e7148c47948a9915209ea44dc63111361162539c467158522be4578aea94db2a542788a82944324cc504c943129127ce499872d129127ae6ba84869263148c49847c78bfe1f1a112c35106e608924dfc52f06a202d44df8d8f0fca1fbc39887111e45034636b80d10d99077e7af814b03bd26fe30f80b520da363a4dcc4f71f5d23be1b08d88814f0dbc053480580fa062c402426d952209b23adc6d7070a409444144a78dea439a162c16b156908ae1aa868d0a4e08ac23d84ed1e250b061b78d910ee61dd467f81bb0aee06e2132c36f045b14bc2bd4225849e185c11282c104ca3a1a115c68d11dd08963ad82c51ba209b210ec21d170231f41128c66843f26d4253421d843a087c1158b88843b324c10e8bb2844f08b44dc822704522ec24dccb9d04563302116cc7918f608b45bf49b587fe102c2068ba08f9f1f3c18449a986820d0c1918308934f065c0c989a1810e141a4cac0b31449) (q (ReplayFast.packedGroup 6 0x44c22f8a2f10d601aa06fca6515b6147c7f387350e6e33fc3f987af0aba33ac68480df15990596349834d0a7e26ec432865d02063f9c128873519fe1fcc0b28ada85e7147c4c582f3069219e44298dd50ee61e3422f84e9138611244d142f380b6117c4c7425380b622e44d78523158637545758b3f01ba2a320d0c0171376068412988c108be2792129c45f12bd06864dd843c82b31aec59f40178006232c3c7864f113e115c00b84390bb60f1a09ac15d0e39037e16d84c307662c9a001c003162e000c55940a582ee0022001c159154a05ec12982f301be05644e0805b095e000c0528929167502963a88aca80070d341b7853f0206016c2778ad71252214c3e88ae9118e1dcc3ba8475026a33fc0d0879319d606ec0528002895f13a42578ad915823f9c39a8cff0fe6112467583b309862b2a257c929167a0374574415982620bcc38b85230c322fc43ba846b0e6e09ec05181111639037e17980df095e2a9402d8af906de2cec7f381590e6a296c67f89c712cd12be4e080df85e605ec38b848901be04c62328a8c81bf0d34291829106de14fc08180df17e21f443b98775026a04c467f873719d606ec13d8d810e4110f642589e685e726ec514861310fa1864257425382f6094c32282f3087a148c28f89ac887b14fc21e855f0f5e1cdc2e28aa485e7148424482f28c8b26ec309864513c2217c8788a128c8b26ec322846513b119164dd86130d1e1864322425382f6148412945c59fce2cea21ec5c51005094e21e853f0abe1ed438987af0e6e0dbc13a832f09123564129443d93761484309843d13c2284c3948fe70e6e1ebc7e58751143910f64dd89e30c26016c4dd87610c321c7c21e86458ef21dc47e58a0f1112187627b8abc887b03fc15389ca85e714fc19786db0abe1ebc3da87370e262fc4129c5c504a50a6642989f084a7013402d88ad10d233b413d802b023604ec04882f282f705ec129899b14ee08d4581425382f6016c129843d0e7e1fc46a28298887b10f43ff452599fe1fcc26dc52515fd094e4cf817b8c3a191426d817b04a60abc1c3cd4515290abe02d8a7084a705ec12982939a8a0a4a0b2cceb037605943624293846a2cb206ec34d0a460dbc29f88530eba1dcc3e881a719fe1fcc0e781350262029467581bb0d8a130c06e83870f6d0596261816484a705ec02d86eb046a2b92128c36f0a7e24c20bdc98513620ff40bd8e7310a5067e0cf8447052505ee1fe85210a7e05ec67f87730f5a03fc2af888509e2262c129817904a105ee1fe85210a7e33ac0ae817b0ee61eb407f855f110a13c44c5825384a242dc4d24251914a25b20bdc98b19d614fc1b781bb07fa0d2c32e81030e8222140bd81658fe6013436386c50b8609443988165055e1a92128c25104a61c8a3a0cceb02ba1ed438980ff0f41059639882ad02c9136e322861d0a42136c3a0882110aa2a2c54990c50e6a1cdc67f87af19d6221422f815d153242dc5404855906e119454248218c3a191429084db10422d1429084db0e8220de1b781370fa120863a0834d06de2fc430c87750fa21cdc2358137034e2c6c05181108e83016c3a08a6908ca29ba3a0c53f00b61d042af8af917e21864235877315ca2b8467f84eb19d6223c57344db89b625ec232898289b7148440185c513822fc4232877309b6221c67f89c7216d200e02d899708ca26423a0c36f0f6a1c4c6ac46459376184c32287408ec327ec4ea89f50c32257230ec9bb00b613a4290861d0ec2281c29f855f0f5e1cdc21e8a770fff4314533443d9fce10f4581813715b91d864cf861d8a4213a430e853f06de157c13a87af0f6a057438987610692233418b81c50f431e84464898a8f43259c4b8476189d2148429f855f0f5e341c1b7893100b626446c789748c3b26ec3a0861d0c8b35144ed8235141918764dd805b12c62584322888508be1872322c7af1a0e19123a0c05b0d4f27544fa823512b91a3e42989e70c3227ba30ec96509fa257a309c9bb12d117161a48dd48b07380c0ad404980923a3c1f044a98a060f2c04184a9009210b411d819889530f2c25b8e9d00910e666b783988947354c49b445d88ce29d21fec05b13310c961b6893085eb093c4df42e59b1e2a5214cc8031b1e299a0ffc1ff126d081e6e0888483e722143d7873700b60ff204cc3231eb10256275883680c30b9430e809480b701847e2805b13761ba443e805b8132148402d40999f8a018202dc2bf040e02640f9837305320d6440388530e5a1dcc0e7805b135d0a66103809903e60dcc4c28a7f11e62a3204cc20703e60dcc030815106ba0c94290829901320214254429980c20afc7f18207000e14841ae81f306e6122429d868f0d160bd414c891309461d0482d42f5930a0d6c3d08d108533208432840619376018414c896906ca26ec14c87e312490a6614c8661057e081c030800706ca26c42b9899e8533198415f8207000e12f40f985210532365c2c190fa85330afc10381f3000e198429d855f08ba1ed449e871303ff214c499419f90a63e9453c4061857e081c00384bd137607cc0cf910d1f961ed438989e310a6281c15f8207000e12f44dd819f221a3f2c3d787370a46278c17a812f0ffe156c1ae832510aa0acc1bc8e5515a2412c88880610615067e3ff8523057e081c003853b097a07cc1b9819f03fe) (ReplayFast.packedGroup 6 0x383405f800f02222a72026c02909d2000402d855b21f6441408280870c5e019c62f861f0dfe316c3378df88053000c06d814b1c1a02fc026800f801e00a206dc0011376016c29081050c5e019c629804d09fa037422f89fe809b000408285211376013406d4111810e052c70685030f220652082c001161102c66e68e671d1e26d2026c53b0a7e280a000c001151a0134000809988ce24ca026c0990002000c54682af0162013402d855b0c5e2a543468c5f01ff0ebc37c40b18a3e0d3c29f80ff0ef21dc42af845f09d219240588a8281ff0abc1a78f8f15360c5418b8207146e2a5407bc08503bd02c6043814b0bbe065418a81348133000443e400f82963b4407b8e0d079602e4368400180b60264000846508ce24e44aa859101fe07fc49585bf05c500160bc8d128003026400180010a7e0dbc6c780b10fca33fc0dd80d3022e045403985988003000c0818099001e12f44dd805b13fa363c39687f10e2603fc0bc80f70c5e2744042800113d203c44b340018f3e117c5fa8b7300021c6400240f7829613dc23e83971c1a065c0ca833b017201cc40240df8c86363a04cc00f000626ec50a836f01321f2c3458e648133016c4dd8a1506de2bac596868d097501360a584f71da2383402080b900521b442ee400f800626ec04c814b001e013450f853f0161013600780990006013429d814b01630dbc6c781050fde13a4385404d801e26ec24780030132052c70680a3001e26ec058804c801f2cc404c834b000626ec29d800f10da285406f89491ae62b0a06fc06102960d2c7068791074201cc0ef8195062a13a446a400f800602640a5800f137628541b787650c9a14843a284e909de2c7467384bb0c1a1a2c2aa825f096e0f241cd40b1800602640078389072e0cf47ae8765001d026604c8521016201fc59888e70e8a2b340b786268163148404c80b101ee037c3a284eb0e5a2b2207bc7452006365a06fc0dd09d613bc0b78b1e81bb14fc06dc82b0abd02c62b98b2c813326ec50f805b137644341b5853b01b501364a189f0801f0d2c4dd805b08fe003c3f1836f17e235cc23387730eee33fc3f9875519d606ec0ae80d30aa63cbc1d986310d3a2bac5618107013234d40588a52801f26ec23f805b001e01fc00b804d12ae252428f84650abe037c17185251272255449b85bf0ee603fc495400f9376000c07b814b072e383419c833d01ba003c69f8b30801f26ec001814b1c1a0e5c19c833d01ba11fc290836f0296003c6c781050fde13a45af400f829638341a58b3f001e2c743c880870a06065206ec0a301ba156c37c862b18ba187c50a41059b1e187c3f28f8319fe0c5455f40f780b6156c07b86f90c5e20f462f40f780b626ec07b847f0696156c29086f9020a054c2758525165a1f9417241058ab604144d08c54820b0dbc2ad832f04ea2334069815d062a232c283819a81ef11fc1b5910d01b7036c2af40df8696214c6ea85250ee5037650a89431eba27c206dc7af1a0e363c77787d713e902c610281dd062e08ba026c34b0f5a1ed438988531f1e0c544ab86bb126d009e02d82c90d7a10dc34689fa80070134058852301b6000c07b85c68007000c069804d0162036c4dd80df004e037429f80cd0a46016c39a873719fe1ebc0dd81b70abe0dcc0ae84e90ea6018454e8ab703ae053c25440278a46009c0a280f708b9009e013873481ef3dc40a240dd81ba037a013ccff0556009c49f40df8996275a06dc04d0006034c07880db0a7e201c0fb8a5f0e86418a06ec05b127a019c82c86ac81b7013442040b1933e013606e804d01b60414058893281bb036c29f800301a60dbc41d81ba81b726ec05880db13b2119c48c40db9376013405880cd01b602ac5dc40db846a247a058c04d000602c429f80d306de06ec67f87731e8902c643e89bb009a000c07882990ede1dd2030c16b0ca5013600180d30c2614fc1b781bb19fe1dcc5f889848007000c030804d08ba24b2026c00300c20134066805b127a02ac5db86a308ce1a2456e808b0106291c0fd8bc080c326ec001804d00c20414058846713b102c62918105137603dc13d873b0ebe03341a6805b0e7a0ccc13586a70212077448b808b05c50186001893300060184026836f21e22522030c9bb00062492026c71b0006244a00bc9bb1249000e0018832801f13bc0304003800605ec00b804d001e14fc058852301b60374494864b0aaa396c716845908720abc37e855f08be13a454184850221037611a8a6481b72b0c546864b1c5a396c291853f064a214c27489030ee902c600b89af1316239c4c2400f802e26ec00780b1109608d44e940b19376005c007834d0a42016c4f389f513b221b412788530fa21dcc3ba8d0711fe1af2007c961001e256a026c017000605ec06f8087022602c428f804d069a036c4948aa90eba212206dc16514c901364dd8503157a11fc432805b1316261428f834b049e214c6ea8773033e33fc3f981cb19d606ec02680db13860ecc79787310b86130c31a811f0cfa07844c940b1822626ec2818abd08fe0fa4432865d0912040c45c89af0a462b0c6ea8a8d0a46214c3e887730eea11d467f87370f2a33ac0dd827b0e56013408d80db016204ec34c80dd11a5044e4dd884b13e1037e00b817b0342094c17980df12522aa4494834d0a3e040c3ae827b0146))) (q (q (ReplayFast.packedGroup 6 0x1b5c87341a189d20bb20b7c55b02de1b320cfc47b0f3905ee346876c82df156c3ad41658f1e03c4327845711961eaa0acc0a3065905564779052829f065c0cd8073018d01de1bb8cff0fe6251c0dd8f2f0f5623e2003c00702de01da04cc5f121ad01de0aa809906e601dc00380871196034c0a74099954e000404c8685156d02660008693000e02c403b8155010e0dbc04c8315062e28fc2f8824916a2084441b802500c22b220aac0010d0a000405989f1000202cc503836d00ee23cc50a415398d62cb20a7c53f03761d0c39b903f023104ee325855503a60eac12d86710bd609e2082c7e50fde33fc38881bb120214e205dc0871196046406980a3037637ec29c4007800202ec781800702a604ec0038abb000e000405d8077113a2c041b981048277001c05d8111a1d6282a003c0bb00023c0c00340fb8d0a0002003c0010d0a044403b80010276001c16d87af063a03ea09dc13b029e117c575414f8176053c837815509de117c59841558a7e01dc29186fd0abd053e0a789bb13f9053e05d814f09de13c47f08a1f0ea2286a0a7c0bb00ee3f844338d4514361d4450f853b05b6142442c40bb829e02ec0a9cb2508ca2c720a7c0bb0223117c43940bb8002241c000868501762c9c05d807715622c04082c8f3163902ee000890700021a1400080b300ee04440a780bb020a04ea05dc69306ea14f450380bb039227f2088c0770222053e22f8b3e8223156c37c81110277117c58441118a46044431886730c1a117c56188e520390416291834d1baa117c277800715d502ee277800713f901de0008135135e041400080870232030405d8077027602cc46580d30a3e25a44db814f065e01845484105820a26920a7c685133d05161a48f0a8277120c405413581860d9c0d6813d1086224411841319a0e184203bc81d00ee022208fc6d91269046e297878081a303444414113871a25fa088c6dd162903d6142855681ab3f441b24007857e001a058c0bb04b102661a68ee6812b14d407a404d8a9e0552024c6dd0c79000e1a183028003012400080990129000600080030162021c281804c81630124546845f1505025654680498002035404a804908e23dec233873519fe340459d8ac320820c840ac40498092194404ac001000601247f1871b1225012600180490a0602540004049809202c487a8940816302c4024823508da2522058c00100063f8c4d280490002000c7f1846d1225012606a853f0002044c2918049065202147b1811121dd0126089804900b708d458e404981aa044c2918001016214fc001805b009208d408d87430f5e157c16d8321074e1bbc08f813106ee0dcc56d413189d2148c29f81bb01a60454051849f0e6a2cfc2248b30823f0dec7b38db082370d5c39b8d07093e156435f41138002000c7f189a50002000c7f1810588be26ba058c00101aa14fc0588329010a04142918119022e044605180d3093e1cd439b8cff0f5e06dc2af815d206102c60588105046a2cea024cdd71d2a0122058c0d5020a016c232846b15c202c48298a4c8163040c001805b099202c42748ab9115629ca024cdcd03f607f473384c9009200342be8f9a820b00040018fe3138200040018fe308d6269206dc3211371035600080031fc626ec37440b181e2043a001c003152a000400180b101aa14fc02d82af0c5e1a3478387e50fde317c10387710dde2a6c5c98aa90aea29b206ac003154a000c0984027804e36c2058c9bb13c6000e058800308ce2cb2001c003129a02c6000802301aa044c05880010222036c78387e50fde1c447bd86130aea224a06dc51d000226ec02d80db13323dc439a90410aea2bea06dc95d0f3e416206ac113000600044dd805b00fe046c06d820706b20d844fe888b01aa041206dc00300fe13ac29d805b0a3a24e406d89488237000c03f81f3040e14ec2758f7507f9044e00180c48223016c00189391a8a244a082ce1515f502c600182e280532f1465640038002008c000800309d202540008003005213a402d80b1065202147b190ef01bf06d40ce40b1963e2bc427480b114ae07741ff840d181630242108b608053000400184e900b613c40148095810e013646581190642021c0da8e708053003c5714027867a0132007cd451349000e04a80012082016c00080950c5e0dfc00189050c5623bc007802916762d1452d861f004d00a630b846514a62cb4013c1dd0d1a31fa001c001012a000c013832906fe0e7c19d8f30801f14844dd805b001d009e02d89bb0006000406f8521004e14fc01489c108d60c840bc828f1349009e1ac8521145225a445180271436185c09b87eb0d1a1d9c16a826c81bf1484007c00f13f9025600080230a42000400189bb064205e41bc83c306760d1c186869d01be025429f81050abe35143d687a3168d041634d89c30dc61af204ac9bb012a037e02d89fd12d2286c7538a14812b016c4cc809515d503762ca8c5c809b03c47564003809a147c06e800281b711ec06d4003800226ec02d80230005036e6c787e51ca6037a04ac53f0a3e02d46a5404d8002008c00089bb00b61484001853f009a26bc2af87af218e0c8460d404d80b62baa014c55f1a8a1ebc45b8b44801f14fc57c870f0591000e4fe8a1b143e25a409b80948003000453f80010006186c08240038002000c014804d0296) (ReplayFast.packedGroup 6 0x2be2090c47b0a4e05ea068c8810005001e00386d71e42000a025c04b0dce1b745aa404b962e1b6458c4007804604cc00180071dfe3afc00c804b145a15040688f071436357c88140d19dfe28b41b883490fca1fc43f987130d8e3c34318869d07220c5418b862913a1012e00181330a6604ec0de804b1d860dbc0a9886f152a2a3423d8f0701a21f940af82ad0241054e130900302a61dd20dec0030a663b0c001894d07b211ec34685270fd61e6c4a48533110236544a084e91a3504ee77f895703be2d1c6af884d1551012e1c0813b00950066001893d1612118c118400780063afc00380190dee18bc0de822b0412286a115c22b04122d12115c36f041220bc59642098d1a317a0dec003000e006431786f700ce2c5c586822b14fe185c3158ce2803314cc28086f71c25001e0018203000e000c75f80191452077c5a24019800606f400380191d7e082412d8ebf08d2285212dc61706de400c6738527165908264f18a9503bf0dbc3468c8c800f000c10180031d7e281c2a1854b0a6604cc25e862f161a019c003847b0a4e3c1c53f87e50ed610bc28c81df035e31cc52541df8b6e082c19185a3090d06f60018ebf124a000c2a585330ad6000c089893d0a8604cc25e893312aa077c19d833d037a080e280854b0f6106f61b783d9129a1f947588cff062e06f449541df8c2e150c2a58133070214cc25e8e8d072e06c4051894d027a11ec34685270b0e2b1c217824d13d614620dec38104160c8c2d18309061605743998d2f0379044e00180198266001e1b3804b1086082400c80068007000457b8023000503e60008a5881a314ac2a1847b0d1a3c1c3f287eb19fe1fcc292876b0f3606e47868493086610c40b086a10d3e0efa001c00103ee081400180f90b2e2cdc6af90031541000e0008205042607dc09986cd01a2000c1288b3714b22894550861f015e0dbc13740f98002081410981f7026603e40e081df02262cdc30f80af10f6363a0efc38104160c8c12886f91972080c0ef86830bda1a520e0c001154103e600081330702084c0fb835506ce095c07c80031aea289c0e08113118634ac35e41c19f1a082c19181c10195084e000821284a319341c4820b064618a42d182a10d5e097404e88f68007000c099416780022892099c13304a23d1c55782511e8e04cc0b3893904b63b0457c425b88d22baa0b3c2511d7e09447a3813302ce096c12f834f1f2e09b20b3c2510266096c0b3826a84db09644fe41678a663d1c70b89fd0a8603640b38af884d70944099825f9e8e2b7a12dc2511e8e04cc49c42598a8635ca128c133040e08be000809312a5081e0008af682ff1b745a34133937604cc0bf820704a228b44f886dd045e286c6af826a845f081c0bf8a2d02661b74117853308f61a342938f070fd61e6c4408d95141613a412d4251924a081e117813302fe0d542a18259040e14046af825115b6299436e8aac84a33c046b942078a8614cc1038adb0dba0942103c355040d09660bf813312ae24dc36e82591abe3d7c49980a314110966099817f12ae1b742a1822f057e0f644a687e50fd611ec34685270fe61e6c3b588810a923cbc21789410c6213b47d88f43092d08be0008a25000205fc099838d0d9a0d542a189531ae62b4a0bfc22f004209640bf822f04be14046af85690dae27c4135d11d13c5097e12c8133045e12f45148a1b0dce11ec12f88811415097e50d8f070fd61e6c293868d177a096e24983bd142909661178021026608bc299838d04b21404779425982fe04cc2a1822f057e18bc12886e7168a1a345a28881164a2cec3a38253877a3102128c36f06aa35cc1ca8e73159105fe492822f004204cc1178533110205fc2808d5f1ebe15a405186d7144224da0bfc36f12aa253449b89410dce11ec2768eb10c760894097817f126508be0008a25026608140008543071a0d54569875b1ae5084e37f9070826708bc1098ec1026508be10985331d860942109c02303ed076e293868d087e11041d686c0826704cc10981db15ae3f8c5648f251d5604bc56d86d908f618ec27688811575076e55b8133842604cc0ed8a2906aa08bc2a08515142908be7928a2c83b7281c099c1330426094c7f1822f168a3aac097836108f6220459284ed03b618ea117cf25045e42147928fe3168d08be2a1822f08d22cfa129c13301b209446af8f5f0c56415c1298bd914fa187c58342538c56415c5ec86170c2a29d2128c2bf00ce2052115c53306ce06c40978b090c2a08ac118c881160104ce1098133123a246c4918fe31e4a24844938541045f397436c883e826724dc109893d1e4a150c1aa895512ae14544a4412182660482109c20500022d3c2348b368423000456942079e9e35ca102c00112a507fe0008b5283ef0004589416f9e0e1a3446840fb9aa627f2000c0fb0ab6000437c816f185907ce12b83811aea032c1c082dd1a8504ee1098cfc81f705bc07d40c58da21382001c3670006238a003c1d70fb219640f9400182de001c0004003871219346a180030fb1000600080c502760b8a000c16f000107ce00182a883c3173c18741df8646082c6e1830b040605e42b841db8dae3a2a0dbc353057e076c7368797036d072e1a48317071d05ee1de817a835f375c74a81ae83931b4479d8024836f1ce431c41b5867612720b7c16f035b)) (q (ReplayFast.packedGroup 6 0x83600089de841300045444203800229ea0f9c001146507be00089ce83db00044ce41e7800226aa0f1c0011221074e000896e837f000452841a1800211da0cfc001169d05fe0008b388293000455140c99f1a03240df814906be196437b804b185905be27f8e7c81cf189487140c98192030c07341598dee3aac37a40c98b4e032413e820b01c60c8c12040e3812e043458840c98b4e025c7c68257070205640b7828703de00fc06580c91c4a038a0b7c62503e505667c685a70416095c07880971b66361c6da8b11076e07b43ee85ab0489052612b90c31a6105162998d17012903be2a38d6501de0ba42b540638a9a018c0a240c58d6203120a2c56b21d61bda090c4951d96124a082c05907cd02f600089bc80a3040c0688003064e01440a4807f056a3cb442180bd03c61b4403c819281cf034402882b5041903863d580bb889a1342059c00f03ed029e6ca80f11c3e1efc465811700e63032007c001001e01dc4de8b49014e02cc5a790eb04ca2892059c0011692029c05980011692029c57b8b3700020dbc30f8fe7112e340c39a824d15a63adc67f8fc2814f000437c8b530d9a0dc40538b4f04ca039c00c8a2501c204ea053c00116a6150436686f9014e289459b8001016a250c30540a780020dc457b87fb1e5e18c4082407780ee003c87580a7143e26dc579836f04ca2d2c77f8acd12122cc2053d0eb0a96029c05d8121028a28a429786e70c2e348450a87ef0e221fb43af834b016a41340d482cd10f5051613282028243152c32e8eff1dca1f0443384e9034224240cf8b2c817727f405d826515f102ee77f8aaf0af22baa053c999014e26644e080bb13163a8c4b4836f0c2e0d2c37389af0a563ba418b82a712e102ee30b86e706da093c13487751d7e1f9c1128968814f152c3768ee50f82217427489af136204844d24077801e01dc4db87b30d0101de0078077014e3b1405d41398dba351205dc2930dae15b4274819f02fd029e7cb823515d501de007826313861b7403b88df138101de4cc807702ca262a03bc6dd06e20d2c12785490f8226c47588f07062e1f943f689710e621d7c0ac8f62801f01dc0b7800f169a26dc0008b490a96029c3808d450f822d02053c0011692152c37687c110ba2cc43178b41107a23f41298b20801f000403b8103001e26f455088f116a6029c4418b4f21d628942a182c11f9a2b4a053c001014e02ce7f08a24814f1d6c1c281390c96074c35486af0ce20cc42d884cd0e1204ec05d400f9d7e01dc0b780a7016605142a5800f0a961b9c3e08f03070d003e37381030f82079c50d813708f63c1c31d87ef177a1c44007881f1d49079e37385431a8a236c1608ac8828b1b9c32e86f7185902ce4c289c3028a02cc4b441458a961b9c2a1836f0f821a6c4d8852708f63ac47838315062e1f943f589710f36021408c89af11f640c421d40a782de01dc0f380a721d602cc55440a7828a029a101c7c1168a1a346a282ed0dae3c720d0cad715923b9434681a0828b152c3e081450dae15b4274819f12962d120a2c54b0f8235145a286ed1859029e516836f028a297405385490f822d1a0f3c9c11296270a0edcb9f11da30aa0ebc07d02f505be03b899915e62bec0b78af903ae43ac4fe41d78dce222c53881030a860b047818aae82df00044a58af6828b3d8c87780a301a63ed46fd900880ef1b0c03b865d0dee1b84616407780021b0c03b86f90d9a081c4de8b4f154226541b887fb1e5e18c40a241058a5e19cc3068b571f4e04ec0428104828b000459b8b490a821b0c29786731ac618346378fa71886108408240778d8601dc7cb899914e22be45758145016627f20a2c52f069a222c0818165155e01ac3ae88a9148902ee3ba841880ef01dc4c286dd1a8a3b1454a40778d86075c03b89b70f6635147628b4080ef3b1405986dd02ca150403b89b1135e262c293847b1e0e1fc4389814512e2079c274816e80ef15041b881030a5e076c6a28ac911b202ec59688db00d61dcc03b832314ad076e2978a1b142a04dc23d8f070fca1fbc3b5871103b63a920f3cf6311f607320ebc3710d861bdc02589c1169614bc0598a291a8a1fec5a285011d4214c462a85130752136a0bdc08902310256001807f10e20136026800300fe077c3e58f5f088a3b42026c00300fe13f4026814b08fa02546f1404d8002165c31781e703ae000c03f81e71d6a15440bd8f490099079e068800300fe1be42a881df0f963d7c76883cb15aa35e2026c64b0099077e000881a83af1b3462f41bd843e26d42048403199106be000862f0b2e330a0bdc00120e104ee000829482670004591411380021b7c52c41078cde0a2a07dc83f1fad0346068853300063b2403f40d180020d9c1cb881a803300044c340038006001e7a3822e800704cc001801906c23aac0a387851e6e1264003853301a206bc6f3862b0b2a291444085fb011a0c8411340d18266000c00c8eab1a72063c7934019800e000c09980d11dfe041c00c80fb052224e47cb8113111601245754113908e2bb2083c1330006164c068c0070226034431585950dee012c62e40d18226000c099800701a22b7c49c82031aa61d1c4fe862f0b2a18ac09d817b03ce2f9c0a3813d031a075c5b8810717ad05ee1b78aef105e2b92089c0030226054e37b8f20827715a436b8a7104b6) (ReplayFast.packedGroup 6 0x3cc08786e302ad032e0138ea3015e1a7433080cb01da074c4cc89fd06c2178c07a8d891e4a22bc0eec6e3021d074e06580270cc212644cc40ed81960dec33086d71a9e2662065c0271d46198406589fc81bb02bc17f831f004e19841bd88270de6074c01c8de103ba15b42e882390d6a108c2c08e40819702bc34e820b0cc2009c1bd80ed05fe07cc06e8afb1fae1fdc6838ebd01a60a7c19e80cb1a422be206ec20b03e6098c01386610de23bfc31580dc841707cc13180af01da0bfc013837b0d3a198436b83a5067a0a8414f863101a608a41058eff0c56165461242298a8a0ddc75d86c88417198457d41f38cc207cc12b8a7083e702bc07682ff03e503b60138ea3015e198469c83a70fc21b5c37889fd14e22bec57c869d0fbe3f5a06fc505103a021c06f8116804f439c118820b0dae03b40138273045202f40ff90cf02cd03b610580af06f603b4870822a84e71f943f986d7004e02bc34e837b07860cf411581ff1fae059a115cd5b060e398a105c20b015e0dec7aa82ff0f1d08a66c781c08417129c013d0e7015e1b2c01382ff0545009e05786cb004d07ee18f837b073e0cf443141f386f63c220f1c6f30f75074e1bd80cb0de619cc19e856d0cea16ac15084ff042a17e2076c0ed03a60be446741dd856e3a3c63a41d3870203b471e82fd1cc5057652b868d1489013e1bb804e82af361452988991519043e3158afb14ba055c4588aa881e727f44e889e301e622c205ac10f15f22cec52d8aa50c3e363c05a87eb0fda1d9c3af82d3066a09ca087c35506b229c2074cd851e0e2cb201cc1fb1bae00e408c40af8642009c05783a6816b2be40ee8aa4815f19841c08db106760c2c14e835f0416043c1a386d70c6202bc05a86f30de2078c074872503a61fd420d84230f4d03a631886d71b620cec1af8381016a1bcc3788ea3061a05740ab870d1bca03a20f1c3810616082c0f181e783ce185c30a8a3083cf2cec30f8a3483c73a8c1c0830b04163d540f18985147209f44e241e39d460e04185820b1eaa078c4e88549022e045444f809b08aa28ec6ca851b1059078e4b9823514a9074e64c8c71045232c205ac0b50fb2428205acdb106be19841c0833b06160a74105810f0dae3d5433680b516f2301a0dfc3811db502d60f981d3046a06fa057c66b0c5502ae055822b016a078a055c0af0156079a16ec5cd1ed90b6e2988dbe85ab2c0436e8b26859b36ec6ee42c98d9a42f2161c34b0dba16441c9404d8d9a01320d7c6cd0df206ba160c08d0da60f9422a41998e0a0f3c01d819884b7096c53142bb8636360a027c6d906b60a4c027428d86c642bc673868b05190ad63198f331bca42b42bb87f6809f151402742af8bea23a42fd42ad85520fd45d642a9854e102c1f98ba8854f103c20684788537143c71a42998b1a32f214ac4bf0982300a149c5450a2902262da808882df05bc6b3429189a2448a145c7691b750a1e2cf85e708550a161a78a9684fb14bc4164279863a3e7213ac5111c8509be007806684db1444715426b80ba3b22128c5011e4d093e6c78b3a84270dc447a41d7996e198c65a40ef80821792031d0eb02663ef432e86f701de018a0e3cd6b067d03be077856c809f185402741bb86de40dc804418184b6317206fc10d01bd05de0e081dd040d05c65148615142905a65208a491a8a25aa0abc7830c2e187c59e40f38c2a185c4ec40e981d2284a065c6f31d5d02767be8fbd0007000c03f404d8df20062000c22f042602740fb8001009a094405e8211069a032c4228775218e081a065c213038e02760fb822f03fe0dc4102804d017a042c000820701960704055809d0422093c29782c2813b070418a809d02ce15140b490968197042c18a80cb042202740b386cd2019032e366836d069a0e548638774813b0e0410581711f76055c4d482bb01e63c7c04e80ca818714ac11840b38b5e16d433b40b1846202f411a81c0811301141ea404f86b61ee4632829b0fca00ac67f81cf0372215c0dd40378d0a013c09a80b3006e030c0588117023203ac044813f02d6064a0b6c8830dfe044a0a0cc61181a396a01bc0b103a20184043808500e602c43428891009e02cc01b8363018601f44c482ef0b76141c88883e70bf22e6c099404f818602c42a7816d051e050403e81d1046e120c02783e30d66139a0a0c0b1018605b40a786850326050408b811901d6022409f812504ca18bc0bb8f310df105de62f81810d990506061816d0162053c34288830dfe0064061816d03361a1437f8883032602c409f874b028105b605881770da205b40eb40c38d0a04d4061831d0165097e30a86e706de2d5a061c0c302ee06140b6817a828313f4089c5fb04be3162061c1130162046408b80c1018603ac012817d090605040c785370ff1044e05881d1031605f2027c0b103a205f405881d100fa1b44448814f0a6e09ac4838217090602140c6812507ba044c28c844b0ce619c4027810706820c22089c907042e021431288eb0bf2044a135c0b100fa1b440a780850d0a03fc441813b035d053e27b814e84d30614402421780e6021410b400180020f5a132c0010b2d042e000810a84bf00042f0425d8002289a12dc0011669024e000809284a700045c1424d800227b2118c001166d08ae0008944844f00045084225800227e210fc0011609)))) (q (q (q (ReplayFast.packedGroup 6 0x22441618e6702ee18bc1328c80842b1b3431b8419009a1a743ba847d04290b0e1d08e0c856f0c7419081f7040e08ac4488e6720a6070215ac6cf03f60abe1018c9c842b017410a405b880e016a156c40500b50aa6237805a854f100c02d42a38802016a150c40d00b50a761fd805a852b0fe402d428587ee016a13ec3f500b509ce1f9805a84d70fc402d426987de016a12cc3ed00b509561f5805a849f103c02d41fb8816016a03bc38d00ed07b60fd81ec847313ec13542338cda1f12062c551018907ce20e81f2800f035400341c79cfe071a115c38d001d08a60818144843f040c04a42158a5e240a105c1870d0d082636e8b3e84070ffc02d41fd83ca02720fdc2951802131c66e41db83b62f0a0f9c5011af907b65ff8cd1098633620f1c46300b501460f180510b7a21840f68117040907b62de80471ace15242b784110acd078e73e81e3094239bc11985bd10c2359c208819c83c7359c2088e6f046616f443084ab033901462de88610b8239bc02381e3020636f40288db483c716f44308bd483bb0274228867483a7173405dc0bb07cd071615781bd837a10b402d41c388c2016a0d6c23d0bf506a63038b3b184a198c6114171984a197c613401b803630920a0c1410259055e0078b16826701cc6d74111835a220a07dc9570dba24f2065c42b0196016a04ec42907c2016a031c3bd00b7027454181111416016c593806316022c741b881a90585027602d8b2700c62c040b8809d1576055c57e409d80b62c9c0318b0102e202744a08111141604cc76c89a50386095c69e833906c6377c07d41c38fee1d0c3014157963a02744a081331db2269402d8b2700c62c040b88c8482230274876894081f71dcc0e28ae2813b02744d2805b164e018c580817103ba2c7204ec05b164e018c5808171026602745058d5315762c7479e81c31505027603181571601018e099809d164a018c76089a480c70274592806300b62c9c09980fb1506231450582f71576204c58e40fb963a04cc04e8b250de603ec505837d1f8214c458f8ea707462b8a07dc09d164a04cc131852f0de6018c02d8b271ee2204c39a8abb19fe0dec32782ab0cea19cc06985ab0c0a18b204ec05b164e1b6403180fb141602744d28271163903ee02d8b270db2018c099908515760dec07d90cf04ae26946ef85331c7e1f9469c8b1d05b2361457140fb9506185c32e8a6280c7250403180271575018e09981d30dae250408880631416016c59388b51e6603ec3fb89a51a0e3b645418d8f1639074e4a08111004e2aec4a080631416016c59388b502663c8407d89a482230de402d8b2702662c94379802715760dd46a7887f074626945418ae312122c7202dc1330a96016c1c5811116021bc41c1856c8223016c09981110dae1bb4592806312822c74417900304e20db454189a507722aea088cb1d022225040e984691649074e7dc805a822343ac02dc05b03da2c0202dc1d300b62a0c0998f25134a04440f141ed80b62a0c58e861f0a56282c099836f0af62c9477f80211576340c4d241d3963a282c09986ed0de22c944708b0080b704cc0e989a500b6206459241e3a0822c920e9ca0b02663b6479281d31601016e58e805b08d2250202dc13310462c04373805a82232c7416381e280b7016c0f6811080b7016c54141ed8266208c0f981ed164907ce099854b0dda04cc75088fd0ffa2c720f6cb0106de20bc58e41e39aa22aea0eec34d0eba3eca0e9c157128106e636e911483531b7418a8d8f11ce1f9435d8aba82e30e3436182d482af2c741b781710266055c58e88b5009310940244171905e2c920abc819164d02de2608c4a81230794252402b8d6213ec0bc826a801714bc2a1836f0dce0d3c0dd882f072a0a1467390af0ee61dd43078cff039e1cdc0dc8fb502c2057c048802b001602dc381870704b2095421a87570ec619fc165872681a33d1c068411f87a227241e7410f806e081207dc52f023e1b6415a40f58de6439a076c6f310b903a657c868d1689037602f813f0b3902b60f6821f046a080a055c0cd177202b4055820881b701cc13440cb85520a9c1568ba6816b181c2d48a8c815f092c77e8240804f0dec05780270dae0e9c1d282ff01d9009e01384e5004e036c06580b506a63a8c29780dd01d203ec07a81371436140405340f38b02162a074c1fb01d23b1401340ed867a3c22074c0dd0cc202bc1bd80db01961a741908d39073e0cf478482150d6a16040fe865d03ba03a206ec0cb015e009c751869d01da009c75180af0d3a03cc3f287f3021e242c3f080dd14ba3f5c4e8410f96aa3f5c51440f381e620c41278aa481e7078c01340b5816a032c0138ea3015e1a744b489c31fae1fdc6838f07136203cc4e0890b0fc203744b840f3804e02d406580af0d3a3a8c4b489c31fae1fdc68383551e5226ba06dc0db01e6197401380af0d3a19840ab87f71fae20c419083c309f605e40cd833b1b86399c0874157804e341c6f080e90195036e07980b50196009c751866112d2223429780fb01ea04bc09b80db143503ee0138ea30cba05c47d340f58fde1c440d480a31c4503ce01380cb1d4602bc34e8de101db0c843f08b55145203ec5a240b5804e1e140518eab025e0dec7aa83150bc603d424c8661016a178c07a8027093218ac1b086611b12032c75180af0d3a) (ReplayFast.packedGroup 6 0x13ec18e823702f20664059819b010a07442b680e50f7e1f5403d40b7816e326c1538b8e816700b429884fb02f2143c28684e1063a066426f823703363ebc02c814d1e6a02cc07f807b811e01ea07fc31d1c66347474482e7041d02ce159836303d6398443a83031a3a090a016c22f01fe0a5c33086f902f208dc18e802d056614441f183e5016619d43398fed0b5603942fc81d1027e009413c88dd09a60ce473c40b381fe00b414b86610df205e4003850d016637d429b40b38d56134c0ec80b30a6e054434840ff82f2001c286850f09be13dc29b40f181e230f407ec255188d03c6151827d187100b6016803701e100b6089800701fe1bfc37a835d0e9e1df440486090baa14dc15980fd0059044e08986610dfd044e088811281ff0c6418d816c81e304440c040c981620324078865d0126097415f81c1017a0d3407f411d812602c4078825d057e02f41a6811d045a03fe45d80ff0eea356208ec0b101e203240a4880101620524106854f045e33fc3f982ab1e5e034c44d40ff846a14bc39b8d0721463ed468886bf04ce1cc408e867b05621e4c0d040c993760322078d0ed045d032607f80c90162097405e82110702043c1a6810b0c9e355c1ca816301a61dcc86a817e819303fc058825d044e093406481ef01e202f41128317006e367c10240f184ae0e0411780f1037e195c741829e81ff02f41188069021d02c607f875b006e02c207fc1f7017a0814000817d069a08441b680fe82fb081400080bd03ee354436b817d0655060631581808317017c0e9418583c6294a0b4cb6b04b22da20b0cd9f0461047e194811f0689050e5b7827d16d504de12a8baa823f092c3d581fc81f33104625826918ad036e2a480d9181a38ea06cce390e91020e7108082816f0a841018b8a814b022c00540838f560c3a03bc58500ee32ec2638cbe80ef130414c405d88862d62016c1d50059012e27d807680170c84005400f8682436c170400b801e012c0c880f91c9e062c0c8800b03960172007c1cb001603e40c8818b0536003c723805d863a18bc0528a1a801f064407c805d05360b5404380830396002c0c2818b082a0b4c03f81db01e615bc18e84b3096a003a052c48b09c5017600580db01f206140c8818b00da37dc2a58b7d063a18bc0a18be912d2286c09b89fc801f050c62980b717e9002e005800f009703e42a487c10fd1003e025800f001617ea025c05d001e002c06d80f9030a064405080590f560f9c1888c0d0a9215f402580a500fa085411587c104020ad40b440a581420c44615807f011e0ba2025c6d710a2012a050c0a1188e314412c8c3c80bb062c07c800b0322017400785fb00f6062c07c800b03220174047c2a303f630ea03dc2af18a1017601d811e801f003c00580db01f206140c8818b1b2a143c2888e3100ba023c03d899e811f01cc0e882b7058d01ee2b686ed0dae036202ec0f9032215b437686d7031606146ca850f1c62003c00580db062a0174052869d00f6023401a808f05c62432047c56d0dda1b5c81580d31d7a078c585407b8ada1bb436b85491b2a143c0e880e5022a028c4cf8fb50e6a3f7458c400f81b603e40c2819103160c541b7808f0a923654287851b0ada38c436b86ed001e017434e807b03a203941a78393022a1dcc0518fdd0902270a03dc2e3122a15141a78212801f03e40c8856d0dda023c06d8185062a003c03d807e801f085400740a181420a541568c38814331141348c3a80f701ec4ab408f8016036c07c81850322023c2a3810306de0c546ca851100ba15b4160869d0dae1bb401a902b01a63af436b8b3f1b3e270a047c1030016036c07c8191062a01fc2a1808f0aca15b436b80a116222f74069902a811f040c03f80f9062a064403dc543069e1b740dc400b81b603e40c2819103160c5404382e500fe150c005885d05aa1b5c14d8e3100f6023c179816101420d3c0dcc1b91eee1dcc3188cff1e82401a050c81106de44543b9877519fe1cdc80380d301420bb44c640a184da367c7da80a301422b120b0c95706de150c1a781b90e3a084c7bb87751226205c0af8161098a1a8434f87371a0e14bc5ab88770ec60f042d085ff0eb10bce42e86d705aa267c06cc93d16322c2406c82ab190a1d0a06cc0d301b21efc3278ab685db193c3df400b832203e4005806c85d331442618bf28017021c172807f01b60ba44aa800b121e2384486400b927a0dbc116800a85d30bb418a819101f2036c04382e500fe0ba42b686d7161209c458b42ed862a064407c80db010e0b9403f82e906de365428d856d0dae367c5e9800b16750ba62a1899f0a9636542b686d7102214445ee80d308b219644c542e581f206140c882d885c724f431b895685b320946ca42d58dda2172169c547082a0a6c26f42cb859609cc12a8ccc8597334c1018cc6858f152455a42b7981a03943df4265805209cc3e9421580e6021c6ca829b0f860744072894e81b703e40a2818b0a6606c419d87db032202e414d80da83973afc07c40ff82fa0e3a07cc31d064203fc04a8205030a03e40fb8207017a08546fb816706de072a10ac0ff040a0c840fb80f9063a025405e820703fe0dc40e5c1cb02fb1dd439b9005046105de0798e4081ff03e419082b701fe0c846c986cd1efa062c0be8073063a06140c8831503ee059c0ff8215017a)) (q (ReplayFast.packedGroup 6 0x2040e083790dae353c05e89bb04a6081c48482308073001c4dd8001009a0814013821104a6020401c80bd040e08c417a81c0807300e40264007800e0752026c1f7000f001c0ff8001040a076c1c68001040a02c4030814b02660b0a00cc6770cea045c08c845103ba032c2e585031c01001e4dd8167000e0e3400086c30d9a081400c804d019208aa026c3150002081406a813b01ee013200cc545071a1b0c1a786cd0df20dc41c98f770eea18c468386730c1a030c35f40078d8600640008205000e05e418e828e80330e3400086cd0df2081400c861d000d023e3d4800d0bc90206000810e80f307d4021c03b04190006000810300861a1405540438002024c01c4001812607dc10f80b10086040c05e80010d9a0582021c9bb04b900e67f181de805b090412480431e9900ae2da8834803f070c0b48954800b001c6f0800709f600ac79f8039105218ac0bc820f000a02041918faf00f2003c7be88711b2a0334016862f02b6007c2db8101205607c4497816c805700e40038005010213ec1918faf00f200ac0078f7d028a15b46ca8095005a023c0ad801f1b0e16dc080902b0f7e07c41198c56805700ac003408f800e05e427d8039064606640474095800e13ec6ca802d0c5d00e60038039005a3b2201cc00709f6003c0bc803903363ebc3978f350a6605140688361036500e600384fb02f2002c0ca8705016d003e00384fb0a9e05e43e081cd0166003c00580b6801f153c00384fb02f23b2411c86b1007200b40e681330f621f042b6819b1f5e01f40ad801f024a003a01cc26d004e3c5c036400f81661ec43e7833906820de4036800f019e041c03d400f867202cc0078039016a01be337807a801300a41da8a8c800f001c03781e3001200dc1d780ad0df2228404a40ad800e01bc05681e30012021403983af02f21f3c1a08111018e3bda088c1e302f2053c0e88237035d031e00381e300de00241d78037010a025437c80ad00fa01cc086880d0f7a031c04d81c9019d031e0bc800703c60c3c0378009010a0ebc2a7845509b238840168faf035e052c0fe40ad83c60024042807306860acc15c81d11dee0e840fe409582221bec0c0406f800e078c0bc837903de008c34280ab040900261d780010591001e003822f001213dc0ef4007800e1a14190800909ee05e433083c3032601bc08c4007801213dc04a8037000d02561178094800f00241d784f7009a0ebc3668007023a02b2004c2151b2605e410e8305064211f4004854f032a031c21c8dcb0d9a044a10ec21502f2066c6c9831d06421b3400c421582f208543a8819b06421be210ac2150335083e2fd832300ea084a0d7c1e3012a083c0d741ef80e6021401381ef0785085618e8321012a1bfc0ed86f883c317e472081e08427042c0f085f283c70c8c005410b8bf601d46a04095840a078c04a80b10215083e042813a809f013c4aa80f50409013e1ad89490a5a185436c8f290fca1fcc027882d04261b644a8907f041d013e0278633041d084e7be8924841f128c492404f809e2522106c04102310826144893284031dec03a85fa83fb02c409d82c883df0cec3e741eb8a820dc467a8f0c83c708bc026906f03b6078c00180b083c70dfc37783a303bd076e82080b101aa077a0ead04103ed02fe08c80bf022e06542cc81d380be0b3a0e5c7d500ea36620dfc2d1153e13e20cfc10d08a219c40d4417182e20a8c12a8cd682e3333c13e8cc482d30aa40f18b3a82a3255448989251292097c49e405b82d2016c14e8c3881c330cc5b3805b185d02e6193822a80eb16bc2d585ad0bda17bc2be80b902a2067c59d81e312aa05c41018443054e095462480e1047e2ebc5da8563022e01d40e940e1833e078c4aa844304aa312403180e11be612c45a240e1854e080c5d78bb509ea158c070811682e316bc60e415596d20a1461c4153854e2dc20a0c65f028105460a885ef038602e42d885ab0462055430b8a8d1f923b643c589af01463efc297835b142a054c58489b304f5054e2f781c30462055430b8153151905562d58c2482a705442d585ed0afe15f401388230cb605c20a8c5ef03860aa44a4414782a2197c65082a7172905066508255195102e62f685ad0b5616bc61286651676110c35b8c4080a706fc5a680b91e8e009c0298fbd0a663a6c0a08a8714d6277453083550525050605c80270a663a6c0298fbd028e054c2f1814082a708640aa414795ce27dc5558359052505064e68a4f148628f41a882928173014c32e81bf02a5014e5a58f470a663a6c0a0813d028e052c41e862f00a602e42cc81d1022e072c02f8505059d0506128853303620cec3ed80b91e8e20f431781d5021a074404380731e4e061c0a041d9867a0ce41528733058907562998e9b180a072e08b80b3026e017c22882dd07cd014e0a5813d0232207408a805303a2063415b80b3059506fe0df85331d361f340108a62837f00845a5414d849e05346be8cda837306e45b482a316dd06e612782a71879068e53f8d8f16110686137817f843a292a0bec7ef0e22068c4cf400589f600120b6cce103f6337a0a8cb71187e09ac624414d854e0a84665414980be0394226813f004a04f42c14137826e331c1428ba4826f0a9c09b40fb83c603ea089cc4318aa016c5ba40ff84122c22059ce7f0fd20462016c02d0a62) (ReplayFast.packedGroup 6 0x24c32e810100b617346538255193d024e08087e90202024c00d86650cc632740eb8255016e329402c845b1819024e32e806f00b617340a04041829e0202006c00d050a2dc2006cc4902a60032014c0fb01fd003661f8107001a0394014804103fe0a84068814c80830c0404781030a320a8424d8cda8053113400680e501a2024c0078d670bca0104144810912660a84014400d81ca2e8c5d885af079a0f44081800d0f52047404040e5849e2e8c06881fb175d0346088810f0601030620f87e8817709f4628400f820e003c0d780b2813f1ecc587409b84060a845c2407b8b9a016a039cbc904aa2f32007c07b0162003c07a406f8b92016a00ac443054632c2008c01108ae045c02c813b08b2045404d8035004a396c0158015019e043c0c68085030e0f9c09687c30f1215f419d88b2802b004422b81171c42063404f40118276039400a806f0022114c28b807280fb010c2f2407380e607440c38e3080e7044405980b70056046404e8147021617ec039863f013e16cc0674011816e113c037801501ca03ac05b802b09ae062c05d857d00fa00441e8809f019e067c08c409f827602dc0ac8c35036101f605b80eb089a0444148406f802a063407280eb023200f4012813d019d005607280eb016e00ac0378025002a01f404f8127089e00ac73d809d0216016c2e78125018219047e483128183027402d857d0425027e01580eb00de00540728025005601f403780b7021e04440c983cf013e3f24060809d0f56113c26b812b0625030609d85fb0402355437b409f813e08ec2fd409f8056006c59d8b4500c632741278b6880fb0434144816f035a06a2037c0110e99005607580e5016e00ac00a80250252113c0c3806f0bf6179415d814700e717f409b84b901d101be04e8111038d00ae0b9801d8cde007403780b7005604440c381891ad602743d58def0492304c267844f022e105a00ec06f02e619bc0ca801d00560644017c08301e100760b9806f0056007408881950cde02740398193005e0c7431740738f56000c0c78249182624ac2e08db3007a36d406d402f8222064c18e802b0cde02743d58f89005e0b5c0ae402f841a310200ec06f022205cc015866f01a204ec05b801d0f5604cc1f382772222175c09a8c690232045c0bd80c105060a040a48245182a012c0d0401d80de04440b981950cde034404e8191031a021403e81f901f2007410a8066803b01cc0c68191005603dc09d80b7003a03cc0b386b5037e163c01781d1109e027c1b4416784ee176409a87151b5a08aa00ec08500e606340c88111005619bc09d80b7003a087402588eb02ba04d40b381b10dbe09dc08683a103b2085a10ec07d010a0856178827f1b590076039802b005e0af409a81d1109e08ac04f801d1b5507e60428073032204446bf862f03f24444741830e841b0a8c62b419580de04446b54173832a05cc00f4195832a195402d80f0832b19540ca40bb80be02ea0cac06f016e007c0ca8117000a04120cac0eb017501be0ca806f041a016c2e680b0841b065403d406f80de06566b385b51c0216e41068195042a0e74175862a842b16e40ca8d6b0423040c0b641958cde0652106ce970b7206720cac1bd016a35aa0b9c0431a4505865e482a317a105465e6827d17a1051633780c681eb37cc3118116816b040c04040b1816203d2044c03b00b21054046400985120022003c48d000d001600283db0111029614480b48113043c0bc81ef07b90186373895480a30924028824a8057043c0638061014a05840158089041901860b0802b0112043c030807a814b19bc32a8e4d0116016a015c1450056043c7d7402b82c200ac087800b014a08fc03d4145821e05841088d6b1bf208440b08d69008616d42e58d6b021e067418a819502e6031c0f78205028a104c33784dd1c160ca42e081508423043c06381bd041b19bc2d5865520aa17ca04bc81d012e045a043c107010d03d661d82551889000607a800080a7014c000404b80960002105c2d50001081e16c800081db03b400040db81b6000206cc0d9000107ce0f98000840b21c400041ff85b6000206fc0df000107f6166800082df05bc00041f78f6200020fac275000107be14d800083c709b4000406d80da00020efc7c10001077640c800083b720e400040a7814e00020eac229000107266028000838722040004021804200020e0c565000106fe10580008367325400041af96fa00020cccfe90001065e3f0800083033b94000416d9de600020b4c7bf0001059e3ed800082c33784000414f8ade00020a5c697000105162a3800082771584000411d89e60002088c5010001043e27d8000820f152400041038a620002080c505000103de376800081ab152c00040d18de60002064c6f10001031e2b68000818715ac00040bd8ace000205bc563000102b62998000810f00040568087016e31143e080b304aa30ea05bc0ad010e00043e080b3016309cc1018c38815b021c05680051be502b600080870f8202cc03d40ab832e0654042800a812b07ec62340938542336a040cd95000101860df8000806f3b7c00040339e4e000200fc169003e2522003c033078900060008205006e001a02dc5fb00ea17ca026c37919f20f0a003c00704b500e602d8b6d188a09ac61d4007809a198400380390002013410280270422))) (q (q (ReplayFast.packedGroup 6 0x7544e1800d02c62cfa006c0010016006c56d801906de040436b801d0e6a33fc80480d30019007600080ed00120754407401b800203b4005800903aa00642a183df117a1d0a00cc9bb000203b4005800903aa1974516854106e225a442d80190a5e098404987a504c6339c857877302c61a8434f85a10fe61f1c363401992d2278c29780930e79005e1a683950ee633fc2a181bb1ffa057c262834d072a1dd468387370e261dcc0b1852f215e3fec7da8fa7039e142c2d080a901ae18043e4862080170004002807f0032000400280ed00fe207405180df062a04040c08043143e005c5a089b7013e14a40f48b0e8013000400580df002e0c7400440198202021c25640098012000440e81011196021c07680050c5e0064056822b04de05945258287172e026473e81bc803307240004017802e0002004c001103a040404388cb0be200240de84510ce2172c00bc1070295002e00580010be2040404581bd00120c8c028400d8c9e0662005c92b00160d3c00686dd129214ac00b80191a0e1afc30686bd0d160014001873721f20dc46c080010202244c03581a7126e028c1c082571cea0a246ef81f11cae24e450281b680331dd4130400d8002082c4ab400b800203b449e40098002040404583b0800300240008035018e00340058039019619bc2e08d670039002e005823f0129003600080c70012001400c800d001604142c4857d0ba60b7401585e88033031c31181cb02d100360028001037a02d41804009832e0014004800d00321eac6b3808f1c22091a00cc00d0002006c065803b00320024002800f000600d41e880e70731006e006801b008e179200dc01b000200d401085c1003900860008144803b003c13282088037374c0064019801a002400080350036007411e877f003100760a8827303f62f3a00dc01b054209cc5ad401b979a0a145ae4019801a00241208dd30485003600480050002003c0018035001a028401c823d003201cc1398203178d0066000803501420014007800307320514144400d801e00340de81050b1215f42e98019073205840fd8203179500662f4801d0ce900360e08df30c46003c0148113005600340848949076a0a8402e40098002003c01a8005003600643d581c1005200c40108df30b9a002407085f901360a8410185b104362dea010c00f0f5606f42cd86de801337cc2e681130bf200ac2d880088033006400dc0050002003c03f801b0062014c065803b07a2023402a805700ce0082029cd67084201c42e78b62806300040078030804301dc0f6827d03f6088c648401b8002003c0448dff000a1eac6b38b77006100660588001802a00840028003122604444a6852912a211ec00c84e9006a00044dd893d124a014c36b80f712ae04e449c831d0566016407880b70cde063400d80a5222208f46f8405985660eec0f2809102420ce43d1879880a70084088894d11fa014c60e40218032044401a80210182170200cc005006a006402c81190006018a00cc035000a1ea404180190231020e002800300c606440c38082806b027400a8005000602cc057809d03e602ec01a80b6817736d406c40b3815e001407a87a9000636ca057c0af013a001406881b900b20062057c0f1013a044473f4095812a09cc05d4095812a311204ec09d006a001400780031b66038c06d409d813a00e407780ca813b00140078003001e36cc1f387a90afa0b7c0de80e3006a036a049c6dd145901e60bc820680df033401e8097019d019e0ee80f280bb111c02e406381a206e43d486230372041c6d981091292181c015866903ea1162029c0631291013e10280028097050c142824f188d010e029807e805f00bc4ab403f820e114a01bc037030e044473f8118806f00540c38189013a13543d58c1300630614495402f809e244a010cc1f04aa307200dc2ef05e20d8c7444019981a00c40744015802a006c01f8111021e04040108037005e040400c403780860f4a010c015007e0444080802101660062010c57d002a0404088810f020a1fa40784015803600fc0cb80150222043c080807900de06340c3808503c216b485c8067009600dc01081770369019e0338ca280df040408780f5022201e400a8154807f006c080806f0bf6083c03a808502ea05ac0578119022e00fc57a406f82220404059801b002a043c080806f005f061c017406f821e040408c8117013a1eac02f822104920f9c2eb830f11f619540f3800c8037044408781010322062408b80b30642024c107831d013a017c228810700220f9c061865500de006a049c111020202cc0c88015021e006407a81548033045c04e801908a200c601586708037043c0ab40158202043c072801505460954623801b02020954072810f002a024c0c38bef0322063407585ad17c2312c0188c3081d704040c88085030e078200dc101021e039400a82550886312200ac0f502663034338801b002a2cea074cdf3181a19d2072c10105460a9c12a810f01ca2e4407a8b6a81cb0404015810f01ca03a408286470ca903a615180fc81cb04040158085021e03d42fb81fc818702b406140b782aa0954049c2a7171901be049806f0036045c228809d020202ca037c10101261974037805b0b9a01e40a340938182024c08080e502e2006c02c8c0d016e075c3338cb0816f02dc22d40e58182) (ReplayFast.packedGroup 5 0x1c056827112d1003e00680ad133e09c4003400b9aa62b0a003c003000e24f44dd800a801b041c00280bc8017002c0038913000e2494000800700c20004003894912aa3d1409887748017001c0274009800a031a003c005010e045c007881d000e032c0de82fb001600cc04b81ef018e000c00086f71cfa11cc004800d039a0314032826f045605fa006c005010e001c007881d05f6025c08b80cb00be05ac0124009800a003c40e8087022e001c06581bd05f6002c0198097019e11cc73e85cb01b9001e0028003000208440028087001e025c08b881d000e02ac01e800903a604fa004c005001e207400380ab001a04bc04380bf018e1b5c05180030456002430681c90a3609bc0be86b88013001400380ab010e003c05f881d00de00340028087001e001c05f822b001202ac320881d007a031c08b800300023f240b686f70c5e09bc167850d08a21b540e682ff172e292a006c00500f2003a003c179000a031c0f18001000e00346bb8e0f0b9a00fa006c00500120c740038005010e002417e800f103a000c86b87910456292c1378b96800f0014004800f103a021c08b80130146000c0008219064e08ec00680d5017a07dc372862f04de146c05c8dfd014e2adc58b8895180e2fac6578007194500360028003000201b2002c101022200440008d7d001a0012008c101001a0444087804b060206e2006c10100220054043400380060032008c001003d001605b807b0371000e19080030202005c088800500020e9c0648019010a047c1198010803300640018101000217ec01b8e070326005c843833680330e9c0018101000206340c181170032381c3c380108033000c0c6811702020444002811f00fa188c05b4017804e003600080030202007a001c017000a003404380030d0a033200bcbb9001a001404380030d0a0e62006c00d020e0c843308023033a066c022812302ea00942d2815a801b06f4000800d002e0c840ce804d0b9e016c0408019084e01d4022814e80330a2c0404017800a00040ed810b01e60c84213819d008a0102006c0050002003420981c303b6005c19080f3033a066c18381c50d0a198401640178642041c0ef819d001206cc1e1866106be06ac2e0802e801b1734000805a8017040c08880808013037c00740018002082c00689bb000203b400481d5140e2c644cf837700164294584400b800203b44dd8a070016002408087350e7e33fc3f8905b20122adc069864f070206646ab86d703450036006834f0dba003400c836f0012000407681d5072a1dcc0e78017009226ba00bc00b0012006400681eb06de197400b400d80320dbc004800101da)) (q (ReplayFast.packedGroup 2 0x3408180ad000a2cec5a289c1162e01a48018d4515ae2a9468f8af8800b003c5848007001a02b4007834f0206146c59689af1a8a3fdc5758a8d00160e5485787750e6e046c13d81a5014604bc248828d000a39f461d400b86de0db40058a14801f001c00680ad001e20bc1b7836d0022354c138898a8023) (ReplayFast.packedGroup 0 0x86d70011000600180070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25892 : (runProg 6 (evenMask 217) (s25892,get4 s25892 0) p25892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h76 h80 h88 h91 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have good : Claims4 f s25892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,(R Z5259 u102 102),Z933,Z933⟩,⟨(R u40 Z1830 40),Z7377,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u49 Z2687 49)⟩,⟨⟨(R u76 Z181 76),Z4407,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1140,Z5469,Z1140,Z1140⟩,⟨(R u109 Z2116 109),Z7565,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z347,(R (R Z4712 u60 60) u124 124),Z347,Z347⟩,⟨(R u91 Z1396 91),(R (R Z5714 u60 60) u124 124),(R u91 Z1396 91),(R u91 Z1396 91)⟩,(R u76 Z2281 76),Z3317⟩,⟨⟨(R u91 Z557 91),Z5097,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6803,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u113 Z2508 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4047,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z997,Z5302,Z997,Z997⟩,⟨Z1860,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z1860,Z1860⟩,Z2757⟩,⟨⟨(R Z244 u77 77),(R (R Z4543 u60 60) u124 124),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1196 u88 88),(R (R Z5500 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2171,(R (R Z7648 u24 24) u88 88),Z2171,Z2171⟩,Z3016⟩,⟨⟨(R Z429 u13 13),Z4777,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u91 (R u76 Z1445 76) 91),(R (R Z5776 u60 60) u124 124),(R u91 (R u76 Z1445 76) 91),(R u91 (R u76 Z1445 76) 91)⟩,(R u62 (R u45 Z2332 45) 62),Z3385⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5148 u102 102),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1654 u88 88),Z6842,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2527 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4180 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1036 u88 88),Z5341,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1934,(R (R Z7450 u16 16) u80 80),Z1934,Z1934⟩,(R Z2812 u39 39)⟩,⟨⟨Z285,(R Z4599 u102 102),Z285,Z285⟩,⟨Z1309,(R Z5555 u102 102),Z1309,Z1309⟩,⟨Z2198,Z7718,Z2198,Z2198⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u76 Z489 76),(R (R Z4865 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1490 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2394 45),Z3460⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5187 u60 60) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1730,(R (R Z6947 u24 24) u88 88),Z1730,Z1730⟩,(R u49 Z2579 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4244 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,Z5425,Z1091,Z1091⟩,⟨(R u40 Z2042 40),(R (R Z7489 u24 24) u88 88),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u40 Z2846 40)⟩,⟨⟨Z328,Z4671,Z328,Z328⟩,⟨Z1347,(R Z5608 u102 102),Z1347,Z1347⟩,⟨Z2238,Z7834,Z2238,Z2238⟩,Z3273⟩,⟨⟨Z530,(R Z5064 u102 102),Z530,Z530⟩,⟨(R u93 Z1529 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2467,Z3536⟩,⟨⟨Z900,Z5218,Z900,Z900⟩,⟨Z1800,(R (R Z7193 u16 16) u80 80),Z1800,Z1800⟩,Z2647,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4012,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z960 u27 27),(R Z5268 u102 102),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1834,(R (R Z7401 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2720 113)⟩,⟨⟨Z186,Z4419,Z186,Z186⟩,⟨(R Z1144 u88 88),(R Z5476 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2136,(R (R Z7572 u24 24) u88 88),Z2136,Z2136⟩,(R Z2942 u125 125)⟩,⟨⟨(R u40 Z366 40),(R (R Z4727 u60 60) u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u91 Z1407 91),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u45 Z2297 45),Z3323⟩,⟨⟨(R u76 Z601 76),Z5110,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1594 93),Z6815,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2512 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4147,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R (R Z5307 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1867 u104 104),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2782 u126 126)⟩,⟨⟨Z258,Z4552,Z258,Z258⟩,⟨Z1200,(R (R Z5507 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2179,(R (R Z7656 u24 24) u88 88),Z2179,Z2179⟩,(R u91 Z3038 91)⟩,⟨⟨(R u65 Z447 65),Z4785,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1456 76),(R Z5796 u102 102),(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u45 Z2336 45),Z3412⟩,⟨⟨(R Z696 u13 13),(R Z5159 u102 102),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6850,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2532 49),Z3741⟩⟩,⟨⟨⟨Z87,Z4210,Z87,Z87⟩,⟨(R Z1040 u88 88),Z5366,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1949,(R (R Z7456 u16 16) u80 80),Z1949,Z1949⟩,Z2820⟩,⟨⟨(R Z295 u102 102),(R Z4607 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1316,(R (R Z5569 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2210,Z7748,Z2210,Z2210⟩,(R Z3237 u61 61)⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1501 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3489⟩,⟨⟨Z830,Z5197,Z830,Z830⟩,⟨Z1752,Z6994,Z1752,Z1752⟩,(R u113 Z2602 113),Z3816⟩⟩,⟨⟨⟨Z141,Z4317,Z141,Z141⟩,⟨Z1114,(R Z5434 u102 102),Z1114,Z1114⟩,⟨(R u40 Z2046 40),(R (R Z7501 u24 24) u88 88),(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2867⟩,⟨⟨Z332,(R (R Z4684 u60 60) u124 124),Z332,Z332⟩,⟨Z1353,(R Z5621 u102 102),Z1353,Z1353⟩,Z2242,(R u62 Z3280 62)⟩,⟨⟨(R u76 Z539 76),(R (R Z5070 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1552 u126 126),(R (R Z6783 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R Z2484 u80 80),Z3589⟩,⟨⟨Z908,Z5228,Z908,Z908⟩,⟨Z1818,(R (R Z7199 u16 16) u80 80),Z1818,Z1818⟩,Z2661,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),(R Z5280 u102 102),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1846,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z1846,Z1846⟩,(R u62 Z2742 62)⟩,⟨⟨(R u1 Z195 1),(R (R Z4460 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z5489,Z1148,Z1148⟩,⟨Z2156,Z7598,Z2156,Z2156⟩,Z2992⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4763,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1411 91),Z5743,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u109 Z2315 109),Z3337⟩,⟨⟨(R u76 Z611 76),(R Z5118 u102 102),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1628 u24 24),(R (R Z6823 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2516 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4156 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1011 u24 24),(R Z5318 u102 102),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u45 Z1879 45),(R (R Z7435 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2787⟩,⟨⟨Z264,Z4575,Z264,Z264⟩,⟨(R Z1278 u27 27),Z5532,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2183,(R (R Z7673 u24 24) u88 88),Z2183,Z2183⟩,(R u91 Z3044 91)⟩,⟨⟨Z465,Z4809,Z465,Z465⟩,⟨(R u29 Z1473 29),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2356 109),Z3427⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5175 u60 60) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6869,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2552 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4220 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1050 29),(R Z5385 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2022 103),(R (R Z7468 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u103 Z2827 103)⟩,⟨⟨(R Z299 u102 102),(R (R (R Z4612 u60 60) u102 102) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1323,Z5577,Z1323,Z1323⟩,⟨Z2220,Z7776,Z2220,Z2220⟩,(R Z3260 u125 125)⟩,⟨⟨(R u76 Z501 76),(R (R Z4891 u60 60) u124 124),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1505 29),Z5865,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2420 109),Z3506⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5205 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1761 u102 102),Z7016,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2612 113),Z3824⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4358 u60 60) u124 124),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1119 u24 24),(R (R Z5440 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u40 Z2050 40),(R (R Z7507 u24 24) u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u103 Z336 103),(R (R Z4697 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1357,(R (R Z5635 u60 60) u124 124),Z1357,Z1357⟩,Z2253,Z3300⟩,⟨⟨(R u91 (R u76 Z544 76) 91),(R (R Z5085 u60 60) u124 124),(R u91 (R u76 Z544 76) 91),(R u91 (R u76 Z544 76) 91)⟩,⟨(R u29 Z1557 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2490 49),Z3613⟩,⟨⟨Z923,(R (R Z5232 u60 60) u124 124),Z923,Z923⟩,⟨Z1822,(R (R Z7300 u16 16) u80 80),Z1822,Z1822⟩,Z2673,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4038 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5294,Z989,Z989⟩,⟨Z1853,(R (R Z7422 u16 16) u80 80),Z1853,Z1853⟩,Z2750⟩,⟨⟨(R u65 Z226 65),Z4534,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1170 u24 24),Z5495,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2161,(R (R Z7638 u24 24) u88 88),Z2161,Z2161⟩,(R Z2997 u126 126)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4769,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1440 91),(R (R Z5751 u60 60) u124 124),(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3355⟩,⟨⟨(R u76 Z615 76),(R (R Z5124 u60 60) u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z6828 u24 24) u88 88),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u113 Z2521 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4175,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5326,Z1025,Z1025⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7444 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2808 u39 39)⟩,⟨⟨Z275,(R (R Z4580 u60 60) u124 124),Z275,Z275⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5542 u102 102),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2187,(R (R Z7686 u24 24) u88 88),Z2187,Z2187⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨(R Z480 u12 12),(R (R Z4835 u60 60) u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1484 93),(R Z5810 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2382,Z3454⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5182,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2556 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4239,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7478 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u103 Z2833 103)⟩,⟨⟨Z308,Z4659,Z308,Z308⟩,⟨Z1336,Z5583,Z1336,Z1336⟩,⟨Z2232,Z7785,Z2232,Z2232⟩,(R u62 Z3266 62)⟩,⟨⟨Z505,Z5058,Z505,Z505⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6721,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u109 Z2424 109),Z3525⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5213 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,(R (R Z7113 u24 24) u88 88),Z1789,Z1789⟩,(R u113 Z2616 113),Z3852⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4368,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1128,Z5458,Z1128,Z1128⟩,⟨Z2083,Z7517,Z2083,Z2083⟩,(R u49 Z2895 49)⟩,⟨⟨Z343,Z4706,Z343,Z343⟩,⟨(R u91 Z1389 91),(R (R Z5647 u60 60) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2273,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u91 (R u76 Z548 76) 91),Z5092,(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6795,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u49 Z2502 49),Z3618⟩,⟨⟨Z929,Z5242,Z929,Z929⟩,⟨Z1826,Z7344,Z1826,Z1826⟩,(R Z2678 u124 124),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3990,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,Z5262,Z934,Z934⟩,⟨(R u40 Z1831 40),Z7386,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u76 Z182 76),(R (R Z4410 u60 60) u124 124),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1141,(R (R Z5470 u60 60) u124 124),Z1141,Z1141⟩,⟨(R u109 Z2122 109),(R (R Z7567 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z353,Z4719,Z353,Z353⟩,⟨(R u91 Z1401 91),(R Z5718 u102 102),(R u91 Z1401 91),(R u91 Z1401 91)⟩,(R u76 Z2283 76),Z3319⟩,⟨⟨(R u76 Z595 76),Z5098,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6807,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u113 Z2509 113),Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4124,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z998,Z5303,Z998,Z998⟩,⟨Z1864,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z1864,Z1864⟩,Z2764⟩,⟨⟨Z247,(R (R Z4544 u60 60) u124 124),Z247,Z247⟩,⟨(R Z1197 u88 88),Z5502,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,(R (R Z7649 u24 24) u88 88),Z2174,Z2174⟩,(R Z3020 u60 60)⟩,⟨⟨(R u65 Z434 65),Z4780,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 (R u76 Z1447 76) 91),(R (R Z5780 u60 60) u124 124),(R u91 (R u76 Z1447 76) 91),(R u91 (R u76 Z1447 76) 91)⟩,(R u45 Z2333 45),Z3390⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5151,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1655 u80 80),Z6843,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2528 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4187,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),Z5346,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1936 40),(R (R Z7452 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u103 Z2816 103)⟩,⟨⟨Z287,(R Z4602 u102 102),Z287,Z287⟩,⟨Z1310,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1310,Z1310⟩,⟨Z2199,Z7731,Z2199,Z2199⟩,Z3211⟩,⟨⟨Z491,Z4867,Z491,Z491⟩,⟨(R u93 Z1493 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2395 45),Z3462⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5191 u60 60) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1735,(R (R Z6973 u24 24) u88 88),Z1735,Z1735⟩,(R u49 Z2586 49),Z3795⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4250,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5426,Z1095,Z1095⟩,⟨(R u40 Z2043 40),Z7490,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u40 Z2852 40)⟩,⟨⟨Z329,Z4679,Z329,Z329⟩,⟨Z1348,(R (R Z5614 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2239,Z7847,Z2239,Z2239⟩,Z3274⟩,⟨⟨(R (R Z535 u12 12) u27 27),Z5066,(R (R Z535 u12 12) u27 27),(R (R Z535 u12 12) u27 27)⟩,⟨(R u93 Z1531 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2473,Z3553⟩,⟨⟨Z901,(R (R Z5219 u60 60) u124 124),Z901,Z901⟩,⟨(R u103 Z1808 103),(R (R Z7195 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2649 u60 60),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4015 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z967 91),(R (R Z5274 u60 60) u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u40 Z1835 40),(R (R Z7404 u16 16) u80 80),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u76 Z187 76),(R (R Z4457 u60 60) u124 124),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1145 u88 88),(R Z5477 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2150,(R (R Z7575 u24 24) u88 88),Z2150,Z2150⟩,Z2946⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4728 u60 60) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u91 Z1408 91),(R Z5724 u102 102),(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3325⟩,⟨⟨(R u76 Z605 76),(R (R Z5112 u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1595 93),(R (R Z6819 u24 24) u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2513 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4151,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,Z5309,Z1005,Z1005⟩,⟨(R Z1869 u104 104),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R Z2784 u102 102) u126 126)⟩,⟨⟨Z261,(R Z4553 u102 102),Z261,Z261⟩,⟨Z1254,Z5515,Z1254,Z1254⟩,⟨Z2180,(R (R Z7667 u24 24) u88 88),Z2180,Z2180⟩,(R u91 Z3041 91)⟩,⟨⟨(R u65 Z452 65),(R (R Z4796 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1468 29),(R Z5797 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u62 (R u45 Z2337 45) 62),Z3413⟩,⟨⟨Z714,(R Z5160 u102 102),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6853,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2549 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4212,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1041 u88 88),(R (R Z5370 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2015 103),(R (R Z7458 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u103 Z2821 103)⟩,⟨⟨(R Z296 u102 102),(R Z4608 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1317,Z5573,Z1317,Z1317⟩,⟨Z2211,Z7749,Z2211,Z2211⟩,Z3242⟩,⟨⟨(R u76 Z498 76),(R Z4875 u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1502 29),(R (R Z5857 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2411 109),Z3491⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5199 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,Z6995,Z1753,Z1753⟩,(R u113 Z2603 113),Z3817⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4329,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1116 u24 24),Z5437,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u40 Z2047 40),(R (R Z7503 u24 24) u88 88),(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2868⟩,⟨⟨(R u103 Z333 103),Z4691,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1354,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1354,Z1354⟩,Z2243,Z3284⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z5077,(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,⟨Z1553,(R (R Z6784 u16 16) u80 80),Z1553,Z1553⟩,(R (R Z2485 u80 80) u104 104),Z3591⟩,⟨⟨Z920,Z5229,Z920,Z920⟩,⟨(R u40 Z1819 40),(R (R Z7235 u24 24) u88 88),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2666,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4035,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),(R Z5281 u102 102),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1847,(R (R Z7412 u16 16) u80 80),Z1847,Z1847⟩,(R u62 Z2743 62)⟩,⟨⟨(R u1 Z200 1),(R Z4519 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1164,Z5490,Z1164,Z1164⟩,⟨Z2157,Z7620,Z2157,Z2157⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4765 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1412 91),(R (R Z5744 u60 60) u124 124),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u109 Z2318 109),Z3339⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5121,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z6824 u24 24) u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2517 113),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4163,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1017,Z5322,Z1017,Z1017⟩,⟨(R u45 Z1880 45),(R (R Z7437 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2796⟩,⟨⟨Z265,Z4576,Z265,Z265⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5533 u102 102),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2184,(R (R Z7674 u24 24) u88 88),Z2184,Z2184⟩,(R u91 Z3045 91)⟩,⟨⟨Z469,(R (R Z4810 u60 60) u124 124),Z469,Z469⟩,⟨(R u29 Z1474 29),(R Z5806 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2359 109),Z3430⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5178,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6871,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2553 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4227,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1051 29),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7471 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u103 Z2829 103)⟩,⟨⟨Z300,(R Z4617 u102 102),Z300,Z300⟩,⟨Z1328,(R (R Z5578 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2223,Z7779,Z2223,Z2223⟩,(R Z3261 u125 125)⟩,⟨⟨Z502,(R (R Z4895 u60 60) u124 124),Z502,Z502⟩,⟨(R u29 Z1506 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2421 109),Z3509⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z7017,Z1762,Z1762⟩,(R u113 Z2613 113),Z3825⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4359 u60 60) u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1120,Z5442,Z1120,Z1120⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z7509 u24 24) u88 88),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z340,(R (R Z4698 u60 60) u124 124),Z340,Z340⟩,⟨Z1358,(R (R Z5640 u60 60) u124 124),Z1358,Z1358⟩,Z2269,Z3310⟩,⟨⟨(R u76 Z545 76),Z5087,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1567 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2493 49),Z3614⟩,⟨⟨Z924,Z5234,Z924,Z924⟩,⟨(R u40 Z1823 40),(R (R Z7301 u16 16) u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R Z2675 u124 124),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4039 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,(R (R Z5295 u60 60) u124 124),Z991,Z991⟩,⟨Z1854,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z1854,Z1854⟩,(R u62 Z2751 62)⟩,⟨⟨(R u65 Z227 65),Z4539,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1173 u24 24),(R (R Z5496 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2164,(R (R Z7645 u24 24) u88 88),Z2164,Z2164⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u1 Z408 1),Z4770,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1441 91),(R Z5754 u102 102),(R u91 Z1441 91),(R u91 Z1441 91)⟩,Z2329,Z3359⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5141,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1639,Z6833,Z1639,Z1639⟩,(R u49 Z2524 49),Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4176,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,Z5329,Z1030,Z1030⟩,⟨(R u40 Z1925 40),(R (R Z7446 u16 16) u80 80),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2809⟩,⟨⟨Z276,Z4587,Z276,Z276⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5548 u60 60) u124 124),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2188,Z7698,Z2188,Z2188⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R Z483 u12 12),(R Z4850 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2383 45),Z3455⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5183,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1712,(R (R Z6936 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2557 113),Z3771⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4241 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R (R Z5412 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7480 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2835⟩,⟨⟨Z314,(R (R Z4661 u60 60) u124 124),Z314,Z314⟩,⟨Z1341,(R (R Z5585 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2235,Z7818,Z2235,Z2235⟩,(R u62 Z3267 62)⟩,⟨⟨Z510,Z5059,Z510,Z510⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6722,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2435,Z3527⟩,⟨⟨Z883,Z5215,Z883,Z883⟩,⟨(R u103 Z1796 103),(R (R Z7188 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2617 113),Z3854⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4378,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1131,Z5459,Z1131,Z1131⟩,⟨(R u45 Z2084 45),Z7552,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u103 Z344 103),Z4708,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u91 Z1391 91),(R (R Z5651 u60 60) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u76 Z2275 76),(R Z3314 u126 126)⟩,⟨⟨Z551,(R Z5093 u102 102),Z551,Z551⟩,⟨(R u93 Z1581 93),Z6796,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2505 49),Z3619⟩,⟨⟨Z930,Z5243,Z930,Z930⟩,⟨Z1827,Z7346,Z1827,Z1827⟩,(R Z2679 u124 124),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z5263,Z936,Z936⟩,⟨Z1832,(R (R Z7398 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2708 113)⟩,⟨⟨(R u76 Z184 76),(R (R Z4411 u60 60) u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1142 u88 88),(R Z5474 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z7568 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u40 Z357 40),Z4720,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u91 Z1404 91),(R Z5720 u102 102),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u76 Z2286 76),Z3320⟩,⟨⟨(R u76 Z599 76),(R (R Z5099 u60 60) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6808,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,(R u113 Z2510 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4135,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,(R (R Z5304 u60 60) u124 124),Z999,Z999⟩,⟨(R Z1865 u104 104),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2773⟩,⟨⟨Z255,Z4550,Z255,Z255⟩,⟨(R Z1198 u88 88),(R (R Z5503 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2176,(R (R Z7654 u24 24) u88 88),Z2176,Z2176⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z4781 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1451 76),(R (R Z5783 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u45 Z2334 45),Z3393⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5154 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6845,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2529 49),Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4188,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),(R (R Z5349 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1937 40),(R (R Z7454 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2817⟩,⟨⟨Z290,(R Z4604 u102 102),Z290,Z290⟩,⟨Z1311,(R Z5558 u102 102),Z1311,Z1311⟩,⟨Z2205,Z7736,Z2205,Z2205⟩,(R Z3234 u61 61)⟩,⟨⟨Z495,(R Z4871 u102 102),Z495,Z495⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5847 u60 60) u124 124),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u45 Z2398 45),Z3465⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5193,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1736,(R (R Z6975 u24 24) u88 88),Z1736,Z1736⟩,(R u49 Z2588 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4302 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,(R (R Z5428 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u40 Z2044 40),Z7495,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u40 Z2854 40)⟩,⟨⟨(R u103 Z330 103),(R (R Z4682 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1350,(R Z5618 u102 102),Z1350,Z1350⟩,Z2240,(R u62 Z3278 62)⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z5067,(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2482 u104 104),Z3559⟩,⟨⟨Z906,Z5225,Z906,Z906⟩,⟨(R u103 Z1809 103),(R (R Z7196 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2651,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4016 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z968,(R Z5278 u102 102),Z968,Z968⟩,⟨(R u40 Z1836 40),(R (R Z7405 u16 16) u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2734⟩,⟨⟨Z190,(R (R Z4458 u60 60) u124 124),Z190,Z190⟩,⟨Z1146,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1146,Z1146⟩,⟨Z2151,(R (R Z7577 u24 24) u88 88),Z2151,Z2151⟩,(R u62 Z2965 62)⟩,⟨⟨Z380,Z4757,Z380,Z380⟩,⟨(R u91 Z1409 91),(R (R Z5735 u60 60) u124 124),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u109 Z2313 109),Z3327⟩,⟨⟨(R u76 Z606 76),Z5114,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1606,(R (R Z6820 u24 24) u88 88),Z1606,Z1606⟩,(R u113 Z2514 113),Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4152,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,(R (R Z5311 u60 60) u124 124),Z1009,Z1009⟩,⟨(R Z1870 u104 104),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z262,(R Z4556 u102 102),Z262,Z262⟩,⟨(R u29 Z1260 29),Z5516,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2181,(R (R Z7668 u24 24) u88 88),Z2181,Z2181⟩,Z3042⟩,⟨⟨(R Z455 u77 77),Z4802,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1469 29),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2338 45),Z3417⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5161 u102 102),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6863,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2550 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4215,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,(R (R Z5379 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u103 Z2016 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2822⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4610 u60 60) u102 102) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1321,(R (R Z5574 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2217,Z7751,Z2217,Z2217⟩,Z3244⟩,⟨⟨(R u76 Z499 76),(R (R Z4886 u60 60) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1503 29),(R (R Z5861 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2412 109),Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5202,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u102 102),Z7002,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2604 113),Z3821⟩⟩,⟨⟨⟨Z164,Z4355,Z164,Z164⟩,⟨(R Z1117 u24 24),Z5438,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 Z2048 40),(R (R Z7505 u24 24) u88 88),(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z2871⟩,⟨⟨Z334,Z4694,Z334,Z334⟩,⟨Z1355,(R Z5624 u102 102),Z1355,Z1355⟩,Z2244,Z3298⟩,⟨⟨(R u76 Z542 76),Z5082,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1555 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2486 u80 80) u104 104),Z3594⟩,⟨⟨Z921,Z5230,Z921,Z921⟩,⟨Z1820,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z1820,Z1820⟩,Z2667,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,(R (R Z7416 u16 16) u80 80),Z1848,Z1848⟩,(R u62 Z2748 62)⟩,⟨⟨(R u1 Z207 1),Z4527,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1167,(R (R Z5491 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2158,(R (R Z7633 u24 24) u88 88),Z2158,Z2158⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4767,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1413,Z5746,Z1413,Z1413⟩,(R u109 Z2319 109),Z3351⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5122,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z6825 u24 24) u88 88),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u113 Z2518 113),Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4165,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z5323,Z1018,Z1018⟩,⟨(R Z1894 u39 39),(R (R Z7438 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2802⟩,⟨⟨Z267,(R (R Z4577 u60 60) u124 124),Z267,Z267⟩,⟨(R u93 Z1286 93),Z5537,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,(R (R Z7677 u24 24) u88 88),Z2185,Z2185⟩,(R Z3046 u124 124)⟩,⟨⟨Z476,(R Z4817 u102 102),Z476,Z476⟩,⟨(R u29 Z1477 29),(R Z5807 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2362 109),Z3451⟩,⟨⟨(R Z722 u77 77),Z5179,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6877,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2554 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4231,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,(R Z5389 u102 102),Z1065,Z1065⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7473 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u103 Z2830 103)⟩,⟨⟨Z302,(R Z4619 u102 102),Z302,Z302⟩,⟨Z1332,Z5580,Z1332,Z1332⟩,⟨Z2224,Z7781,Z2224,Z2224⟩,(R Z3263 u125 125)⟩,⟨⟨Z503,(R (R Z4898 u60 60) u124 124),Z503,Z503⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5870 u60 60) u124 124),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u109 (R u103 Z2422 103) 109),Z3512⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5209,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u102 102),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2614 113),Z3830⟩⟩,⟨⟨⟨Z173,(R (R Z4360 u60 60) u124 124),Z173,Z173⟩,⟨(R Z1121 u24 24),(R Z5455 u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z7511 u24 24) u88 88),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u103 Z341 103),(R (R Z4699 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1359,Z5643,Z1359,Z1359⟩,Z2270,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u91 (R u76 Z546 76) 91),Z5089,(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,⟨(R u29 Z1568 29),(R (R Z6792 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2495 49),Z3615⟩,⟨⟨Z926,(R Z5238 u102 102),Z926,Z926⟩,⟨(R u40 Z1824 40),(R (R Z7304 u16 16) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R Z2676 u124 124),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4040 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z5299,Z992,Z992⟩,⟨Z1858,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z1858,Z1858⟩,(R u62 Z2752 62)⟩,⟨⟨(R u65 Z232 65),Z4540,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z5498,Z1193,Z1193⟩,⟨Z2165,(R (R Z7646 u24 24) u88 88),Z2165,Z2165⟩,Z2999⟩,⟨⟨(R u1 Z414 1),Z4773,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 (R u76 Z1442 76) 91),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u91 (R u76 Z1442 76) 91),(R u91 (R u76 Z1442 76) 91)⟩,(R u45 Z2330 45),Z3372⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5143,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1645,Z6834,Z1645,Z1645⟩,(R u49 Z2525 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4178 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,Z5334,Z1031,Z1031⟩,⟨(R u40 Z1927 40),(R (R Z7447 u16 16) u80 80),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R Z2810 u39 39)⟩,⟨⟨Z281,(R Z4595 u102 102),Z281,Z281⟩,⟨(R u93 Z1299 93),(R Z5553 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z7703,Z2189,Z2189⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u76 Z486 76),(R (R Z4856 u60 60) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1486 93),(R Z5813 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2385 45),Z3456⟩,⟨⟨(R Z750 u13 13),(R (R Z5184 u60 60) u124 124),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1723,(R (R Z6939 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2558 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4242 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2029 103),(R (R Z7482 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2840⟩,⟨⟨Z317,(R (R Z4662 u60 60) u124 124),Z317,Z317⟩,⟨Z1344,(R Z5599 u102 102),Z1344,Z1344⟩,⟨Z2236,Z7821,Z2236,Z2236⟩,(R u62 Z3268 62)⟩,⟨⟨Z512,Z5060,Z512,Z512⟩,⟨(R u93 Z1527 93),Z6724,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u40 Z2440 40),Z3528⟩,⟨⟨Z894,Z5216,Z894,Z894⟩,⟨(R u103 Z1797 103),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2626,Z3857⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4402,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1138,Z5460,Z1138,Z1138⟩,⟨(R u109 Z2110 109),Z7554,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u103 Z345 103),(R (R Z4710 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u91 Z1394 91),(R Z5708 u102 102),(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u76 Z2277 76),(R Z3315 u124 124)⟩,⟨⟨(R u91 Z554 91),Z5095,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1582 93),Z6800,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2506 113),Z3620⟩,⟨⟨Z931,(R (R Z5244 u60 60) u124 124),Z931,Z931⟩,⟨Z1828,Z7351,Z1828,Z1828⟩,(R Z2680 u124 124),(R (R Z3963 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z958 u27 27),(R (R Z5265 u60 60) u124 124),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1833,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1833,Z1833⟩,(R u113 Z2714 113)⟩,⟨⟨(R u76 Z185 76),Z4418,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1143 u88 88),(R Z5475 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2133,(R (R Z7571 u24 24) u88 88),Z2133,Z2133⟩,(R u113 Z2934 113)⟩,⟨⟨(R u40 Z360 40),(R (R Z4726 u60 60) u124 124),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u91 Z1406 91),(R Z5721 u102 102),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R Z2289 u124 124),Z3321⟩,⟨⟨(R u76 Z600 76),Z5109,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1593 93),Z6812,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2511 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4139,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,Z5306,Z1003,Z1003⟩,⟨(R Z1866 u104 104),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z2781 u102 102) u126 126)⟩,⟨⟨Z256,Z4551,Z256,Z256⟩,⟨(R Z1199 u88 88),Z5505,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2177,(R (R Z7655 u24 24) u88 88),Z2177,Z2177⟩,Z3037⟩,⟨⟨(R u65 Z441 65),Z4783,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1453 76),(R (R Z5787 u60 60) u124 124),(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u62 (R u45 Z2335 45) 62),Z3401⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5158 u102 102),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6849,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2530 49),Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4198,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1039,(R Z5364 u102 102),Z1039,Z1039⟩,⟨(R u40 Z1940 40),(R (R Z7455 u16 16) u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u103 Z2819 103)⟩,⟨⟨Z294,(R Z4605 u102 102),Z294,Z294⟩,⟨Z1315,Z5567,Z1315,Z1315⟩,⟨Z2209,Z7738,Z2209,Z2209⟩,(R Z3235 u61 61)⟩,⟨⟨(R u76 Z496 76),(R Z4872 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1500,(R (R Z5851 u60 60) u124 124),Z1500,Z1500⟩,(R u109 Z2409 109),Z3467⟩,⟨⟨(R Z776 u77 77),Z5194,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1737,Z6992,Z1737,Z1737⟩,(R u49 Z2591 49),Z3813⟩⟩,⟨⟨⟨Z139,(R (R Z4303 u60 60) u124 124),Z139,Z139⟩,⟨Z1105,Z5432,Z1105,Z1105⟩,⟨(R u40 Z2045 40),Z7498,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u40 Z2857 40)⟩,⟨⟨Z331,(R (R Z4683 u60 60) u124 124),Z331,Z331⟩,⟨Z1352,(R Z5619 u102 102),Z1352,Z1352⟩,Z2241,(R u62 Z3279 62)⟩,⟨⟨(R (R Z537 u12 12) u27 27),Z5068,(R (R Z537 u12 12) u27 27),(R (R Z537 u12 12) u27 27)⟩,⟨(R u93 Z1534 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2483 u80 80) u104 104),Z3566⟩,⟨⟨Z907,(R Z5226 u102 102),Z907,Z907⟩,⟨Z1815,(R (R Z7197 u16 16) u80 80),Z1815,Z1815⟩,Z2660,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4027,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5279 u102 102),Z969,Z969⟩,⟨(R u40 Z1837 40),(R (R Z7410 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u62 Z2736 62)⟩,⟨⟨Z194,(R (R Z4459 u60 60) u124 124),Z194,Z194⟩,⟨(R Z1147 u88 88),(R Z5480 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2152,Z7582,Z2152,Z2152⟩,Z2982⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4759 u102 102),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1410 91),(R (R Z5740 u60 60) u124 124),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u109 Z2314 109),Z3331⟩,⟨⟨(R u76 Z607 76),Z5117,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6822 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2515 113),Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4155 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1010 u24 24),Z5317,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1871,(R (R Z7434 u16 16) u80 80),Z1871,Z1871⟩,(R (R Z2786 u102 102) u126 126)⟩,⟨⟨Z263,Z4563,Z263,Z263⟩,⟨(R u29 Z1261 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2182,(R (R Z7670 u24 24) u88 88),Z2182,Z2182⟩,(R u91 Z3043 91)⟩,⟨⟨Z459,(R Z4804 u102 102),Z459,Z459⟩,⟨(R u29 Z1470 29),(R Z5803 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u62 (R u45 Z2339 45) 62),Z3422⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R (R Z5162 u60 60) u102 102) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6864,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2551 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4219 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),(R Z5384 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2021 103),(R (R Z7460 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u103 Z2823 103)⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1322,Z5576,Z1322,Z1322⟩,⟨Z2219,Z7754,Z2219,Z2219⟩,(R Z3258 u125 125)⟩,⟨⟨(R u76 Z500 76),Z4888,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5863 u60 60) u124 124),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u109 (R u103 Z2419 103) 109),Z3498⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5203,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1760 u102 102),Z7003,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2605 113),Z3823⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4357 u60 60) u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1118 u24 24),Z5439,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u40 Z2049 40),(R (R Z7506 u24 24) u88 88),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2877⟩,⟨⟨(R u103 Z335 103),Z4696,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1356,Z5634,Z1356,Z1356⟩,Z2247,Z3299⟩,⟨⟨(R u76 Z543 76),Z5083,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1556 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2487 u80 80) u104 104),Z3596⟩,⟨⟨Z922,Z5231,Z922,Z922⟩,⟨Z1821,(R (R Z7298 u16 16) u80 80),Z1821,Z1821⟩,Z2670,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4037 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R Z5284 u102 102),Z985,Z985⟩,⟨Z1852,(R (R Z7417 u16 16) u80 80),Z1852,Z1852⟩,(R u62 Z2749 62)⟩,⟨⟨(R u65 Z221 65),Z4531,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),Z5494,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2159,(R (R Z7637 u24 24) u88 88),Z2159,Z2159⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4768,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1424,(R (R Z5747 u60 60) u124 124),Z1424,Z1424⟩,(R u109 Z2322 109),Z3352⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5123,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z6826 u24 24) u88 88),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u113 Z2519 113),Z3694⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4172,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1019,(R (R Z5324 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7443 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2805⟩,⟨⟨Z270,(R (R Z4579 u60 60) u124 124),Z270,Z270⟩,⟨(R u93 Z1287 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2186,(R (R Z7681 u24 24) u88 88),Z2186,Z2186⟩,(R u62 Z3169 62)⟩,⟨⟨Z478,(R (R Z4823 u60 60) u124 124),Z478,Z478⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z5808 u60 60) u102 102) u124 124),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R (R Z2381 u102 102) u126 126),Z3452⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5180 u60 60) u124 124),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6886 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2555 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4234,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7476 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u103 Z2832 103)⟩,⟨⟨Z305,(R Z4620 u102 102),Z305,Z305⟩,⟨Z1335,(R (R Z5581 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2229,Z7782,Z2229,Z2229⟩,Z3264⟩,⟨⟨Z504,(R (R Z4902 u60 60) u124 124),Z504,Z504⟩,⟨(R u29 Z1508 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3524⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5211,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z7077 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2615 113),Z3850⟩⟩,⟨⟨⟨Z174,Z4367,Z174,Z174⟩,⟨Z1127,Z5457,Z1127,Z1127⟩,⟨(R u40 (R Z2054 u39 39) 40),Z7516,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u103 Z342 103),(R (R Z4700 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u91 Z1388 91),(R (R Z5644 u60 60) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u76 Z2272 76),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u76 Z547 76),Z5091,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1569 29),Z6793,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2497 49),Z3617⟩,⟨⟨Z927,Z5241,Z927,Z927⟩,⟨(R u40 Z1825 40),(R (R Z7305 u16 16) u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2677,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,(R (R Z5300 u60 60) u124 124),Z993,Z993⟩,⟨Z1859,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z1859,Z1859⟩,(R u62 Z2754 62)⟩,⟨⟨(R u65 Z233 65),(R (R Z4542 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),Z5499,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2170,(R (R Z7647 u24 24) u88 88),Z2170,Z2170⟩,Z3011⟩,⟨⟨(R u1 Z420 1),(R Z4775 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1444 91),(R (R Z5771 u60 60) u124 124),(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u45 Z2331 45),Z3382⟩,⟨⟨Z671,(R (R Z5145 u60 60) u124 124),Z671,Z671⟩,⟨(R (R Z1653 u80 80) u88 88),Z6841,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2526 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4179 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1035,(R (R Z5337 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1931,(R (R Z7448 u16 16) u80 80),Z1931,Z1931⟩,(R Z2811 u39 39)⟩,⟨⟨Z284,(R Z4596 u102 102),Z284,Z284⟩,⟨Z1307,(R Z5554 u102 102),Z1307,Z1307⟩,⟨Z2197,Z7716,Z2197,Z2197⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u76 Z488 76),Z4858,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1489 93),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2386 45),Z3458⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5186,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1729,(R (R Z6941 u16 16) u80 80),Z1729,Z1729⟩,(R u49 Z2576 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4243 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z5420,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2041 40),(R (R Z7487 u16 16) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u40 Z2843 40)⟩,⟨⟨(R Z323 u39 39),(R (R Z4663 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1345,(R (R Z5605 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2237,Z7824,Z2237,Z2237⟩,Z3272⟩,⟨⟨Z525,Z5063,Z525,Z525⟩,⟨(R u93 Z1528 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2458 u16 16),Z3531⟩,⟨⟨Z898,Z5217,Z898,Z898⟩,⟨(R u103 Z1798 103),(R (R Z7192 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2644,Z3861⟩⟩,⟨⟨⟨Z180,Z4404,Z180,Z180⟩,⟨Z1139,(R (R Z5461 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u109 Z2115 109),Z7558,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u49 Z2913 49)⟩,⟨⟨(R u103 Z346 103),(R (R Z4711 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1395 91),Z5712,(R u91 Z1395 91),(R u91 Z1395 91)⟩,Z2279,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u91 Z555 91),Z5096,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1583 93),Z6801,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2507 113),Z3632⟩,⟨⟨Z932,Z5258,Z932,Z932⟩,⟨(R u40 Z1829 40),Z7364,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u49 Z2682 49),Z3982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25892 ok25892)
