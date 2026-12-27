import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 13690830888) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 1130504670935449612) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 108862657576996) (lf 1908841) (lf 1908841))) (node (node (lf 9740205152082650513412) (lf 13087408144) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 136352864600136) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 134152231018612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 8560226100085774745656) (lf 7986913395) (lf 7986913395))) (node (node (lf 97316510998665) (lf 1008905283517022260) (lf 97316510998665) (lf 97316510998665)) (node (lf 66524816023605) (lf 7822338308443889827870) (lf 66524816023605) (lf 66524816023605)) (node (lf 122609976533143) (lf 882802293115224072) (lf 122609976533143) (lf 122609976533143)) (lf 66528440295481)) (node (node (lf 10551960982613777399830) (lf 7527055287578597376016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 954858784151945262) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 107761669537806) (lf 15101321425) (lf 15101321425)) (lf 3244303))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 1130533258372415502) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1107982276497424422) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 12080930868) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 117661971955796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750363153) (lf 13288824902) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 8560226106682844512324) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801122323) (lf 1135024766928781398) (lf 46732801122323) (lf 46732801122323)) (node (lf 516157) (lf 95662746484776) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 8707800026287440527368) (lf 1827037) (lf 1827037)) (lf 1040507)) (node (node (lf 319523) (lf 8264961079325340647440) (lf 319523) (lf 319523)) (node (lf 1581241) (lf 9150449851752004452406) (lf 1581241) (lf 1581241)) (node (lf 1892515) (lf 101165002326036) (lf 1892515) (lf 1892515)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 105565196386356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162635) (lf 1130512369127571492) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590573) (lf 12349472824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 14228676692) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 819741997224230942) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 16846274670) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618513076) (lf 127557308317776) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10256777044238822162438) (lf 117657408552976) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 105558351282216) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 792724803277864972) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902398014)) (node (node (lf 125906229502117) (lf 1008885487811280912) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 123153758814286) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 7305658333195195957270) (lf 15906709733) (lf 15906709733)) (lf 3506479))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 123157516910646) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1130533259983028262) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 1107999869354557520) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 783713206245908614) (lf 107212987547678) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322663) (lf 783713201815928862) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 81372987424776) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775538391)) (node (node (lf 7896026205551422750854) (lf 774698303698042896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980123837) (lf 138546787237928) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 129751768203276) (lf 8523620447) (lf 8523620447)) (lf 3219847)) (node (node (lf 1035923583015338118) (lf 105563719991326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 1130512367248523272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 134150485868566) (lf 7449927751) (lf 7449927751)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 16643981352) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 10403020812) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 127554355527716) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13490004103) (lf 918841536031588368) (lf 13490004103) (lf 13490004103)) (node (lf 16308936883) (lf 116561923440716) (lf 16308936883) (lf 16308936883)) (node (lf 44535523155985) (lf 16845832248) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 9076734934150581715000) (lf 16443662515) (lf 16443662515))) (node (node (lf 11879456905) (lf 1008911880586788928) (lf 11879456905) (lf 11879456905)) (node (lf 11511308765289750364200) (lf 1134993975838097438) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1108007568553951382) (lf 1044931879700856840) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1693419988130267192)) (node (node (lf 8191210140077751713934) (lf 6715425569931664982032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144030826654) (lf 95665967972398) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843421) (lf 9076734911060837531662) (lf 1843421) (lf 1843421)) (lf 3195157))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 100067235512366) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 1130537656821645332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 107763280150566) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 12886237248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573477) (lf 14228111444) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1130534361642156102) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576213) (lf 130855037943876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408787) (lf 138551552360572) (lf 14295408787) (lf 14295408787)) (node (lf 516123) (lf 864790088797028392) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 129751499767816) (lf 1810587) (lf 1810587)) (lf 2056427)) (node (node (lf 1368227) (lf 864770298527350800) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 1008906378532208694) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 9002947938064399990804) (lf 1990851) (lf 1990851)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (node (lf 11142112669538808283150) (lf 116560312827956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 1130534359360454692) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1107986675215024184) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 43432789811215) (lf 15033172035) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508519) (lf 86866653413406) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 1130534363923857512) (lf 16309182611) (lf 16309182611)) (node (lf 9298276040562678857908) (lf 135253889826896) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546503) (lf 9664708624) (lf 10671546503) (lf 10671546503)) (node (lf 2056363) (lf 1117002666804314152) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 1071953477733564428) (lf 8389369941) (lf 8389369941)) (lf 16980582593)) (node (node (lf 1026919682161262724) (lf 9150539902853831098384) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 138004682096667) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 11812388886) (lf 16443613413) (lf 16443613413)) (lf 3178809))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 109964048269376) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 138001058758712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040902830) (lf 16376004724) (lf 16040902830) (lf 16040902830))) (node (node (lf 44531361898505) (lf 112155286634531) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 810734799580200990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 792723703497785352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905775308983)) (node (node (lf 1515671) (lf 864770297587630096) (lf 1515671) (lf 1515671)) (node (lf 1564735) (lf 138546921832488) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 82472901722126) (lf 6376054815) (lf 6376054815)) (lf 3416479)) (node (node (lf 22542605918217) (lf 116558836432926) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007083520135) (lf 10402988040) (lf 127007083520135) (lf 127007083520135)) (node (lf 6912794663) (lf 7305658340891777351716) (lf 6912794663) (lf 6912794663)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 98967589650476) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 1130534357749841932) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 135250937036836) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900799099506311300) (lf 13087522846) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929043885775664726162) (lf 138552156323916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223439) (lf 1130537659237564472) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 134152767569976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674638247921714299016) (lf 112163273293900) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 136901614297269) (lf 1134993975972691998) (lf 136901614297269) (lf 136901614297269)) (node (lf 778333) (lf 101164197019656) (lf 778333) (lf 778333)) (lf 16712130793)) (node (node (lf 12953313425) (lf 7822230214356251344912) (lf 12953313425) (lf 12953313425)) (node (lf 1441187619047702584) (lf 7527136372163099492404) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 134149948997646) (lf 1892581) (lf 1892581)) (lf 3293463))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 130304812916909) (lf 11677581358) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 10403102742) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 114360350015526) (lf 8389500973) (lf 8389500973))) (node (node (lf 112709673787525) (lf 13423370312) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025317) (lf 14362329174) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912656949392) (lf 1071971070926241872) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104933028021) (lf 9003074065242245660740) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670933) (lf 95667175669776) (lf 14295670933) (lf 14295670933)) (node (lf 1548467) (lf 1135006070465789992) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 8707908112678497615880) (lf 1826971) (lf 1826971)) (lf 14020088513050138345532)) (node (node (lf 29140078370853) (lf 900799095546380304) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 918839882334961728) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 134150351650836) (lf 7315726437) (lf 7315726437)) (lf 3244331))) (node (node (node (lf 1543577607) (lf 3309943) (lf 1543577607) (lf 1543577607)) (node (lf 105015240155303) (lf 138550545711156) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082885) (lf 138000521805862) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 936857585956028486) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 81605370723237347941498886) (lf 16912769148) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855638) (lf 6715389548831227346974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045637) (lf 1130537662727225452) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511255) (lf 135255500439656) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429642887) (lf 6641539514444890226704) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 954875276826345512) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 107761535320076) (lf 16980386013) (lf 16980386013)) (lf 16913465536)) (node (node (lf 88859811084653856798556166) (lf 9298275985030361579536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 1130481580922486792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 8560172038198548529174) (lf 16443547813) (lf 16443547813)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 106114751783085) (lf 117660629778496) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523106831) (lf 114361021718608) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449944145) (lf 1099005864239333480) (lf 7449944145) (lf 7449944145))) (node (node (lf 1225023080250834952) (lf 810742501865848876) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1515577) (lf 9150404802561591132190) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 9002749773083725561864) (lf 65426781003799) (lf 65426781003799)) (lf 1117028513516142774)) (node (node (lf 101165137297544) (lf 1134986279256391696) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523358271) (lf 9297969755648862617644) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 7305658328797149446158) (lf 15101321431) (lf 15101321431)) (lf 3383707)) (node (node (lf 57727112241161) (lf 138549069316126) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 1130531058946473992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 828759099465728036) (lf 15638257831) (lf 15638257831)) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 11068532865973856059428) (lf 11543363628) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 1130511268139532302) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080093896) (lf 936845490657034278) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9597722763) (lf 11544059948) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 15033172046) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 16845930564) (lf 6510223437) (lf 6510223437)) (node (lf 68727597867061) (lf 8781713129760258621496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 123158389325902) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184565) (lf 1116987273641295912) (lf 136902151184565) (lf 136902151184565)) (node (lf 761883) (lf 8707745983091911983112) (lf 761883) (lf 761883)) (lf 16712016057)) (node (node (lf 1843393) (lf 810727106220032016) (lf 1843393) (lf 1843393)) (node (lf 1581247) (lf 9298077846437966217268) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 91269397528596) (lf 1876131) (lf 1876131)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 136351119769646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 96768030367780) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 130853024677926) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918813498284261508) (lf 1335374) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 16644030584) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 15570526312) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 127556637229126) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836371475) (lf 109960827043856) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 100060793061416) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 81373255860236) (lf 2056395) (lf 2056395)) (lf 16980484285)) (node (node (lf 88255274378863047984037892) (lf 9298077826646756917264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412128261) (lf 1135012667670364224) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 90170020102166) (lf 7315693637) (lf 7315693637)) (lf 3522861))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 131404458762415) (lf 112162400469046) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724033677) (lf 1130517866820010022) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 1044949474571255888) (lf 8523735119) (lf 8523735119))) (node (node (lf 6420178585566483398790) (lf 1032259) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669463) (lf 9150359766565317345310) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 76974940848136) (lf 117112149942421) (lf 117112149942421)) (lf 69826975260727)) (node (node (lf 118209782145171) (lf 7822131135164449013776) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 1135019264605519912) (lf 8389107765) (lf 8389107765)) (node (lf 1135030266232471756) (lf 8781587004781436207116) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 138555109933248)) (node (node (lf 127005875364007) (lf 94568603549726) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 1130494775062216712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 114359276273686) (lf 7986815079) (lf 7986815079)) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 13086867491) (lf 40134926016521) (lf 40134926016521)) (node (lf 105564995961004) (lf 12885934144) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028197523471) (lf 127555161251944) (lf 61028197523471) (lf 61028197523471)) (node (lf 202317522370640) (lf 107764488110136) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 97316511015049) (lf 1008901984982138926) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737953558569) (lf 9298023791147809767454) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116164807) (lf 91268592222216) (lf 135804116164807) (lf 135804116164807)) (lf 1112522164304265398)) (node (node (lf 1269899) (lf 774698309201002512) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 864786791201767470) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818524) (lf 11812323342) (lf 193520556818524) (lf 193520556818524)) (lf 3326217)) (node (node (lf 57728185999369) (lf 12080021544) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 698136016963354636) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 101166076067876) (lf 16577781959) (lf 16577781959)) (lf 3457353))))) (node (node (node (node (node (lf 90117) (lf 3539277) (lf 90117) (lf 90117)) (node (lf 3020251147) (lf 639016) (lf 3020251147) (lf 3020251147)) (node (lf 57729259986953) (lf 1130512367516958732) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 8781541981979301953572) (lf 8121032777) (lf 8121032777))) (node (node (lf 9740205152083120300038) (lf 878288798419763216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691421747) (lf 138551887888456) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 138005085290612) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 8707800052675719594040) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 114908697043081) (lf 1135006073083625524) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279119913) (lf 9298077834343338311710) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 891809492369981448) (lf 135804116066455) (lf 135804116066455)) (lf 66528306077753)) (node (node (lf 10551960982613777399822) (lf 783705505234534416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 963865983540903982) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 7674737325460087685134) (lf 15101321425) (lf 15101321425)) (lf 3457297))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 138550008840236) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 1130493676355878932) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 7674674288259443916838) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740152582155) (lf 13087703092) (lf 24740152582155) (lf 24740152582155)) (node (lf 93091568025198314593337364) (lf 123159530176596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 16845946950) (lf 5436416017) (lf 5436416017)) (node (lf 112434676557187077582389300) (lf 8707800059272789360708) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1243039678052057092) (lf 117660831432790) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 499763) (lf 1116988373152940072) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 8781587002582412951560) (lf 1810643) (lf 1810643)) (lf 1007731)) (node (node (lf 352291) (lf 9150404794865009737744) (lf 352291) (lf 352291)) (node (lf 1581233) (lf 9298023804341949300790) (lf 1581233) (lf 1581233)) (node (lf 1990891) (lf 107762072190996) (lf 1990891) (lf 1990891)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 109963242962996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 16845668388) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1044936280431722552) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 17043571204107) (lf 14362632278) (lf 17043571204107) (lf 17043571204107)) (node (lf 9002857885867424645268) (lf 864777994169024542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 16846323828) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040563618382004) (lf 129756331606096) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10671546515) (lf 123154966773776) (lf 10671546515) (lf 10671546515)) (node (lf 1466523) (lf 105561572507688) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 936845488912203788) (lf 6510321741) (lf 6510321741)) (lf 14093884496544365527102)) (node (node (lf 810742502000967812) (lf 1116971880478785552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840344261) (lf 136347898544206) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 91269531746326) (lf 16443580645) (lf 16443580645)) (lf 3522863))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 136351656640566) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 1130534359494672422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040935654) (lf 15570698344) (lf 16040935654) (lf 16040935654))) (node (node (lf 1187857) (lf 107212987940894) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 8264925058224903012382) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 82472499068936) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905775538359)) (node (node (lf 1237141) (lf 783705503087001616) (lf 1237141) (lf 1237141)) (node (lf 12685058221) (lf 8456355880) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 135249326424076) (lf 6510338079) (lf 6510338079)) (lf 3260675)) (node (node (lf 1035927981061849222) (lf 109961766567966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 936833943771676680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927719) (lf 792724804888477732) (lf 7449927719) (lf 7449927719)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 16912449576) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 16845471756) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 129753378816036) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731907717) (lf 1135014318145765392) (lf 9731907717) (lf 9731907717)) (node (lf 12282388627) (lf 117661435084876) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 1044936279022436408) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 127555697705016) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026940553) (lf 112163272900684) (lf 14026940553) (lf 14026940553)) (node (lf 11511308769138242388008) (lf 86869874950174) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1108003719927611542) (lf 1071953477465128968) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712130805)) (node (node (lf 1302673) (lf 7084360451406527102992) (lf 1302673) (lf 1302673)) (node (lf 1581121) (lf 1008901982499110958) (lf 1581121) (lf 1581121)) (node (lf 1843409) (lf 127552879132686) (lf 1843409) (lf 1843409)) (lf 3162391))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 105564793733166) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 96767426347030) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389501035) (lf 8707745999584586399782) (lf 8389501035) (lf 8389501035))) (node (node (lf 95117487743115) (lf 12885450816) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573461) (lf 123159664394326) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 13959913552) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576181) (lf 134153572876356) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283283) (lf 86871082516496) (lf 117110136283283) (lf 117110136283283)) (node (lf 417835) (lf 900818886352863272) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 130851011411976) (lf 1827027) (lf 1827027)) (lf 2072701)) (node (node (lf 1400995) (lf 9150449830861283524624) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 1116992771199713334) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 127553281785876) (lf 1990819) (lf 1990819)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3277173) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852390) (lf 117659824472116) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827885064449117683724) (lf 1130537657895387172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 891820490170613828) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43433863553039) (lf 15033983072) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508503) (lf 1008893184392364062) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 1130537662458789992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 129757942218856) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 711647908646338576) (lf 12282224791) (lf 12282224791)) (node (lf 2056347) (lf 1135017065582231592) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 7674674273965792755724) (lf 8389369933) (lf 8389369933)) (lf 16980385985)) (node (node (lf 8412526040113556504708) (lf 9298113855443775946768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571875973) (lf 698134917183275016) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 1107982275423682582) (lf 15906676933) (lf 15906676933)) (lf 3211577))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 112163071557696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 138001864065092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 16510222454) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361882121) (lf 112163272884264) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 810734802801426462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 6789140484234552836104) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 135805995245751)) (node (node (lf 1220745) (lf 79170072018960) (lf 1220745) (lf 1220745)) (node (lf 4362592311) (lf 7084360466799689891884) (lf 4362592311) (lf 4362592311)) (node (lf 8523604047) (lf 792723703900438542) (lf 8523604047) (lf 8523604047)) (lf 3449251)) (node (node (lf 57727112241189) (lf 117658348077086) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 9127813128) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 91270471270436) (lf 16040927463) (lf 16040927463)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 100067101294636) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 1130537656284774412) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093924) (lf 9003056033251550101540) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1138699) (lf 327715) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 13691240524) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 1130512371275055172) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 135252279214136) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 116561319460942) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 810742494416699432) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 8560117987306438590472) (lf 761939) (lf 761939)) (lf 16712130745)) (node (node (lf 15101075615) (lf 8264952072126085890064) (lf 15101075615) (lf 15101075615)) (node (lf 175926223028284) (lf 864790089736650804) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 135249460641806) (lf 1925349) (lf 1925349)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 116559910174766) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 16845553686) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 8560226090190170095654) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 13691543628) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 136354475212896) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734800) (lf 1130534362313244752) (lf 123159329734800) (lf 123159329734800)) (node (lf 136905641205973) (lf 114362497499206) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136283269) (lf 98965710602256) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 864791188308672552) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 9003056017858387312648) (lf 1728715) (lf 1728715)) (lf 16980549869)) (node (node (lf 55528894308389) (lf 8265042144118633463824) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 954868682575216704) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 6125057705276382412822) (lf 7852597349) (lf 7852597349)) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3342711) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 12080627764) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871749) (lf 828753601303609382) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 13288996934) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 16913031292) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107957927) (lf 7527046288075924013086) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 1130538762373087342) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827109511223) (lf 130857722298476) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905047) (lf 6715326490739862650896) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 963882476215304232) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 108861046964236) (lf 14832804045) (lf 14832804045)) (lf 138555109933248)) (node (node (lf 88859811120682653817520134) (lf 1116971880881782800) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 738675560167014408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 8707745990788493377558) (lf 15369543845) (lf 15369543845)) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 97318524526737) (lf 123158187999296) (lf 97318524526737) (lf 97318524526737)) (node (lf 61028331806735) (lf 138002669371472) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315726417) (lf 1071986465498316908) (lf 7315726417) (lf 7315726417))) (node (node (lf 79724190736521) (lf 918841537910636588) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558581) (lf 819742002056183838) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 792724803009429512) (lf 65426780905495) (lf 65426780905495)) (lf 1117028513516011702)) (node (node (lf 253979) (lf 79173293244432) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 7084369475098456277038) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 91268994875406) (lf 14967038111) (lf 14967038111)) (lf 3178761)) (node (node (lf 31338833158153) (lf 10604232734) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 1130533257969762312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 11812503588) (lf 16577847527) (lf 16577847527)) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 11068532857727317475340) (lf 116559775957036) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147913) (lf 1130512367651176462) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355080077512) (lf 11812519974) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 16643981390) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 1130531062973005892) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528305913909) (lf 9076870042139403075640) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161436819) (lf 138551552344142) (lf 14161436819) (lf 14161436819)) (node (lf 16711622837) (lf 94566456066088) (lf 16711622837) (lf 16711622837)) (node (lf 778315) (lf 108860778528776) (lf 778315) (lf 778315)) (lf 1121531563521933496)) (node (node (lf 15101075601) (lf 7084369458605781860368) (lf 15101075601) (lf 15101075601)) (node (lf 1581245) (lf 1116991671688085556) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 828759098391986196) (lf 1925351) (lf 1925351)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 138550143057966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 138000521789476) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 135251071254566) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046280383705464964) (lf 639043) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759972) (lf 16912466044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 16846225512) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 129755660517446) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47830836371463) (lf 112159850332176) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564843) (lf 1135007169977434152) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 82472767504396) (lf 1663131) (lf 1663131)) (lf 9335178535360133824700)) (node (node (lf 88255274414891845003001860) (lf 918813497277120528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 918844280381472840) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 8560027923010472411158) (lf 7852564549) (lf 7852564549)) (lf 3359023))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221903) (lf 12214452278) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 16845684774) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 1062963873080770640) (lf 8523735087) (lf 8523735087))) (node (node (lf 711647915559436422) (lf 1597566) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 100617327796375) (lf 9297933719155262193694) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 792711608869699592) (lf 134705007206597) (lf 134705007206597)) (lf 69826975031351)) (node (node (lf 100615985488007) (lf 9150296708473952649232) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 112158642372648) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9002947933666353479692) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 127005338427527) (lf 95668115193886) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 96767426232328) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 127553416003606) (lf 7047274567) (lf 7047274567)) (lf 3473729))) (node (node (node (lf 9740061023700435124228) (lf 13087260707) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 864788446912544912) (lf 13422411848) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100949364644900102929465414) (lf 138004279984232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 202317522337872) (lf 108863999754296) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 14026940559) (lf 819754099167117364) (lf 14026940559) (lf 14026940559)) (node (lf 66524816023607) (lf 864777998329970718) (lf 66524816023607) (lf 66524816023607)) (node (lf 118211661586583) (lf 8560036922513145774088) (lf 118211661586583) (lf 118211661586583)) (lf 2039929)) (node (node (lf 1302559) (lf 6641611572038928285712) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 864786794422992942) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 1071953477867782158) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178765)) (node (node (lf 10920940896786378440740) (lf 12214255656) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259987013) (lf 1130484879725854732) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 8560118002699601379364) (lf 16577781927) (lf 16577781927)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 155653) (lf 155653)) (node (lf 7181033515) (lf 14227767336) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 936833944040112140) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032745) (lf 9002902910864219226148) (lf 8121032745) (lf 8121032745))) (node (node (lf 9740205152083120300036) (lf 878297594512916496) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12282405043) (lf 13422805064) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 135251742646390) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 8781587028970692018232) (lf 16577896691) (lf 16577896691))) (node (node (lf 11879456909) (lf 98966986276916) (lf 11879456909) (lf 11879456909)) (node (lf 66524816023593) (lf 918821193858514974) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553951430) (lf 936845488643768328) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 13872496543863466164280)) (node (node (lf 86441664369572064459407374) (lf 9150368766067990708240) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 1008901980485697582) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 108861181181966) (lf 1843423) (lf 1843423)) (lf 3522833))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 11543756844) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044949476249747652) (lf 1130504671472320532) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 101166210285606) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740152582149) (lf 12215148598) (lf 24740152582149) (lf 24740152582149)) (node (lf 101716973740197) (lf 136353669906516) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223377) (lf 1130531063107223622) (lf 6510223377) (lf 6510223377)) (node (lf 136905641320661) (lf 127556503011396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981059645083369476) (lf 123156242088032) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499755) (lf 95665967710248) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 9076734907762302648328) (lf 1810635) (lf 1810635)) (lf 2072827)) (node (node (lf 417827) (lf 819734305474789392) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 864791192469504054) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 108861583835156) (lf 1925315) (lf 1925315)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 112162266251316) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1130531060825522212) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 1071957878195994680) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 17043571204103) (lf 14362894422) (lf 17043571204103) (lf 17043571204103)) (node (lf 1499191) (lf 900806791724859422) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 16846340214) (lf 16309215443) (lf 16309215443)) (node (lf 9150688575524852891828) (lf 130855843250256) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282159251) (lf 136349106503696) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 918844280247222312) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 11812306956) (lf 8389402717) (lf 8389402717)) (lf 115457101795695841518534718)) (node (node (lf 1026919682631049378) (lf 1134986279256702992) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713432342661) (lf 138546921832526) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 828759098526203926) (lf 15638241477) (lf 15638241477)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 138550679928886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 1130538757541249062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 15839133804) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 94568939094056) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 783713205037154334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 9076473698983914684424) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905775440087)) (node (node (lf 10134659209) (lf 810727101253877776) (lf 10134659209) (lf 10134659209)) (node (lf 16980091061) (lf 1135023662652096552) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 81373390077966) (lf 6376054863) (lf 6376054863)) (lf 3293443)) (node (node (lf 8486322024707295297670) (lf 112160789856286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 1130517864806744072) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 6789149506826970382372) (lf 7986798663) (lf 7986798663)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 1032232) (lf 15772000427) (lf 15772000427)) (node (lf 12101532530700077023240) (lf 1130531059214909452) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835915977) (lf 130852890460196) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490004101) (lf 10940039198) (lf 13490004101) (lf 13490004101)) (node (lf 16308953267) (lf 123158993305676) (lf 16308953267) (lf 16308953267)) (node (lf 5436465225) (lf 1130531062167699512) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 129754720993336) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559497) (lf 963882483530252364) (lf 114910844559497) (lf 114910844559497)) (node (lf 106115288719541) (lf 8265096195010743402526) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 1098975075229401096) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905775554793)) (node (node (lf 1581215) (lf 7527082309176361648144) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 1116988373556199470) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843811) (lf 129751902421006) (lf 843811) (lf 843811)) (lf 3211543))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 109962840309806) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747592) (lf 138000521674774) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315693613) (lf 7674737338654227218470) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835723) (lf 13087801408) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447589) (lf 136353804124246) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085524113) (lf 16846028880) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104933028069) (lf 135253084520516) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925125) (lf 9664004112) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558540946620442) (lf 918833285130780712) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 134149546344456) (lf 1827019) (lf 1827019)) (lf 14020088513050675347516)) (node (node (lf 1466531) (lf 864770301748576272) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 100064014483510) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 129752305074196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3211639) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 123157382692916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947084) (lf 1130538757407031332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 13154779204) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 25840603750411) (lf 16644333688) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633159703) (lf 1116979577059868702) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 1130538761970434152) (lf 1744981) (lf 1744981)) (node (lf 69827109511283) (lf 130857453863016) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14429708439) (lf 6346391609265000529936) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150015983770) (lf 109959619084328) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 101164465455116) (lf 15101305045) (lf 15101305045)) (lf 16711950529)) (node (node (lf 1368103) (lf 8265105194513416765456) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1130480481410842632) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 101165136543766) (lf 15906676901) (lf 15906676901)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 12885540928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 108863463579718) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976937) (lf 1062977067220303976) (lf 7449976937) (lf 7449976937))) (node (node (lf 1225023080250851340) (lf 138549404860456) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653869361651826838) (lf 7084369466302363254814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 90169080578056) (lf 1761367) (lf 1761367)) (lf 135805189939383)) (node (node (lf 1515669) (lf 1008885487810969616) (lf 1515669) (lf 1515669)) (node (lf 4362592303) (lf 7527082324569524437036) (lf 4362592303) (lf 4362592303)) (node (lf 6375989279) (lf 90169483231246) (lf 6375989279) (lf 6375989279)) (lf 3482023)) (node (node (lf 31338833174537) (lf 123155906297886) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 16845438984) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 8560036937906308562980) (lf 16577798375) (lf 16577798375)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1130494775464869902) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 828759099599945766) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1006739467) (lf 1335336) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 14227767374) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 1130517868833275972) (lf 5436465169) (lf 5436465169)) (node (lf 68727329415253) (lf 8707908139066776682552) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3422740499) (lf 117660831105102) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 864785690750451752) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 9076626821371245559816) (lf 761931) (lf 761931)) (lf 16712114409)) (node (node (lf 1581201) (lf 9150395787665754980368) (lf 1581201) (lf 1581201)) (node (lf 175926223028280) (lf 9298023803242437673012) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 7305649324896429572116) (lf 1990885) (lf 1990885)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 117659421818926) (lf 130304812884133) (lf 130304812884133)) (node (lf 99740291179273090748661770) (lf 747687708499165220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792429613) (lf 127554489745446) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552835717) (lf 13691805772) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460773) (lf 138553498501216) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159329702032) (lf 1130537660848177232) (lf 123159329702032) (lf 123159329702032)) (node (lf 136905641205941) (lf 8560226107782356140102) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 954862087049461892) (lf 100065222246416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 900819985864507432) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 792711609138135052) (lf 2056403) (lf 2056403)) (lf 16980549821)) (node (node (lf 29140078338053) (lf 918813494055895056) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 9150548936441364922432) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 6789140491931134230550) (lf 7047258181) (lf 7047258181)) (lf 3391789))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 105565330604086) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 1130504672680280102) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 1044943977013116998) (lf 8523735147) (lf 8523735147))) (node (node (lf 96217938911371) (lf 1032227) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015777091751) (lf 774706002561171486) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879316) (lf 792710509358055432) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440148023) (lf 135255768875116) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 100615985488019) (lf 7084261372214724771856) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 1008918473160097832) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 114358605185036) (lf 16980353237) (lf 16980353237)) (lf 16913268928)) (node (node (lf 88859811120685952352403462) (lf 1134986279391297552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 1130493675550572552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 108861718052886) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766673) (lf 136352327729216) (lf 106114751766673) (lf 106114751766673)) (node (lf 61028197556295) (lf 1441947) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657385143260479568) (lf 1099009162774216814) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 9731956877) (lf 1135014320024813612) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 7527136360068471586846) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104422856248672326) (lf 6789149491433807593480) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9150697582724241866934)) (node (node (lf 1302683) (lf 6641602564839673528336) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 819750794927980590) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 828759097989333006) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 57728185999397) (lf 11543085096) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 1130534357481406472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1044931881579905060) (lf 16040911047) (lf 16040911047)) (lf 3293511)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059404) (lf 117659287601196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035269) (lf 936833944174329870) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 1044931881714122790) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 11678277678) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 16912449614) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 1130533261996294212) (lf 5436448785) (lf 5436448785)) (node (lf 68727329300565) (lf 108864805060676) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7748434236364146507923) (lf 13087260750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 864786790262095912) (lf 16711688377) (lf 16711688377)) (node (lf 680011) (lf 114358336749576) (lf 680011) (lf 680011)) (lf 2056315)) (node (node (lf 123158188507280) (lf 819734302253563920) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953526449) (lf 7527136373262611120182) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 11812372500) (lf 1990887) (lf 1990887)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 11677974574) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1053954476615417994) (lf 828752501791981604) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 9003056034351061729318) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401546) (lf 1597518) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759956) (lf 783713199668396062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933395) (lf 15838961772) (lf 5704933395) (lf 5704933395)) (node (lf 139104664330421) (lf 130855172161606) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 9664315408) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 100064014286888) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 7305649320498383061004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902529118)) (node (node (lf 88255274414894044026257412) (lf 954842291477528592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 109959619133512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 9076536757075279380502) (lf 7852564517) (lf 7852564517)) (lf 3408175))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971431) (lf 116560447045686) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 1044926383417786406) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 1071971072335528016) (lf 7449731119) (lf 7449731119))) (node (node (lf 783705509597364358) (lf 878297595452440606) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968418983) (lf 774706005782396958) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 6789041405042750504968) (lf 121510330671253) (lf 121510330671253)) (lf 113039213253971786519593046)) (node (node (lf 118209782210711) (lf 9297870661063897497616) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559221) (lf 123151745400872) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 9076734909961325903884) (lf 6510338135) (lf 6510338135)) (lf 3187075)) (node (node (lf 819750800901554310) (lf 98966650126366) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47834058006599) (lf 138000521560072) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 129752439291926) (lf 7047274535) (lf 7047274535)) (lf 3506497))) (node (node (node (lf 9740205138888510980100) (lf 10939924496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105564995960976) (lf 117661166649416) (lf 105564995960976) (lf 105564995960976)) (node (lf 100948774286038799349235726) (lf 138004548419692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 202317388120144) (lf 9076689898154307928120) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 114910844559503) (lf 864790095440904244) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524279136297) (lf 8265042151815214858270) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116164759) (lf 9002758780282980319240) (lf 135804116164759) (lf 135804116164759)) (lf 66528440393833)) (node (node (lf 10551816850382935736334) (lf 6715398548333900709904) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 918829986730311726) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818512) (lf 7674674275065304383502) (lf 193520556818512) (lf 193520556818512)) (lf 3244301)) (node (node (lf 10920940896786378424328) (lf 12885426216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 40136939708425) (lf 1130494775330652172) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 107763145932836) (lf 15503777959) (lf 15503777959)) (lf 3293515))))) (node (node (node (node (node (lf 286739) (lf 3457359) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 15033172008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1130517865075179532) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 114360215797796) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731907719) (lf 810737552788455440) (lf 9731907719) (lf 9731907719)) (node (lf 12148170899) (lf 13690847308) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 138005219508342) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 9002947957855609290808) (lf 16443662547) (lf 16443662547))) (node (node (lf 14026940557) (lf 1008906383028650038) (lf 14026940557) (lf 14026940557)) (node (lf 11511056563710617616424) (lf 1008893184392675358) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 999917328870719638) (lf 11812274184) (lf 999917328870719638) (lf 999917328870719638)) (lf 1693419988264583224)) (node (node (lf 10671546511) (lf 783705508455759888) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 1116988373153202222) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 114358739402766) (lf 15101305041) (lf 15101305041)) (lf 3178773))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 98967723868206) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 16845537300) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224444023324234301610) (lf 8560118003799113007142) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 13087719478) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 138552693194836) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553310987325458780586000) (lf 1130533262130511942) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905641320629) (lf 129755526299716) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925139) (lf 123158389571680) (lf 12147925139) (lf 12147925139)) (node (lf 516139) (lf 819754091852234792) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 127552476479496) (lf 2056413) (lf 2056413)) (lf 2056435)) (node (node (lf 1351843) (lf 7527136352371890192400) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 918834387998048310) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 114359142055956) (lf 1925283) (lf 1925283)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 12080234548) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 1130533259848810532) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 1098979475960266808) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 25840603766799) (lf 15033720928) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772698647) (lf 918821190502776862) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1130533264412213352) (lf 14430134419) (lf 14430134419)) (node (lf 9298262528114529304756) (lf 134154378182736) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642899) (lf 138548129792016) (lf 14429642899) (lf 14429642899)) (node (lf 1400987) (lf 954873077803057192) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1044931879969292300) (lf 6241820749) (lf 6241820749)) (lf 16980582625)) (node (node (lf 1026915284114751620) (lf 79173293555728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377215173) (lf 2056219) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 891809493309505558) (lf 15638241445) (lf 15638241445)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 12214845494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 101166882185272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040935598) (lf 15973351534) (lf 16040935598) (lf 16040935598))) (node (node (lf 44531361898509) (lf 109955995164712) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 7527082316872943042590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 6125057697579801018376) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905775440055)) (node (node (lf 1237129) (lf 819734300642836496) (lf 1237129) (lf 1237129)) (node (lf 16980091053) (lf 136347898544168) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 7305586271203111387150) (lf 8523604055) (lf 8523604055)) (lf 3326211)) (node (node (lf 31338833174565) (lf 10603839518) (lf 31338833174565) (lf 31338833174565)) (node (lf 118210990497927) (lf 9127026696) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 7231871364596804927524) (lf 7986798631) (lf 7986798631)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 95669054717996) (lf 11745452171) (lf 11745452171)) (node (lf 12101532530700077006856) (lf 1130533258238197772) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835899593) (lf 134151425392676) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490069641) (lf 10603749406) (lf 13490069641) (lf 13490069641)) (node (lf 16308920467) (lf 136353133035596) (lf 16308920467) (lf 16308920467)) (node (lf 44535523123217) (lf 1130533261190987832) (lf 44535523123217) (lf 44535523123217)) (node (lf 16309182643) (lf 130854232637496) (lf 16309182643) (lf 16309182643))) (node (node (lf 14027202705) (lf 1135019269370642508) (lf 14027202705) (lf 14027202705)) (node (lf 12416639157) (lf 963857190132301854) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 7674674271766769500168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775554745)) (node (node (lf 1843359) (lf 810727102998806544) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702584) (lf 819754093462863924) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 130851414065166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511117) (lf 112161863598126) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249731208) (lf 1130512368188047382) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389501005) (lf 108862791794726) (lf 8389501005) (lf 8389501005))) (node (node (lf 95117487743109) (lf 13422362659) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 138552827412566) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734856) (lf 1130531063778312272) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028053) (lf 8707908145663846449220) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408773) (lf 94567664025616) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 1116991671687872552) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 135249057988616) (lf 2056415) (lf 2056415)) (lf 14020088513050675216444)) (node (node (lf 1351717) (lf 7527172381168909221904) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1116992771602710582) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 130851816718356) (lf 1876069) (lf 1876069)) (lf 3457321))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 97318524510375) (lf 136351522422836) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 96768164585510) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 1044942877501489220) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43433863667727) (lf 16644595832) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855654) (lf 86869874638878) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158341) (lf 1130534364192292972) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511271) (lf 134155988795496) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 12282159239) (lf 6420178585559972954128) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 112155421147176) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 9076626823570268815372) (lf 15101305037) (lf 15101305037)) (lf 16913465568)) (node (node (lf 30239724216359) (lf 9150593946049359642640) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 698136016694919176) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 107762206408726) (lf 16443547845) (lf 16443547845)) (lf 3309881))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 116561118134336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806791) (lf 138001998282822) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976913) (lf 1071984266475061352) (lf 7449976913) (lf 7449976913))) (node (node (lf 1225023080250851336) (lf 138551552344104) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653868811560468630) (lf 819741998834958366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003847) (lf 8560027915313891016712) (lf 65426781003847) (lf 65426781003847)) (lf 1117028513516142806)) (node (node (lf 1515657) (lf 1116971880478474256) (lf 1515657) (lf 1515657)) (node (lf 4362592287) (lf 810742496161595436) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 792724803412082702) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 57728185999399) (lf 136350046027806) (lf 57728185999399) (lf 57728185999399)) (node (lf 963880284776317062) (lf 1044920334828765192) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 9002758795676143108132) (lf 15638257863) (lf 15638257863)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 112161729380396) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 138000521609230) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 891809494383247398) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5033287691) (lf 1597480) (lf 5033287691) (lf 5033287691)) (node (lf 31339638464533) (lf 14362001486) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 13154607172) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 8781695115361749106744) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 123156241842254) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 94563234840616) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 107761266884616) (lf 1007709) (lf 1007709)) (lf 16712114361)) (node (node (lf 1843345) (lf 9297969740255699828752) (lf 1843345) (lf 1843345)) (node (lf 175926223011896) (lf 918833285265195060) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 90169885884436) (lf 1876163) (lf 1876163)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3260777) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 123156980039726) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 1130494776941264932) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 129753513033766) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774698310208405636) (lf 639011) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 15033417824) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229187940496) (lf 1130538760359821392) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905641074869) (lf 8707800060372300988486) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 918834384642424872) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 6789041407241773760524) (lf 1728667) (lf 1728667)) (lf 16980484317)) (node (node (lf 55528894341157) (lf 9150503874056812068880) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 1116998269160849472) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 7231862349700968775702) (lf 7047258149) (lf 7047258149)) (lf 3457325))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155279) (lf 109963377180726) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 1130512369261789222) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960527) (lf 13960085584) (lf 7449960527) (lf 7449960527))) (node (node (lf 96217938911367) (lf 1335422) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 8264916051025648255006) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 6789032397843495747592) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 135256305746036) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532435) (lf 711647911196475408) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 1117004865827602472) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 8707800028486463782924) (lf 16980353229) (lf 16980353229)) (lf 16644833472)) (node (node (lf 100617059360903) (lf 10603528222) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 747682759421771784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 9076689879462610255894) (lf 7449944167) (lf 7449944167)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 864788446912544912) (lf 138551351017536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 61028197556239) (lf 2056368) (lf 61028197556239) (lf 61028197556239)) (node (lf 202317522370664) (lf 1108016362028974190) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 97316511015053) (lf 810743601377476654) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524279136309) (lf 9150449838557864919070) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104422856248672278) (lf 7674593206973476683784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1117028512710705334)) (node (node (lf 1269907) (lf 774698305979777040) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 819750798149206062) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 936845489046421518) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449)) (node (node (lf 57727112224777) (lf 11677319208) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 1130538755527983112) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1098975077108449316) (lf 16040911015) (lf 16040911015)) (lf 3342663)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856010252) (lf 123156845821996) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455598217) (lf 1130531059349127182) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1098975077242667046) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 13087653934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 1032270) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 1130534361507938372) (lf 6510223433) (lf 6510223433)) (node (lf 68727329300533) (lf 114362363281476) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1220629) (lf 116561319805012) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780468) (lf 900815587817930792) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608356753915930) (lf 8560226073697495678984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1024123)) (node (node (lf 303139) (lf 7896026197850478526480) (lf 303139) (lf 303139)) (node (lf 12953526449) (lf 7822284278442500816950) (lf 12953526449) (lf 12953526449)) (node (lf 1892547) (lf 7674674278363839266836) (lf 1892547) (lf 1892547)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 100067638165556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1130504672546062372) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 936849889374634040) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401540) (lf 14228414548) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 810734797835272222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 16846258284) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513108) (lf 134153707094086) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10256632915856606773254) (lf 116557896908816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056383) (lf 918839882200645672) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (lf 14093884496544902529086)) (node (node (lf 99517413499013) (lf 963849490866487312) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 112158642389068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 792724803948953622) (lf 6778560549) (lf 6778560549)) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 131404458746023) (lf 117659958689846) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 1130531060959739942) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324271) (lf 1098992670099800144) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 783713206245908618) (lf 810737553727979550) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105015642742935) (lf 6715398556030482104350) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 9076437670186895654920) (lf 134704470204565) (lf 134704470204565)) (lf 113038991888536552793096246)) (node (node (lf 118209782145159) (lf 711647914417700880) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559213) (lf 136347495546920) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 127552744914956) (lf 6510338127) (lf 6510338127)) (lf 3195139)) (node (node (lf 1035927981531652258) (lf 100066161770526) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217785703672605851654) (lf 828747552714588168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 130851950936086) (lf 7986864231) (lf 7986864231)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 9664225296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105564995944592) (lf 123158724870216) (lf 105564995944592) (lf 105564995944592)) (node (lf 100949364644900102929465358) (lf 138004682637422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 114361557975096) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 98966985883700) (lf 9731940489) (lf 9731940489)) (node (lf 35737953542185) (lf 918821190637289502) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804653068487) (lf 828759097586679816) (lf 135804653068487) (lf 135804653068487)) (lf 66528440393785)) (node (node (lf 10551960965571011592206) (lf 7084333429808762830864) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 918829989951537198) (lf 12953575607) (lf 12953575607)) (node (lf 193520556802128) (lf 101164599672846) (lf 193520556802128) (lf 193520556802128)) (lf 3293453)) (node (node (lf 1400875) (lf 13422362664) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 138000521592844) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 8707745998485074772004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p27827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a41f942eb85d60ce417647c9833e1f227f8c1a11fe11e0642787809fe3177402e81d287db0ebc1f64f418342044c16381d3028220f63d4878f907a1e3a161c06f07e10afe1618331057d352603a8f409a8f0534426c5730a111b762c786dd105a21744264b6b9a8e2e541ad8b6a9a8f0d541a8835316e11b261b785631f511b0e6a38d430ce23522328c6c90b2a1b0a326c6510b2619327f7c4a90a9e11b23dbc8450f6d1ee63f087b89fdb176c3054feb8ba6072a7f4c4d90a793f9e04c80b69fcb1a143604fe38d0a173c3604fe187060b927efc5ab00493f767ec8ec09d0b16442c986649d073a04742866d1d053f6e7628ec10cda3b0a77bc24d0e423bda41dc7d510753f6676387031cfd3f5e04c80ba9cbb1c943a946f78a5e0d32379c6f30b3a1bda72dce5b1cba19b472c444f8702113a7eac3ad0a9a153c1ec4fd385a221c43e3c8570f8d3f462f986f09f9f1bc437782e30a0d0b6616c85069f9b026405c4fcb82f202e27e4c4c10d213f1e04c80da9f8b06ac10580249f870b240e94fc1803216b27dfc5e907bf0ea41ef4ed79dae1c0c7494fbd875201841f0484b907a212a7ddc28506993ee637f8e8a939706a42fb85ac8ee73bf43b949919396265c34b899093971a6434d89ca9f6f3bf4419480b9f62202a3f6c7ed10b61dca435c86b10da20327c7c0171f1d324610482649853324414b8c2890831c7c4204fb58b5a1c9c345853c90c317ac309476990c21da440f857890ab2194383876b8ed621527d9c3550e590ef61d383bc9f63216c3f641b9833e06e2396c71f0e593ebe38f83590e593eae3938faa9f5b0e9c2da840507793eae343853c8f930a5c2db803503751e9618487a510b61f2205fc14d0ae6062205ec0bd001a02fa7d4cf9d0af13e9e0b98379019e060a7c6c36d1f191aa635c86a90b593e9639086d10e793e8e1ad86370e613e861aa85450aba3e7e2bd8f9d87263e6e41288270fb9113e104827104d5112e2258515089d3e0e2a085769eeb1c942aa86af0e753dce27b8f3d0f2d3d0e0d3803d0ba20ac40e44e5180920f4a3b0c7750ebf00243b0875e9c5b189421e43f580e60fd270bc57b0e86371e771881c87eb0ebc28185f907e937062e283d09acf171c30a42d78b6e06e2070c1a905ae078a026c0e100a2013402a80531b82371c0278d6704a6038c1d1827c809b014c02680e11f05360e2fe8d7183520782026c5fd035201340f08d7104a60384028804f1ad135c607080511b91038607580e300a60154027804d1e8635c46c18e511c5a061c0704d719e86014c02a804f1eea35c47b98e169f33135c26d853c9efb15d40ce4f759e863df47ba4f97835217c40f04f7d809a038c0c38f7d01c3094c0704f7d9e863df27c7c01d01b53d0e7a180eb00a63e3c7184f95851a0d327c9c55308d13e3e7a18053009e35cc7c78f7387463dca7c8c28505cd3dce07181871ee53e3e7a180531c353e361aa83929f1739fc76087011d911f2e3cf87ca9f130d941b381ca9e8701347a185fd075e054c1fa4f87951e029c5104f8586a63b7a3e6c83d0f993e0e0288dc29f030eb40d3804b00493dfe25f853c9efb01547294f43809a3d0a3c4c85d0f113dee1ae819c9ef31e7c41a4f778ba6012c1ea41dd835207723cfc85d0f3d3dd602a804f1b0909462f78f6e813f05e404f424f84a2093c1a64f738b1606727b8c09d01b50fbe1d783ee9edf0ebc1f84f6581c606727afc3af1ec91e4e7af87929edb194c1354f6b8eda1e623b8c7710f253da62f881e29df306a40f148079df2201a7b3c61f0cc53d962fe83f09ec717ec0f141e5835207927b0c18f13c120164028f5f90da20727aec129025e00927adc55309c53d662fc8f57875e0fd27aacf3f0af53d4e1d785fd07e93d460c689f29e9f06a42fe81e49e9b153c25484648efb213c3be4f4b90da20127a4c6850d7d3d1e2a784649e8b21743f24f4383523d062fe81e2902321b4408476d8eda201a3dac8630f691dc63b8881d0af53cfe778881e9e7b1dac4094f3b93e63ce60c68a788fd31fa440d87a29e6f155c2354f3586be3c62799c17502f2036a798c69906b21cba797c6051e5b06c46fa4f2b8c3e192233ccf230cf1186e10482668c3318642c8861a9e5316742d186629e4f16442c986629e4b19ec791c86b10da20fa421c76d10853c86390856b0cb21cf278fc2ef1e3b0d041374f1b835606b41a64f19841208fa76fc7210cb23b7a78bc4390a793c5639283670c8a1cea789c6050cf53c460318091001a036a787c06b01b53c363b6878301d93c2e780838e8f8b218c3e24f0987620ecc29e4f07850a3c0a782c0c90ada3bb2781c20906c60d32780cef10fb13bfe2e783d69dfb216c3d246699db60e52333c6670b3619a277dc0c91dcd037e06f801501c11f7e43b838f0edf1dbc3ef47c38ede1f0a415c7210ad61d0a3aec75d1056163a77bcef70e853be642288729def21cc3dfc8450f7d3bd61c087508f7721b43dd4ef3897e1392420c6790e622104778c86310c13bbe03180da9dcf1c847734eed82e60dbc1c981831dd71f5c774c86d0f253b9e2b681730cb20df43a181831dcb21d43cdc8270f353b8e436886a9dc30d8c11d4edf86e215ac3a18edd87263b6e435886d0fad3b6624883978abe15ea1cac39706420e522bfc43708c515f62bf85110af9) (ReplayFast.packedGroup 6 0x3fc26cacdbd1f71264e6fc8fb9133a380c3888dba89173e8c24584711326365414d8e049f47263c6cb829b1c1d36f62f6870d205136ee4c789c3060226a26dbc28b0239185e7d18df085db35b4703861710da0bb469e90629b6b154c271853308c90bb6703861710da0bb48314db380ce3d82176ce070c2e21b40b3806905da218c0b78db300ae37f47048e111bd641a46fc4db39b7636d46db8dbd1b6616d402c8082a0d316d4041486d90da01a442d8dfd080a382230bc6171ad9419e18a82ea8c2f40b430b8e0720c7418c832c4711c01418e69f80e7136204246f9506180ce024282fcdf91c12415e0f78dea9c0711cc2388e02a05f137c77f502d80d20fba30bc6171ad934f6034885a8c2f40b40338069010e415c2e281672062381c69f80e702d605bc69e899d0bda1c3430b499d9bf20bac70084711bd640bc4ce502da05a37ca69ecdf9057e34f42388d3f1b2e383c073905e9a7b34f46ca8e031c0a039c239905f8536263a816c03f2059415e703905700d23ee282ec439013d3c7e1c18f1ea0af381c1f78fb8a05f0b1c1648dbca0573ba40c04ffb8bea0fca3f2cfbf0fca40227fac4451f593e967d28fbe9fe7172c1ea4fe98bd63c9c30a4fcf9e523fc27dcce0107fe38227d2c7f70f5a07427d1cdf503de378a7b0c2551e6317dc6b8486d9c020fe46fe48638bfa0fca42dc5ef07e5214e7848fe8909f17ec7e7484988063fca041c5dd01052116029902a90630eb482b482f8592214a413c053205d20961d68ffa90370ea47fa48198dfa3ee216bc19f05ad205e38f8fa2902b159c7d2480183323d820bec17302f9060e0b98182837b067c0de41bb833e06ea1ddc3a7077506160b98184830305cc0c0417f82e605fa0eac1a103a90f861d483e083a306840e8473f8e421cfa3a2c7210e891d0639087408e7b1c8439e47ff8e3e3cc2397c71f0e5d0f8e1d483e28e631c7c39847438e421d0a3f0c70b10311e163f087848ffb209c41247d5904e20023b3c7d50ecd1de63ea87788f63206c3d8476590361d923c8c81b0f211dfe40d877e8ff721143ff47f9908a1fe23d7c8450f5d1e0e42287828f67218c3d9432d90c60cb2341c86d0d05147e436851e886b213c21a4763909e1d8a3adc85b0eb51a0e42486828b1f20c42c747d3905e163a28fc8150a3d1ece40b851e886b1fec21a47b18ffa10d2196c7d30659081e3d982068ec71ec410340098ec600223adc75b00111d963b280088ecf1d9c004450d8e661724286505b8bd2018423883dea0b317d41f6502780b6409a804c06120110bb61d782ec85870ebc1614feb834e3faa7e4c7271f913efe0308fbe817f05d405f4e2d876238b27d3c56d1f4d1f260fa87c89ca30eb47284f89834e3e226e0c3ad1b81038603880e09acf17c46b3411d82ee0472348c7270d21077e0d481de887b0ec421e41cb834e072a0e4c1a7039107160d381c4838f069c0e343d3875a0f4a1ecc3ad07b1189e394862687e70ebc1f94291835a0a42265c3b30995070e0d381c2831305d40c4473b8e4a1cea1eac3ad07a90f461d683d0a06b17e481a485d80da21727a7c0751e9d3dde1d68f769e2b155c78a505788b20f520f0c0250b3e078282ac4bf0a09050e0a18024a0a71d5c357875483a717740d0904503a5090e03381a904a6078211ec23d0666090a828c4151edd413e066813ea09b17e47b7504b80d23dba824c5f51edd3c1e1c18f068f5b1f543d6485183de2142823c43908d13fc62f986ee902707bc7f844f78a3e204c27b408383de1c0404190459f6e182a821c42f1edd078e0d481e303c20b4c127480f90c6203a820c02f010140fe0bd819c9fd33eac29e811909953d8e00e813489bb13747f442e380e206a41718f62877f0e9c1df50118342074a428c1a10bba214242bc365069920662e490109027204c42b8818a07b01bc7ab503b8c4214f281cc0751ea520ee41d8778a03313fc80c503780de3f1a81ac3af00e6140c1f94f4180ba3d02819c55309c9214e0f680530bce1bfc4294e178ac2385a818c5eb0c2940be14d86ff205540b60848090a05707b416487a501051f4643687d106590e761ce827ea0531a1437741258536134c09250278bc211e41ef502580ba179c7a043f1875e17bc20d83f09a9306a46a4485381061a0436fc6df10a61eb27b4c6e905d513ae0d48f6889cf139c29184eaa0471ba428543d7875a0f5a810c3df01a21e043f8501f8a6614b4282501d8682099280dc33304c9185e2108616a00705043f1878b90b61e2a428c2c703a51fd63fa88510dbd020e0d080829f2f044c0a0485d84a63e5a3f2d0030fe91dd63f2885d0eea020222fc45f08aa14f280cc4f90a79405e3998750a02b104c30a48538faa214a416c85d105a163a428c81b10a13f0e2f784130c2f171430b40858b82184a041c5e71f85000604180010109404e1d3802f077d404634287330d7d403e108834ca01b06842f382cd03a5402e2f88612a01306842f481d2a00f09547cb5005809205c27f8c2c70e060a6c3d28ff0844708bc111834ca007206c3d550018b4619927ffc5b10c15143632485a30d7d142e285852b0a193d7e03a8f5e9ffb12fc2844ffb8d0a173c2d64ff79fee050277fc3ad1dfd3fe60208fcc9fef1e3c3f94ff58bca13cc1f04ff39fda015441c80810eef206c3bb42ed8bf2)) (q (ReplayFast.packedGroup 6 0x1aac35d85aca2af15848658dc70af13bde10080cb1ded45562ce85910d89454e21784270bde3d5a77bc37b0cc23bda865c3772195454606484930306453e3c9857ca29b15f4076914b8f0a20a28a4c3e50849451e299852d0a113ad60c1821f8f2615e210dc21f064a086a750cea11a3e0ff475a51459dc64452895c37d2255450e300871a84db17440e5426984da0cec13448178a863d5440b51418c66447a89fc633227b121c88f424d8cc2093289dc38f22733b6c3a041df8bf6077a89bc5450ffd44d6263811c9e5f06c418186051e5e0e7c6fd51338cb644c61be856f0e8519e624c8678a25f17340e347c3849a1f0c23f512d8d16132a895cee503093db60608f6c8f831f0412651298b9a07123e0c79b0f8109260e78248a24f1eec1265125838a17442e6873aa197158486551238a96205a890c4330899447e1b88659223b15ac33c511b8c521cea88cc1d71fc143ce2b390f2a22f0dc43a050f58ad643d2435c3590d421cba057c4bb0da213544358740815702bc05551158ada0df487a511385fe0e3a888c65b0e8502ae0558024a21f0a1415e510d8a5a11a2885c5cb07ad4426785872ea20f3c0439851058cb219e2881c53308d1440609884e48f2f3c8c33a42d186ea15a409e86d5030a0b443e38796a1ff173c1ea50fd8bee077a867c6d30e82433c38250fb9dc61d0a87cc4c3023943de0f48e1c90b31dbc42c50f58cb21d0a879c6d10e8143c611c90ef8b9a0722876c6050cf943ae25f8506a1d301b401250e78cb619e2872c7fd0aed438e059823e8cf319e43a14ff18be63fc2870c37d0e82437e7728182a1bb17e41f64807900e11ea86dc6610e8543663a1880708fd435e1a0823aa1ab12fc27050d38a921a5c39750d18e0e433e3b58870a19b1b6c3a050cb8da61d02864c5f103bd1f0e3e1880890cb1dac43250c78bf2412a3eac7d510cd43162e881c4a1871dac38450c1887a14f285fc5a30c8d42f609b86cb05d142ee2e381c4a17301cc1f750b78f061e6285ac5c7216700f40e34d3d883634f2184d09105320c22758c5c30b8a3ac2858c1170049215e36286bf050a215a000c00101011ef62ee805308da40441418373065a1ef4126504980de4122245c4d3091534fe0368d3ea003167480050af8fae0e4a80ac5c52029427e2e9909ea15b1ddc03f509b808e426a344c689052142ae2e9804b20e142a602283d2a14f174c02583d8a14b00b40404001809a0002851c047056e4212850c2b10391427e02583d6a13b089c1a6502f809240ba418c04510611fb62e287ec9fcf03d47f3509b8b8e426615781c8a1230a6484850978b861c54308509580e60942849c5bf077942462de81baa11f04c415e508d886e189a845c5ef0c291f2e14282e886131f2c18447e987ee1fa20f1c07503c542263b981d0a10f01c483947ed88260f5203ec5e100aa00a423780eb07be1fb403e50858ba207227bcc03907f606ec7bc8feca1070a141c182e8a1031484284507f8b223dba83ec3631e3141ee0988ef2a0f3051c08e5077807a019c83950758b8e071a3f4c5bf03721fa41df50738be2171c838cef91ae2072478381c6a0df174c0e4506988461852813c5d3038d3fd611581c687e301a41f84fad807a070a7a9c06904a1383e034841b0121383601f8421012135b612d80dc88db17740f881d088cf119c292846c9a7f0984798499d933a36e2436c4c90d1a04723f8c5db106a20cc7a28fb11f5a12241ef40cd87460672001cd6d10da3d4c03380cd084205ac0018ff50fe20fdc6fe8e0701ce12747068d971be634fc81380370fde3d1470747f18ca641a2001ce070fe203347a9842110da0fdc6fe80031be541b62bc87b3103d41ae14282b89ea721b40338e071c1219c48344dbd8bf635c2405c2110b591fc643680671ea638023c0c6b70d6a0f62068c80b07bd000e03385f11ae2091402d847120d2409c3f787f11e8a1e0406880930006025469f803b020236f470750699be63d84706506389be0f6282fc59b0c8d413e35b84e09b2b3c9c430486d9ada37ac066886d0842106c1fb8e071c02413c6fe486d819a381c1fb816f02ce37ac6ca847120be37e44368db89b2b059c0b783f700b2417c6fc8e091b723654831506588863eb26cac2c71b29418e70084151bf9413e82d87f70f5a1fcc3c785e9075201640d0816f02ce05ac6fc8db91b2e0b1c01b811303aa413c3b34e0f877a0eec2dc85bb099a382c70782330e2a1432814c5c30bda1c343094ff5883638027f8cf290df13ee62fa8f5690a301744284fa38a9a138a702c6850e163fc2701c54f08c536f621f8443017608cc7054d958b6a020c70881d30df61c0c70786851fe219c47064b838b661c0c30547e580663fd2245c5bb077d0bb619782ee827f17141ea40cd9ada122c81687e502d60bb407f816f00764184700805b0752381c5c18d971bf237ac08981a1058e416c2f487f30fee1e3c3d6813f03aa091c0668e0d0ece40c401b85c51bf92e0e0b38db88fcb1f9403382ed007603fc048499d89e638423f2c16f205a122c0b38d6d1c0e37e46dc90651bd6417c16387e51c0121b616387e48917381c4368d6d05da00ec0b38e0701fe40b47dc85c507ae0f542a990610946122a4c9cb83027a2dd2245ce071f7205bc6fc816b133a365415f84e5091613040cc89930e22) (ReplayFast.packedGroup 6 0x49961fb860a97df0e2c5f752638cb647cc930cee52261497e14082c0a4b30e1c78141df8dd2057417441dd83be3d3c0ee80710a1548e614292311e0e1c9c92c5237819215b485b523586aa1cba88dc13703012fbe55b8bef1c8a48da87ec6cb237939161a98a1e97df391491c87570d620c6c1b28725156e43f41428f07057614a488d8beea1fb0dc45308a07236e1f5c77190f51531391691c87570d620c6c1b28ab701c609f4722828524620aec0d388cb246939165308a07146e0be40e78e150cb643f4722525d8ade27b292dc65b146d49661428f0707061ca48e452578d6e04c415f51c786c6471c15c5253892a494a92ac06b00c605c2929d1e501921e62928c5330a0d493e2b48eeca49b18fc39d524b8d7a472a924c49501d9491e39982bea47348e455a50db8ad6436a922c36f23c9490e91b8ab6a4833524285523f82a20f9c285523d9dca060285ed1bd217a060291dc1ad240d48d691a819c9edb44c47b68bf8a21b14848865239956e0d5491bcedf153148d60ba838502960ba437392338e5208341a6523186c6070435a82baa3e715bc8f9522f86aa42ba0a4c6cb2285050e0a48142a45b018c0484f0d83821ad415f47999e1a1e62915ceeb030148a614087d0a44f0de40c1522582ee0a1c781521581ae4852890c1bf025a0afa3ead1230faa4482559ca07060a2aca911c6bf0579479e2a991e6a15f3ba48575221857e487e81384e6a43b3bac0c151218a9618dc8904ae386da0dbc571521b8c3e08ea90cc36306820a9c11c4d7180e235c21a3c34106660d1c4055217892a03ba90ac0d50049484e22b842aa4230a24348520f85760af402381c6a41b0dac1c9520b8e6248268ef8868a40f0a1c012520586c63c0c78d82890b59480e2a983c123aa13823e0cfa706f21f02900c26723ee09aa8ffc045085d202e78d880b069947f60219074a3f7409c21551f980de10aa8fbc06d1df147d6144834ca3e7031c0c146f58b2a164437a51f1869a3c6c10685aca3df01141ec51ed8d1616b28f5c42f084a01a47ab51e980ce07728f3c3c108c54796064856d03050a96152834ca243029c2449120a3c7083484651e186de060a8efc76f072547761c2834ca3b708343134ff580863fd28ecc13d23af15a40c051d58a66118a8e9c3c123a304c427351cf850a052c17451cd84123b828e5c3c109cd47262d686e703b20b9a8e3c34104811a5634a882ca34708f4120820904f91b9e37186e70b59439e1bd90e6a19f0ddc86747f187f21fc270bc7211c2d45462af9150a30f150426a41e38bfa078a7bcc5bf1ef144461bd9110a1c316cc8d14ef780aa461a6b6c56b1ded1c8e2b790e080fb100403e40fd81fa35b2341c7230d05081e0d182068ec7068c3b14435875610d23d8c3ab0f6146f62b791bca19b0ddc86650938072424a758c5c11d6121ae2a4886aa02b17bc80a448b806e122a7d7c5c70391206e02f881a9daf3c2c7d74e919dae1bf43808e90a0c7173c8315183875e460a813c04b204d218e03a88629fd7012c7f551c186fa3ba477191c0a38b44548e1cdc71db147062b791bd03021b2c09b8508a37f150c24c857aa20b15842489104a37b0df43a050cd8ace43328ddc5f909f20fca8dcc5610af1302e35b84e49813302c604853c9ee73dcc0c051b785f20e5285bc183216e03ba8dac5630e4215ec70b881d0ca63ba422780c1030546ce2bc91b19b8e1d028d7c5210a56440635b9100a35b052c1c282e4a1d3099c135809921d146ae1aa90d288bb114c22e853c9ff303d47fc446d80a611b2831c04920c546a62fd8ef8a157019c2fd90aaa32b05dc0bc9194a34f187c8d2c5f50cc5468e2ec86fd0c1546860058f6e97df32f463a822d0b9a0cd41a18bef057a07128cfc5750ea941161e0842e83a341140e8519d88ae191a8cdc1670a113e960308fa4837300e42df81b89f83006c7e0519981ea3f1a7d2c5e91f49465e32380b50c9146560d38043004946462da83bc9eab3d543984c8b989e07b46334c5d8086464261ccc4f187207a45ed4c538e6630f61cf8750986b1c443094bef808e44ba5efc04b225d2f5e61e8bef17ae07bc5ef4bd3986a2f4c5eb81e717bd30f662e8c8a986b30f40f981ed186930f662981e91879322e64581f118a531760fc81ed18b9464e2f8917ca323173411b81c6932710940484479848e11e44c98ae080b711e402d518f807a44ba845c5c1211546360bb81790b4a169c012512f845a44ba850c5d12141462e02284591f9546261a3833502f202e405e80430475461e1fe83dea30b00ec048518382ee05e40d480750049460612d80de9b0707a403f4c1da1420724602c2af09c92fe62b7818297c701d46c14bcf84321ede3db87da97972f3c5e580e501ce2f8a5e5cbcb01d230125e7cbcf17f203ac60e517f82ea06728bec5c10c2945ee2f48f40a2df172c01f841f22dd45e618a81530dd20ba28bbc15302e1328665083fd192d09b6023826ca2eb17ac33150218be63d9a02dc05b204100060148000a2e701541f051718c3e272a7efc17702f216a47ef516f88ae0f528b6c2c9164d3ad62b18eb4a2d701447cb516986de0e428b3c5fd00ea42aa8b2c5cb0b9213828b1c5730dd2057428451618e52189429e413382661adc273515f897e138a136c2b704d94576107826aa2b70eb41d88462a2b3))) (q (q (ReplayFast.packedGroup 6 0x37cc70d81e91a0d4e6e2ab8462a7330a1c1a2828924f14e5e3818848a72b158c3b8817ea16717348595079850e41e210fc563043e05fa9c9c36f07254e462a2854315214e3e1b182bca71b0afc15e8363038d47c61b191f0954f15142a08aa6a6e33acc76084031a3948762e583d0a3df172c8f74af786720cbc1604acd95ee4dc456682fb1581389e1a98355144537b60348de5807a0242689c563043e0602677c0a713c933ae1b7921c855b00f491642a5855a0a92673ccef1a2633ac0f581f719cd344e67781f903de339a675cceb03e23792677ccef1a26079c0f98ce69a27389c0f48d1299df37ec6f681ed19dd4e2e0c38170a7134e249c581eb03ee33e29c5cced03e237aa9c4ce091a4e07a471a53878b9e1afa9c2c34106660b0270ed3851c2a38740fc8cf2a70b4e1468481ef19fd4e160f881ed1c854e0e0b782bea7030a1c093811ca6ff053428352079e36481c1a6537d9e020e529bdc2fd1d154a062ce85910d7d46ae0d381ad235548261aa9209246946ae2d5859925013c2e8d583551e154de66a282171be54dde2b1836f26eb15ec9b9c79303054dc618282f915e14dbe1bc8eb495ef2b0c57b82fd15d94db670d82c71b914dae15e868524474aa491153698ffa15f29b3c017001604d2359c6a50d654d961b887df21e54d8e0a781d705d54d861a682d304c94d7e263868ca6bb0d5477653378ba21b0206cd33701b216b20f2c07103c9037600680dca6b705bc87b5359801a002c06d51ed9e1247b429e40d99f82008406c535785220d329aac42b09691a363468290a6a705cc4f653518aaa13829a7c5c90d8d4d363ef90cca6971adc847483d907a07529a4c3511dbd4aee0f58d1ea3e70ddc95d4f6b86f647ca244cf6b09114d1e2b98ffca6070e0c981534586a20e4a9a1c3550e614d0637084c50a093ed6263811d068a14f2151c5f91f690a563ca87c5054508663da832d052a086299fcfab0d8d4cf61b3834ca677173432353398b9e215a99bc01f0032036299ac5c908d51a3e34784c705214cce1b3864525ee3c52964c371259113262648690a663007400780b89edb3ba47718f6ca65f1304272532d86a24c9295dc56725754cae0a5855702ea15cc25f8ffd0dda14f421b86a897831abc78a44898866122423f4b8ba4b62f045c55329807602e2993c28b05d14c2698487d6a64b0dc4991c30107214c8624a847aa6373ba47718bf92262030498d531f88ba138298ec33325894c6e329826ea63318a4349873aa62f196439e53158d0a1bc2989c5ef0b59037600580dca53b0e1494e53119e4e0722987c28b06994c360218faea61705ac21753099dd22fe2983c1f71c854c1601e81c8a6073ba477190bd06823db2980c6e902a63da45f1850a9e27210c78952ff896a381a97ec62921d93db61be8f6ca3b30dd48ec52fb86ee43d2837c04b20dd4be62e186c08d671acc2d652f7847e08ec0219084a5eb007c00880b8a5e70ecc1d684e0a5e31ac42ab920ea54b010c02082b89afb4a943eb4d4b9a96343c0728d7ca5df0dc487a52ed86a60862975c5f70cc54ba689c8394a5cf3f1c03780630851483e1b2920f0e754b966c38d5501ca3472971c2bd008e0aea05dc015001602ea970c021002602da96fc56f06fa060296ec3650d7a155439d52db807641825fcc37d17f1249e2a9846b0a6613a248cc9270cb2246296cd2c1007a0ae296bc3f721254b561f2842ca5a70dac1c652d18b8e170c15f52cf8ca6030413452cd897e3d6e1e08f5aa597172432452c98fbe1d0a963c1ab0352099a86fd13106fa15bc86f52c584d6099c0368fc6a58707dc67f52c185724aa40e352bf80c63f1a95ecf27038d2fbe2e6864882b7056c5f752bb8db61d128e4c2850d6a1a9c8e4500f8e52403a95cc63118f9056e0c6815aa23b196424a911ca56f12fc2a983c109c14ad606484950f324ac20adc9ed156e3bec54c415582b6055401252b3a50601c413252b186ea47928fac72723e94abe0208043057d4a0e13582650bee3be27bfc5531efd336e9418cdb01ca03a46a152ad898e14f2955c3530725077e1c281dea17b15bc1be8ee91dc642f2954c2b90ba20af28eec28523b94a661009298a41f0aec2e6920ea54f01dc07752a59dc646f2951c37107254a862b98188849b0dec065824ca53f154c231529d8ae605740c4529b8bf21bc294cc65d0f8133ee2fd86f08ec31d840404cf583ea3872673ccf519ce07d467d52978a6a149c2714cdd81d63372947c6d509763dce2b48f72a1ef4a3c6fa90f71a114a3e94781f103ee378a86cc56b21b142de1ba90b6a52b018c0338264a527053c88c529186820aa411d528f99d207ac679528d8b3e1694331528b98ea0d32944c5f70cc949ce2f692730de146a628580672351484626286e10d4e4842943c7150e9d49860b3850aa47b0df42b7923d2261485e06492169aef0df49304d35850a0b9266dccdb1a6a03ac6bb528597ba31a40fc8c7aa507336c66a80e71a094a0635f82baa4ff31a462881ed17b949f63698722a4f7063406f5279899614f293bc56906fa433409e923ca4c70de4931527586f643ca939c5950c252f0632e8bc0a4e30a9c1a64bef97de29ca937c03b047149b663a8f06a4c30824132861b0182194c9308bf8a4d717c41334dbd80ce36f2934c26b04ca17dc933c0671df1) (ReplayFast.packedGroup 6 0x467401e80871f5e41bc18394251949040e081810d047d0c1e8ce808720de00f47d7830707f632ea183d4251935021e8ce83f7010e31dca1394391eed021e8ce8307010e32942878c6e810f50d4032919d185e019c62b80631836021c297833f068a30140c482f103de0b1c17289671582032459c4307a86a0a4c19f80630a5e01940c480670e4a0d1423c8c0505e20b9462d8c33058e07bc42887a516762cf456087a90e020df43e691bd060e21dc1aa91de980b46741fb85270a6a5094644909f1e86301223cc4791976143ea1a808700ce018c1fb8349067e171c818826f096a066413e4479a86a0cfc031852f00ca0624033919d06920d1429a8265287631ec2f685eb05de143c63f8c1718a211e4616543ba86a006c3948727034e16b42e38cbaa86b00f41fb809102160fdc01e8091233a14e42938535284e409c8378f77213e02cc88084690c3218a48b7cca319760ffc8b754279932328c1fc8caca33b0fdc29c8527286a46745f68ded287631dc8c7810d020211a47bb9426a87b07242e6823ea87737b48208c9b1eee31ec08694398a72149c5ef93ff08d14676a19943508164672a1bd3131985467664c941d0bea33042e9866d233a2f7c65f5435a86610241fb840517da37b4656810d18ed50ce65d9041834e171c5fd405180a24102667c663199d50c62e68c7ca79b1ca439383af27994676394872518fa4674639542f8e4e17ec377529b8e4e4a6a99bc3fb09154c4e393872505624cda895c58b19593f5e2b7912a97f71ca439383af262503de021822b01ee3f5a3bac775202521262d88848805700a40158bfaa85b11241de4bef8e521c941168beea0831024820542b9976100c5f6542997da328c1fe8c98a84f32642028caca84b328c1fd8c988cd71ca42fa866aa8471c04644542198fe19c4639541f8bea31faa0ec7290e4e069c1d685d30b59506e2c5874ea2df32fc8b78caca833427c25490a69bcb019c6f254178b9e4592a0ac4990c5e3d52a09c5b507f63fb2a08c5dd0c15503e3868fe4a7730dc42a293b8a81b196c70b540b86de158c7cf5299819e4a62a04c35b0c623d52a03c5630a8a4dd2a02c7110c314b4e17d92d2a8070d0c19e82e48f4b1e948045401886e11a26c1c02d1b054ffe1159026a3fb08ac8fe4fbd8bd23ef25aac49f092e2d529fece071d0e367e14e8d9ea7f700e40de513986e2159c89c93a4a7f315848729116a7ef079c67b45258a66149427053f58ae243aa9f9c16b09cd4fc69e79184a1f7158487d53ef8aa613824d7c49f094a26ba9f6c6e91a914fae087810508cd3b5e1a886311dad45962a68ef2a0774594323872920754c269848394a77b181417e8708a7730d548dc91b3103e20a4778876f246a1bfc1c8524b850a0c3c847485590aa48d2883c3550c62441c955484d8d6246c20a4c51127724ef42a0893f27c2213449b894906e2492c4a286af1e2a24bc1a993eb05e24fb431483930fae1f6c7718843222e052433e53eda7d64ef42a0893f109a24dc96e893305fe24b29f5d3bd2772150449f924b128a1abc78a892f109a24dc1a9894906e20e3c3eb8ee321ea24f2992c35126491f7e1b887df21e9492e426893724964c5e1ca83051259492e9f093e8a2374fa4955484d92924ef42a0893f0e92251498b84bf24961b2c3698935223624ac0ae884ca2374c5c49e865924961b2c9f085110a2a4454439876d08f60f6c88d850aa497492c790893ca49721d43fe924aa62f4ef43a4894527c214444a086d1127a4f8c98b53e9a6d21f729f3c30127854f962f783eca64b15f47cd9324a7c7371c2be513b86e244ea9f0c49112794d961a8830126c94c8e31c908ca5b718fc35c873aa1e70df487952c786a24c8a925c93d092215f288dc8750f360df42b0911a9c9f15742bc418586fa0612725ce4f0812100c72551b58262492a629c71718a543a608092daa1b70dec86d44c9851e13223dec1f10f7942c61be91b4a09f4b1c87440af8ace02ba7aac5451ea92dce1bb8b729cc31584730857882671adc9798133209e42c42734b3396862ccc93b8ac296ef0dc41b6836b16ed4f7e9d4937127bb345c2028d26a7b70d6c39753d982a6408a90fc1310d6e487c92b53d78ac2158c5675123a246285292bc31b24ad07860d481e0a0f3049c83c53d59a0a07a470c53b38b8a4eca9e9c5cf07b14dbe063936ea7a315842b1895ea44f031c91353cf802a002c05b53cd8bfa16b29e5c04507a947be23091ee85c70b8c28253c983ee07a47194e558426189a727ce4f07fa39529d5ce631a0e07e47204d03a752345c9d58d269a03342468083fb1a0546c61b2873aa1cb439443a50fba36215ea730d0fb103920be71f8d051c3239844178e5ea78f0ce419782baa78b15841b88f9ea78715f49e0cf9b07294ebe0d393aea77f0dc470b52afa55e3f329dec545128d48061a082852401435e05c81bf21ae4a929ddc4c302c14ee62a1893aa76f102474f51dd82ea47729dad09f0456119a9d9c04507ad4ec61b181bf22424a4415c53a9a7523a941fe8eb8a75f06ac11d53ada752345c9d5c3fb1a354ea620184091d394e9e7208d0703e637ca9d2c355254541e62639078a747170c2e382baa74317141eb4bb58da61b6c5da539f8a8615045444a5f8da6297a948c363252145661b291590e7546ce2b091b2a73b)) (q (ReplayFast.packedGroup 6 0x50cc0288055194503ee0288ca280ab015466087292349015602a8cac80b71c9c392805a815f1c4c94d40558cda014402a8ca717de31ba041d1751951015682081030e52469402a8bef197d01560d38055010650c49e6408398a207c42568419021637b202acc6b00aa16d41d780870e5214e41a5852f0a4e069c63f8c7d0bae173430582a3190e03eca114055810e20d47a28c7d18ba2ffc0199191087e0ee2028c0af0e5204cc8ba813319320154221844500a211e41dc8cc7181e020c7938ff481070eec1ef405582663264028847900aa31ec1dc8cc7010603e612d866681071a5462f85b9010e307c793905b1fea1fbc6068f450105015609984750d2a014423c83b900aa0f6c043867318c207c45f980f9076e308223ac05108f20ee43398c7c87bf1ca41a4833f0cc6199c2fb8264877734fc5ff8c510086015402883db03e22f7403180f313250ede23883b6826733040288479193204cc1dd8c9918ba014423c82af07be11be2228bfe87bf11bc028847907b6021c1db43bb80a211e464c813308de3264028847907b6021c65f8443076f10945dd413388de1ca439381a70b8e0edc2d6890b0886111439487250c8e04ca1dbc5c708de021c39487270e4a17c4323866f18c23efc3f78c7d1e8a3fd46078033088a0eec5dd83bd0c1a13342dd86bf19a10abe39487250b9a08b432740f9807a018c07c899280ab014402a84790e521c941578c9d0b9a193c1168c6a855f014402a8c95055e19cc64d42af8b8e014402a8c950e521c9c0d3866f193e17ac94685ac80ab014423c83a9010e1ca43938725034e015401b82af0b720edc2e380af08862d145ac88eb11d22d6c1de85ad0fc6175430685eb0bda2d5c337862b19a61b343ae43b7855e015408f805108f2149c3928535076e174427483df0ce632d42698b650c5e2d421efccaf1996110c2698b50876f0abc2dc8055006e014423c83a9010e1ca43938725034e0edc657844316b223ac4748b5b077a18ac2d687e30cde175477e8cc90eba272c2f98c5f199a1b6480443b7855e19cc2ed82af0b72014423c83a9010e1ca43938725034e0edc7fa8c070cda11240418cb316b223ac4748b5b0fc63d1431585ad106a1d742f994130d9a32da1dbc05118e50abe0288cad00a211e415785d10e521c943238cbe855f015408f929700a211e41ed8087076e0b642698b47084a0abc1dcc7290e4a4cea1dbc445140101562938535184e428c270805485b3334462e8c1280ab0154057c0511959020e019942c80ab309c0578443088a020c02a42af8b8e04ce0998c0e8107011c2e3808318ba04ce7fa8c7c8107303c8978bfe80ab111422190a3010e020c0998b47076e0ee40b582af1802304c6068bcd0e060154a0988390fe242b2157d0a318ba323c6638cd1272e2fca099c05107b61092041d0a300a20f6c043872507be0abc2e6808319a102be613805108f22d4402884790e4a2d642a48b5b11d6021c5a283db0e521c9c297833f068a14d40d384250b8e426c2d685f10c1a17b41738b570a0a2cdc34b8b5306ee02ba041c4250df9016e2e890a305624a5c3634051810e020c02d82d902663264644805103f207bc5f68c5b18ee2fbc6d98cbf0cda3302028cc89178e16cc2ed871d170620d441988391e8a3ec43bb933700a2309c0b58bec860f11d428f40518bb600bc809805122e63bdc1de84bb0aca10cc2a384f685b3020c6628cc30ba21c2c183405b8106016c1ed80870e4e14bc29a8cbb193233142ed87a519861c4c2458c2707be164437782d90de1122e1ed87270a6a14bc4278c5b00c2122c3f18efd1f623efc7de84ed1f9e1bcc66082c50cba07523d2c70f26251bf65a58b470d422caa041cc9901061a7639283a10b161d5207dc6fb0dfa50da041c13301f633042da80870e52322404192eb18b5020e03080828d2b1ca412a9288895b30145f943df808e4262099c05b1975040e6638bef18f503f61d1875481f7016c65d866d197e2fbc63b405b8e521c9c29381a70b8e040c02a805b01fa12ac3d284ad0c1a16b47e0802100263ebc09980fb0e2a330a07dc7290cc633040d387270b5a17841d480870e4a03ec32c865507be246c48988790fde1a7434a44ad80b603f4256888b8e4a1d3a444c5f105cd03f663b80fd0e4a506a183c7270e4a428c94b86be81fb0c1c5f7805b0206171c39487270e4a069c30685ad1f82004c0e38faf045603ec58f8911111222d401087250c5e23bc18d80fd182230047b081ed17f903f622480e5193e03f460c4889911618bc44449118e52333a07dc725122203ec4944b1f8cb21c94485891b01f718bc65f405b8206016c07d8b1f060e12c258fc5c7206201dc0438349067e18646b38267163e1c6493f4b1f969a196c58f40fb8b8e40c4660405b81f6043c071810717fe171c81880870c2a359c2ea8c7f18a2305c04a824700b5040e081810b0206108c59d4103820630165f78bdc82072fb421190b502062cee258830718ed040e1a4833702051e9639487250c8d0c1e29c852717de47f42354087810e46741fb8307213e50a223cc5390a4e119462e8462860f11e4183804702623eba287c50f194511e618383f708f21862287cbed080232b223cc087233a11e4837942888f3149c29a8c0a860f0c1c043919d28563292183c087233a2fb42018ca2810f) (ReplayFast.packedGroup 6 0x23d4319890e90b3000411d485586fa3982425c00106920cdc138823a8f331e640c1484984e212ba41bc5a50b2e0ec41d692e108ca119c2ab86488ff7167c2cb83af075a184c21247f186aa3ea23f5c89b2812234a3e0c5450f811f9e2a088c08fcb12644d747cf8ff6208a3e6c3010d321b2c42a47c186aa502a3d2cf9b07211e861b683928efb12142bd4779818e23823aec00120e11bf61c291ce8dbb1adc8e844e9826213a2351c201019e1f02335cf0122d1195e42c87088baf0d742eb44e9875a0ecc35e855509d1193e34b862b86aa44222ebc285061a0af2256c37b1cc111d623a88ad0212232c0ca818d0b02151446d84ad110222442bd837d103a3ba48f288bc8bab217c43545bd914e236c86688c48b77207c778886a8b6b0bfc1ca4583895a15ea2c0c5610ac6238a26dc109119511d61c5872b02121d52196c49b0af504262cf810909b6165c3a38612821b09c479a4109821a22c4196858b075e0eb4213858b0b4a167c3318109121e246c49484870cb232cc6588474821316942cb86470b3e198c2c0810911b622f445a86590c5e39ca2c0c18f1122220427bc8db1df622f2196c58b065a165c2d28649075a153c1d88465046631d4059859f0cc6236c44088bd092a1964659847489b70eb41d784d70b16109226bc10d1161134e2b8850489a318bc31888f287770eec72944cf8ae2141a085c10b096912be1c08c90830b13cc69d410d8026006c1fb818501220ebc08681091ca50436009801b07ee061404883ad099e12bc0868e6307f63932267c3f70b2e167c30a44af895e3a7c1fd8ec0895f0ffc1fc8ea4830b0fdc2cf8597075e0eb40c28615275111e69b48866874f39341fe8e52874b00b484885bd05321e8442586a2834b1abc1d3418587ee167c1d783ad030a4eb484b8d26830b0ebc68d8185074a0f740d28479122506961fb84db034a12ba1d3c3ad07664d421d2cd2d09ae134c67083f70b2e167c1d683af275a349c30881850e2234bc1d78d1b09e6058c6714185830a248c2d2859f122a198c27b41858b02165c2cf83f7075a0ebc9d68d270c221bec26d84831a5a346c5f38beb09ae06942d283b30b0610fc1d38d2f0a0a142c2ad8573026e198c6958919030a244c32c891e830b1a042f285bb099e13441d2818510f61b7432b891c830b0e9432c86551f0621e4470858f103a3ba428f8185012e1ec21d3c3ad075e4eb469383f70b2e167c1d3458387ee12ba2c0c5970b3e0fdc1d683af275a349c30885a5076611e427085210aaa191c69485810e2214122c0c90d0c5e248226bc3ad1a2d06961d683af2852135c0d284da89ef196469544db875e0eb426d8d171a360fe468e44db875e0eb426d8401080e3a7226dc3af075a3a7c1fe8eb289af0ebc1d68ca117d112b624888bc865b153c8ad41a587620ecc2c385830a79068e0d181a50659122e0648bf888f3154c97944758b0a1624784447389221264485446f8ae64dfa1efc03b23fd0eee73584f31b910ee630f862304d50ede2c8859b0c950e9e388861080f7039403d407f809e03a4205807e8617392c68042d98d7a492a157c35b0c621514398425b89c643fc27241338e062cba081c703061104067bb80b3204d03ee72c81f51c7d03de21085c5206102ee22b85c907a2136c26b873320761604257408780720efa028c5f9104900ce02580012306459a000c00100a232b2015c15b12d900062c58001006641bc01586b7111500ae019906f00020ac464490a30e4e0cdc3928345213e429c911841f083a104422c84570df62fb465d8ca3197e00ac0fc884880031a7401980bb213e107465d80330176427c20f8bed010e00cca0e80bb283232240fc80f70baa41bc14987250eaa0e2c18587cf0f9a1ddc41b800117063ffc16c40f78e06330a05dc03320de0cdc1a2908e81070f94282405ba8463312028cc770066120ca1c90a720de0cdc392834500a20e8c9a5875080ab141c37940518066174c02585270a6a3072019c0fb00a24104019807700aa120c2178f5e80a3015402880fb2082016c3398c7a80b7014407d9041006601dc02a848308f2021c0d380831936317c01785b90886068402983bd0fc61fac3bc80bb00fe07b4646805b1996040c66481010bc603da081c3af0e521c9c2fa8f270b59040660f8c5f06920cfc664826f048e11cc5be40f7993616e41d3848300de03dc664861d0eba1a0466685f9208503de12d866a817703ec820803300aa120c23c80e901d6307c07b8c0c8107040c028ccbf00a20154241847918ba0abc2378055090611e41dd4051806601dc07d904100aa120c21780fb208200cc02a848308f2021c5a28051055e331c0f88f5f18c1014607d90410066069c63d8c7d03e217349e68c5080670144019904118de00cc028904100aa120c23c8729055e329c337808280670154241805102662f84652803d077202ec60180330212264a019c051076e329c01e80630066306a05dc3b9007a01542418479020208ac05d8992806701540288c93088600cc3f280e7012a1f9c3be80a90cde085495e8ca88773014463743b780a201542418479055e31ba099c133076e0ee465f83af00aa120c23c87290e4e069c2e682af283e16b21ddc2af18d50ee63388054876f04cc02a848308f2331c1578c7a8547059c08e41339976040e339805581f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc7af8601194650ac8b7866d0d2a330205dcf5f284901fe0b28059037601fc236887b18b6322416b8bed00020d2429c834b066e14bc29383450a6a10246218cc31932173c81780bb10620ae46138cbf0482302414b821716250b5e5f68001068a0cdc34982bb0376100c6218ca3005a0e7c84882d70f3a40d477e8851186511b60b2805913fe06ee000846d037630fa236c00103ea07bc61b429b8bba3d0202ac52f0a6a015203fc07f18ed015694d805480ff059402c829b02ce01fa19fc70b0ca23f8c271407f916206ec39487251912316c61988510f4e3d143cf87c9184e40bc64c8039037208549658cbf20ca01fa14dc16700b2059414d860100d21c941d18751209a1c6a14dc059067e0d1417281650c021c9c29787250a6a141c1d187510eaa1c6c37c85f3225619c466041bb83ea07ac62a416580b232ec14d86190e2a05940b581ba873f322414c8cc285cf48b40014165997631dc14d86190e22016438a8165068a000419b82bb11620b5e1a2833f05ce322462d82d7198905960008345066e0aec1a48539067e149c39285f121d2499c8c9861504820ba42e2816508d606ec65f839f0c6218bc5b6439f973218cc5b8429b85362fb216bc1e722d90a6e65d8c7700b2186438a829b090622c416b850f080e405464c42d780020d1419b82bb1912330c0f987e685371c9403fc07f195908160cc874e83a700046348c3b0532320a0e8c71525f106ee00081bb187e312c14d8c22837730a414c829d184903f60008c3b17fe085c63e40af8be2499a03fc58b01f9016634e80010bb201642db85b103a230ec6298c4680b3199442f881100b216cc2ec883703a6220402982c5000201fc0dd883310723ec43bb80af214a3132057c05300021c4c05786f309da3ef48528c4083771c94a0886fb0ea20e7ca10407f8bb2217c40880590b66199441b81d3110201fc41a94110da62d3203fc2050376176442f881100b222042ee81a10f3e01fc416420590be16cc2ec8665106e239a0ddc85f0b661764332883703a61b645a6407f90be204402c85b30bb2199441b81d311022d342ee80010e3a1b4c305883310723bf43bb846d0cbe08146598c49179200b40dd82d700fe0d5c3de488198b219c46314837800207c40fb8c3683a719942ec85b31022217c02c80010e4a20dc63f8c4918c60e7c2db805303a61bec3a848378cca17642d988370bb2217c3388c58906f000402988370ce2381a41bc7250b6e074c33886fb187a31ca332c16f0bb2204442f805917ca19c45fa45d99022220c408885f0002311462f81e913fe16ce408888080b331dc392839f0ea21bec38b871302de03e402c41d1800216dc2d98c4a80b3000402c850f0cce091441b889117c22f945ea8bd117b211c40f58fa480b3000439485f50cca0914440883711222fdc5ea8bd117b217642db805903d60742448c8910b6e00b40fb889b1066225c77e846d18b1226ea08860b0bb2319244bc83310723bf43bb846d00fe3052448c001186e312c62681f108da3edc8704837800231146578c5f199a307c2f3805917e207a407488369103220465d488382de2fc2440c16f10f72fb42058cac90bf217c34ac69518ed217e4088cad198219c465d4837a112360a408c7190c311f9e14c8b2a8ef31644377439789260e5a2decf8d1dd63daa2d4c4a51f3d160e1a08333057111260d8821a888f004c2e69170888b11142238d5508863542223c44708923a7a222cec31ac2111475345818c66287a274ca991dce2ada191c3230721134686d8ee51f4d0ebe1a8940a834b0c3c8414109860a0e52009c10900261d5c08488cb075e06943f343af89a2207408488cb075e16042c144db86a23ea2268c5a911b63b8c97788bc88eb0d44889446f86e24aaa1d7c3af09b50ece1b88fa8875f0ebc0ba85a911b60ecc46793b911a61c942aa8f090ae623149b284e911450ece1d781a588ea069446943af8b52063c1d788db06e2232c26887e7237246cc40e88290d963b8c3b788c50b7a1de41c2814b119e0c543e5934511450ebe1d783b308dd1fee1c2814b061e1f2a3bcc6d1222d0c1e2b38721097615042bb881d1dc620443a0873d09ea0ca418345a9802622b22d2c4a52785167e1b885610a8a1fc22cbc4a50af911ce104827304d50eb61aa86c880270654009888083c30dfc23940d9861a3e42011c56122210086252801b86f65032009c0230036004c01080d90ff6078206cc3a3031a4a341d68815113e167c2d285a90b2e4a341d6881501b220dc6bd88830ef120de32e88bc902b0e04138861a8ff70eb4946801b0042229c22747eb8ac20cb227bd0e52195135e6e3881488e70c343e543b187460e846fa8d0903e6390a1d6c199119606540c683ad029213dc44843ad91b606644658473090606543f5818d09ae4b841d883ad0ac215ec4118843112e233c44d90ed0c523cdc42f47eb8e921faa30bc61710f6079c67a47eb833211cc24188cb11b615843f544d79122158c3f544d18ac215744914473832a20dc26b85a50b2e192c23987fb09a23b0a3fdc7490ff511ce0cc8473119522d61bd866101964362458c0011885229e0c680da910b1da4398485986922162441c883110a032446e4883819e032c441488ba7aa381a43dce1503d6390a43cc3771c2d219e1b792aa90bf18cc45a44d189a2) (ReplayFast.packedGroup 6 0x41e1c0835d0326034c11b82bf041247d42e480fd01ea041c165818d2331041e04c8237057e172439982090c3e465c92a866481eb09ac28782648057034c0c9802b01ea08dc92340f5870200ac06980fd1e0e3c0c1048ee12522010c78a8195020100ae104812b1dc2070401582b70e9a065407a402b841204ac06980fd070248941ae8f1b0056066c07a80ff020e087c055419b81a608247708043070203f4783835d0336162c08080ad0cca4a5410fc463085904067e680ef910a4a0a015c20902563b84069802b020203ba07ac15b128500ae104812b1dc2034c07e8381244a010c2978199043e03d4824922d0055087e1c0820901fa3c1c0cc82652506019c03a830b14fd00ae015821f095e12d43038ea08257034c1c0820906ba47d407e8193244a08dc15f85c9025602b405a846108b618f4332852f0b624a54231850f0bd610a430b93df13fd04ae0c980d3046e0afc2e483810c8e0ee407a80ef81de06640ad40ef8332250a069c0fd1e0e0e04104835d23ea3c6c83e82390b9a0ec4077812b01a50b4609e8934843f056c257848d138104ae0df85cd070241cc40a861f0bd616c2077c07b1a922052069c38101fa3c0c1ae820904720aa483e80ef0e3604ac0b3850b01a503be1c09021102a17ec90040d387020d741048239037e03f478183b10d2a3c1c94180d303323c6c91285b301820a040778345043e00ac4e789a105a2273210fc149043d0b4617e82d0843f149c29484df043e04f44b345299346270c09e84912729149e2b189bf133e3b641ba9372868b252c4ad89530c0a4dea077c19902b612941c0835d01fa3c1c83e820907624a0c11c81bf018204ac03b819902b603bc78d92250b6627bc1c0835d01fa3c1c781907d04120ec49418239037e1a54069819905523f7425986450e9d03be2b184a5068a42dc3148ee7167a03bc3c2884721da298a1a2c34516722eac26fc6051cc50d162b190b6840b124c24d8a86825703f41c0835d1e36082411c81bf244a3c1c1d892830b663c0c34a80d3055241f42e6820523ee35242fd8345085a4eac09544af82b626ca095c34501821c6c257812b07aa4f7a257cb4d166a2b1493e8b48840b03f41c0835d1e36082411c81bf244a3c1c1d892830b663c0c34a80d3055241f42e691f5102a01ec8108345025610b483e838106ba205430f86531c3a082411c85cd0c8e1d2c10243b186ba08241c091f503260b2c92a8446840b08146bb8a0c868b162c259921309690b2e227806d10290ade80588611029064e10480fd06ba0e040c992192515064e07e8381244a08241ae80410a5e064c77081c1054e0adc1a6852708c60d1481883f710c21bec388816318ce31b46428c811856179434082cb0db10d161c0820903263b841ae80fd054e0d342938463068a02cc94a83b10b16462c9aa446380de01d413243b18412064c770835d070203f4153834d0a4e14a41a2853b08c64a540e08041085a04c41eb4345870208240c98ee106ba03f4153834d02f2065486b419381fa31d478383810412064c2c886431ff2099477c819511090aae1d882ab03ea4b0a155cce903f237c2102cac5158e2b3c5608acb16aa150c43c4193870203f463a8f03055608241ae91f500824894297861f0b620b5c2f985eb095e03d47e6812b8c8a1c6c10240fd86ba0d14392872706921ca4000805905760ae407e88590472172409586bf23de1c54323845b261504ae1ae834500020ae41c0834901fa08e495282bb10b2172402c87290e4e1c9435b84df025614bc16b874f0326162c35a888d1aee235a35ac1b900f617ac21240fd83320d741a2800105720aec39483490e4e1c941c080fd00fe09ac13282d70d6a1d3a07ec34506ba000415d82b90e521c9494392cb01fa27d40b592849123185c4724885802a002c05c48838dba3ddc92b4881850a446243dc13122c9217e142830f0579213e38f85490f6520e62b2848f07ba1202108c211264518de31b880a906f3bac7d348358b863d22419c48b0f271e4c1cb4831a29603ba40dc55d0f39055e26381570a1120462b1922690170d5490547698ac215043b4886a888f08242234473841211cc139844784ca3c642238238846b3ba47d34229845208d41a647f585960b1c71042c99b960b246df47e7811a022401247bd80de0fba03dc61f0bea06e2014c04f005201ea3cec5410af11c761a28725066e000415c86c68dcf15c482a46d9903613cc3fa46b3808a47bc1ec86a98b9e1cea009c01323e11a7600991588d2b004c91d46658026481a32fc0130d65055600981548c17004c99541438026050a2ecc013239116ce00992148b63004c90245ad8026202a1a3c013068d14e600992388a5f004c827452780264652287c01322e111b600986e68807004c7ae40ab802602aa1cfc0131f890b5e00989ca8377004c35441b9802616b2012c013004905967b7859b087902ee0349050810f15142b0888480ff01047f3405b807e0f4a02cc087017601fc0b2805900020cdc1a28c43191216dc0fa81bb1946016c7f688350f3e1f24613902f05760e7c5954087817601fc0b2805919323d7c0008c43191207d42db87270e4a328c02d8f791fda0a4c1cf88351e8a1e7c04390930372133436385c90c6632fa02dc7270a5e14d437d884f00b506ee7af807e817701fc0b280bb02ca)) (q (ReplayFast.packedGroup 6 0x231408286370356069c1a781d1071e0902466c54b1015232e7cd8396918f158c4604193819215b40c948c5918a0e8c45448c590fa0602461c545072d2306252940890fb004443e48bf8352069c2d848bd897e3ff49f685069173409c02384e685c7352417148b38aae1cea16fc067007a17443ae42db85be0b6c1a6475b8226015c3ad48b1851644d2146c6e3051a0ba23bac31d06261bca017c02f0ee922b61ad937d0e6107061b792ab0382441a453c9f110d627a2239d303141903ee07d8e0681570e0c104826503ae1c941b38473015605dc987447386ce1c941c1820918ea3e5423945d98622176238ec7270e3908a600082288d7f0dd435f48a582ea4962451c0012155228600090868597155416541578ae6055a06cc37f01b1227e2a690d485b30d9416c489d8aae4b6a44dc5bf27f522662e1940e868f0cec1a34897800241da448c5c7260922360d493cc90f318f48f1421986ae0862434c38326c1182e392860a8bb30e0c2ec4859825a4ec2404c34327311fd619c92008f9b08b49da4539862214e2152c00105491f0e18d934a868f0d241a347a5851a1a423c2ca031df62832387cefb169d1bbe2be8dc721e51b662ba874903391b062a28a0a88ff0db4288851508fe1f0c404832523bd1a663d28578846b08d440e45bd86ce191487145298e4a4cf21c6c54b26850b06160916883a30d4c44c419b8cd244ca008c19b01c61c94008836703a23c6c8bf83a30a5107461cc836900220d9c0d581a70b7a0e1c1c281d1094a0e34120862911ae2274293c56121cd0e362de83870022038c97a827d0a4d07460cd8907124a056c480890906a20bcc1c687d71dc61a6200fc3510b5100460718011003e02dc0e84699922e436c47c462b82da138a0e8c1d10c5622a2335c3930fba1ff42cb462b83a2066c39280e322fe18ac78d864f869e235c31bcedf117118ae315838711ae226445c8d6d113918ae2de81d1874607422dec19b1ec916ae9ad86168337063c0cd41d18356069c1b0823903a1066e44688d71172066c77345a7862a4c02214c65b24790e3e31488a91172235c0c0911f0c8a121c459434586c60ae2172c31505c90bbe0d481ad062a46b2160c7d71dd23b8c32441818302229400c82c111a2069c92b8429118e0d541b588a105e60e3c3ee87fd11a2151476c88b88583234445f854900320604452836b035a069c16086930d42228418d82bb06c6441c44c42c191a222fc2a48181114a23441aa872f10d21dbc90640198302229446682c100321b4c46b42c1830216842d586f0803300640c088a5119a0bec749401991a223340c088a506aa006446192d30fae3b8c86688d6803305a446881810032231c2a285a70a8a233445281ad034e0bbc3498697117e04c41608363113212fc452836b206618dc45942ef86aa0bbc36c401991a216842cc80190b5615c431585490a9616f445f88b30d8204c425f834521d518ae0c088a5119a0bec468836b0b4e193c349862a8c9f21ec32788be8b4f060445288cd11a20d5445087ff05df21a43b792d2830323442cc85ab0dde23340c088c302a60bbc446836f0e1e1b0445083010d3219ac46385a70c5616f62a488bf02da45922d3c8d10dde2334177888d0302230c0a9870f114219ac46381a9035a3f8446b889d0b7a169a387c1a9035a069c1878d35065e1c3a335c54506aa0c0433587fe85df234437781a9035a46b40c782f1061e231c46b88a10a8a0dc434c862a8303234437788cd035206b40c0888d235a063c0a58385061e231c17788a10a8a1f320c0c6ef119a060418788a126ca235a15bcf3f1c9d06062b484ed11a21bbc1aa8181056d1bbe46881a9062a0b9446181ad235a22342b483550dde060609b836f215e0602377c1a905d61b2c89c88d68db3151491a46bf827a4a3a324cbf9259e44c22d3c19710f904460c180c102210b2614e8d9a843f087c2d382c91b89169e16687f51c29087e72487f51b9507461cc81d083a70d6c318849f1ea907461d086ef07361c942d385990c92074436c86bf257223b20e8c5a70b321c9432485ab03a21e1439281d3043e31f23c2c1d311e11bbe1cd8337035a069c377878506321c5415d478587360cdc39281ad034e0c5c387c2b9026246aa377c39b112a1b660d481a718f630ec0f58c508d7f06a40d388908bcb1794674439b835606b41cd928a8d6b37dc70f81e91a191a664688699119917960f68de28b6337c467f81e91c2914a60d581ad06be4a2a293c64506ce4eba231c5a10b3206a40d386171be2385430a81e9011e33fa22dc54d097e3bcc38785088853065c43e8199085222a422d846289bf0bcc1ca445b86de116c9a244af81924922231c18f1119116e3eb8ee923ca22e2214c1970e8e221c4818199031e23f446f88ff076303242b6935c868b3d6c7b7430b933a3802172c1531ed10b2e3578ef2856f16840d485ab0dde0baa10fc631120507063eb85112055066e45c80c91119064e675839482570cbc17241078d7a41ea080c5ef207903f624f84911361034e0538a24805731d407e8381244a08247818f0701a6028401581071dc24a44021852f0ca604040598f15025606340c9894913e6299c95a8a9e8327064c2a28149153a3bec4f8419390f242c44ef412b894a4f82080c195041203f478380d30702041c77080430201) (ReplayFast.packedGroup 6 0x2ab63588f14906320c42be4aa18d2e135252fc70b0e260af2525c00124e127d61b8837b16e5273e250849317792736306860f0301272e249849b177d06261c381889383131428449bf8afa26ce8a580f093274d1c4c98f749363059429e49afa2c221e24d0c4bf080620144cfc3cd27dd26761cf905c9327190431d880492db3d7c824861a92a713143484929860a4f02492c153034924660a8891892470a2c294492186aa4f1248fc49309362ec248ec5410a862c0248dc4bf0aa6440248cc1470049245e41083030c0a430a48ad0cb0da60bdc868491185e6259a47bc06f004920ae0c6821a9007086c4a08ab1031a27ac77d8a968f3303243cc421b94e2250410d88f7152e20ac32c8ab08f9f12a41e084268f731a6c38445ad83b216b2244c0c90ada122c32c84888437063c10d444b8f9e112a382c4930af9163e43c818084372aac3c9894114e2086c50e835315623b7c54b421b894a0d9c10d85570c8a1d5c7ba884d1562163c9e285411541163e1a88a4a8437244455888c9152d06de31681b70435146e0da81b70b1d01360268760889b181487693190e0900263c78008843b0d4c2528543014e18cc48a91bf0a361134401876f0f72087248ac353103e20a43da876f043b087419392aa843b029c319821c92271a2c08c84ca9223150c545490f8c8218ec0c0490d86a22362481cf2905211e4e3c98aae865b2044774881d0ac6150c19647938f260664481490b80ca0582484c8851f8d241e7949356920b0f3c27349038f2625040c78a7106aa2a5c78289ea92030f7c7e6479392020e2c3c94901955629c44a083550a8a2ac454b849327891e4e3c98a711556250448089028b1f1d942c74903952e157c45c8a1c920315140c689eb11e62ac23c9ca71031a2aac4a08a350a8a2a5c3c989ea91ff2ab452f8ab091fb181418187088f271e4c40848f9a0de11aa3b1c7630fa51dc62b187711021103e1b785a0876b0ed4207482b91f23b94558882b152d23ee3938f9491f327ac8f28a9691ef0dc41b78b0e91df0d8c13e823e8eb723bc1eb419183221d6a3b0c1910ec100260c880088ecf06443b347d383221f4a2c7c1910b1d20b60c8882c8ecb06443b2475f83221d7a28cc4250bf247aa10ccef10e3e4d0c7d98519043111fe32e847e83570d6c0d5402b84e200aa47ac35928291456249851491a7234c39748f3894a42c2478cee321f9219643293bc91df003c26548ed86363c3246cc3711dba4442468d0531e29233e1b883531dba436a18cd0d31e7e1e72015c3190055233618d871a9193124445dc659277d22e62489408915b0de424880cf280d070e0e190c5117122ae13883170055223e09b81e090ff0f148a948058dca1b840c046b78c821cea2b5c6b723a50eae31888ac87531c9425f86af263e3dd20c8c8bb0322233c46488d9092620144684191919e232446c83a9111e15ac0c843a991b20df446c88cf119215841d483ab119a1d0c439876d1176124423d419190fe06444554805900a15f2475c55f08f915ae2b588ba8fff20742cb456b892215aa15bc545056e1ffa474c4211d71239e21b818091cb15c47fe44e3835a00941e784e291c71af478a480780b214f22b5c56b07520eac40348e187da0fbc2c8800b07a9237e1ea889e91bb17e416148db87a60f44005907e91af0f248af41df850a077a467c18f119e223a469c6930e6218a490148d18ad60ea41d58659264100461398010919f2364467837d075622ec0648659092a4362467c19710fd201e9778659100d233632c88ba916b1b541ba813d1ee5229e2b990ea817717e405d447f81960db4249855f08fe3e7c1cb8325224e20720c4c2c90311225645389dc82ff03248a7817e8a2b225428a88b484930dcc12447eb8a961faa292c5530d5e1494270929f0982231631c81808cf719ec7919130917f01bc42d48a98aa21cea44ac37b0926198470b488786da3e7a412c5430fd51f9e1a993c48f830b342798e2e8f2f3af42798dde8d6b41bc35b909e8d3b083c04f465f850a4e3a327c64f1a2207a46fc464f83ce07b4676460b841209ba2f2c3391e39176624392ef0cb21e5a2d9c4910f81168631788cc8b3343d424a8f2481571a447e485230a6611a48534011802202aa29cc0110fcd01ee008807a80a30044028446d80222fea231c0110d3910a600891ec8807004432f4155802205521cdc0110c15050e008814285df00442ec42c9802216ca0ddc0110a7106e6008846c835b004420141a9802220920d3c0110375060600881b8804b0044012410580ba403200cc04b214100461cd864f073604140d48895034e231430b82ef003206b438a81810022221c17f85e51be2391c0b582c8830306041cd41ad834e04140d48895118a185c2d085990c250066177839b020a06a444a81a7118a185c0d682bb0e2a0062177c39b020a06a444a81a7118a185c2d08599035a184c30a84630e221c5404782ff05f20aec61c927f11f63c6c177838305d6237c47b8905026e10a22f2c895020a06a40d388bf0d6a0a642f2439b820a22a41cc8c77073523160b788c48d47198435148c5912a04140d481a7273921f62a1884186a24f1241bc5711ead006643e80188c6f0dbc4054105874604121c7c8371f1906ae31881aa83a3124432e80cf08fe4dda0d5c4910a8a2102082c8a911ae))) (q (q (ReplayFast.packedGroup 6 0x222c3f2831d031a00ac10486891f1e20540368b131e660d3240ac271102a3fa470e46898106016407d835f04e20e0444587e501820c740c6802b04121d242528f8f12da22f41a6868d0d120a4438d85950b3a185245ec5370a62141c3608137272a275a445c209252a024401e926e8fcb2c3c424831d070209c40158209250605440b89367120614c445e40fb810649ec2ba84b501061d240c68bd90fca169c0ee80fb0e22129400d8be719b6222c05a80ad261a171c48c90790c2a142c1f5899c81f7129404183990e92063418e8bd90fca169c02c835f0cce21e45f5816b02ce006c07d8c71007a37b4048850b002e1b943708805155e174c47684670d1a427200dd3d70d82006c2bd8771103a2c948a28b2097d7077470e93d70d8212025f3c1671ea6142a3f2c7e51cad21069c8801b0ee227da1dcc38104120d7c08685cd0772191a240c57b103a3ba477184811082444497d8a3097cb39fc184c3091d8d2f863278cf892070e041af844f1092240c7948f27201e0b5a481c38104124a0c22780171205006e567801b15792f661d180828b9b08fc2e6823882bf075c0af8f689713082406d8fc7001a50f411c468f8a6a1a3c1a64b7381922e2259ac8050d1a48ca4d0cbe30be235c481141e59e9e1c442f881e50a15230e1ac8a768efb1a5c53a44b7819e2cba11ac499003503762b9814d0311020e2ba875701061d54358872501ba3df42b98387244a0c6c0a691210311077e11a8ed8820f155408340dd8aea1d5c0ef80dd12fe05240418575135a1d5400d8aad166903762ba8757010615d483c819d029a15cc1b1921111860c6c3aa8aad0d6212dc3be84b30dca1c4448789a1017e4abc06e44b783be020c2ba8755155a247c25b8b7297ab148c8ea4b7182624b325b6c36b06da25f25a6c43b2031077e0ef80830aea1d5c5568754960326ec24289c695e717e42f6842c91df111449d40dd81ba46c4291850707ce0e7c47741df83be264a4d0c70b06360ce49e38a5f214e4c2a0efc57501060c6c0ce814d20f215cc0ef818922421ac43aa41df8aea12cc0ef8b4916e51df6562877c91d712fc28280731ff9077e4c98575033a077c04188c3897e04c436e831b029a351c45380bb02e1149e1b8836b15e50ac615891a288c7129429341df8aea06742ba87570106118c46181df09262ab4553839710461e0c47544639326230c0ef8083155a2a9c1cb88290ede232423148c3932615d40ce81df273e0e5c41187830926020c46188eb870e41e418d814d017e0b24060812d254e05c2461c47f119228f2420c9df102228a20efc9930aea077c0ce477d969a1c6a240c9f3102228f20efc0830b2e077c414876f08fb296c8db8a0288c728f47c68aba8753155c23141578d2e4822041c08302ae24da0aec55f0866121423e4157810624f40a488c91291020e0ab83a90902020c53689e1134215d42a1884114d5020e580855f092615cc0ba8157090212fc47583a90aea020c53a8bd50e4a155429e843114f2210453585430efa20747718f4b2196057452a4841a0a64ada041c55f108229dc04188c306b2207c778872f0d264adca0a8a6a96030ea45364481875212045368a6f13c215044d0c83314f112064c983a911d629b42af849302ae29bc2a08397103a207c7718f4b1de221ac53b848114aa4bec53c48eb875229020aed29d02ba030447588a687530ea44c9c5750ead23ae1ed88ea875312942ba83a9033921061b3814d13250ea6580835102ae2db4420853f0a86150404183671dbe15cc0ba8aa907522a4a041c53f0ae605d45539391097e4adc4d789a10106100a420c15716022db42af8397103a20a47718f4b0ede137c4208bd909031ba41c2929d02ba458c81180c1228e2b1426283db07ca45e435b8481121e06041a086530c4d21065b8884115752dc61cb88290ede137c40f8ef1103a3b8c4358b71097e458c5ecd2ef14cd2db62b9817517b214fc2a285430a822a745438b6d15292f664208a9e960315d40ce857302ea2c0429f85450a8615045288a4514922db61b383a89603291c1cb881d1dc64bbc529415782ae24dc0ab80fd0aea40fc0ab8b011266251499289489603055c0a48933125624f42af857b10521dbc26f89350dd24a745808b6c97ab290453b8a7514da44dc79f88c297a3151453b4bcd8a8229ba0abc57502ae06725e4c0b513392f1e9a389a18dca26825ddc493094229ea5c1d36702e1055e2ba81570ead23760a685731a8e23742834157a33e12942ba84b502ae2dce13e8e5682af05342b9817504120e1c05f852902ae2db49ec935f0a0d055e7af82e505861674372815705212dc64208aa896db061c2854b658ac20eca4e4c0431f9926464c889c896af126c3b84b5586aa2aea4e8c03f1fe527264e889c896a724cc34d894496a305dc95646b786ce1ab435b4b4d86ce183438a8b4b921e1cea4cec99d015a00925a4c491093226d25a3c351110d2d1671882c71cfd26261b792c692232624488896493130bfc17c8988967b1b1c38d4b3b8b220f6259ac499134d2cbe2b193749657357469280e51b1119b668f8d230cda3482147c28f22692c7e0af815900492546996895096270a442ce8ef8961f4f64580cf5f05c9077e18881de958b148c84049d193a21a844ca4aaf8c8618f40c0499d933a009247cd0ef11f1) (ReplayFast.packedGroup 6 0x4dc9204b7987063eea5b5c35513e12d264338a10966b0d4c4ec4ae5908643b2570c4990c6643b256dd1c51431292e32e81aa93972d4401249c38ac2439439e4479894a11e415749bd86b60c624d0c0a713b1253e2af856116152486317863315b524264ed91151461241e54f8fa713e5034e069894891af155446b4905970e47145c648fb95c21964572468f8d1e2fc20f2c9a103c923a60bb8fb488b715c422d4125806e0492155c3a1055508de800823681fb129407e48c3840a2d22159c2b3149522e609789049097105447448498abe22e2293c36f0a4d20d600988028e1b1c3441a42ab87460aaa081c1f502050e960f983a48def0d54548469193962c02321c49114d917562a18a2e8b9b47145bc44b786f212da27bc36d255512069778a3c889f448c53b44478ac213da20bc54512410ee64c1865b138d0e662a190fa84ef09dc66d42398876395211bce8500f508a671388c316d5057e389850a81df1c4c28440838da624d2009c083129e15d400980ef082e0c4c0a988bd031a0e040af828d155e0e648cc810c81df253c04180130626054c45e8271115606341c0820906be15d463a88fb01de1d3c487810d04764b14021931081df09c418988ab031a0d7c0af8b89046d004e4a78013010615d40778417115606341c0827104121d241cc80c126b208a425f823902f214c47998291923201bc2834239831a0e647c7935911560e04138820906be08e43218b3505224b1424042919e52469c14886f70a0908e61c0827104120d7c086884b120e4b12114c94912563b9c7b689bd131e17544e240ef8106253c455818d04e20824009835f0aea0e842598b4901de1d3c11480c10d224d6448489c30e6608e47d78fdc84530e04138835f089e21247938f290a1e111c8c48bf481df22ac0c6838104e208241af874901de1a447c7890918ea1734114823881df1d241c08271041203bc1dc49c393a6256c77389c297eb0e04104835f021a212c998935697e72fac4984bf1930e257c06789c697df3a447674985930a033c4e14bed92c625ac4b984d11295253e0098149010606344a7894912562fae268893c8ecb1d947034be7807e0f625f0cdab03de36625e4c543046912b632d84ac977748fc4ce494f929e27264c191c5130d08a64e4822896e735e40748d06853707bc14d48b19162142a564cb970c251d9670c81eb1cb10836106921a83bb0314061876481f70a646cf40138aea020c00981dd01f6105e45582710412105a07dc08303ba0e04138820900260d7c2ba8c7515920c4c0a988fb117a03ec348890f0e9d03ee56481dd010621240eb844f06be09c463a8209070223ec223831302a622f400985750cc61d3c793863b01f52b2604181dd159222ac0c6890926b21202564c1dd0106113c1388c7511560e04104801306be15d43a785291e520a449988446939342fc14848bd83b222f2348c27104120d7c34847378e6e18ec860490381962b220eec9c91206004c04185751776063406f83a3096607740b58167011202344ce84c720f22dcc20bd3330e9d0776259818d01be0e841d1874f1e2a105c1558e1d214645dc0ee44178aae3c543228417083a40a491f901f0a1611ac0a38bc897b345543094bbb810606343c24b9787ca17b42854b73868204741cf4b138c8a3c54851823c9393020c1d184a51cad26ce21684270b8a21824b6c4c508b9240e48185750969240e5dd8bd91cad1e163c289d691f307e468248ed8a8a28ea45ec6ed05d522c626286f0900b082c04f406580ca01a4875475d898a1d723f2c49309362e5a3d2cf5f218e0baa0acc15911611d7637587a4867f0cfc2724691821a272411d468f8d1e031c5b9468f9616032c572468d9a0e39040f68e1a8c9f390473181ef1c3518861a6868f0d1a14222adce070ab2343c0f48e228ab307cc9fb452d8a5a2f840f981ed1bd514b63278e2480d7381c015c02b03ea079c719402b9d0207ac711401ba12a1412009c08306be004c104802b04e20e0400d839926b212049628fc71e4e01bc03581c90a16408411d448184e208241af90f102190e661c08271005608241af844f046e3ca479380f5088e08ec05a81c8846f212422785f7070209c4104874906be0ee44428f291e4e03d48c480fb8476010c3ae40138026037c00dc18d0105004e07d80830e922f643338481002621e40c6831d0b4e022404681dd133a131c83c814700361c5438884c91399006e00d80770c2e43bc84292b7154e129411b84190a0e1484296855b11f215ec05089b2846f199c72d401389022f6407d80830e9215d4102818d0fca004c388841b24c1004e25985a703ba023418e86670e920d7c30b8c71073205ac0b38559002608dc72d4559884a41bc85391af21d5004e00083e5082a156427f871b210a174490880128ab30004348870b09f2139c2ac853d100a0834310823e900b10f4402820b0b991a46000871b158a451c84285d11f56004e15480128903020c3338bd901f61d241af848110f2063418e85a70036077470e86010e2a1c444e692b7247e131434884c9154e0d044ce80b519b608fc24184170c524d042ad857b1117208c421867c8903020c3a49391040a06342d388150901210690889cc902b15842b189f28fcb1294420401b894a006a344c59120bd03ee587808300b203ec1af82710702)) (q (ReplayFast.packedGroup 6 0x28d44988a3d094a1bba482d151146107860838b6f120a041c5b785630af220747748a3d06fa455c8d992df0d9604dc0f08a288d7f1afc51a4b6f8a8228ca5b6c23903011afe51986bf14512d767cd8866968b0c3c0a986ed05d617f428545cd8b9a2dea2c0ca31147212442be88290ede16045154b13a1ca43ca586c3530a821b22583c49114610a7e2a283ac82ab0a7c0aa818d14552bf651c8319863228ca14fc29f02aa06345204ae394a223045084ad79432502454e4865952a286454e8a5b1536280c34b8865055d292e53b8a1514de29c41578f3f1035269623c8a129073251c4978a4b12790a7e0c5829e8fd71b544d2429f82aa0a7a330caf30df115ae5a28dd8853f06344c9893714f20a7c53c893714ee2b2c009838514e2295486688750ffa15ac3f58a6a8ad70e1452a90cd10e61db436d8a6d0cc2124c0658307107229bc2b58a68959728546b68a6c954b1b445314a8d8da21b6c4d14997928e0abc4974155831605524bec49927f119e62b0865b0c6619e24bdc8c9146125d624c8b8c91e3124454a47878aae191442644e38ac20db446c910509c514fe105905c82ab055429f893082ab14fc0aa8a39094a4f0c18289f68b0304244fb453f8a7e05543c3858091cf157c24888868f0f0e2c009821b0aba05242bc88290ede4c5c4a246fd8da246ca29fc1550a7e12949e1830508fe280a29fc47f1535138e1a98a1888c7150c54744418ac2157c54f42358a822a920aac4410a7e20d4271823512f62ab40aa814913022db44be89870932118a11ac4e30a7e11044998aad029224ec11a894889c714fc41a844109c6289c5568155094a17545bb8a2908c628f229fc53f1262160649784f70fae3b8c01189488a7f11042718a0f147a0d4c76f8a3089c711fc523847f07160a7c54f44638db643ea224ca25219a284a220c441089220d44998a27094a0db47d08a50889311042248975132e25ec1578f0109ed11262208a2706da11fc5288545220e2dba220c449070a118c220893106aa20d42ae854527c2221a220c3550a8a20d42ae84a50b52221c2204463928e28ec23f8a9c8893112451d859f14791126713836d07261f5c7718023157615148838a24870b0d8c18d8175070a0a1437e9231246606e2220c36b14510c9e2ae8fa8853f15d401084630a7e18a4426421986a62362101c491138d07fe91490bc8383154c271410f832a043c5394123828a4c9a087ca4d021e022c55a410f8316043c1398ae3021e09cc1a883930fae3ba451b858113d9043e0878351064e0dbc56b8acb03fe16d43188bce821f043c17f8a06821f0d441c987d91de221ac3e287b50882048c56b8acb03fe2c3458386311dae0a7c349811f23962a340878afd091a381a091ca1f06a21c7c1c987d902e6068c778886b0f8a1ed43eb8ee9075607043188511140e086414f84490306080c018819102261e1c09148d788ce3e4c1e688e68f971f2c6788e1303e237ba220c3a308810bb619882ec914f003c00581608f971f2c0f581f719f91f2e71e81e91a651d0e9ee8d1c849701241ea42419a523b2c0f88e3683ff23c456b41cf8e4a1f2a0e4c6f3262a17e4453408b956e235c1b38bff16ba2ab405986451e2a300438b86ad039e08f458981c90116062c3a18170839f2adc5ff8b5d11ae1d245568b8b11ae0d9c05986451802062c9f589ed146e41bc2b784d104822ea40e781ff04952e2e46b8f150e161c5c55688d706ce02cc3228c0103164fac837824106820cec1748743826e27b45c5923c849727d492d874310e61efc1258a3697ff06543ab4b858aaa2ffa5aec1950881195e08483050cad0b5e31282d682570cc4095428b851604a487c430d861a0a149d18613201617b406c4ab386fa04f436d8fd323e5073e5c281cf16b9235e0ca88d714e52aae2559202951b3fac89493ea933f2fd40d348f183622b2a426c84d0ead235e72292428f6f1ae44cf43a98c7e0ea23d9c20109ee1edc97640f586820a2407a467b804a06b446b45819f4e2a62220ca8d14e62adc22083710b422ad2274c371269911065398ab70882062c4f68a070b0209cc2748a6124ee46dc55586778fae1926478864889d3004406084e889772b2430c4441831630141b3818b26a627b4559856f06e21c845038a370cb62364899819b064a0d44437887305f229343df884314c21ac4925824b0b4e2a8c0f78aab0a8e19dc33d84bb08821eca559cab3033628da2c0c581227a2a62602ca371c8a497446c47c78f8e1e52601c127025a0092550c4bb1541213e0df80248f8f12ec42743238a9a1392167c56f06de1b4c17d8723222e0304438887704d21f1c3b781cd06460b3a600c2731e312ffe1b3873b25ba4bda5fec3670c82170c39d4bfb87aa00340058164924708241c1892297ef17d47af82688caf181432b4bf5885e17bc2134bb5894a26020bfc49302fd12de1108582890b121425b47cb9e0e09cc63a44ef841e2de20aac285070a05d4294820b06c648cc0aa432b9192291a14fc35103624bb4195829e876f0edc7b3415586221ac491892e3037205543e5443394da0ca639084330cb23c8487a847b09de0ca43d94af1976a1b445d04adfa19a2b7c93a8af097e343344ef41bb83760d2c9364b0586e20dbc5824b8d89222a1a5c4c1b112e5205e24d88168c933b8c77492df0c92) (ReplayFast.packedGroup 6 0x43b40fe8217137d13be06a8ad915a2455c56e43b5a42e296a1a0c285061e144a186c545144504b654d812d06ea298a155c341061a03541da892b126e251c09883170292158c2bc881f1de20aac49743b586820ed42b18770876b035450e834189de04c4186807101aa0ed41ae831725b20a14290834114ca0dd42d6d15115390d062b18131062e15142bc881f1de20d04155c2ab27b50d062a2813106ba0c5c96c828506820e0450983751d6a03041d192688a4303544f880d515aa03544ec43b5826201dc5e889e10ac629dc2bc881f10463bc43fc8a1506b6205c9ed873114d627f453a86930c52472c9f88a69124e182425083b489df11dc2b1830d154e15e440e84ef14ee0c5c1c08521050a42f455d45218ac62a9c2bc881d1dd2148453245138d624b62277c4770ac62a9c2bc881f1de20c342778513058a2a9c2b18579103a3ba4290d2b110c9144e1c0831706ba158c5538579103e3bc440e851327b61a4c29082850bae0aec00086b08a431a5c52e451394260a1485e8a2489df28549ed877d14dd11de06a89f101aa11e44ec4465a7b62762186c38b08ed0aae349922083f326846778ad280e301c418b847683b70dd409e88b50a26344a096c49301922cba06ccd491df217c421640718aea0354038819d0e9e1c947bd86b102c603641d1812d03b6387430c8b970c26165435d85c10de22b148d841db9a921bd40ed850b090a33ec98a85210512483a096c57501aa01c43a787251ef61ac40b1812d01b2200c2ba819d074607e2038c57501aa06740b880d50aea3dec3a780d9061a0e8c038815109de0e8c968867910c20aaa186c3810e4a0a1442f830d25521aac1d18e1d18ea16b206cc74f0e4a15d406a8f7b01b204c4358846481b31d3c0b880d501b21b5c08384648f0b1e140a446d78aea03547bd8071074609fa06cc1710aea3dec142929320d6054c813819d061a1b5c7ab81d90bf203623a7c5750e9d0aae1c0935901b64b040e3820f0fea49ac15546f59a922d5c77c4071914e4b0419c828700e11b5e681842b13fd1ac614292930752300a0fcc1f91c3a41d49ce41f99a9207e480586f5077507e60fc91fb055501c6453816125824954038901c89df387415581f91a9247ea23bc57501aa06720fcc57503f111969eb8a050f3a20747718a0913f6432c50641f9896a03f40fc8a26875305e427740d583160352164c13124410a7e14f871a81ab15d40c680d50ea9042e085846481eb433449a40d7811a05c206ac18d01aa230c2ba827f0966395a06ac18d086a1ac418d8365070e0ea497888b304fe0a1c07a80d501ae0b2460182bf007a4e2a0fcc8f91cb107b60f681f91c6510d60c68992812f05cc2bc881d1dd2207c1be8e6123662fe496f81a30c3a177c36b84f10fa641b423b809708691a5e34b8a6296f310dc4e64b35966a27c25b9caa924ee2972572cae510452dc66a491a896af17ec2854b359092279a1d4c5910b260ea2550c57f0cc52876550895c937b0a145bc8001057526d62008eb8934b2dcc72b491b8a46440a478c26904ca17ac1a348b1934a299242acdd909e63aca41cc94709262a7235fc8f10af919e66ca84eb04d11216458850686f7083c82e4203894a080a14fc5950b221be2010c29f0d7e055418c802113d6287494c8a9680430c64010854306f62d5c242829f032a24f21bdc29f00420c640aa8195002627644f9837b0cf11dc64a389bd127d008614f819500420c6441c87712722041c9cf47718ee2077c4da4771840a1dc241cc319004215d442a883912361d3a41cc0131071215601081550632041c4bd8854937b24bc4de894490732a9c9b7883883070de42b181831d6a1e6c2a0887522662aa242ac37926de3ad4067868f07722152010c29f063205540ca802095fb197432d8b0a9543256c4a6895927a226f2010c9f313ca15840098afd020e2dc44828aa100412bf627184ac95ab11e44954aa1954203f4a04402192ba00845884aa1929a2b5428a8adc944f0e8c71f497b8a822aa42688a94923b033c50c49058a8a27c2426cb351f51138e2a089e8853f0c64271829f14e2074454b429f8632138c426890503a20a7c54e4905863222b653b88ad14d92136271884d063207444828107152924162a084ad153d21362718319020e2f340ef8a6c8b9b3e9c248914e89c705544f581550632138c4f089e713e2157c248854506aa221a271c15506321734083884d09c615d43c344e3820e138c426c91d0aaf12b44f944e38aae15d4426862909c627ca2e6c15513c10c6651381e183c205542e68318911f0a143e146bf832a20d22e6c32113b606542a28931147a20cc51843ad89322ed2190c74914750c6619083ad06310c860aa89da863307840aa8321063228ea2c0c36f1f390c6655685d513b6173455685d506310c860f0921f14562dbc18cc97b1479078651c8581032a05540f0858113b60c6435f835d106a1514727881d1dd2476440f8ef1126228a492586930e5e0c8448246bf906a004c18b85451c9e207c407856306ba1cac5198afd0d7e2a841908285023e344c9b5888e863305540f08581141e276c18c89db0ac61514498857906ba151440e881f1dd23bc49ed8693249628a49588a308633283c2b1835b063116060aa81e113b60eb62a283ad145507860aa858113b628ec0ca8a3903c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28aa1b5c2991d8d0d96038893314a628445238377223a18a43188a510e923dd4520834f1dbd0d76357808f15560f042558bf50c7e1492198c65907710c1e2488982851b0dac2d440bf817e0a340c68a6e851b02fc554818b127e286c1b892ab0fba1ff43828a94817f0cc405f818b051a0634168ca79159628aa146c18d126d07161b68371147905764a4892f127a233c49840bf8a82062c0388387031a071410d814d017e0b441838331126e29b41cb88210ed6057436586e914ea1a6c383830313f905762a08a6d072e207c778886b14ee20747a5815d14ea1a6c536839710421dac47e89fc82bb03049ec8ac507b60a340ae8a6a866301c40c58541031a0b441a884410766252454f839710521dbc224430780e215040c682d102f60c1c52a8f3b126e29b41bb84930cb2385a183c54100e20c1c4978a131432232c26f4307888215041b287dd0ffa1e72174c493153d07160c683870a82062c0bd80710aea13b440d881d103e20a47718ef10ede0d740a582d110d6113c79d8937142a29b453b8493060e1b2c3688a75062a0bac17489fd20720cc40d8830b2176431489481c511663c9c13f84b31cb5113e038818b0a82063416883510aba0ecc038818b0a82063440d88290ede0b44224c5b514190b461688a4086bb1124227835d08c90b461688a1088cb29e48668a54889f294c8668a3e86cb0b441aec4df08de299a168ca5305a21f9a1add0cd1db6137a18bc2f309d10b66248865913850b462528932851b0c5414682eb05d234fc0ec833104220604356924c8593008c2408a30843343d44f342018db62a920c1c88b1f05032e319849915ca15da038c2010306032c1498071004215740aa81e1120a1d244ec89e1043227ca100c29300e2060c0aa855703c106be5dc92771745060e0c180cb035e487c55341af8d2e060c149807103c200840d782008493134453642018aba15e440f88291de21dbc27b8a7714f2113c38f835b010e18d404b41af819601c40d7837f050a0a4c0f0831b004215749b78579103a42f40ca8948835f0a4c03881e106f200849b78d13027a065449a4183852601c4010855d03c2060c0d785410492080416c8bcd04322aa2124ca1b144a0b6493b8a12835f1a5c0c1829300e200840d781e084030a4c03880cb0042487c5b941af8aba15e4414876f09ee12b453c41838e92032e168829300e2055416481af120a00840f08e4f10521dbc27b89e1052601c40108155059206bc4828e4f103e3bc40c181310196175c349846513e1032e0ca829300e200840f08155059206bc4828e4f103a1eec168820113be24ac4eb89e701960922164c2c90a86060c96e8629035e0a4c038815513de27948da89e3093e180c445857c85a30a4c0d7807102aa2762164c29300e205540d7818305b200842ae8579103a3b8c56f89f2835f0b442a282c9035e0a4c03881e117a20c3427b87d71dd23e9c54e42d1852601c4010855d0af220a43b781e106f23ad406782c9035e286427b88ac85930a4c0d7807103c20b240ca854506f216b40a442c9832a0a4c03880210aba15e440f8ef103c20de475a80cf26de0d740c181af05a2492c349892f27b627120d7c3170526060c16492dd0c520b6435e836500e207841bc817302620084276851708ee1aac10084f706a61ecc3eb87d1035e497a355ca1303b6288218bc29303060b2416c807103c20de4010855d0af2344c414813d0ede0c5c27b8a54862f060c16c8a1285930c5c0c186bd0591060e1498071004205540c181e113d227bc40d881d1dc649d44f94183852601c40f081830d5615045e68a1b09ee1f5c7748fa715291aae14980710042060c0f083790aba3ad42bc80cf10521dbc34b84f714d91a5e149807103c20de448e8eb483070654149807103c21a5c0a480c703051a5e149807103c20de475a936f019e24f2168c3791a264dbc16840d593e22304495407181aa487c0388195132519e624f849114f511de53a8a5503b629c2038c0d5243e01c2071c8c3239603f206ac0d501c611dc4ec447986fa1bf223bc0e31436150456d8a2481c7035423c84e301c6278406a82af88ee27ca071c0e30e920aba2d9d277173d11e623c8b0d15523e1454a447988f22aa45378195127e144e77d8a9488f3038c23c85410a26065453c8521a38a29b2289c0d50db113be8e2893c88f315041578a7914ea0df48d991571a261b2c52a813703490abe0ca807081c7035415789d908f20abc071892f032a28542d98a1888f3288c157c0d5055e2cd223bc56106e22132157caa70ac615e4414876f103e3bc407182af132e06544338a76855f2a9c2b18579103e3bc41574341909224f2071c0e308ee2a9c1a040e388ee158c553857910521dbc433881d1dd2038c038831b09de1e4c52591d9070222c414290bd08f22aea277c47701c601c40968563154e15e440e8ee911624ac41dac4a515ad0d0651282ab9066286211ac527072504b6374892480e301c4155812d02624b7435e90b3270504b60968071055625140a4872506ca0d0449a9157129107f60319198825b01c4155872506ca0d040fe83b5046a04b21dac1fd05560d942cb88230f0620747718ee900e21c941a08077076a4ac48658a9e83fb01c4155872506ca0d0403b80d509c613bc4a789ef0af2208c4eb89df0f5e210c17e84a50c0a) (ReplayFast.packedGroup 6 0x27fa0c1c3b50a820354078805500e20edc2b1840d06d6104425085410ac615dc40e8ee3226246f42ef8ee917f203143908357103e05cc1be81a325be20cc2768655153615042bb881f101e048422386cd0c0605040c1878d0c5a20b2208c4a10a8210421b5c4a10a82158c2bb88230ff220747718ee9082e4b7c40191bd094243cc279836b1411105e25085410ac610462bb88210ed62ae434d86030e120c0c506440d8942158c2bb881d1dc6294c1be80fc876f2774250854113de27cc2b086030aee20843b587b90606275a1dac0d501e20154038854127a215e4410876b1266251430187b9060624b21cdd36f14590e5e79d876913e10d7679d8bf113d503562a080f100aa0d740db88150af2035440f8ef110d6265c1bdcabb10660ed21b5c0790c0e10321b2ce291d4a21446e7435d80e2015407880dd063a15d44fc80cd06ba39049d38df327e2079c0fa8d451c36398c10b85f122fa39921aecfad21764eaa18bcae3126506de3a480dc81e3065406e406d80da0362076ca0b03a627fa017c49b014e18cc570831701e203b40db804f005d048634d84bd0242461a18bc499089646fa165c56105950c36181844c85430c0c150430991a6273a168c5bb10350b2e1b88698855f0cbc98e428b828a0a2a13dca6510d6297206ec0550aea03740ce427794f2084677d8a6c838b47144bb417594a606c4506414d8a86148206ec0dd0c86037402a814c817705e405d415d8aaa139206ec0dd00e205740ba8543148a07144ba857c82eb05d40aec05502ba06d62a189e482bb015415740dd81ba09ec1b7805502ba0d440e283930afa1f5c2488ee3153e44cc484415d80e20c642e68a4681bb037413d81b502ba07142be8491143107161a8858082bb05d42a2807116ba15f42488a9f06de4aac3eb8ee32262194c24884830cf22a7404783c106ba08445fa815d034e4adc54b41b580e22d243ee87fd038a15f20bac5630af220a43b781b504ed048e02a89d881bb048c5e6805501ba470c536412382ea048a0e4c8d9153d07162488a4682eb01540e481748247015409181c485930dc4585427b80aa27644f38f8513e509de1b78071255628420e4c36f036a150450d92ab0fba1ff435f412389c6279c2af857910521dbc09141c580aa01c44ee41b586a21b220bac0711492284458689dc829b15f440e8ee301b9048e2da89d681fb291c87a8a5281c70c549b183830246009206eca7914da44544f040bf9f0e251205dc5530a7a10e40e04055831a02fc071818b043615cc0a68ffd01fa015405d8175040a4e44365856100e215ec9fc80dd103e1ba47788a75142a0c2489b82d081bb4fe487d837714a902ee05f80e30316086c25f814d0ae603f403885750aaa05d405d86af059612cc46184e1025e04a47f580dd1c0e055413d8e5f01de0a6471f4175831603f446181b481fb063405f818b01c60c342ba821b0ea612fc2b9814d0a0e3ff42fc81750e4a3dfc21b81a7256e4fbc46e845d25420cbc4594055831a062c02a80e3043602fc0e280fd059202ee2b9814d1ffa12fc28381750e4a155480c80bb253a0a2c46e806f013a19ea05dc573029a3ff40ba84bf0a0e155439290190bf202f40e486f109ca13842ca85a3025e04a41ea80bb087a0624208809d04ed03f602a81c50592062c071821b029a02fc2b982cb025e04a40c480fc80ab063405f818b01c60c342a98071043615cc0a684bf0a0e3ff402a929d0516237403783c11eb64adc0e0807f07363f9421c933480ab02fc071818b043615cc0a68ffd097e141c1868553038a05d40e48055256e40cc9f7901911ba431c097812908be114466d818904f50c36415855302ea15cc0a684bf0a0e3ff45e38729086e4062184c7e506122e445c987d517290c263f384170a862e62168ca770fce2aea10ec071126507160c5894881c7038c0c588c30aea12cc05e817b031a0b4418481c500e20874508887d142d08767c2821d150d0c2679d8a25043a2a4a168c18d031606aa164ca25153e2a4c3ea8aba838b29ac50a8a6d0c66029c32c8d57076e35620dac949125e24f449b91411275050e51288c11575038e0c6818b02f601c40d584a501fa038c0a18071036a05745089365144106d65368a750cb2135c2be415d9f0a291c9b28a9a82873cec52993e7157103f60d5815505a20d440e283930fae3b8c16480fd1479038e05f818b01c606340ae814b05160c540d58071036a15740a18309061a28544648a188613230454e8f8514ed042e2a9800d001604bc1e781c102e214cc01d808d0215050e05f84a5031601c42ba86af1172062429587b727de072c1e084b51c0e050c1848a1126922862184c3712235050e0a18a40836b1bec0c681ab094a15740bd85751e76294c51288c115761abc45c81890a561edc9f781cb078212d470381b1036a0c242d241ab929224bc49e8f85126d061e2fc903c82bb299c5098a551f0a296a071c435031a062c05f836501c606ac1688351062e057407ec47f153d038e0c685750eaa02fc0c5836500e21abc45c80e301fa14ac261818881fb02fc35788b903160d942a980710aea1edc81984e1039605b41e084b501fa381c0a1c36b1cfd038e45c818702d2058c0a1837b09ce038c7f584591c0e0c8607d836b1d0d0b461688936835728f45188a0f06ae196418b81ab0642)) (q (ReplayFast.packedGroup 6 0x70e2b18543179226645808b468383274c5e489b6836b05d44a081b5130e0eb437741b793aa2f244dc41b582920de40ba89410dfa1a3c75a4183935a269c5e4897e81db0d8c18783a901da0a148359293109d05fe40d8597127d05d6009804c82af20d4026414da56249145d24143a5662e0a09dc11111fd04e63f589d2824703240638b8681bb03745db86d5174904860a28db6823f147423d411184022ae436a8a66821705d451240f193ea2dec1b98ba4811f0dd41b78ba080230654008818b13c229e40478a7901e2092451540f1809a29e413982090b7a0534535408f97a21482008c10b01e2023c0088545153a12441b786c127d211d2008c10b01e2023c1a8804d002215042a185630aea04e478a905312f628ca008c04d0a8609cc10485bd1526013413982090b7a150c2b18a8704e608242de83511dce196406092c900220bcc52c408f8ac60d4408f808f022204844ba8886824328ec47a8a2e8223023c08f83af0922120c1b78351160e19e454e8f8d24121f643508ef111a62a52047c11f06a20484026827306de158c05983af0906124433c8a9d011e48bc088412192ea502a08fc56306a2048408f8122827328bc46c8a92824707245184121809a09cc10485bd0ac625d49bb857b018220a4008876f09be296c4648a6681e303c4090818b120904860788543024201342ba8f150316414c27140f1821603c41a8818b13b6239c4f341218316279208fc4911192221c51e40f1809a09cc104818b01e206d42de890481e3062c4f9818b01e1042e8cf810b0ac6047c8df812106322f2440e8ee90316241a090c10b023e01342a1849926ee03040088563237e20a43b785430242471423e4121941a46dc533411f809a047c5228121063207445434121809a09cc0e78a9314b249dc5458a010cee46da08fc3670ac602cc3228c01063207445238aad11c62a6c54a8a0312521e72085c18b13ba042c01080a50aba0db408f89050fe227c208fc10b014a00842ae804d023e27945e489f2823f2ab447189ef13d21e744f389d71046124432e8f128217042c4f8859f13e5042e026820904e616f40da89f301e323244f340bb81760702076c30f0d6103762768af0819b05dc491402f842a00ba010c29300410316056853e814b0a4c0f040a38e4a1cda03fc54902ad015632c8598809b00bc50c802f01e224bc02a89d91df62892017c0f1018a00bc4638340805f031406e802f157606540768946805f01fc078857509660374026897500e2133406280cd07ee048c01780bd01463bec54380a70746350a017c56312922ae45298a93237e207c41187b50f06210c017407f80fe013406e8361113a03c409180cd018a01c405184a51df62a6c52386ef152e4b3495b816304da2a6c5018ac91e5d028e0a484ee80ff013406e8361113a03341e080f10aaa048c062807112922ae45298203153e0d5c0649299147a028c55884bf259a4adc315811f02c61a4c13680a514ce22f40d38639086e11ac1d1807f02ea35aa052c2f705060a5495840a3818a03740268a9f019223540388a5302462ae406683f70ac615d40ed817f14ce04dc09d813910624534189828b014a028c08587610396048206aca3901aa28d2091c0c5024603743a48563028603140918563118203743a480c501da048e06e874901e20d044a340ed9df62a72066c0f1018a158c06680ed118224e2076c0cd018a158c0e940cd81ba013403880cd148627fc541874906c2155430c8a81224a3cba066c0f1018a158c06e804d00aa01c42ba81b7038a18640e18123043a1e1449680ed26de15e425283610aaa180c4fb881d1046210c33e86290e761a4c1d080cd08e6060a10ec1b10c120c0c1d08dfa824728241d18122838b06dc07880dd009a01c42ba8749141620e40e181b125fd06de07880c500e224cc4fc849f00f220c40648a468307283448a89fa8247181c79640c5818a0374026805513e61584078892b094a01c44ee874913de155409181c313ae06c479786050606381c20e8183097e138434986b9219e2b240a989de830706c44f989eb0da238443ba81208247031406e804d00aa01c43a483610aaa186489289dd13de3cbc4eb412183620c0c6fc404d8242013450d412181ba06540268121024628942a082aa824715040e289788243013409140d58ac62c4a026c04d01aa01544f485131551035602680f1127d032e57e88fa809b032c06a8563118203542a080cb009a158c1bd40d581e2032c4a4854109dd032e02680c581e2015406a404d80e2015406e80c5036e060c06583f70a82129410e85630af6207c4118821101e1e0c3b582810d36048447e88931406485c25780a501460132140c1830a8208740db8ab910662a6a10ec18300e2015406e81b7019627bc2a0869b13ce275c48b8ed8834723f44eb40cb8a82277452780cb26de0c62065c9f9094a158c2bd88210ed6208c421881d06c2032c8768a450c5222cc1d083a30d26294c98193bd147d060e07881b7030608742b18071128a2d4c3ce88210ed623f4496418381e2015449540d595aa27c2062c0d501e2060c0388055148624e406e85411502278c34d8563094a15dc40f880f02422a1425285630aee207c3e2881d1dc63ba41cd8381115e0d5c5fc91bd2262111c06180c50bbe1b3432a8a570a360c4c85e82810542) (ReplayFast.packedGroup 6 0x12942bd881d1dc6008c40f8f4b148a0ca45234087803e294a021c3770db6129487d401f8022007c02180230aba00840268209010e025c1c0827101aa15142bc881d1dc63db4866818d13bd03560c6817e812f021c011855d012e151407a8578812f29dc1ad8a64810f008c2ae8a67157615142bc881d10523ba43b791d909be3cea021c0d5003e0554010804d031a008c2ae835f04e20824189828b0706025c0bf854506b2021c15b85790c522074086823b1dc64c0c02189ef0a5e194c39e94150d96279405680e282ff251c4f8837d0b59025e010804d0626008c2ae827104120a2c1c18abb0a8a0d6415b85791572207c77880970e621cbc3148693021a22e405680e3004a1c4494a93ab141903568cf801f82fe007c06a8749009a004c01082710412008c1c0838b031a060c3ff80211dc63db41ae40d582aa05fc00f80d5004601340ab82050afa03d640e88291dc61dbc0e4846481ab008c2b081490af2207477180f4803f0084026820902aa008c0bf8555003e1d241898271031a060c999804d06ce008c01082050afa207441188212606210c3b589ef01aa275a0c1c149128a11e4495401f809a05540ab8183009a0d9c011817f02aa15540d19365003e1abc7ba83150d6e0814314863b0afa06e4411871b1086180433e401f88c6007a0d1c0230ac229ac2a1849b104a207440f8ee31e9610ca0c1c17f0ac2052449b8351076505fe0aa89490046060c40e882902fe3ba4771876f14ce137c8ec8f5108c9060e174857c82ff05fc02683670aaa1cac411882910861dbc0e28ab9036a1abc7ba83150d6e1a44314863b0cfa06e48a1417f804201341048a790e9209c455c82030afa208c4218b8525fa28320aac155154e05fc2b08579103e3bc440e8ee3030609ec8668022830705fc0aa8aa70046072c0268aa70ac215e440e8021030629bc1898271260606344f44183809a00843b48a77062609c4981818d072d05fe0aa8aa915760b44011415583060554011817f06b624d452e8541003d05fe0bf881d0042013410484ed1dc611941c082711eda070a0aac023030605541a8837116ca19ac0a44155830600840aa8175179a013478a8021041213b42ba87570e163df40a581c114da40e432c82d9266609543cb41839292068c0c185a4834705540108a7902eb0d8402682091e2a191413892f682ab05d49cf81550f26068c0db81cb86a20b2c17f8a0505a2282a0dbc155273e05d43c9855d0af2207c0d1881d1dc6433477881cb036e09ea0e5c1750f2629bc1688a76836f05d43c981a31de20084026831304e24c0c0c68894834706dc55d4155a73e05542b0857910521dbc0d181c986a24a8a0d1c023273e05542b08579103a3b8c86681a314aa00840268209273e15842bc881d070209c47b68ee302ea070e0c6835c834705540e1939f02aa15842bc88210ed62074010804d062609c40c68749260627a44f7869b0345070e9cf85610af2207c40e8f4b1dc624dc48f843314d505569cf80230aba15e4414876f02aa29e426f81c314cd07160848a0c838729e42ba86910966264c18a8e7f03070bfc5064155a73e008c2ae857910421dac3a48ab915521a6c0c140d58da20c32052d277133500860108023809a004441a4021804206340108011038a02940e4802302aa01340ab80d50386008c18381490395029601185d5118602944bf81cb9176260a0e4c1c500462dbc5158371004205541a88326838b008c51e41c39476151400f40d5804628aa052c0230baa029200fc561003d02962b0802300420554515801f86e2007a011c0a501aa008c0e1851514d9035606a81c3804205540118561121907060a5906682af15d446840d5802224da011c021031a004402688350aba055c010815500460d642a28a7901aa1e845a387d909063bc41848011009a20d40dbc2d11551025e008872b02ea1e4c2ae88f51525008e0ab802102aa0134008809700462aec010815517822ae410193e680470d441b688350aba008c7d4418391fa28320abc02102aa0044017804d106a157404b836d003e03560088948814b063401040979e720082017c543152500860088020804715045544021812e00bc01089db094a4f8c0114097804227ca017c92b004300bc05281b7014a0de4010807106c6025c4a4927702921bf449a888f1289025e01080a50ac6252488888750ffa206c49f402f82ae060c0e181c1012e035421f88ed005e129437792771df60df439083190ac605cc2bd90fb165e007c70b881d0186195477492df09e2147c3d88207147628e45148a2b06b20c741bf81fe81ab03540e181830382025c25286ef1df601345e08b8681ab070c0c181c101aa0c6451d82d11465035677d80d50a822e0206ac4a506fa0c642b1801f09da28ac3a480d4838728f40e0c183036f204477487fe836b013455d8bc11571060e0c181491391060e5f5814903be271a04bc56302ea060c0da8319075a06dc38f872b0a8a0d643c9857b103e3bc439787310d3e070447a809683830c6447a8b7e836f28f40db8efb16f906de0ba8a350632070451581b7147507062a1837d0ac6136a0dbc54306fa1bf43a48a38836b498c1968a928307158c0c181b5063223d44c041b59276060c2b18bc9137623d44cc4183926206d40db81c103861d240c141c38ac6070c4dd890d1319))) (q (q (ReplayFast.packedGroup 6 0x153412d423f86c608fa1dcc3f7077d0ede1fb83bc876b0fdc1f041098c0e04221d9c409021101e603c8108875f123c08443ad891a04221d4c4a302110e9e203810887431014084439b880204221ccc3ff02110e5e1fe8108871f0fec084438787f204221c2c40b02110e063018108829b122c0a6436186c23ae20dfc363037d013e200804e8247048c4c240f196ee03c21bfc4fd1225075e2e281d685970b2c8d841eb8e8e07aa0ffc17303fd028e32280a286f7002c43f437982b610a21bbc5c50495006e7fe84bf00350dd627d817084f309e4124827c86e712fc4758ffd028e02ea1b6c3151df10dae37089c086c3376c2798ed086bf17b461a435d87ea0342063c0c712062af2063c0c701922c821adc96b0cb225ca1a0c75d0dd63eac8a38439163d0b4672d834105a10d6627d850108b90d5e6828d090ce2342a1a0ce5b0ce219cc73943318bfa01d441b40819c7e020467f430d9a960c3466e8d36865b2cfc5618b4309122d02195c331077219744c34329972e4522146c28d010f021c2178108864f042430c8086863b125c08441eb811607aa165c2cb0aa207aa18cc0011eee427c2288f7e862f0f74084402180422502186c0e901ce335a068c42d01a10c2604e88f6860f15bc1be8ee91dc64b7c3a090f3026e1b2c472821a8607489407642ff9266029c52241f983f224aa103cd030211034606881088293081c084c14906062a0c0848747150104265428149033229a417f88770ede04244ff42ff8292063c4f181971272498c516856f033229a417f90f3222e29f436586d3124a295a17fc149033229a4521818f13c6065c17f898886070c0c534819902910c0e5428303060e278a181c30305fe4e92183c18f02910c0e0cb814885ff1f5c7748939248a29ea0d4c3d5282e0f4a0caceff0b9e06a47cc843707a906360e1818d032a06dc0e58efb03690bde0378fb885e704e41a881c485af19a48de4265841e457404f82651e4e3ca416b427597ee412a068d37104ea034468d42e98b2a1de216cce710ce239d2168ce6d0cde39ba165c55101150aee7eb911485570aac46f42b7814e29aa155c89f00924592150c3d1243a1aa20dfd2a5037e471a053c0a703910a5631f88c4852300fc802428d8c262fd430c40cf9d06033c74c86731d2d033e74180cf0ce23a52067c66f1d05032e06580cf1642196c5b140cf819e1964592428186c60a2435382ba809f178402741d18c4a11a2068c3ff1a4d013e027847101a2074213dce0727924aec67b4275881626d20e8c40103a109ce5618b1d168213445a142718aa22ff2124c197049109b603991528493062c13981a3039606d413a81c501160e3c0e74243861e45da11dd10b07a63bfc4594207874e341a0e4c20713b2063c0e4421d85f61b4c97442078392081c0cb892e840f289477d8a18840b3d9c55040d381a62a4a101c92115a618c4581420182ee14c429b8179052200920e8c47103a107ae01781b683c31a248be41df9dbe070a0edc18b039504b609685a683af108401f83d683a717f4121410f8e4a46c496e885280230044087408b8022022a0e8c011094d073e0088ab4839700444f641c98022287a0e2c01114e5070e0088ab68383004455141b78022250a0dac0111531068e0088a368307299c0d18183126a277c77d8a5a834700440c78a60830700440cb8a6082ff37e474581eb1c49018e03191f882eb1c6c3a840f3813203cc994411f8aca1d1443888731e7a1db408f84f482b71c9c394818082af0044530415580d20fca0a5c011140d05260088a7e82730044526410d8022065c04540fd8782479c39984e081eb0dc42d040d597de033634988191d223b4204bc4592151021e3a180871d82101c752408788164eda040c0e91ae901c673187031c81010e1c181d7203a4a4a017c01102b5008e1fb808080432a3409c401f938e128c5de4013971225e2008c575003e01c401088ab00221cac3aa4011808600bc00f8071004600844558575019a0044866887510ee1ff43b78825236e1d5400f8071004222ac2ba8787140100460178043003e01c401082090022004c0438387012e22ac2ba8a650f0e29642a188c914b50336021802f003e01c401082090022004c0438387012e008c45585750292251c49a87870db625f449d4043819a1514017801f00e2008410480110026021c1c38097004622ac52a8043126d0336017801f00e2008410480110026021c1c38097004622ac2ba8a7714aa24dc3c383770db612941cc8a6a805f00bc06683550a8a007c0388021041200440098087070e025c011855d12920a3453340cd803e01c401088ab14f100be00f8071004208240088013010e0e1c04b80230aba22ac2ba8abb14f2299c1018787005e15ec414876f236e283204bc363070a47740a5830f0ff650bc69a4087803e0044038802111563df2026c725019a03b200fc011003e03540268021010e063404b8545126623cc4ee40d5810e025c00f859f1481025e00f8a51003e025c3a48a4f126612942be881d1dc6007c529802321e6035204bc01f1482294c04b804d02ae29142a1832a812f025c2a2872b010e158400f802112660c5c252859f148242c406ac18d13b9025e00f8a51010e158400f8a490a8224cc252857b103a3b8c010809702ea29041b880fc812f007c2b085411266) (ReplayFast.packedGroup 6 0xe64752409d813a3acc1c78ec0813b0e1c1d08eb8805f027401740d781ae00ba18bc317005d11ee23d802e84e309c401741b7836e00ba1fdc3fb005d133e9fa802e8493092401744c7899e00ba12dc25b005d12f67d1802e880f101c017440b881600ba198c331005d0c1e183802e896b3d1c01744b39c0600ba191c323005d06a60d4802e85570aac01744af915200ba256c8e5005d116e22d802e895721ec01744a98dce00ba253c89f005d12968b2802e89471d2c01744a19faa00ba24fcfef005d126e7a6802e8933200401744978ae200ba249c54d005d063e0c7802e892312a4017448f8e8e00ba245c74d005d11e62c4802e88e7161c01744358b0a00ba215c551005d10162a7802e876739341d98d0687ff162c01741d1805e17dc2a7850f03a206021fcc3851cad0f76368847e875f40f481c8268803700bc2b8871100350d2e269802e869316441eb42b18b662eca052c0a5135904361b1810d05620b2a031c0631f8d0cee0348fb8865b0cb44b44337893a2b1a19ac3a9063a24ea103c42b040d073e0e7802e807300e43f44313841243c478c4311880a00ba184c7cf005d0bbe017857106110bb638c82b79be616c40f381f319e50ad6683839b1ca508ee42d819d801604fa0ccd0c91e9e47a4068419780de3dc20c6cb5916c212245b4409d813a02647a64139875e1e62095c72906920d2c19b831105de26f206bc4c7099d011e02380d681fb143407e4013805e162c009408b85224e82009cb0f0026022c30c80d0814f0ea41d68dba811700bc0b781530026142c37680a70eba2c3c1fc93f5032e066404580671bca0244148803b0c321d441ff8138811704ac04586190ea21cec487813984fe112a045c48d0ea1004e0a9801302de1e92009c02f02a63d7c04582eb061e0634043906f06260bc417680a7161e063c0cb88e500263dbc005823b02721f2c13d83a9132104e64fe89d707ba24b2009d06f1ebe0bac17885910bea0f5c1e89359008a1d4478f8f1504f2336c6f990f70025022e7af86ed09fe13e41618f6f031a034c043813900b22c3c0458197033a117c442419d961e04e40458197010e067466d82b5061e24b483785aa856b38740218bec833b2c3c09c808b0b1206640cb86ed014e1d740ce41df8326275a0cec75104fe0d9c5a5418d961e1862045c18d0ea6022c0ce40a782a6016401785710b16029c47290eb0dda431c7b7800b212e0656043819501a7077c5f440a7805e162c2b88b0f02a6029c28585091ebe1314175830f02de1b142e78326814f0ad439a802f0b161bb484b80a7218e3dbc043800b0475029e01782b50dda425c37587350e66162c0cc819b161e054c26780d10a6605ac246833b27361b142e880a7110a4612053d1a3088a103449d81c901a60adc7c280a6856b00bc2c5819b0ae2063c02c8b0f02a61944940848b02d6412c19d84cf0a160cd41b182b50a6613143f0870d086a11e45ea80bd1e22105c477840d01ce11cc703448b961e1944187802f0b16054c0b8902f010e122c386850a891b00fc11d419b832e00ba009c96312ca252c009819b12d1122e2e185ef0c210cee187828509162d142b881530486217c83592a9032e379469a82eb1fc20cec37587e10302199c3d292510c4d122e2b8830f02a604c487587a504850c5e18b932c814f029c5434481833200ba23fc56706e23b7488b447da5de1964792447b8a9e411a23ccec31d4e0e1c75d44779b261bfc6c84473842e0722235cfc71ee211aa200c5e708010e5e74f8d1d072e3aca238d01921b911be1d38d2888cb0ea41d6893c88c7092c26e844f8b22055e0ab80151edd0eae2a483aa889b052c76f42f38a0a1c4406842e3977e470457f41df99560e1465c41cf8b16021a0e5c1cb1a51070e1b781c283970e6c75d41c5875a447a008c1970021070e0a581a283771dcc01441b78ae2352417184ce836b3a9c1d98eca834748ac11a418b874e3a9a0abc593079a10f20a5c353039104e646e929c805f04e40ab818d0316072c0da802f0022077c0e481c3034606ec72e926c827306340e2818b03960dbc0da81390386445443b876f08ea052a0abc1b702ad068e26881a2836f070c0c681c5005e022c0e78355036a052c17c87de8317062c017c1c3031a06dc01782f3038a3b7c0da41df831a07141a981df0369112e7318e4d071e394a224c32f203505762e5864702ba2f9a223c16f010d06c60d88df28883187441640239076008a21acf99270d10ce42a8ec88853364c6b484f31b09107614b8da8882f361c6c283991b1510466c08d85071e362a206cd5f1aa20e3c6a9440ba2ca4eec1914409856604d2184c54d097e43ac184853c880f15c47bf44058b160342200c105059a1b7a18bc3070fad0c0e6e68e7b09e63a4a124d0271c0631747a341db96be2c6459186a316cd07061c1830281fb1d7414a40118116073c0ed82490022152407e836f220e072207ec3a303890046008808b07461d62008c0110492487c0e040bb87821c9407e80bb09c210dc044899e823f0c5c1d6837d0da2196408f428385062aca0bbc17902ee14e21ffc367121e468a1fec109070225ba1fdc03f03510fe62918ac5218e133a1fbc937081e251a1f9ca870b422a721f0c5a114150f761b78193152a2a6c7858a9c877f491454f43bd9d7e3b1c1c38eaa84b7)) (q (ReplayFast.packedGroup 6 0x124c3f684a711321c945a681a680a301ec25f84a5097a023c1e480510fda12a426785ed02a64c52028c4bf097a023c1e484a50b9e125c1ab83e507ce056c07e8051231a3e6421d802502b24c5207ec4a5097e12f42e7808f06ae0f940ad83c9092e12b448c81791f3210ec0d38750811f12fc25e84a500f6125c02c861907f6096c1ab80d3001a002c0b28f9880f712fc24b807b259a129425e80590c320f3c1b983570bf2412c0ca407b897e124c24b816b02c604c40948ffd00f64adc1e080bb1132021a03dc163099e125c7fe85f9025e05ac0cd807100b218640ca80d31ebe0b0c0438407079a10dc0c08f290ea212bc197833304de09f41684071892e0c7c0db838d00e212fc95b93ef094a016430c845d02d6034a038c1b70902066c244864503560c9c18f807b00e204dc0a9808f153501c603881b7091218fc18f84ba81ab052c951407b80e206dc244863f063e12ec193856d019201c40db84890c8a0e3418f807b031e12040cd813702ce05440a980fd01aa116c0e18efb176d03560b380d5036e122431f84fd07ea0efa07ec63f0c8a1c9420284971ee24d64100853d098a0a542f8827f038e0adc0e182ba81ab01c418f8618811f2a7c96f879b10ea46f4369818280e3122439c807103b612342688071071a06dc244873903b6123407e816b00261914193831f00f6063c240819b00d2412c863847701aa12d405091990246463c15f808f04ea274c9298bc284eb09d449e844d135509d61d48efb1c0e03ec5cd4249975e268c77d8baa824709d40918d7883b701c42448725036e01ec068808701a6442c1ac829080e3122439281b700e24b54068808704920a541f383c51fbe0d62038c1b7091218fc3228725071a125c193831f00f612040cd816b02ce023413f81c700e20a54262828f085501c61f2850b0d9640842fd861703b609a4060872300e22d9a0edc1db00e33f7403882d88913120418f875088ef06dc24b853308a6407c8cd85ef010d116e23b8d7e88570fcc18f84971232009428383e707561864885808687e710140bc8f16871b0c7c2409016836f06dc2408a6b033612040db8937090206dc5368327090206dc2448a78857b0af449d849517610af624e8487135106de193836f0c5206dc15e831d07e649143ca8ef1071a122455d431d86de1bdc1c987d71dd247941f942bd836e0c9c15e8a931df62a1a15ec1b7064e0c7c15e8ab909122a6a15ec733036e01ec31482bd093a3f6433e42bd836e0c9c1b7883f108e3ba43b791e510ce26240e482bd148d06de18f807b033618a449d81b70e6625144a4893d090e3f642ec42bd8c8218ec39c8733063e01ec083912107b20a340b58167057a12ec1448fdd03020ca418e41b7833624ec31481b712910c9e193818f13e50efe20284970a0a109c579845308c20f140ad853d04022f2a1d5c497218e466a1abc4c702ce0342193c499031e066c495818f06e218a488e89e6863f063c2408629091e0b3c18f832715f22c441b8911d16110c9e18f848f15760df418f82cf091e18a488e8a9c863f0b3c2408629063e0c9c108837d092e4e943eb880b1dd247042a49245097e2a52193c31f059e120453c835527261f5c77483be863f063c4f98499031e01ec314835525460dc43eb87d910163b8c77885110a961524396911713d2279434986cb094e0f0400d871a859f123c240819b128e24dc4a48355044b3b7c49e41c58a9624ac31b893682bf2afc5988b29081e2cb20a6c4bf097903f67638ecf07423aaa051ce7f1cf20e9c688407b8902066c03d80a30c5224dc4a481c51279028e0cd807b092e028c202816902da05bc178818f09024b3427080fd010e034412484530b9611841e283e711d2056c012817908ba13140c08aaf0c46027c06f875106360db449b8229129209fc160895912ba0eac4a640fd82d21c640af407b814605a403d82250c7e12ec07e807b0902053418f424981a2021c392849709c20f141f382951fbe25b207ec16d0146089439984a50c8a01ec0b4816f0026138407e414d814605bc043845301a2089439c87330c8a05b4240819b049209fc9c28af718ea47d472b814d0529089603d84de82bf170425d407b892e028c0b4816d02de063c240819b08b60dac38c815f010e172c03d808708c208942708aaf04fe0a861ab86c301d6395a112d10b26b20ea4972414d87ca0ea2051c16902da0bc40c784810336028c247845b062a0c6c0a6822484ef0f84500414d829a09dc24c414d872a149c3ec8ef1112a0e543eb8ee9029a0fca112c93b129224dc1b885a1128d06de1b885a1227a2712051c16902da05bc0c784810336125c26f842b0e661ce425282a1064e1acc2e583d9001a138416784e3121e0894262875d0a0e06dc8d3935901460cf45e5826f127624f419584871961138e0cd8481031e05bc0b6816909be0c9c13f82cf88561ce439984a5054213842e583d90d661c9463a84e30c96187c311935919b61394434892b128a252449b82cf030513961958e6689c731d42e583d9001a125c48784c5014513865cb92d4864f05bc0b484df0e7205b439984a50542021c1948084854310ac150832689bf12043a844dd892a2a1a008c01104fd136e7668ec507323af215dcb4116860aec56144d79cf639fc1c38e7889a7394c72b83871c99134604e8e9f1d3a) (ReplayFast.packedGroup 6 0x37e49ff8e40806f075c745839907fe39fa002c3ff0009001e2b68138800b0014091816702de05ac0c7819b09da01c40038063006e3b0c7188da71bb215ac02b85b900ba4afc22280fc806f018c0038071000a048c0b3816b09da027406680371b5e377c769805d0b72110c07e403782ce01c404d84ed033605ac0b38123000a01c40038063013a033402e803702ae19bc1f88dad0a1603f42d7835e806f01742f181a1087e111422180f3265236b46c68093006e044c123875f0f4e075207ec0370226400c1db409d800e01c4002809d019b38dc3378e38813b001c0b3816f013a3a3c1638dde813b05bc0b380710139030624a893a813b026c163866f1d19026e3378ddc80c7001c0388005024605ac0b3816f031e066c2768f1100ae0e841c380630136142ca02809c81370fc40ab40639d9a0fc475e40579c623b146d38dd90ad6361c02e85e30226091c41e8140800f059c24b805707e217ac28580070e22121202bc47900ae059c031800502de063c240819b013603f415e80c1127612545478b4f019a195a07ec2eb1cfe3e2c2b582491599030624e84871279026e04d85f30cc63ca43948fd128064064003409b892e14cc31291a50a0d018e0388167080a12cc233853b228e069c0ca405780e2059c02b840509660814372914680af066c0c780571dde0014172807102ce05bc9948445022a026c7168062813738c4760856b03de2cda031c19b02ce05ac24b83350a7211e447440578cce3c9c247800505ca01c4091816702de05ac0c784810336003400e8179002a083c194866302b610ec25980c100c624ec04d827f2302015c402409b8c9e39049b68b3680af053402b809a80c711140318d8708863632060c0710966199c1078179003a0034793848f05ca05340c784810336030434e809b059e015e02b864f1c82395c9b684951671015e05084971fea09641178621057e1a4c02b8a9101fa149c90485491511015e24e8ec30ad601ac317818d158100160b5816702de12040cd806716e2004c0ac808d02ee14e40028db307fe001c20d814d092e015c1b586e9025a123c38d8f270d8d015e69f8f3104ba097c2fb8071029a3ca43318f2704ca1d44394885701360d9c257400780264f646ca8424800b05ac0b38b7102b2004c29c809302ee0b14091816f09da00146d78e8f1bbe00dc08980070832142c75e85fb00be0492003c4ed00e23b1476985b908860edc3f1878b0282015c02f8d8f1d7a106c003400582ce2dc400980050836106403881579fb619c43378eca822b353473f81571afd001e0e982d0800b059c5b8816b02b2004c29c8177058a048c0a6816f0902066c276850b098e4f643658dbd0bf60b8416e86eb097214cc29a8115000e001473d8da100be17840c1c113025f3fdc1da4115841e1a74135822304fd001e1298dc8800b083c049800500ae017c6c282531ca5001616281251b4a17841da87ef0fe63d143cf878f0282001c0028115025e365c2df92d7077210fc2a381831b62135442b880d0b921a0c2208dac8307365c3498299057e06f410a80bd05fe34e2097c897025d049601b811302821e343c787890ebe1fcc092858d033e0ed470082df1d7d048e0b3816f02d613b473c8dcf1b46044c0d581ad16e2004c0918e9d0306017c75481410bc21e3c3f983b4830706b469f8182824706b409181d31c9906b60b3816f1cf206ac0b58da31b9e044c2768e2900ba05043c8878f0f561fcc1b283f11b9e0174276850b1d3a17a41da94048357373c16282c716e238a2091cc9902d6368c0b38dcf02de39e464b819b09da06ac2398419002637b40918d491bfa406471481e7204a3ab20d5c18300e23a7c754866f1d4d060e6c0819b030600ec1ff80711d3e3a9c0ca8e0f0ce63a920d3c4f90bea125c8b08662832b01c401d81670336142c2638bd5110a024421287111b29060e0cd8d5102ae0ffc74f417d83de45ea0abc48301ce01c423388ee813702dc05e809b096504be1ff8424802b003400a8090824714cc1d54051892e124c25f848102d6466c0288c0b067d03f657a8b9d256a2ec2078c21f167212544b34081824602042e292d102de109c30c408181fa49cc0c7819b024641e40288071092e142c282816902ce0544040827f20161d4416587350a6e09e425b861913660a34078833904ae0ae40df899d214d03c6165852904de0aa47e391c6810301c424b85050ea20b2c39a85230a1605440b38169026e063c0cd812301fa41e4028812f0c3226cc805828d204e160c15b82b90672099c078827301be052c11a87d71dd2055c063808102fa2b320abc97312c23e144b5412f85961cd442c839f047e009414680ad0d65048e07e849702c6142c2f6848481fb004c0a980fd02d6109c2e284ba81fb2d1418792d10c2502fe24b814d094e058c09888991ff9023e8b0823880f7124c12d80d3001a26c2028c493092e01ec028816b02c604bc7fe84cf0bf2023c02c861901a6065480c808702ae0aaa047c05102c6133c24b8ffd0bf204bc094813102d605b403d8493031e12fc0cd807107ce06b40bc808f010e418c1e3815b05de40643a8843b01361cac25781810cc60d3c7c483670cfe1d7407e830d092e02fc15e8495093a08d417187d6817f19b47ee8e07017e0e946ad40fd9276033c6dd84871fba2512047c1790bf2)))) (q (q (q (ReplayFast.packedGroup 6 0x35240cd8cdb21ee24b20d2c479091e021c06881a51e4e352417b81a70bea41bc1ec809d05ee17d40cd8fb90cce198c9e784490419069e2e591ef046e3cac2248312834b021c83780d11a920b440d2819b0b5624b20d2c08723de0a820d0c073031e05820ced1bb002e44b20cac4810ea2405c39a91a2831b29ac4f28a930dee35f4582839283170fdc495418593ae0dbc13b4183925a0f84563870f16b505f65f18d4901c606947b1416582de0baa093c6c7024e300c26583f282b3108ca0241578c9a07e41018d5682ab25044a5896712e625941ad8282829b0c6c30c414186de0b2203dc08700f6034209fc467096600149f2909501e504e61388bd91e2904ce22e83d8825f2c442b68bc4824b358c0c28d528247077c50141158336086a089c481126d04166aa8d5307363362081c19b012103fe21a845e819b066c44283ee8197002404340c79222266c4b482f513150306774856f0c92031c8f0406580ca0c1417c89a280cb26ac17e899a80b72cac07380eb19bd014659d8f568087010c24380c0808724f424e8a86806b010c24080348087137449d4035893a0af40c7893b090e255c20789c480631204066819b08ca059c004819b043600fc21980350b2217b42f983d7031e05ac0b7922d1b0e3b0426d8433033603fc0848e5706b6463c3858e0724ae280c01880c9157d00d60cd821b086605ac02d8043020a00d2021c03f03ae040c1eb403580a2066c10d84330df20b140b5816f00b6369c0c7803f079a235c145818103fa019443c899d0cce019c0218fe91fea0b9c035870b006a1bec5f2405b80a2063c0cd821b086600fc88584610b963d9c02d81050df20604089828b0c46361c82e802500ce42cc30a827f0eca136c13480ca8227063c0cd8f10820b1304342832280b7101443c8aaf08064cba028c03f00b6274409f83d5091e1644028815502073c9c07fc15709b500c601893fc81fb17ac7b340fb886e10e40c083eb0049035e20285f50409012613f860b04f1006e00d83ff00920e6c761401b80360ffc0e58eb68093006c1ff81cb1a4100a692a840a8037006c1ff846f1d85006e0148ecb0036012401480d7197a4f94128909500164e8420380f31f85006e0148eaf0bde42546e993e509da006c7af8e2b0092101406b8cbd0c321bec07990191daa18542e38eb11bfe1a040f4840081e71c448a340498052035c00d8cbd009203cc0c58ea281e7066c258404991c2125c02481a9001a002c7b781650b220f447cc82aa81af331c64e85c508d9006e0148d191a6217149f2825100160f5c00d8fc2805300a46944097880a114423840298052035a024c4631ca100a61c286011d8600a4431824110c638dc85c90dd11c21ef46ee8ed508b2363408281bb1ac100a61c28ec3197e32f424b83191c1607dc0148493097e14f4228844f17f500a646d8f5f1c6e025c6b0849709da32fc65e840508a214f480c84fb1daa377416681050f521eac3c7877722d600a46d68d8d00920d2416140d78c0206d2049c0931aa9027623484370cc500de01b8e7a8137027404d80d7091e078206bc09d0c32026a04ec3ff21160274066c0092059027603d808681370ffc26889d10621024e6a983991abd01ee03d819d04a101ee04988e100b212fc24b849301a614f422783d50496002c03d40939b820f4402d83d30b224684068401f8776086a002c05d000a017401d8803031e07f4830809302de05ac8fe861902ce135c00187150e220bac21983bd057e0eb400f8299171e49dc574409380ba200c30c81670e220eea032c0ff27e101761cb805d1a2e0e1c68d4063875a0ea44b5406182ce0c0a02ec39707360e9c74e40379d160e3c73c403181f61072004c19b02d6059c0028057099e142c26380d70a6a14dc2628031006e002402e841f0a7201c402f8e011c5e212c6d28b711b7a0b8401a82c527b2083c08193391d7d017e81390a7015a11ea02ec009006200140b3819b00ae004c5b88e2e801300dc018800502ce066c02b84cf03ae00fc0b7816b031e00246cc805d245a427c77f82bf1b8638d46b98deb0226067c01a82970f9207d43d1896503ba2afa02ec167000a066c02b84cf03ae00c4004841f00e238dc71a86731c61002601b81670336001402b84c7098a14dc29a850b099e075c06b803f02de05ac27688a300ce2dc46de82e10122009416293d9041e024c99c82bf00ba376c6d58e0900be044c004405d80ba365c6d881f5053204ca02ec5db00ba36e46f080350205017602f8182806f00c400281670336015c26781d702de05ac27680371c4a36846e68e7b1d162dc4089805f0bb60b1409740099f2e067c01a8008806f00c40b3816f00262dc471240318336001402b816702de05ac01880371cf5015e01f8069082a024201bc03f092e13b401b809100ca01a40eb8eff1baa369475c88131d7d00de20a884b1baa0a6c6d24031800a059c1ed84cf03ae00c46ed8037083e01c46ec86731bb900de6ed839907fe3762018c00502ce0f6c26781d70bd201840e6803f02d6063c0cd84ed00620b1c01b83b507c6004c916909f00ae45ec0be81e71c11015e5f08d6512ce03245604037858e07343f987f70f1e1eb40a0901102262f82018c00502ce0f6c26780d70bd201840d0816f02d613b46d08113006e0ed429c87f701261d9c01880351a9a) (ReplayFast.packedGroup 6 0xc440b7861704f20044015817f07fe3b0401880a703820192015c03700ba07d40f78de9071e379a00ac19b00320c4400a8009031e3bbc1ff802a80bb38240f38e34805705bc0cd84d10126105c001803f01ce41840154019816200642fe808500ae03ac02e8075271102c624080eb010a0f0c02b805d00ea00642488405030200cc21b810b018211a2042c0eb00ba01d400c84910936127c21c80850bf217f404380b10c2e0e8c052816b0c8a08c46da87510e364d3c15c82870a7102c62488446810b03ac02e807509220212052c3a300210216043800923d501d62f784130936127c21b89cd010901760cd80eb092202c400c80a5090202dc043845507860f7c008805d080a31d40858331207201d42fe8d4917c60b5444680e105a62d441a38189069a46641a7816d048626940e481b1131e266476f898a8217004487b40b7802205bc00490390c2d02c624080eb082617bc05280190922101405881810afe184c00880b7018301c481c40b787e20bb2058c4910c1e170c2e08413096602dc1f88439016602c413f939c816f10e45f180b3016209fc3a888b31b2a063c15740b3833602da052c0eb0922101405280b30bde2abc2bf89cd030209c426f40b3814a02b405980b5003203ac24880c100d20094240816f02d600240c7903906764b9c30b804904660ce45ea82a28183029408580ea814b10140758491016a02b402b83c30826115402d801920724e2202dc49725aa0f9c0ad89ca806710140c08aaf28010066052902701d6016c01980191e2a41bc240831b0ea10296075849100b6111c019403d880a00f202dc491080a17bc20985c7030200f621b857f18ba12d2019c19b01d612440198069082a00f40048f570b22071c07d80c08067120400080eb09221014043803307820f0c1e2906f204e2f5c70e8ff5225e0d8c110891b208e443423489af086206042fa85f907ca0fa410d8f810cca1a541b48279114a3c1c12b9381026e049c247805b019e0694052895480b70c3402d81a5035205cc2b481af23ae1f1c15841a995da1b6c57d41a585f204b41c987d71dd2475c4ef412d86aa2992093c21b024e0446088805b80b6358a093c065019d03ee116822b093d03c60c08879038d03ae0cd80f11bda03aa078c0f101f60024075c0eb01e2073a07dcf5f205a4e22078c3ff01d6066c845813f0c3103ae80a83ff01d6101407880fb0ba6012c83781c7213e3fd4471891b074644043a840fb80ae3d7c9c440f180ae3d7c5ef938881d70ffc02b809781f6398a048c15b0786016202bc19b00ad017602e8df303e607d4684405d9be64c1c67f402d884e0172011c6fb0c02066c0058091012e03c409383ff010e04b40ae8df321ee16dc016892d004603aa0aed06f0096409c2e990a706361e041b184a1026212ac88084c3221e06840b8412d801618041ff80870336049c04b8091090200cc0c7848f1be607dc72b86710ce604b449d81c512e104b6074849d066e437c5ad40eb9c3203a40758d6f12023502093c00b1a0d03c604b800b033612c407d409798ea002c078815d01f6115c00d80911ebe1164300812717ba335404b812d20de1ad4466412d801612046f9823d21ee085c0964127801603c40ae80fb08ae006c0488f5f08b2120463b8e1b012e07c4735812720de08f49bc812d962a2c5c2268b1a824f1bec149831b108a390207dc3f91a0d03c6005815d080a024430083c5078603c418d8127092e0f94096921120f2056c63a8d4901f6387480c853d09f6087c4fd41278c02002c048815d078603c42489045024e17e47ac8017225a31d421a815b080a069429e8f290351049e81c81eb06360a4c248800b208a1bec38d86a7035610d40938c67190a2f6c4228c4e824f12441e181a507d217d40d481268357002c5ee8c8718a221146344127880a049c42981708353114c16841a5880a056c7ab8181002e10dc93c40f1801605741e183c50c021244822809101e2123c0d28d4900ea17f419891831eae10141a086e91679069670e84910902411424789fd013a0b94029871b05d61b1c039859d1ead014e1fa8b831eb1008e2ee8053004649920aec6010766042e248808681e31c5c3898091062a352418d800b0c0205b40b481cf20de37cc87b8e1b1cd639a46ce8dc9059a0a7459340cb87fe38fa048c00b0c020c42005c1590906042c07880910016023406583ef089503c60cd805702b2120c085847901e205dc63c803107520ff2078c10b02b2059c240819b0012086c1dd816b1cc619cc33884351cca399c2e5861f0be638141bc853308a60572048c1590906042c04880c101e10246085819b012201a422540f18216056424184250012059c0b7819b0a3240e40b280f082b30ffc72b410b833612040d281ab02b206a4085415989da34f40b383bb02b2395a0d5c16709da34f41dd81ab0c1e0ba20d6c19b008506ae1af83ba8353120c0d3c421006218620d2c0090435042e24183f109a503060438425001205bc81c864e813b069403882d1034a01c423c818f01a2066c2fa81a9018240dc04e40c1834a06a406885f5031e149c23c8435091e021c8378d490902069c63a84551e4e0f5c0ad933f07ce40645a886670e3626741788229072206ac3eb85ab1be6275c060810a8357066c4a482c1125506a60438f2707b1069e068808720de)) (q (ReplayFast.packedGroup 6 0xda4501800713ad00ae816802987fe066c24b8029080a1c4c2458315063e063c0b4836b228e000423489fd0142275c2938a03000e24b2014c719001201ea013c19b096201ea010c4931815007e5aa872316d500762ce80008033021c19d8424802f3eac2e7853d1f321d6a007c3ff09a1001600883ba800712a41a593b31235000600c819b00060014248818f00021094016803d0b8e42d44e68177002a225c00f80fb10c209a2000c0050922000c00080190ba6012c837902706c6003c062801700660074068800902d602240bb8695003e00840e08a5f0de50086813906f06c6007c0008f030016096412785fe803f120413c800a803b001400185d3204e003c837804b0002108400e81c1004d007600c84810336000c2e99027000a003c00b8491006641bc30680810be217b42f58421003a01244788cdb0656008473b401d803212040cd80050922063c00185d3204e003c00b803320de1834040821b0bda17ac2108389003a2f7c77a810d022201940108d4f1cfa3454744807d1d35005e00780050006409c837804b0ba612440c7848100323fd400f800b01a2005c1c4802789220c3c33380f115e617c41758145029e267200bc0050922006400185d31fea007c00580d120de012c333801701e20a141878af31111005e00f80050922066400c80030ba63fd40cd84810016034400b81690d19007e0019027044e174c7fa800f20de001424880010336120400c81c1003e4a0c94a92b3002e034200fc0030ba63fd400284910032007400580d0803b0cf4001800120de409c0e0800f0096174c00284910336120400c8421002e228413489b306361a3200bc017043619841dd401786be142a007c0050782000c813906f0096174c248818f0002066c24080191f1e037c0768209001e0344036801700be036c787801d23fa009c13180f115e62e5c00f402784ce26cc18d81710812322c5ed401d84121014234823f0a76095c15982a524a9005e002819b0922063c06f80030002409c8378f8f01da003c036801901a22f7c55786450bd6183477a861a801f066c20280050922063c0018089257e3dc42348bdf0015001600180010336006400282ad001e41bc813818f1f1e037c0768311213e41bc0c7813103360ab430c814d0d6a00a40b8400f87fe00b2002c003033600641ff800f005a13440028de51fd2186485a889104d21b743e6400f87fe000c00c906f213e409c471906f204e0d8c84f81310096066c240875106361f0c018817106720d0c06888a11fd2012415a8e56800b120413c800b0291000e0cd8003001e001403385f11c1a005c30c917d07fe04fa00bc00f00060014057818f0336019c70685f102d61204248808d002a005c0088aaf133a2f5409040178016003a002c00f000a002a00ac02f1ddd0016007800300320ffc00b80150bda069c0c78481002209e40cd8009043605ac0b78005046608c425a84391dde059c2f2842902ca10cc18181250572039c0634005831e1204008827902d6066c5ea8467257e02b400281670bca047429c4015831e1204008801504f2066c0c08aaf0b8a09c423392bf000a01244e68ef4802f12040089175002b164c2cd843710f218f483480f70965003e00c800f0612000c1ff802d0b8a0d7c00a89b3002e00b42e2900b06be10140c7819b090209e400887510e4a3c5409c8693032a02040e084550436007418584351012009c0158d2f03d238ea015c4810336086c06e87c10056195c5d740278902066c10d82790ea200441048ddf004e10a412b8c310a51009e240819b043610cc21f813b004d00ae0cd86d10db609244f7402799ca375c074804e803b12040cd80110ea23c540ca80ad0c8a10140c78f0f00920cf421a810e802f00b42e2900b0c26066c24082b7003a005c10d401d82d22e5a00bc16907750056001801907fe00b42e2835f001e0f14184819b0c1a273438c8015004e00741a3801701fa0744130825f006e4f3c27593d9005500de8e680ad01c6050c06c402b8902066c10d83ff0006003c4e68015004e006401685c506120f14306835f003a005c0e88c7504be09841a3815b07764acc0a284cb01fd00760cd848103ca35c400f4017804e31d400c802d0b8a056c1af8347211a01c421a81330996007400b80e309d5009e24082790022095443c4015800600641ff802d0b8a003c306815b0e3227341af83c50612063c0cd8481056e2f4c13c801110f200cc12c9181044603fc08d8bbb0995003e001801907fe00b42e286190c2a17c438c852c80070064007800301a21164103400382ce12040cd8009043605bc007803b0032063c95f801500ce040c248842500060f0c2308027060617ec6de8347030242347b0800a804f019c240819b0012086c00c81f500160d840088f610bf6163a00ac17f004e0172007c019062205bc007801502fe009e0fa9056802b0c440b7805d02fd003e00c83110016003c00c8491084a0f0c18884810336002410d816f04f200441298033000617ec00a81f500c10056240819b0012086c0b38360801f0064188816b02de0024240843f002a042401580670206003c013803f081a00dc2688dab1c12120c14b819f02b209e4008818f1ec2094c10a887908220254054877b0efe06443d181bd113616bc6e8818103b2242a015c19b002a042424080590032) (ReplayFast.packedGroup 6 0xf649e9829e804f11e40b4816702c6003400c842d00e610bc2478145004a05e401385330a6a00ac06d803f0e35009e216807307160454217813700a200862478021004d003600c842d00e610bc247800d079201141e283cb1eae166c2fc843d01c601f405d871d017100ae1bf84cb0d0e01f2013c02700b60dbc0114027871600f2011d1d71dd21f5c1c9835106aa294200cc42d00e610bc247831f09f64b54281807d0b9e056c01780190046168c35283d9001a011421e80bb0169008e2e7815b003206b434981530a4e04dc0c080230792011402586c7238e052c08180810a2215bc904812e804724648c6808e80330f1407b891880170ffc2478097004e002c217842d00320274054817105220e2c01181150056019c01c803300fa05f48518ce7140500ce04e86cb0dc6149c019804308fe2c2a019c03324ee04b423f40338ad22d54040813d14cd00ae1c590630e361b2c0c6402381d6018a00cc09707160ffc013800b085e0a44216817108f2123c00c8115063e03ac1f384e100460044015803320c61c6c374852701b2339c07e403387860244042803308aa0392015c07527fe174c0194019812e0ffc00584ed004e10bc2168171091e40e400f8ce700ea428c03380190e35007e5018565009e02b47738094803310b427690390716008c13c8011085e009c24786cb15e63d640c3805311021be47f8828127fe08b4073866d03da280c02780ad003e493a005c09707fe0024049801900ae0e2c08a8077004e123c067800b013a06b40358a03012200ac03e86a720de0d8418581f5060500ae38580368017009c03b800b0716045402b80cf04f205dc04680891d8210cc365870b1cfe00ac04883c3006e1be455780330706021407f811b044500de0b5868b010603dc29c402b891e061401581f5006e41bc70340cf891e16742c8859b00d610cc36585f30372149c08480010c8e00ac067410994060424027c04f159d01ae04e8063835a00e60008a028033002404483ff00c6006404e81ad1eae0074501401987fe018c049821500120234013848f0032133436e93f3210a40e47038e9f00d600e200cc09701260024031838b001609e4044816b1eb23d5c81c8019022201f42ce8591002a03ec36385e5068904460318f5700321a247ed410f86e227ca014c3b10051043621a88068217066c0cb4017886a005a084d237005100560cd8014820f066c09f41038336055a07ec19b030503de21a83f2811f10d404740498336012207ac19b08d503c621a82f281df066c18340ed875200a2075c43506d501e603c802881d3064c01440e7861a00a2072c43516a1038e0cd935881c3066c99840dfa5ca00a202ac055005103760cd888481b710d47cc40d1886a2022064c4352681031e77d8028818b093401440c399b600a2060d263005102f621a91c081772f2c01440b9886a214a05bc19b1f9502d621a8faa816310d428440af818600a2056c0c9005102a624e8028814f066c05e40a581ca00a2050c19b0171027624a80288057066c293818305f204b423f802b174d00be0cd84351e6600ba04cc19b1406060c23e836f13e5025e24089e114f20844014409596aa3bb202dc9f101ea27ca015c5a1157500a6240819b126e066c0158945091e063c0cd802912760e2c0c5402b831e066c014893b013a00ac04a81c88057066c04e838b00b600a449d85a1128e1c94015893306a20892015c19b1256025c0e0802a812f066c495819b129224c489988770ede4c5a015c19b126a0bec4a4802b05ad025689f893c81270294005406d892201b405a807108cd0216012899d013211ea014c18f012e027401480930716016c04a808525dd025604980a11f0a025432281c88143066c049848f25de21dc3b78873108619641d680a112b60e0433a862925ba2542050c48f0142066c049848f014e26547c288e30391029e0cd838b023e086c08389328143066c049838b062e066c97788770ede11d44b74095886a101424883c117aa02ec09484bc80530274014819b127a066c04992ef10de21dc778876f127e24cc435932d128e123c4a24029831e02740cd8093127a00a404a92ef10ee1dbc8db892c812b066c049893d126a02547c2800103921c9c0e0409d8336252204bc19b127902560cd892c8127066c0894029833600a2042c8770ede066c9d28946810721b4264408182f6068a02ec37d00b901f6240817480eb015c0ae406d89220dea033c4912089019627c819c80c710942684061882608ea02fc4050afd017639081fe80b7066c02d837d06de26b202dc19b12aa0dc44af404f9dbe010e1a88b6b03d6277201fc16706b900f60cd89e514d60c7449d403b83360ffc0218ec8806f04ac0e04035912241bc016402f9ee214f2015c19b01062522014cbf31255009e18a816f01a2352418d808720de009c178818f2712066c40184811666048c0aa40278336125c1b5848f005200d4000848b02de009a014c16f091e001c04380d125aa0f9c240831506360db4837827b004e066c0c7832d0a4e060a013c19b063e0c6c18a80d1010e125c0038405208a0f141e1871301de27f48a3891b013a016c056839c8047008c72c40078e32001c1ff816f01a1001e1ff80290e320bc401583150636066c240886307da416401387bd0b3a00040c7806302aa4b9404b80a10092))) (q (q (ReplayFast.packedGroup 5 0x123c00f400d826e0e2c08a8601091e183c00783c50826004c23e800d006a381c1908a5100522baa006d1cb0c1e4e341448b7901a10016247838b01da0274307800d022a001409b816702c6003c1e280138282280c000801305124e32009c02313cd003e1368426800b0454076860d001e001469e8171013a03b406b8f57020240e400a801300d5005681c82eb075e087c5ba8bad01822bba009c279002201242f280fb1f924f1c9b3400581da00b4002816b0112023400a806b01062672007c0ed07820f142098421000a0eec0b8806b099204d414082a727fe2f7c055400d863e0034079850b082612ca006d23f0c1a0c7c00481531df2003402f8467084e035c07a89cd1082254c9868a030672012415b400d8826032401c400b835a025c1ff80070016003c388800d0026104c039801702a6454a00bc09707fe001c005800f002601cc20987110e2a0034307860d02b61c6423c848f22a6352404b852700e613b427d882f01fa00bc2ad91fd01bd004e04b838b07fe001c005800f02c61c4438a800d0c1a1c64247802d00264f640a880f1097e3be4853855b1c0e0afc190815e8027025c1ff80070e221c54005800d005a0e2c00781630c1e18340ad8719091e347400980dd01c2029c02280a102c2082c32f802d008a02dc01a8e070642057c0f9855b019608bc16d401387fe001c38880970e2a002c0068d1d001e058c38c80df007639fc72b8da71d8e21744138e30801f1c543888719071606b400784330a160452007c00d001e004c03780de8027104c1c5800d02e21804247915309da0c7c07580bf0162451c4e681170026011c07180990186156c008900723b5004e0b8802502fa084c11c882f01f2027a007c413001a183406e8f5702e2010424784ed017e05f441782eb23fa149c2ad8276801b0e2c0048167083604540d684328017001c38883ff012e0e2c076800b0012059c69e84330229002e04d80ed000e1c5438c83ff012e006c005802d001a033445f80de801b025c1ff80070e321c5404d801b001600b42f780a301da123c00985270c2a171c70382771a921562005c0ed091e0e2c7bb85c51b820ddc70393cb094a220c190811500c2294468e810506aa18bc052924f15cd001e1ff800b00b2001c04d807b01da0024018800f00d23fec7ed4007800e0024018902d001d001e00384790622034c043800d002e1c6c032903509b205c200bc533205e0dd400b400d810e034c076810d01fe042c06f400b88f20ffc04b800b02d2059c0b1842d00e60064006838b022a123c7ab801d003d00361c5847902d2059c0b1800d00320454216842f026e009c0d081190042) (ReplayFast.packedGroup 4 0x279a000c0050002031c2408a78800b000c00080c701d20c145064001800600042408a6d06de0d549c9807f0fae2a540778a9e80032a7400084a3000a000c0e48007152e2a7c93b8a5b14da01349b28a46800f000c536836f153e15bc003821d14b5001e00181c906ce001454f856f0412091445b8725009a054c1c18a4714060c044c483510c0a4c2489d92c90fae1f6c05786cb0d9e1b3432a80bd26363db43d7850b0a6e07340f181fb00ba06cc3b140059462030454f40018902001c0028a6d01da0002003ca97000629b41a983dd153d0016536800500032a7c00188670fb6210c3eb80bd098a280c87680010c662a1a002c8670fae0d4c10a81ad153e024c00180051dc63ba41b784910ade0f7489892df0e82045432981370d9601c405e84e10a16131448d8bd51f860f7c05983c316d9001637d8003831e000c0028a9b015a3b9c55c400593de000e04b838b07fe11e400387190e221c540058005001a13b4004831f001e051c0a981510006183477c882f002202141e2806c8007041c84a8002801f0c7c28580b1095a2f54209808a801b025c1ff8479000e1c64388871500160014247838b022a00342198e571a7a4f94209801101f640e42ad801e801b025c1c583ff08f2001c38c871500161c44002816702c6003408a8d1d00f2)) (q (ReplayFast.packedGroup 2 0x278400080030012001c1b8800513ce015438083948013000400383710fae3b8c10c4005800212044f0800700020014004800b000e1cfc43987bf000600040058393064a0e5417d8007265a03545b589dd13be01344ed80c513cd002e1b880068013000408780010fae3b8c39f89f2800f00044f940058cb2) (ReplayFast.packedGroup 0 0xc784810002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27827 : (runProg 6 (evenMask 217) (s27827,get4 s27827 0) p27827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h78 h80 h84 h103 h108 h120 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z6060,Z1825,Z1825⟩,⟨Z2628,(R (R Z7532 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z3980 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1254,(R (R Z5154 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2002,(R Z6482 u24 24),Z2002,Z2002⟩,⟨(R u49 Z2895 49),Z7706,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z391,Z4450,Z391,Z391⟩,⟨Z1426,Z5278,Z1426,Z1426⟩,⟨Z2233,(R Z6819 u24 24),Z2233,Z2233⟩,Z3061⟩,⟨⟨(R Z747 u16 16),Z4817,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5559 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 Z2469 128),(R (R Z7130 u44 44) u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,(R (R Z5099 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1860,Z6152,Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R Z7576 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,(R (R Z4138 u14 14) u78 78),Z247,Z247⟩,⟨Z1329,(R (R Z5172 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2048,(R (R Z6574 u44 44) u108 108),Z2048,Z2048⟩,⟨Z2965,Z7742,Z2965,Z2965⟩⟩,⟨⟨Z469,Z4688,Z469,Z469⟩,⟨(R u29 Z1468 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6858,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4844,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5660,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2514 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,(R (R Z5116 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1927,Z6368,Z1927,Z1927⟩,⟨Z2778,(R (R (R Z7636 u24 24) u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z300,(R (R Z4164 u14 14) u78 78),Z300,Z300⟩,⟨Z1358,(R Z5196 u84 84),Z1358,Z1358⟩,⟨(R u109 Z2115 109),(R (R Z6640 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2994,(R (R Z7797 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4762 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z6959 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z927,(R Z4878 u103 103),Z927,Z927⟩,⟨Z1749,(R (R Z5831 u103 103) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z7323,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,(R (R Z5133 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1969,Z6432,Z1969,Z1969⟩,⟨Z2807,(R Z7665 u24 24),Z2807,Z2807⟩⟩,⟨⟨(R Z351 u103 103),(R Z4224 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1404,(R Z5227 u103 103),Z1404,Z1404⟩,⟨(R Z2183 u108 108),(R (R Z6757 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3028⟩,⟨⟨Z564,(R Z4784 u84 84),Z564,Z564⟩,⟨(R u93 Z1530 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R (R Z7017 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3320⟩,⟨⟨(R Z985 u84 84),(R (R Z5062 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,Z5996,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R (R Z7380 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z6074 u44 44) u108 108),Z1834,Z1834⟩,⟨Z2648,(R (R Z7546 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨(R u76 Z176 76),Z4016,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1287 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2034,(R (R Z6508 u44 44) u108 108),Z2034,Z2034⟩,⟨(R u113 Z2928 113),Z7710,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z396 80),Z4534,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1437 u12 12),(R Z5290 u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2238 u108 108),(R Z6823 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z776,Z4826,Z776,Z776⟩,⟨(R Z1604 u127 127),(R (R Z5565 u103 103) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7150,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R (R Z5103 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1867,Z6224,Z1867,Z1867⟩,⟨Z2734,(R (R Z7590 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z270,(R (R Z4146 u14 14) u78 78),Z270,Z270⟩,⟨Z1342,(R (R (R Z5177 u14 14) u78 78) u127 127),Z1342,Z1342⟩,⟨Z2067,Z6588,Z2067,Z2067⟩,⟨Z2978,(R (R Z7750 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z489 76),(R Z4732 u127 127),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1475 29),(R Z5341 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),(R (R Z6864 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4851 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5682 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z7269,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1169 u24 24),(R (R Z5120 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,Z6388,Z1943,Z1943⟩,⟨(R Z2782 u120 120),(R Z7641 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z309,(R (R Z4171 u14 14) u78 78),Z309,Z309⟩,⟨Z1369,(R (R Z5200 u84 84) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2128 109),Z6660,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2998,(R (R Z7801 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z543 76),(R (R (R Z4767 u14 14) u78 78) u127 127),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1497 93),(R Z5379 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R Z6978 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3303 128)⟩,⟨⟨(R Z933 u84 84),Z4886,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1753,Z5938,Z1753,Z1753⟩,⟨(R u113 Z2553 113),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1197,(R (R Z5138 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1974,(R Z6452 u24 24),Z1974,Z1974⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z7670 u24 24) u44 44) u108 108),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z360,(R Z4277 u84 84),Z360,Z360⟩,⟨Z1409,(R Z5239 u103 103),Z1409,Z1409⟩,⟨Z2187,(R Z6794 u24 24),Z2187,Z2187⟩,Z3035⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4788 u84 84),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1553,(R (R Z5417 u84 84) u127 127),Z1553,Z1553⟩,⟨(R u45 Z2395 45),(R (R Z7061 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3331⟩,⟨⟨Z992,(R (R Z5066 u14 14) u78 78),Z992,Z992⟩,⟨Z1801,(R (R Z6002 u44 44) u108 108),Z1801,Z1801⟩,⟨(R u49 Z2591 49),Z7492,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6088,Z1845,Z1845⟩,⟨(R Z2675 u120 120),(R (R Z7550 u44 44) u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4124 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1304,(R (R Z5163 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u56 Z2038 56),Z6524,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2942,(R (R Z7715 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z402,(R Z4620 u127 127),Z402,Z402⟩,⟨Z1443,(R Z5312 u127 127),Z1443,Z1443⟩,⟨(R u45 Z2297 45),(R (R Z6832 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u80 Z811 80),Z4831,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5599,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7155 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1136,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1136,Z1136⟩,⟨Z1871,(R (R Z6266 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u56 Z2749 56),(R (R Z7605 u44 44) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z286,(R (R Z4152 u14 14) u78 78),Z286,Z286⟩,⟨Z1348,(R (R (R Z5182 u14 14) u78 78) u127 127),Z1348,Z1348⟩,⟨(R (R Z2079 u103 103) u120 120),Z6614,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2985,Z7760,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4754 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1485 93),(R Z5350 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6869,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z894,(R Z4860 u103 103),Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5717 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7275 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3856,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1179,(R (R Z5125 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1951,(R Z6404 u24 24),Z1951,Z1951⟩,⟨(R Z2786 u120 120),(R Z7652 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z323,(R (R Z4182 u14 14) u78 78),Z323,Z323⟩,⟨Z1383,Z5210,Z1383,Z1383⟩,⟨Z2153,Z6680,Z2153,Z2153⟩,⟨Z3005,(R (R Z7821 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u76 Z547 76),Z4771,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1501 29),(R Z5383 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),(R (R Z6994 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R (R Z3312 u120 120) u127 127) 128)⟩,⟨⟨Z959,Z4901,Z959,Z959⟩,⟨Z1759,Z5960,Z1759,Z1759⟩,⟨(R u113 Z2557 113),Z7356,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1229,(R (R Z5142 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1984,(R Z6462 u24 24),Z1984,Z1984⟩,⟨(R u56 Z2846 56),(R Z7675 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4318,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1413,Z5255,Z1413,Z1413⟩,⟨Z2205,Z6803,Z2205,Z2205⟩,(R Z3047 u127 127)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4797 u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1557 29),Z5441,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z7098,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3341⟩,⟨⟨Z999,(R (R Z5071 u14 14) u78 78),Z999,Z999⟩,⟨(R Z1814 u103 103),Z6008,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R Z7501 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,Z6132,Z1851,Z1851⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z7570 u24 24),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4130 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1322,Z1322⟩,⟨(R u56 Z2044 56),(R (R Z6544 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2959,Z7723,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z447 65),(R Z4632 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R Z5324 u84 84),Z1452,Z1452⟩,⟨(R u45 Z2301 45),Z6843,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4837 u127 127),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5623,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2510 113),(R (R Z7220 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1142,(R (R Z5112 u14 14) u78 78),Z1142,Z1142⟩,⟨(R u109 Z1906 109),(R Z6354 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R (R Z7614 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1354,(R (R (R Z5191 u14 14) u78 78) u127 127),Z1354,Z1354⟩,⟨Z2083,(R (R Z6630 u44 44) u108 108),Z2083,Z2083⟩,⟨Z2989,(R (R Z7776 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z525,(R (R Z4758 u14 14) u78 78),Z525,Z525⟩,⟨(R u93 Z1489 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R (R Z6910 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3199 128)⟩,⟨⟨Z906,Z4874,Z906,Z906⟩,⟨Z1730,(R Z5752 u127 127),Z1730,Z1730⟩,⟨(R u49 Z2528 49),(R (R Z7313 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1183,(R (R Z5129 u14 14) u78 78),Z1183,Z1183⟩,⟨Z1963,Z6420,Z1963,Z1963⟩,⟨(R u56 Z2795 56),(R Z7661 u24 24),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z347,(R (R (R Z4187 u14 14) u78 78) u127 127),Z347,Z347⟩,⟨Z1396,Z5219,Z1396,Z1396⟩,⟨Z2171,(R (R Z6724 u44 44) u108 108),Z2171,Z2171⟩,Z3012⟩,⟨⟨Z554,Z4777,Z554,Z554⟩,⟨(R u29 Z1507 29),(R Z5388 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2381 u78 78),Z7012,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨Z980,(R (R Z5058 u14 14) u78 78),Z980,Z980⟩,⟨Z1763,Z5980,Z1763,Z1763⟩,⟨(R u49 Z2577 49),(R (R Z7370 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3615⟩⟩,⟨⟨⟨Z160,(R Z3942 u103 103),Z160,Z160⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z5147 u14 14) u78 78) u127 127),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1996,(R Z6470 u24 24),Z1996,Z1996⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7690 u44 44) u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z385,Z4402,Z385,Z385⟩,⟨Z1418,Z5266,Z1418,Z1418⟩,⟨Z2229,(R (R Z6811 u44 44) u108 108),Z2229,Z2229⟩,(R Z3051 u127 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4812 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5534 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7111 u24 24) u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3359⟩,⟨⟨Z1009,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1009,Z1009⟩,⟨Z1819,Z6030,Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R (R Z7515 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1050 29),(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1828,Z6068,Z1828,Z1828⟩,⟨(R u56 Z2645 56),Z7535,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z166 u12 12),Z3984,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1255 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R Z6484 u24 24),Z2030,Z2030⟩,⟨Z2916,Z7707,Z2916,Z2916⟩⟩,⟨⟨Z392,Z4462,Z392,Z392⟩,⟨Z1428,Z5283,Z1428,Z1428⟩,⟨Z2235,(R Z6820 u24 24),Z2235,Z2235⟩,Z3067⟩,⟨⟨(R Z748 u16 16),(R Z4818 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5560 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2470 80),Z7137,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R (R Z5100 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1863,Z6180,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z7580,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z250,(R (R Z4140 u14 14) u78 78),Z250,Z250⟩,⟨Z1330,(R (R Z5173 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u56 Z2049 56),(R (R Z6576 u44 44) u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2968,Z7743,Z2968,Z2968⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4692 u127 127),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1469 29),(R Z5337 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6859,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4846,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5661,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2515 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1147,(R (R Z5117 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1936,(R (R Z6376 u44 44) u108 108),Z1936,Z1936⟩,⟨Z2779,(R Z7637 u24 24),Z2779,Z2779⟩⟩,⟨⟨Z302,(R (R Z4166 u14 14) u78 78),Z302,Z302⟩,⟨Z1359,(R Z5197 u84 84),Z1359,Z1359⟩,⟨(R u109 Z2116 109),(R (R Z6644 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2995,(R (R Z7798 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4763 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),(R (R Z5372 u84 84) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R Z6974 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z930 u84 84),(R Z4880 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1750,(R (R Z5836 u103 103) u127 127),Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,(R (R Z5135 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1971,Z6436,Z1971,Z1971⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z7667 u24 24) u44 44) u108 108),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z353,(R Z4252 u127 127),Z353,Z353⟩,⟨Z1406,Z5230,Z1406,Z1406⟩,⟨(R Z2184 u108 108),(R (R Z6772 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3029⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4785 u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R (R Z7020 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3323⟩,⟨⟨(R Z986 u84 84),(R (R Z5063 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1791,Z5998,Z1791,Z1791⟩,⟨(R u49 Z2588 49),(R Z7489 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R (R Z6076 u44 44) u108 108),Z1837,Z1837⟩,⟨Z2652,(R (R Z7547 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u76 Z178 76),Z4044,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1292 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,Z6510,Z2035,Z2035⟩,⟨(R u113 Z2933 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4592 u103 103),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1439 u12 12),(R (R Z5291 u103 103) u127 127),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R Z2239 u108 108),(R Z6825 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u128 Z3079 128)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4827,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1606,(R Z5580 u127 127),Z1606,Z1606⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7152 u44 44) u108 108),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1133,(R (R Z5104 u14 14) u78 78),Z1133,Z1133⟩,⟨(R Z1868 u108 108),(R Z6246 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2736 56),Z7592,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z276,(R (R Z4147 u14 14) u78 78),Z276,Z276⟩,⟨Z1343,(R (R Z5178 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2069,(R (R Z6602 u44 44) u108 108),Z2069,Z2069⟩,⟨Z2979,(R (R Z7751 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z495,(R (R Z4751 u14 14) u78 78),Z495,Z495⟩,⟨(R u29 Z1477 29),(R Z5342 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R (R Z6865 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4856,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5684 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1170 u24 24),(R (R Z5121 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1947,Z6392,Z1947,Z1947⟩,⟨(R Z2783 u120 120),(R Z7643 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z310,(R (R Z4172 u14 14) u78 78),Z310,Z310⟩,⟨Z1370,(R Z5203 u84 84),Z1370,Z1370⟩,⟨Z2133,Z6664,Z2133,Z2133⟩,⟨Z2999,(R (R Z7818 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z544 76),(R Z4768 u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1498 93),(R Z5380 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z6984,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3306 128)⟩,⟨⟨Z934,Z4887,Z934,Z934⟩,⟨Z1754,Z5954,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z7341 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1198,(R (R Z5139 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1975,(R Z6456 u24 24),Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7671 u24 24) u44 44) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z366,(R Z4280 u84 84),Z366,Z366⟩,⟨Z1410,(R Z5246 u127 127),Z1410,Z1410⟩,⟨(R Z2188 u108 108),Z6795,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3041⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4791 u84 84) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1554 29),Z5432,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2396 45),(R Z7083 u24 24),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3333⟩,⟨⟨Z993,(R (R Z5067 u14 14) u78 78),Z993,Z993⟩,⟨Z1811,(R (R Z6003 u44 44) u108 108),Z1811,Z1811⟩,⟨(R u113 Z2602 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,Z6092,Z1847,Z1847⟩,⟨(R (R Z2676 u84 84) u120 120),Z7554,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z194,(R (R (R Z4125 u14 14) u78 78) u84 84),Z194,Z194⟩,⟨Z1307,(R (R (R Z5164 u14 14) u78 78) u127 127),Z1307,Z1307⟩,⟨Z2039,Z6536,Z2039,Z2039⟩,⟨Z2946,(R (R Z7716 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),(R Z4624 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1445 76),(R Z5314 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2298 45),Z6833,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u80 Z813 80),Z4833,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5600 u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R (R Z5108 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u45 Z1873 45),(R (R Z6268 u44 44) u108 108),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2750 56),Z7606,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z289,(R (R Z4154 u14 14) u78 78),Z289,Z289⟩,⟨Z1350,(R (R Z5184 u14 14) u78 78),Z1350,Z1350⟩,⟨(R (R Z2080 u103 103) u120 120),Z6616,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2986,(R (R Z7769 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z505,(R (R Z4755 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1486 93),(R Z5352 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6871,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z898,Z4863,Z898,Z898⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5737 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z7307,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3857,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,(R (R (R Z5126 u14 14) u78 78) u127 127),Z1180,Z1180⟩,⟨Z1956,Z6406,Z1956,Z1956⟩,⟨Z2787,(R (R (R Z7653 u24 24) u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z329,(R (R Z4184 u14 14) u78 78),Z329,Z329⟩,⟨Z1388,Z5213,Z1388,Z1388⟩,⟨Z2156,Z6696,Z2156,Z2156⟩,⟨Z3006,(R (R Z7823 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z548 76),Z4772,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1502 29),(R Z5384 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R (R Z7002 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R Z3313 u127 127) 128)⟩,⟨⟨Z960,(R Z4902 u127 127),Z960,Z960⟩,⟨Z1760,Z5974,Z1760,Z1760⟩,⟨(R u113 Z2558 113),Z7357,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1230,(R (R Z5143 u14 14) u78 78),Z1230,Z1230⟩,⟨Z1987,(R Z6464 u24 24),Z1987,Z1987⟩,⟨(R u56 Z2852 56),(R Z7678 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z380,Z4336,Z380,Z380⟩,⟨Z1414,(R Z5257 u127 127),Z1414,Z1414⟩,⟨Z2209,(R Z6806 u24 24),Z2209,Z2209⟩,(R Z3048 u127 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4798 u84 84) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z5521,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R (R Z7100 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3351⟩,⟨⟨Z1003,(R (R (R Z5072 u14 14) u78 78) u127 127),Z1003,Z1003⟩,⟨Z1815,Z6012,Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1118 u24 24),(R (R Z5095 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1854,Z6136,Z1854,Z1854⟩,⟨(R (R Z2680 u84 84) u120 120),(R (R (R Z7571 u24 24) u44 44) u108 108),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4132 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1323,Z1323⟩,⟨Z2045,Z6548,Z2045,Z2045⟩,⟨Z2962,Z7728,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z452 65),(R Z4644 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1455 76),(R (R Z5326 u84 84) u127 127),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2303 45),(R (R Z6849 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u80 Z823 80),Z4838,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5629 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2511 113),(R Z7227 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1143,(R (R Z5113 u14 14) u78 78),Z1143,Z1143⟩,⟨(R u109 Z1917 109),(R Z6356 u24 24),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,(R (R Z7616 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z296,(R (R (R Z4159 u14 14) u78 78) u103 103),Z296,Z296⟩,⟨Z1355,(R (R (R Z5192 u14 14) u78 78) u127 127),Z1355,Z1355⟩,⟨(R u45 Z2084 45),(R (R Z6632 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2990,(R (R Z7777 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z530,(R (R Z4759 u14 14) u78 78),Z530,Z530⟩,⟨(R u93 Z1490 93),(R Z5361 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R (R Z6925 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3209⟩,⟨⟨Z907,(R Z4875 u127 127),Z907,Z907⟩,⟨Z1734,(R Z5753 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z7314,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1184,Z1184⟩,⟨Z1966,(R (R Z6424 u44 44) u108 108),Z1966,Z1966⟩,⟨(R u56 Z2796 56),(R Z7662 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4188 u14 14) u78 78) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1400,Z5220,Z1400,Z1400⟩,⟨Z2179,(R Z6736 u24 24),Z2179,Z2179⟩,Z3018⟩,⟨⟨Z555,Z4781,Z555,Z555⟩,⟨(R u29 Z1509 29),(R (R Z5389 u84 84) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z7013,Z2382,Z2382⟩,Z3317⟩,⟨⟨Z981,(R (R Z5059 u14 14) u78 78),Z981,Z981⟩,⟨Z1765,(R Z5982 u24 24),Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R (R Z7377 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3617⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3970 u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1251 u120 120),(R (R (R Z5149 u14 14) u78 78) u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1998,(R Z6472 u24 24),Z1998,Z1998⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7698 u44 44) u108 108),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u80 Z388 80),Z4422,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1420,(R Z5267 u127 127),Z1420,Z1420⟩,⟨Z2230,Z6812,Z2230,Z2230⟩,Z3052⟩,⟨⟨Z724,Z4813,Z724,Z724⟩,⟨(R u29 Z1568 29),(R Z5541 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7114 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3372⟩,⟨⟨(R Z1011 u24 24),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1821,Z6036,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z7516,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1057 29),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,Z6070,Z1830,Z1830⟩,⟨(R u56 Z2646 56),Z7536,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z167 u12 12),Z3996,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1281 93),(R (R (R Z5156 u14 14) u78 78) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,(R Z6486 u24 24),Z2032,Z2032⟩,⟨(R u113 Z2921 113),Z7708,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z393 80),(R Z4466 u127 127),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1431,(R Z5284 u127 127),Z1431,Z1431⟩,⟨(R Z2236 u108 108),(R Z6821 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3074 u64 64)⟩,⟨⟨Z750,Z4823,Z750,Z750⟩,⟨(R u93 Z1591 93),(R Z5561 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z7138 u44 44) u108 108),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R (R (R Z5101 u14 14) u78 78) u127 127),Z1125,Z1125⟩,⟨(R Z1865 u108 108),Z6192,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7581 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z259,(R (R Z4142 u14 14) u78 78),Z259,Z259⟩,⟨Z1335,(R (R Z5175 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u56 Z2050 56),Z6580,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2975,(R (R Z7748 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R Z483 u12 12),(R Z4706 u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1470 29),(R (R Z5339 u84 84) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6861,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4848 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,(R Z5662 u127 127),Z1659,Z1659⟩,⟨(R u113 Z2516 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,(R (R Z5118 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1937,Z6380,Z1937,Z1937⟩,⟨Z2780,(R Z7639 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z305,(R (R Z4168 u14 14) u78 78),Z305,Z305⟩,⟨Z1360,(R Z5198 u84 84),Z1360,Z1360⟩,⟨(R u109 Z2121 109),(R (R Z6648 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2996,(R (R Z7799 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4765 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1495 93),(R Z5373 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3237⟩,⟨⟨(R Z931 u84 84),(R Z4881 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1751,(R (R Z5837 u103 103) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R Z7332 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1195,(R (R Z5136 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1972,Z6444,Z1972,Z1972⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R (R Z7668 u24 24) u44 44) u108 108),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z354,(R Z4254 u84 84),Z354,Z354⟩,⟨Z1407,(R Z5234 u127 127),Z1407,Z1407⟩,⟨(R Z2185 u108 108),Z6777,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3033⟩,⟨⟨(R u76 Z593 76),(R Z4786 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),(R Z5401 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),(R (R Z7046 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3325⟩,⟨⟨Z988,(R (R Z5064 u14 14) u78 78),Z988,Z988⟩,⟨Z1799,Z6000,Z1799,Z1799⟩,⟨(R u49 Z2589 49),Z7490,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z5087 u14 14) u78 78) u84 84) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1843 u44 44),Z6080,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2662,(R (R Z7548 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4122 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1293 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2036 56),Z6512,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2934 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z398,Z4600,Z398,Z398⟩,⟨Z1440,Z5293,Z1440,Z1440⟩,⟨(R Z2240 u108 108),(R Z6826 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3080⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4829,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5585 u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2498 49),(R (R Z7153 u44 44) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1134,(R (R Z5105 u14 14) u78 78),Z1134,Z1134⟩,⟨(R Z1869 u108 108),(R Z6248 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2747 56),Z7597,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z283,(R (R Z4148 u14 14) u78 78),Z283,Z283⟩,⟨Z1344,(R (R Z5180 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2074,(R (R Z6604 u44 44) u108 108),Z2074,Z2074⟩,⟨Z2983,(R (R Z7752 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1483 29),(R Z5343 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4858 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5686 u103 103) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3852,Z88,Z88⟩,⟨(R Z1172 u24 24),(R (R Z5122 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1948,Z6396,Z1948,Z1948⟩,⟨(R Z2784 u120 120),(R (R (R Z7645 u24 24) u44 44) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z314,(R (R Z4178 u14 14) u78 78),Z314,Z314⟩,⟨Z1380,(R Z5205 u84 84),Z1380,Z1380⟩,⟨Z2136,Z6668,Z2136,Z2136⟩,⟨Z3000,(R (R Z7819 u44 44) u108 108),Z3000,Z3000⟩⟩,⟨⟨(R u76 Z545 76),Z4769,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1499 93),(R (R Z5381 u84 84) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),(R (R Z6985 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3309 128)⟩,⟨⟨Z936,Z4889,Z936,Z936⟩,⟨Z1755,Z5956,Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R Z7346 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1199,Z1199⟩,⟨Z1976,(R Z6458 u24 24),Z1976,Z1976⟩,⟨(R u56 Z2841 56),(R Z7673 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4306 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1411,Z5247,Z1411,Z1411⟩,⟨Z2189,(R (R Z6799 u44 44) u108 108),Z2189,Z2189⟩,Z3045⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4794 u84 84),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1555 29),Z5434,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2397 45),(R (R Z7088 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3335⟩,⟨⟨Z997,(R (R Z5068 u14 14) u78 78),Z997,Z997⟩,⟨(R Z1812 u103 103),(R (R Z6004 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),Z7495,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z5091 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1848,Z6120,Z1848,Z1848⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7567 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1316,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1316,Z1316⟩,⟨(R u56 Z2040 56),Z6540,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2952,Z7718,Z2952,Z2952⟩⟩,⟨⟨(R u1 Z420 1),(R Z4628 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1449 76),(R Z5316 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2299 45),Z6837,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4835,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5606,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z7206,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,(R (R Z5109 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1894,Z6350,Z1894,Z1894⟩,⟨Z2752,(R (R Z7612 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨Z292,(R (R Z4156 u14 14) u78 78),Z292,Z292⟩,⟨Z1351,(R (R Z5185 u14 14) u78 78),Z1351,Z1351⟩,⟨(R (R Z2081 u103 103) u120 120),Z6620,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2987,Z7770,Z2987,Z2987⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4756 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1487 93),(R Z5353 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z6889 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3197 128)⟩,⟨⟨Z900,(R Z4868 u103 103),Z900,Z900⟩,⟨Z1712,Z5740,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z7309,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,(R (R Z5127 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1957,Z6408,Z1957,Z1957⟩,⟨(R u56 Z2789 56),(R Z7654 u24 24),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z340,(R (R (R Z4185 u14 14) u78 78) u127 127),Z340,Z340⟩,⟨Z1391,(R Z5214 u103 103),Z1391,Z1391⟩,⟨(R Z2159 u44 44),(R Z6719 u24 24),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3009,(R (R Z7825 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨Z550,Z4773,Z550,Z550⟩,⟨(R u29 Z1504 29),(R Z5385 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R (R Z7009 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨Z962,(R Z4903 u127 127),Z962,Z962⟩,⟨Z1761,Z5976,Z1761,Z1761⟩,⟨Z2575,(R (R Z7363 u44 44) u108 108),Z2575,Z2575⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1241,(R (R Z5145 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1989,(R (R (R Z6466 u24 24) u44 44) u108 108),Z1989,Z1989⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7682 u24 24),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z4364,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1415,Z5259,Z1415,Z1415⟩,⟨(R Z2210 u44 44),Z6807,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3049⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4800,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5524 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R Z7107 u24 24),Z2435,Z2435⟩,Z3352⟩,⟨⟨Z1004,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1004,Z1004⟩,⟨(R Z1817 u103 103),Z6016,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7506 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1119 u24 24),(R (R Z5096 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1856,Z6138,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z7572 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4134 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1327,Z1327⟩,⟨(R u56 Z2046 56),Z6552,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2963,(R (R Z7734 u44 44) u108 108),Z2963,Z2963⟩⟩,⟨⟨Z455,(R (R Z4648 u103 103) u127 127),Z455,Z455⟩,⟨(R u76 Z1458 76),(R Z5329 u84 84),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2306 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3105⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R Z4841 u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u80 Z1649 80),Z5654,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2512 113),(R (R (R Z7231 u24 24) u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1144,(R (R (R Z5114 u14 14) u78 78) u127 127),Z1144,Z1144⟩,⟨(R Z1920 u103 103),Z6358,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,Z7620,Z2770,Z2770⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1356,(R Z5194 u84 84),Z1356,Z1356⟩,⟨(R u45 Z2090 45),(R (R Z6634 u44 44) u108 108),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2991,(R (R Z7778 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨Z531,(R (R (R Z4760 u14 14) u78 78) u103 103),Z531,Z531⟩,⟨(R u93 Z1491 93),(R (R Z5362 u84 84) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6950,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z908,(R Z4876 u103 103),Z908,Z908⟩,⟨Z1735,(R (R Z5767 u103 103) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z7318,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1187,(R (R Z5131 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1967,Z6426,Z1967,Z1967⟩,⟨(R u56 Z2797 56),(R Z7663 u24 24),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4200,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1401,(R Z5221 u127 127),Z1401,Z1401⟩,⟨Z2180,Z6737,Z2180,Z2180⟩,Z3020⟩,⟨⟨Z557,Z4782,Z557,Z557⟩,⟨(R u93 Z1527 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z7014,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3318⟩,⟨⟨(R Z983 u84 84),(R (R Z5060 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1770,(R Z5984 u24 24),Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R (R Z7378 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3618⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3978 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5151 u14 14) u78 78),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1999,(R Z6476 u24 24),Z1999,Z1999⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7703,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z389,Z4426,Z389,Z389⟩,⟨Z1422,Z5272,Z1422,Z1422⟩,⟨Z2231,Z6815,Z2231,Z2231⟩,Z3054⟩,⟨⟨(R Z745 u16 16),Z4814,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5551 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7120,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3375⟩,⟨⟨(R Z1015 u24 24),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1822,Z6052,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1065,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1065,Z1065⟩,⟨Z1831,Z6072,Z1831,Z1831⟩,⟨(R u56 Z2647 56),(R (R Z7539 u44 44) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u76 Z172 76),Z3998,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1286 93),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2033 56),(R Z6488 u24 24),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2927 113),Z7709,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z394 80),Z4494,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1434 u12 12),(R Z5287 u103 103),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R Z2237 u108 108),(R (R (R Z6822 u24 24) u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u80 Z755 80),(R Z4825 u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),(R Z5563 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2476 80),(R (R Z7145 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3412⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1127,(R (R Z5102 u14 14) u78 78),Z1127,Z1127⟩,⟨(R Z1866 u108 108),(R (R Z6208 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2731,Z7582,Z2731,Z2731⟩⟩,⟨⟨Z263,(R (R Z4144 u14 14) u78 78),Z263,Z263⟩,⟨Z1341,(R (R Z5176 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2052,Z6584,Z2052,Z2052⟩,⟨Z2976,(R (R Z7749 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z488 76),(R Z4708 u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1474 29),(R Z5340 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4850,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5679 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1167,Z1167⟩,⟨Z1940,Z6384,Z1940,Z1940⟩,⟨(R Z2781 u120 120),(R Z7640 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z308,(R (R Z4170 u14 14) u78 78),Z308,Z308⟩,⟨Z1368,(R Z5199 u84 84),Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z6656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2997,(R (R Z7800 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4766 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1496 93),(R Z5375 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R Z6976 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3302 128)⟩,⟨⟨(R Z932 u84 84),(R (R Z4882 u103 103) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1752,(R (R Z5926 u44 44) u108 108),Z1752,Z1752⟩,⟨(R u113 Z2552 113),(R Z7334 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1196,(R (R (R Z5137 u14 14) u78 78) u127 127),Z1196,Z1196⟩,⟨Z1973,(R Z6450 u24 24),Z1973,Z1973⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z7669 u24 24) u44 44) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z357,(R Z4275 u84 84),Z357,Z357⟩,⟨Z1408,Z5238,Z1408,Z1408⟩,⟨(R Z2186 u108 108),Z6793,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3034⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4787 u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5416 u84 84) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z7059,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3327⟩,⟨⟨Z991,(R (R (R Z5065 u14 14) u78 78) u103 103),Z991,Z991⟩,⟨Z1800,(R (R Z6001 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u49 Z2590 49),Z7491,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1844 u44 44),Z6084,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2668,(R (R Z7549 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4123 u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1299 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2037,Z6516,Z2037,Z2037⟩,⟨(R u113 Z2939 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z399 80),Z4616,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u76 Z1442 76),(R Z5302 u127 127),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2241,Z6831,Z2241,Z2241⟩,Z3082⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4830 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5590 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7154 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1135,(R (R Z5106 u14 14) u78 78),Z1135,Z1135⟩,⟨(R Z1870 u108 108),Z6260,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2748 56),(R (R Z7598 u44 44) u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z285,(R (R Z4149 u14 14) u78 78),Z285,Z285⟩,⟨Z1347,(R (R Z5181 u14 14) u78 78),Z1347,Z1347⟩,⟨(R (R Z2077 u103 103) u120 120),Z6608,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2984,Z7754,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4753 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1484 93),(R Z5349 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R (R Z6867 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z883,Z4859,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5706 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R (R Z7274 u44 44) u108 108),Z2522,Z2522⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1175,(R (R Z5124 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1950,(R Z6402 u24 24),Z1950,Z1950⟩,⟨Z2785,(R Z7646 u24 24),Z2785,Z2785⟩⟩,⟨⟨Z320,(R (R Z4180 u14 14) u78 78),Z320,Z320⟩,⟨Z1382,(R (R Z5207 u84 84) u127 127),Z1382,Z1382⟩,⟨Z2144,Z6676,Z2144,Z2144⟩,⟨Z3004,(R (R Z7820 u44 44) u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u76 Z546 76),Z4770,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1500,(R (R Z5382 u84 84) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6990,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R (R Z3311 u120 120) u127 127) 128)⟩,⟨⟨Z941,Z4895,Z941,Z941⟩,⟨Z1756,Z5958,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R (R Z7355 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,(R (R Z5141 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1983,(R Z6460 u24 24),Z1983,Z1983⟩,⟨(R u56 Z2843 56),(R Z7674 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4308 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1412,(R Z5250 u103 103),Z1412,Z1412⟩,⟨Z2203,Z6800,Z2203,Z2203⟩,(R Z3046 u127 127)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4796 u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1556 29),(R Z5435 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),(R Z7095 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3339⟩,⟨⟨Z998,(R (R Z5070 u14 14) u78 78),Z998,Z998⟩,⟨(R Z1813 u103 103),Z6006,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),Z7498,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z5093 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1850,(R Z6124 u24 24),Z1850,Z1850⟩,⟨(R Z2678 u84 84),(R Z7569 u24 24),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1321,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1321,Z1321⟩,⟨(R u56 Z2042 56),(R (R Z6542 u44 44) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2958,Z7719,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z441 65),(R Z4630 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1451 76),(R (R Z5319 u84 84) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2300 45),(R (R Z6841 u44 44) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4836,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5617 u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R (R Z5110 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6352,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R (R Z7613 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4157 u14 14) u78 78) u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1353,(R (R (R Z5186 u14 14) u78 78) u127 127),Z1353,Z1353⟩,⟨(R Z2082 u120 120),Z6624,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2988,Z7771,Z2988,Z2988⟩⟩,⟨⟨Z512,(R (R Z4757 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1488 93),(R Z5354 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6890,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3198 128)⟩,⟨⟨Z901,Z4873,Z901,Z901⟩,⟨Z1729,(R Z5751 u127 127),Z1729,Z1729⟩,⟨(R u49 Z2526 49),Z7310,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1182,(R (R Z5128 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1962,Z6416,Z1962,Z1962⟩,⟨(R u56 Z2790 56),(R (R (R Z7660 u24 24) u44 44) u108 108),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z343,(R (R (R Z4186 u14 14) u78 78) u127 127),Z343,Z343⟩,⟨Z1394,Z5217,Z1394,Z1394⟩,⟨Z2170,Z6720,Z2170,Z2170⟩,⟨Z3011,(R (R Z7830 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨Z551,(R Z4776 u103 103),Z551,Z551⟩,⟨(R u29 Z1505 29),(R Z5387 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z7011,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R (R Z3315 u120 120) u127 127) 128)⟩,⟨⟨Z979,(R (R (R Z5057 u14 14) u78 78) u84 84),Z979,Z979⟩,⟨Z1762,Z5978,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z7368,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨(R Z1248 u84 84),(R (R Z5146 u14 14) u78 78),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1993,(R (R (R Z6468 u24 24) u44 44) u108 108),Z1993,Z1993⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7683 u24 24),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z382,Z4370,Z382,Z382⟩,⟨Z1417,Z5265,Z1417,Z1417⟩,⟨(R Z2212 u44 44),Z6810,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4805 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5531 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7110 u24 24),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3357⟩,⟨⟨Z1005,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1005,Z1005⟩,⟨Z1818,Z6024,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z7509 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1121 u24 24),(R (R Z5097 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1857,Z6148,Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R Z7575 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,(R (R Z4136 u14 14) u78 78),Z244,Z244⟩,⟨Z1328,(R (R (R (R Z5171 u14 14) u78 78) u103 103) u127 127),Z1328,Z1328⟩,⟨(R u56 Z2047 56),Z6556,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2964,(R (R Z7741 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨Z459,(R Z4672 u127 127),Z459,Z459⟩,⟨(R Z1461 u84 84),(R Z5330 u84 84),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2312 45),Z6857,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4843,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 Z1650 128),Z5656,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2513 113),Z7240,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1145,(R (R Z5115 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1924,Z6360,Z1924,Z1924⟩,⟨Z2777,(R Z7635 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4162 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1357,(R Z5195 u84 84),Z1357,Z1357⟩,⟨(R u109 Z2110 109),(R (R Z6636 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2993,(R (R Z7779 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4761 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5364 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R (R Z6952 u44 44) u108 108),Z2329,Z2329⟩,(R Z3233 u64 64)⟩,⟨⟨Z926,(R Z4877 u103 103),Z926,Z926⟩,⟨Z1736,(R (R Z5795 u103 103) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z7320 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1192,(R (R Z5132 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1968,Z6428,Z1968,Z1968⟩,⟨Z2802,(R Z7664 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R Z350 u103 103),Z4202,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1403,Z5223,Z1403,Z1403⟩,⟨Z2182,Z6746,Z2182,Z2182⟩,Z3023⟩,⟨⟨Z558,(R Z4783 u127 127),Z558,Z558⟩,⟨(R u93 Z1528 93),(R (R Z5394 u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),(R (R Z7016 u44 44) u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3319⟩,⟨⟨(R Z984 u84 84),(R (R Z5061 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨(R u49 Z2586 49),(R (R Z7379 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3619⟩⟩,⟨⟨⟨Z164,(R (R Z3979 u14 14) u78 78),Z164,Z164⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5152 u14 14) u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2001,(R Z6480 u24 24),Z2001,Z2001⟩,⟨Z2893,(R (R Z7705 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z390 80),(R Z4438 u103 103),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1424,(R Z5277 u103 103),Z1424,Z1424⟩,⟨Z2232,(R Z6818 u24 24),Z2232,Z2232⟩,Z3056⟩,⟨⟨(R Z746 u16 16),Z4815,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5558 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7121 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3378⟩,⟨⟨Z1042,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1042,Z1042⟩,⟨Z1824,(R Z6056 u24 24),Z1824,Z1824⟩,⟨Z2626,Z7526,Z2626,Z2626⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27827 ok27827)
