import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s32669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 135253084520516) (lf 57349)) (node (lf 352291) (lf 86866653634590) (lf 352291) (lf 352291)) (node (lf 516147) (lf 963856087936253980) (lf 516147) (lf 516147)) (node (lf 680011) (lf 118761215713360) (lf 680011) (lf 680011))) (node (node (lf 1188963496369373188) (lf 3391797) (lf 1153049059096592422) (lf 1188963496369373188)) (node (lf 128105521160329) (lf 112163272900684) (lf 128105521160329) (lf 128105521160329)) (node (lf 1153027620231151792) (lf 7527055302971760164908) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 876647) (lf 9003074032256896827400) (lf 876647) (lf 876647))) (node (node (lf 95667109314694) (lf 3162467) (lf 1153049061244076102) (lf 95667109314694)) (node (lf 97318524477583) (lf 100067101294636) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 891797947497889800) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257833) (lf 1153029266276384782) (lf 15638257833) (lf 15638257833))) (node (node (lf 118208171532423) (lf 13690830915) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 783718704340123672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412361) (lf 13288824902) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 6493992586751244533782) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597579) (lf 3195149) (lf 17181573200) (lf 1597579)) (node (lf 125906229469349) (lf 810742495423397932) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575925) (lf 783713202218582046) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 140753327317100) (lf 794717) (lf 794717))) (node (node (lf 7379454317793297612932) (lf 3506497) (lf 1153051258790969392) (lf 7379454317793297612932)) (node (lf 15771984011) (lf 94568200896536) (lf 15771984011) (lf 15771984011)) (node (lf 97926681079912863791333380) (lf 810743595673223214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 129751768203276) (lf 1597603) (lf 1597603))) (node (node (lf 29139004465171) (lf 3309935) (lf 1108019663248212084) (lf 29139004465171)) (node (lf 167130062790702) (lf 123156980039726) (lf 167130062790702) (lf 167130062790702)) (node (lf 7181295691) (lf 936833944040112140) (lf 7181295691) (lf 7181295691)) (node (lf 7315693613) (lf 14496727060) (lf 7315693613) (lf 7315693613))) (node (node (lf 84122774184073) (lf 734172511369134104) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104703966975552176150) (lf 7527055291976643887128) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135158341) (lf 118758262923300) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852433461) (lf 91270471270436) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 17181818990) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 95668451000366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 864795044384964764) (lf 918821190637289502) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6376054863) (lf 127552476479496) (lf 6376054863) (lf 6376054863))) (node (node (lf 24740957888517) (lf 3440973) (lf 9003083065844430651448) (lf 24740957888517)) (node (lf 130303739125925) (lf 100066027552796) (lf 130303739125925) (lf 130303739125925)) (node (lf 98530627489893313900199942) (lf 8265042163909842763828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241445) (lf 1153022669072302092) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626117) (lf 3473789) (lf 99516339626117) (lf 99516339626117)) (node (lf 92487031301390908245950482) (lf 109964048269376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344237589254090412032012) (lf 118757658837006) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 1153018271562596372) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 6346391615862070296604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 1107976778201088038) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 114360350015526) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3227943) (lf 1153030367264423972) (lf 4764852231)) (node (lf 128104447402149) (lf 1008905279020490804) (lf 128104447402149) (lf 128104447402149)) (node (lf 1564847) (lf 819754099502661684) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 8707745983091911983112) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918828892453707914) (lf 3473751) (lf 140751985475652) (lf 918828892453707914)) (node (lf 1433647) (lf 10603839518) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 918839882334961728) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 82472901722126) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830836371463) (lf 11543085091) (lf 47830836371463) (lf 47830836371463)) (node (lf 93091568025198314593337380) (lf 14362001486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132620) (lf 10403102742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919785) (lf 1062968269248233492) (lf 17248919785) (lf 17248919785))) (node (node (lf 8117414155484147122316) (lf 85767142006812) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107974313) (lf 774704903452196892) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 891820488761327684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16040845503) (lf 107764488110136) (lf 16040845503) (lf 16040845503))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 127556637229126) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 963857187447791646) (lf 1400995) (lf 1400995)) (node (lf 1564861) (lf 92369580572702) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1107999867945271376) (lf 1810635) (lf 1810635))) (node (node (lf 1188989885655097350) (lf 3408183) (lf 972885283463266352) (lf 1188989885655097350)) (node (lf 8560118005452542083208) (lf 963882476215304259) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 581699) (lf 810742496564248620) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1153056753664835592) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3211625) (lf 1062968273274765392) (lf 1204243)) (node (lf 131403384971431) (lf 11543363628) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 1071941932593037320) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 1071975468100337678) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7895918115861830975622) (lf 1597518) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796967) (lf 918826693161484312) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556937) (lf 15570526312) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 972874286601994262) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 872488965) (lf 3244303) (lf 16376332404) (lf 872488965)) (node (lf 125906229436549) (lf 94568939372588) (lf 125906229436549) (lf 125906229436549)) (node (lf 4094074925) (lf 810734799982854174) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 1152998479547695112) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3195205) (lf 1153029269094957112) (lf 1006739467)) (node (lf 59926672416811) (lf 105563317338136) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713432342661) (lf 918829986730311726) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 17181016076) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190542357) (lf 3252619) (lf 1153055660595642472) (lf 46731190542357)) (node (lf 106114751783081) (lf 112162266251316) (lf 106114751783081) (lf 106114751783081)) (node (lf 15772246155) (lf 1071941932861472780) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 135249863294996) (lf 15906726061) (lf 15906726061))) (node (node (lf 119307280507017) (lf 810737553325326360) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091751) (lf 810731501045317656) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544200348022960848916) (lf 1098968479434702884) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443654324) (lf 108862657576996) (lf 16443654324) (lf 16443654324)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 6494001601647080685604) (lf 13221601413)) (node (lf 100616656707719) (lf 1008901984982138926) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592287) (lf 963857187447881758) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 17180983304) (lf 1843423) (lf 1843423))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 972886384317087812) (lf 9887797121270128132100)) (node (lf 130304007577765) (lf 10469621788) (lf 130304007577765) (lf 130304007577765)) (node (lf 118210990497927) (lf 963869282075787316) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 1153030365653811212) (lf 16443547845) (lf 16443547845))) (node (node (lf 810731505810817156) (lf 89620398759960) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388627) (lf 117660629778496) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 1098963530759962638) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 7674728321559367811092) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302683) (lf 783715955829489692) (lf 1302683) (lf 1302683)) (node (lf 1515577) (lf 7526983236581629083676) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 118759068229680) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597305) (lf 135251071254566) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 1153049058962374692) (lf 9597689991)) (node (lf 101716168335497) (lf 100061195821110) (lf 101716168335497) (lf 101716168335497)) (node (lf 11806208975238779568176) (lf 864791195288076342) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474265) (lf 8560181037701221892104) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 43432789794827) (lf 3391835) (lf 1153052359644790852) (lf 43432789794827)) (node (lf 34637904994343) (lf 11544100908) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729796874249) (lf 963875879145553984) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 114358739402766) (lf 16577798375) (lf 16577798375))) (node (node (lf 87421443301523) (lf 11678277678) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740181) (lf 123159664394326) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523106831) (lf 882790749182656534) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248919729) (lf 1153055654958497812) (lf 17248919729) (lf 17248919729))) (node (node (lf 10551960965571011592206) (lf 107212853379100) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717107875993) (lf 7895990175650529263644) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441666201) (lf 1062957274601717828) (lf 119311441666201) (lf 119311441666201)) (node (lf 140753462083774) (lf 127555697705016) (lf 140753462083774) (lf 140753462083774))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 135253218738246) (lf 1335429)) (node (lf 10773348927599370608674) (lf 100066832859171) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564851) (lf 7527046288075924013086) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 17181638811) (lf 1826971) (lf 1826971))) (node (node (lf 110512261111943) (lf 3391803) (lf 1153030368069730352) (lf 110512261111943)) (node (lf 3154485291) (lf 117653516173379) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 864785692092792876) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 6789077436038792790028) (lf 1925351) (lf 1925351))) (node (node (lf 5570224147) (lf 3178861) (lf 1153049061915164752) (lf 5570224147)) (node (lf 7010555477762724118670) (lf 98967723868206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906121) (lf 698140415009931276) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 1153052356020912142) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026205551422750854) (lf 1597524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424767508519) (lf 6715389545532692463640) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 16509747227) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880243) (lf 9002839852772854530070) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 130857453863016) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 1008900885470511148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499757) (lf 819741998834958366) (lf 499757) (lf 499757)) (node (lf 15101305037) (lf 972858892499451912) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3342661) (lf 1153035866164822072) (lf 11476770955)) (node (lf 26941055082509) (lf 10201235480) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 8264961099116549947444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 9002749775282748817420) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801122309) (lf 3449251) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686313) (lf 123157382692916) (lf 11879686313) (lf 11879686313)) (node (lf 59928551710789) (lf 10403037198) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906480301) (lf 1153012774004375572) (lf 15906480301) (lf 15906480301))) (node (node (lf 119309428007061) (lf 918841536568459288) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669479) (lf 7527136356769936703512) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 882796796832153638) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 129753378816036) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7231862348606289805445) (lf 3178789) (lf 9002803831672416895012) (lf 7231862348606289805445)) (node (lf 6715398561535624495238) (lf 98966985883700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575607) (lf 900814494748966956) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 972874285662470152) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835723) (lf 3211601) (lf 972891881875308612) (lf 112711552835723)) (node (lf 130304812884133) (lf 11275583518) (lf 130304812884133) (lf 130304812884133)) (node (lf 8486466154191170060422) (lf 864791189248278582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1098997065730392076) (lf 1892455) (lf 1892455))) (node (node (lf 17044108140563) (lf 10940022812) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638579237) (lf 13422461000) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 738675560972320788) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960209) (lf 8560181044298291658772) (lf 16040960209) (lf 16040960209))) (node (node (lf 10478164998020038606868) (lf 819744752848519196) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35737953558553) (lf 900812294920405020) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 1107982275759226928) (lf 135804116164807) (lf 135804116164807)) (node (lf 208914994790492) (lf 108863462883376) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 1153022670817132582) (lf 10134610055)) (node (lf 97318121808009) (lf 105558753960000) (lf 97318121808009) (lf 97318121808009)) (node (lf 1441187618913452080) (lf 105564391194688) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1013431976714764496) (lf 8560226073697495678984) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 43433863667727) (lf 3539291) (lf 8707800060372300988486) (lf 43433863667727)) (node (lf 25841409253391) (lf 13423149128) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 963882476215320652) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 135249460641806) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985504407) (lf 13087703092) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916265447573) (lf 6346391613663047041048) (lf 103916265447573) (lf 103916265447573)) (node (lf 61028197523471) (lf 1044920335768289302) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638077617) (lf 107762206408726) (lf 15638077617) (lf 15638077617))) (node (node (lf 855771350710796430) (lf 107213659291678) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288604825) (lf 7527136358968959959068) (lf 106115288604825) (lf 106115288604825)) (node (lf 123159866687640) (lf 140750642962500) (lf 123159866687640) (lf 123159866687640)) (node (lf 17248821441) (lf 17181376568) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 129756331606096) (lf 1335431)) (node (lf 99517413531813) (lf 783720896249823267) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466523) (lf 6715398556030482104350) (lf 1466523) (lf 1466523)) (node (lf 999920077649821850) (lf 1108013062084804712) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 110512261243017) (lf 3350935) (lf 1062968271127281712) (lf 110512261243017)) (node (lf 11611234443) (lf 123158389325908) (lf 11611234443) (lf 11611234443)) (node (lf 46734412161093) (lf 918828887218683948) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891))) (node (node (lf 14161207443) (lf 3162479) (lf 1099005866923688040) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 112161863598126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262138234951729288) (lf 792718755963994124) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742797) (lf 90169885884436) (lf 7315742797) (lf 7315742797))) (node (node (lf 31337759301641) (lf 15033172003) (lf 31337759301641) (lf 31337759301641)) (node (lf 65425170161687) (lf 774702704428941336) (lf 65425170161687) (lf 65425170161687)) (node (lf 16309215443) (lf 792723704772952100) (lf 16309215443) (lf 16309215443)) (node (lf 7852679253) (lf 140751985098774) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 134156257230956) (lf 4630683653)) (node (lf 56628540203047) (lf 864786796906020910) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559197) (lf 864777995108745246) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 107761266884616) (lf 1826911) (lf 1826911))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 140751985377336) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 11275567132) (lf 59926403915789) (lf 59926403915789)) (node (lf 47834058006599) (lf 8265006135112823734324) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 1153012773467504652) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339626131) (lf 3375485) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 12214452278) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 828747553117241358) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627318350) (lf 7674638249566820237332) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 972878684850667668) (lf 83568521404440) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802505322663) (lf 918817892102406168) (lf 135802505322663) (lf 135802505322663)) (node (lf 12617996332616565440534) (lf 1044926383417786406) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880247) (lf 96768163708966) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617319431) (lf 3309861) (lf 8560172045895129923620) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 107214463991860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 900815594260594734) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818524) (lf 7305793433487435923464) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 112711552966797) (lf 3539285) (lf 1153035866970128452) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 100066161770526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259987013) (lf 918834385179476022) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1153051256375050252) (lf 7047274535) (lf 7047274535))) (node (node (lf 30238650327059) (lf 10603749406) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638464533) (lf 13690896460) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629901) (lf 936833944576983060) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040927409) (lf 8707800032884510294036) (lf 16040927409) (lf 16040927409))) (node (node (lf 846763051944411276) (lf 878307490923020316) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362543157) (lf 6715389547731715719196) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 936849887965347896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711431637323710524) (lf 130853695766576) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 1153035864956862502) (lf 13355901063)) (node (lf 128104447385737) (lf 109962102161480) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197695665) (lf 112161461010508) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430691536) (lf 1062968268442927112) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 96217938911371) (lf 3440993) (lf 1098997069622706246) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 14362673238) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107668906183) (lf 698139315229851656) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 1153012773601722382) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322458773) (lf 7526983234382605828120) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644900102929465358) (lf 11812429872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1071986469257216176) (lf 127553416003606) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 8191210140077751713934) (lf 810734797835231262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845361676440) (lf 7527172387765978988572) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778333) (lf 1062958374113345606) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 127556503011396) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 17181474884) (lf 90117)) (node (lf 417827) (lf 89620801552414) (lf 417827) (lf 417827)) (node (lf 516123) (lf 774711505488019486) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 1044949473161969744) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 9740205143286557491204) (lf 3424565) (lf 1153052357631524902) (lf 9740205143286557491204)) (node (lf 6789194545579406164104) (lf 112161125466188) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231119024) (lf 783720898397323308) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 843843) (lf 1153051256106614792) (lf 843843) (lf 843843))) (node (node (lf 95668115988618) (lf 3195235) (lf 1153055658313941062) (lf 95668115988618)) (node (lf 131403519221927) (lf 105564659515436) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 936833943771676680) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 1153030365788028942) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782210711) (lf 13691805772) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 819747501359153176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395977) (lf 13959913552) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 7305649325995941199894) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335443) (lf 3244301) (lf 15571026024) (lf 1335443)) (node (lf 125905424130181) (lf 819749701120606252) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575917) (lf 7895990176750040891422) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 1099009161364930670) (lf 6510321693) (lf 6510321693))) (node (node (lf 900812294652502150) (lf 3522881) (lf 1153052358302613552) (lf 900812294652502150)) (node (lf 8633859947400709554314) (lf 95667712540696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 7896017207143898185774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 130851279847436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46731190509587) (lf 3342703) (lf 140753864687732) (lf 46731190509587)) (node (lf 97318524526761) (lf 100067638165556) (lf 97318524526761) (lf 97318524526761)) (node (lf 5302214667) (lf 118757658820620) (lf 5302214667) (lf 5302214667)) (node (lf 7315497005) (lf 127553281785876) (lf 7315497005) (lf 7315497005))) (node (node (lf 101715094462613) (lf 734173610880778264) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407757334) (lf 783709903281045528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 1044925283906158628) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852433461) (lf 96768029491236) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 135256305746036) (lf 13221568645)) (node (lf 100617059377319) (lf 107214061289518) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 918821191039942686) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 129751499767816) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932933) (lf 3457357) (lf 1153055657374416952) (lf 42333143932933)) (node (lf 130303739125901) (lf 105563585773596) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217785703672605851654) (lf 918833285667848244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 972885281047347212) (lf 16443613413) (lf 16443613413))) (node (node (lf 6641530511650192507012) (lf 3506557) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 112163071557696) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 1044920335231418382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958119) (lf 7674674278363839266836) (lf 1958119) (lf 1958119))) (node (node (lf 237595) (lf 711654507528044572) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 6641539521041959993372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415315) (lf 882802294390292528) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913385) (lf 14496874534) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 1062968270321975332) (lf 2617434119)) (node (lf 101716705222823) (lf 864791194952532022) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564831) (lf 864790095776448564) (lf 1564831) (lf 1564831)) (node (lf 141302345490649) (lf 1153029265873731592) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 9003056050843736145988) (lf 7527046286980775231620)) (node (lf 26941189349415) (lf 10603888670) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874309) (lf 918839882737614912) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 6789077437138304417806) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447049751) (lf 11544059948) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 15033172046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 738675561106538518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906709713) (lf 8707908119275567382548) (lf 15906709713) (lf 15906709713))) (node (node (lf 1302559) (lf 107212853329948) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 7527055294175667142684) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 936856485035114564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999085790) (lf 108863999754296) (lf 140753999085790) (lf 140753999085790))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 129755660517446) (lf 1106053)) (node (lf 1466531) (lf 94569275613228) (lf 1466531) (lf 1466531)) (node (lf 1548467) (lf 92369580621854) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 140751448268880) (lf 1810587) (lf 1810587))) (node (node (lf 1188989885655097348) (lf 3424567) (lf 9002893910262034235440) (lf 1188989885655097348)) (node (lf 8560118009301034123400) (lf 1008918473160097859) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 614467) (lf 819749695819005996) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 7305550241306580729868) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3228009) (lf 140751985573968) (lf 1543675923)) (node (lf 131403384971407) (lf 11543412780) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668971721) (lf 140747891343368) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 1098997065864609806) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900690) (lf 688163) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772796951) (lf 92369177968664) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432137) (lf 15838961772) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 7231952421693516349462) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 16510550134) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 107213927071788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 7896017198347805163550) (lf 4094074909) (lf 4094074909)) (node (lf 761933) (lf 9002650693891923230728) (lf 761933) (lf 761933))) (node (node (lf 5033287691) (lf 3227973) (lf 9002902921859335503928) (lf 5033287691)) (node (lf 59926403964965) (lf 109961363914776) (lf 59926403964965) (lf 59926403964965)) (node (lf 125907571875973) (lf 918829987132964910) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 7674584201973245181964) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801155093) (lf 3309943) (lf 1153056760107286632) (lf 46732801155093)) (node (lf 11879702697) (lf 12080234548) (lf 11879702697) (lf 11879702697)) (node (lf 1053954476615417994) (lf 1098963530625744908) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 17181081620) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119309428007063) (lf 819744752580083736) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091735) (lf 7084369463003828371480) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308438262509879316) (lf 1107975678689460260) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134706416615604) (lf 114360215797796) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 8781397866791225835556) (lf 11074183301)) (node (lf 127005875314855) (lf 819754099167117364) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309039) (lf 8265105202209998159902) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 8707601867903835865096) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887797121271134789636) (lf 3408207) (lf 8560181070686570725444) (lf 9887797121271134789636)) (node (lf 103915728511117) (lf 10469670940) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575462789314) (lf 963869282075836468) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 972891878117212172) (lf 16443547813) (lf 16443547813))) (node (node (lf 810733704834072708) (lf 89620801413150) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16308953267) (lf 123158187999296) (lf 16308953267) (lf 16308953267)) (node (lf 121510062301381) (lf 1107970730014720014) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 8560172037099036901396) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269907) (lf 878297595318222876) (lf 1269907) (lf 1269907)) (node (lf 35737953558581) (lf 711654508668895260) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1044931880975925296) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716105818168) (lf 17181229094) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 1153055656032239652) (lf 10134560903)) (node (lf 128105521160359) (lf 107214598209590) (lf 128105521160359) (lf 128105521160359)) (node (lf 1441187619047702584) (lf 900819992307105846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474257) (lf 8707754990291166740488) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 43433863536651) (lf 3440987) (lf 1153056757691367492) (lf 43433863536651)) (node (lf 26941189316623) (lf 11678318638) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 1008911876090396736) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 14496677902) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834835) (lf 13087653934) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025331) (lf 756690509505986584) (lf 134702591025331) (lf 134702591025331)) (node (lf 61028331806735) (lf 891797948437413910) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906513073) (lf 90170020102166) (lf 15906513073) (lf 15906513073))) (node (node (lf 10551960982613777399830) (lf 963856087936163868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288703145) (lf 7084360458003596869660) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622395033) (lf 1071964473856475204) (lf 123709622395033) (lf 123709622395033)) (node (lf 135255903944894) (lf 129754720993336) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 17181491270) (lf 1597573)) (node (lf 10773348923200854310916) (lf 107214598897718) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564843) (lf 774706002561171486) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 1062977065811017832) (lf 1728715) (lf 1728715))) (node (node (lf 92919001325701) (lf 3473723) (lf 9002947953457562779696) (lf 92919001325701)) (node (lf 3154468875) (lf 117660831105102) (lf 3154468875) (lf 3154468875)) (node (lf 1663171) (lf 7896071249239915102252) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 9002686724887965515788) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3195245) (lf 1153055658985029712) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 100067235512366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769540) (lf 10403020812) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 82473304375316) (lf 16040943819) (lf 16040943819))) (node (node (lf 1253401) (lf 14362001443) (lf 1253401) (lf 1253401)) (node (lf 65424767508503) (lf 7084324427007554584600) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 16510050422) (lf 5839167571) (lf 5839167571)) (node (lf 1108019665060905138) (lf 8707800033984021921814) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 134155988795496) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 810743593928343587) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499741) (lf 819741999237611550) (lf 499741) (lf 499741)) (node (lf 15101304989) (lf 82472499068936) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624254603) (lf 3162439) (lf 1044953873154637880) (lf 13624254603)) (node (lf 59926672416805) (lf 117657945423896) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026930679425286276) (lf 7527136372163099492404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 1153011673955860492) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840614172431630340) (lf 3539321) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 105565330604086) (lf 12953460909) (lf 12953460909)) (node (lf 42336231399437) (lf 738675560569667598) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 6789194534027151147028) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119309428007049) (lf 83568118751256) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802102669463) (lf 864774696573861912) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 891803996086911014) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 134151425392676) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3195173) (lf 9002839860469435924516) (lf 1105927)) (node (lf 8486322024707362447522) (lf 98961281540148) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575599) (lf 918828893258481708) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 9002803816279254106120) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3244369) (lf 8560226106682844512324) (lf 95118293049477)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 140751985016844) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238650343447) (lf 10469531676) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579221) (lf 117661166649416) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629957) (lf 747682760227078164) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960177) (lf 1153030366190682132) (lf 16040960177) (lf 16040960177))) (node (node (lf 10478164998020038606860) (lf 819740898585133084) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543159) (lf 918826693429919772) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 140749300785200) (lf 118211661586583) (lf 118211661586583)) (node (lf 208914994790460) (lf 114361021104176) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 1153029267886997542) (lf 11208351879)) (node (lf 128104984289445) (lf 963875884313002048) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691389105) (lf 1008911880922333248) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942040) (lf 8707800026287440527368) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9961448981879698046982) (lf 3318163) (lf 9002947965552190685254) (lf 9961448981879698046982)) (node (lf 34637770711055) (lf 13691584588) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013063) (lf 1008918473160163404) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911015) (lf 17181032462) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171548823) (lf 12215148598) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 6715326495137909162008) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929465414) (lf 1071941933532561430) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248690353) (lf 108861718052886) (lf 17248690353) (lf 17248690353))) (node (node (lf 999886538786652302) (lf 774708756708950046) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864792845495992472) (lf 864776895597117468) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311374549144) (lf 936857584546742342) (lf 119311374549144) (lf 119311374549144)) (node (lf 17248821441) (lf 108864805060676) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 130855843250256) (lf 1597575)) (node (lf 95119098552453) (lf 783720904101576748) (lf 95119098552453) (lf 95119098552453)) (node (lf 1400987) (lf 7084333437505344225310) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 140753058881640) (lf 1810525) (lf 1810525))) (node (node (lf 756688309476966532) (lf 3375425) (lf 1071975470382039088) (lf 756688309476966532)) (node (lf 15772000427) (lf 85772107743256) (lf 15772000427) (lf 15772000427)) (node (lf 42336097181701) (lf 94563637772332) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925315) (lf 114358605185036) (lf 1925315) (lf 1925315))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 1108013066178445416) (lf 7748434236364146507923)) (node (lf 1450033) (lf 11677581358) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769480) (lf 828747552983023628) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742765) (lf 91269397528596) (lf 7315742765) (lf 7315742765))) (node (node (lf 31337759285257) (lf 15033720928) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424633159703) (lf 6641611576436974796824) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 828752501791981604) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 8707908120375079010326) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 135255768875116) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 900827139535339566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12685058221) (lf 864777995511398430) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 108860778528776) (lf 6510338135) (lf 6510338135))) (node (node (lf 1155085) (lf 3342663) (lf 9003056044246666379320) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 94568469331996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 56630687899719) (lf 7527172400960118521908) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709733) (lf 972874285930905612) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321931657349) (lf 3391869) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 12214501430) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 882790748645785614) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627318318) (lf 972874286467776532) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7969822186296669536392) (lf 107212584943640) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135801968320663) (lf 918817892505059352) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672278) (lf 1062940781927301158) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 101166210285606) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764803079) (lf 3326245) (lf 1153029267752779812) (lf 4764803079)) (node (lf 97318121824421) (lf 963869287243235380) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819292319) (lf 918829992770109486) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 7674728314962298044424) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 774704907278172292) (lf 3359063) (lf 1044953873959944260) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 105563719991326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 100061195911222) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 6493920524759159963662) (lf 7986864231) (lf 7986864231))) (node (node (lf 47830836371475) (lf 13087522846) (lf 47830836371475) (lf 47830836371475)) (node (lf 64325255864357) (lf 117661435084876) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 118757658886164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936145) (lf 9002947938064399990804) (lf 17248936145) (lf 17248936145))) (node (node (lf 990878240020267148) (lf 900805692213452828) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825639449) (lf 7084324429206577840156) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 1062950677531951160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249001711) (lf 134152230699056) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13356032135) (lf 3309873) (lf 1062968270456193062) (lf 13356032135)) (node (lf 101716705222793) (lf 109956397858883) (lf 101716705222793) (lf 101716705222793)) (node (lf 869299194305118384) (lf 11274977358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 140751984984072) (lf 843877) (lf 843877))) (node (node (lf 96217938911367) (lf 3490145) (lf 140751985492038) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 15033761888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119310502125705) (lf 10402988040) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 972874286065123342) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532435) (lf 13087801408) (lf 118208171532435) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 711652309242986520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 13153894427) (lf 1712209) (lf 1712209)) (node (lf 1153052362329948336) (lf 129752439291926) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1335331) (lf 810737553727979550) (lf 1335331) (lf 1335331)) (node (lf 516157) (lf 918820091528314908) (lf 516157) (lf 516157)) (node (lf 761939) (lf 1071965573368102982) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 129755526299716) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 114362497499206) (lf 286725)) (node (lf 1351843) (lf 86867056287774) (lf 1351843) (lf 1351843)) (node (lf 417835) (lf 783718704742776862) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1071971070926241872) (lf 1827037) (lf 1827037))) (node (node (lf 1188989884648439812) (lf 3522869) (lf 972878686393401392) (lf 1188989884648439812)) (node (lf 8560118009301034123428) (lf 112155823800387) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620096901296) (lf 7084360466799689891884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 106994141370981130044981282) (lf 1153052355618258952) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95668115988614) (lf 3309923) (lf 1153056757825585222) (lf 95668115988614)) (node (lf 131403519221903) (lf 109962706092076) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906181) (lf 1044920334828765192) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241449) (lf 1153035863346249742) (lf 15638241449) (lf 15638241449))) (node (node (lf 118209782145159) (lf 1335374) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424645268) (lf 864783497632940056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513254010252525640) (lf 1769499) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7852679219) (lf 972867689532129302) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 15839461484) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 918828892922937388) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575901) (lf 7527082316872943042590) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 1108016360619688046) (lf 6241820749) (lf 6241820749))) (node (node (lf 900812294652502148) (lf 3547567) (lf 1153055656837546032) (lf 900812294652502148)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (node (lf 97926681115943859833552900) (lf 819750795330633774) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 134149814779916) (lf 1876069) (lf 1876069))) (node (node (lf 15944596496389) (lf 3482023) (lf 140753998905462) (lf 15944596496389)) (node (lf 106114751783085) (lf 105565196386356) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772262603) (lf 1044920335097200652) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 129752305074196) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119307280507029) (lf 774708756306296856) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107957927) (lf 6715425574329711493144) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 1062939682415673380) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443654372) (lf 101166076067876) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 17181868148) (lf 10000375941)) (node (lf 96218610196615) (lf 107214061338670) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592311) (lf 7896125284738862252062) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 134149546344456) (lf 6375989279) (lf 6375989279))) (node (node (lf 42334217805837) (lf 3490125) (lf 1153056756886061112) (lf 42334217805837)) (node (lf 103915728511141) (lf 109961632350236) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 7896125296833490157620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 8707745985290935238668) (lf 15906676933) (lf 15906676933))) (node (node (lf 702645114753925252) (lf 3539325) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12148170899) (lf 12885540928) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 1062934733740933134) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911023) (lf 8560117993903508357140) (lf 16040911023) (lf 16040911023))) (node (node (lf 253979) (lf 92369916755996) (lf 253979) (lf 253979)) (node (lf 9076653869361651826838) (lf 6715326497336932417564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 891809493645049904) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913337) (lf 127554489745446) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 140751985213476) (lf 4764917767)) (node (lf 97318121824393) (lf 918834390481076278) (lf 97318121824393) (lf 97318121824393)) (node (lf 1581121) (lf 918833291304992820) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 7674737322161552801800) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918828892453707908) (lf 3539287) (lf 1153049061109858372) (lf 918828892453707908)) (node (lf 26941189349391) (lf 117658348077086) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120437257) (lf 7896125303430559924288) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 90169483231246) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517438318590189256710) (lf 11543273516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593222676) (lf 14362001492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898083468) (lf 747682760361295894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906709681) (lf 9003056024455457079316) (lf 15906709681) (lf 15906709681))) (node (node (lf 34636696838159) (lf 89620667334684) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115288719529) (lf 783712102304301084) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509769) (lf 118760410406980) (lf 123709622509769) (lf 123709622509769)) (node (lf 140753999085758) (lf 114361557975096) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 130855172161606) (lf 1138821)) (node (lf 1351717) (lf 107213927809068) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 6715389548831227346974) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 127557845606504) (lf 1827027) (lf 1827027))) (node (node (lf 92919001325703) (lf 3522871) (lf 1153029268558086192) (lf 92919001325703)) (node (lf 8560118009301034107016) (lf 13086916686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 680003) (lf 7527136367765052981292) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 8707502790911056789516) (lf 1876163) (lf 1876163))) (node (node (lf 3422724115) (lf 3309929) (lf 8707908152260916215888) (lf 3422724115)) (node (lf 131404458746023) (lf 117659287601196) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013001) (lf 698136016963354636) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 140751985033230) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026202252887867526) (lf 1335380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930791) (lf 963862689435271192) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101206733) (lf 15973179502) (lf 15101206733) (lf 15101206733)) (node (lf 16443662515) (lf 7305739397988488773654) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 2097368) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 94568939421740) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 499765) (lf 7084369466302363254814) (lf 499765) (lf 499765)) (node (lf 6241755165) (lf 1152999579059339272) (lf 6241755165) (lf 6241755165))) (node (node (lf 80396297311661228071944203) (lf 3260741) (lf 1153030368606601272) (lf 80396297311661228071944203)) (node (lf 59926403964941) (lf 112160387203096) (lf 59926403964941) (lf 59926403964941)) (node (lf 1026932878649893058) (lf 95663149400110) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258149) (lf 972867688861040652) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190509573) (lf 3375481) (lf 1153056760912593012) (lf 46731190509573)) (node (lf 12953460911) (lf 12080283700) (lf 12953460911) (lf 12953460911)) (node (lf 1679437) (lf 1107970729880502284) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 8560027921910960783380) (lf 15906676941) (lf 15906676941))) (node (node (lf 101715094446217) (lf 864780748853870616) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505339063) (lf 819738700702728216) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308434414017740820) (lf 140748495478820) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443539636) (lf 14496858148) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 1153012775078117412) (lf 13221666949)) (node (lf 127004935774343) (lf 864790095440904244) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228309023) (lf 783720904437121068) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 8707610875103090622472) (lf 1827031) (lf 1827031))) (node (node (lf 95118293049483) (lf 3457359) (lf 9002902928456405270596) (lf 95118293049483)) (node (lf 130304007577741) (lf 117658213859356) (lf 130304007577741) (lf 130304007577741)) (node (lf 963880284776317062) (lf 1008905279020630068) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 1044953870201847820) (lf 15369543845) (lf 15369543845))) (node (node (lf 810733705035423876) (lf 10939990040) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8929043885775664726162) (lf 112163608428616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 140747891392526) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960233) (lf 1153029266679037972) (lf 16040960233) (lf 16040960233))) (node (node (lf 1269899) (lf 810737553593761820) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 7895918118056491204636) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 1062946279485440048) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716105719864) (lf 101166881374256) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 972874287675736102) (lf 11208302727)) (node (lf 128104447402121) (lf 900825489529700416) (lf 128104447402121) (lf 128104447402121)) (node (lf 1441187619047702576) (lf 100066833055798) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345441489) (lf 1153030365385375752) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 25840603750407) (lf 3473755) (lf 972891882009526342) (lf 25840603750407)) (node (lf 61026184060967) (lf 12080971828) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125765) (lf 918844280784126024) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 127552879132686) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879251) (lf 12080930868) (lf 118207768879251) (lf 118207768879251)) (node (lf 99517816152213) (lf 7379400274593406222360) (lf 99517816152213) (lf 99517816152213)) (node (lf 43435743043599) (lf 936833944711200790) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248886993) (lf 96767089967126) (lf 17248886993) (lf 17248886993))) (node (node (lf 10551960982613777399822) (lf 1008895937198424092) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288703129) (lf 7527082315773431414812) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866687688) (lf 1098986071620747332) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105569) (lf 134152767569976) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 14497218640) (lf 1138823)) (node (lf 10773348927598900822020) (lf 109962437656643) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564827) (lf 774706002963824670) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1071984265065775208) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370117) (lf 3506491) (lf 1153035865627951152) (lf 110511187370117)) (node (lf 90068884478223274941366282) (lf 117653516222531) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 101164465455116) (lf 1892547) (lf 1892547))) (node (node (lf 14161191059) (lf 3244397) (lf 1153056758496673872) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 105564793733166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7969930299079227113608) (lf 738675560435449868) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1071986469458493610) (lf 8559964871516177481748) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 13745439023113) (lf 14362001475) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 7527046284777389129752) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933395) (lf 2097307) (lf 5704933395) (lf 5704933395)) (node (lf 2007157) (lf 1153035863883120662) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 135255500439656) (lf 4630618117)) (node (lf 1368103) (lf 810743601377476654) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 8264961087021922041886) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 8707538817509052563464) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476787339) (lf 3211591) (lf 1098997068683182136) (lf 11476787339)) (node (lf 59926672416781) (lf 123155503644696) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026932878448541828) (lf 864790089736650804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 7305658327697637818380) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460905) (lf 109963377180726) (lf 12953460905) (lf 12953460905)) (node (lf 59928551710733) (lf 747682759824424974) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 7231916391796985692180) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 828746454143238280) (lf 107212584894488) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968418983) (lf 864774696976515096) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 936839992360697894) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 135250937036836) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 7305793448880598712356) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 98966985932852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575583) (lf 94569274916908) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 9002839845076273135624) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112710479093893) (lf 3391829) (lf 8707800059272789360708) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 95668115193886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 900819986267308086) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 8707908114877520871436) (lf 7986815079) (lf 7986815079))) (node (node (lf 47830836387863) (lf 13087506460) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987412501) (lf 123158724870216) (lf 64324987412501) (lf 64324987412501)) (node (lf 121509793800333) (lf 882790749048438804) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936169) (lf 972891878654083092) (lf 17248936169) (lf 17248936169))) (node (node (lf 85837127663780156267462668) (lf 864780749122306076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655833) (lf 6420241642551826022428) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 882806692436803640) (lf 135804653068487) (lf 135804653068487)) (node (lf 208914994659388) (lf 14496956464) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 13355835527) (lf 3178801) (lf 1153030367398641702) (lf 13355835527)) (node (lf 101716168319113) (lf 918844280247222307) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744825) (lf 918844286421270600) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 1153035862943596552) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9961593105863866925062) (lf 3375457) (lf 1153035867104346182) (lf 9961593105863866925062)) (node (lf 61026049777679) (lf 1376334) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 698134917183275016) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 6125057700878335901710) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834823) (lf 13087719478) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702591025317) (lf 7084261376612771282968) (lf 134702591025317) (lf 134702591025317)) (node (lf 100948774286038799349235726) (lf 11007123492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153052362330144976) (lf 114359276273686) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 999903581552459926) (lf 878296495940796446) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 833265998702641304) (lf 864776895999770652) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1008925627905540248) (lf 118760544624710) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162371) (lf 114362363281476) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3457291) (lf 134154378182736) (lf 1204363)) (node (lf 125905692598437) (lf 878297596391964716) (lf 125905692598437) (lf 125905692598437)) (node (lf 855787295240175770) (lf 7527055295275178770462) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321749) (lf 1071986464089030764) (lf 6510321749) (lf 6510321749))) (node (node (lf 900803497552822404) (lf 3408193) (lf 140751985311792) (lf 900803497552822404)) (node (lf 11745452171) (lf 86871619387416) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943860034904130) (lf 963864884029276204) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 14496661516) (lf 1990851) (lf 1990851))) (node (node (lf 1220629) (lf 3244399) (lf 140753059381352) (lf 1220629)) (node (lf 35737416622125) (lf 11677630510) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262142083443753096) (lf 882790748511567884) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 59930564993069) (lf 96766955749396) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1261038683667218452) (lf 15033172035) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 93694038668630720082395158) (lf 6715398552731947221016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309182611) (lf 882795697320525860) (lf 16309182611) (lf 16309182611)) (node (lf 958549) (lf 1153049058022850582) (lf 958549) (lf 958549)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 17181802604) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 918829992434565166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12685058205) (lf 900806792127774750) (lf 12685058205) (lf 12685058205)) (node (lf 6510338127) (lf 114358336749576) (lf 6510338127) (lf 6510338127))) (node (node (lf 24740957888523) (lf 3375437) (lf 1153049060304551992) (lf 24740957888523)) (node (lf 97318390292645) (lf 95667980976156) (lf 97318390292645) (lf 97318390292645)) (node (lf 56630687948871) (lf 900818886755680308) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443580645) (lf 9002803818478277361676) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 117659958689846) (lf 3691405331) (lf 3691405331)) (node (lf 59928551661581) (lf 891797947900542990) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503516619794991923246) (lf 8560081965106489327636) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 972878684850667656) (lf 963859940656201752) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 7010591510958326464662) (lf 963853888912998424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419007622332438) (lf 1071947981182058534) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781943) (lf 107763280150566) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543626759) (lf 3162407) (lf 972886382169604132) (lf 1543626759)) (node (lf 101716168335525) (lf 963869282075697204) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564855) (lf 95668786544686) (lf 1564855) (lf 1564855)) (node (lf 193520556818512) (lf 972885280778911752) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 918820095354028164) (lf 3408215) (lf 1062968272469459012) (lf 918820095354028164)) (node (lf 8707709974640019669132) (lf 109961766567966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 8265105215404137693238) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 8559955861018387841038) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832446984211) (lf 1376419) (lf 47832446984211) (lf 47832446984211)) (node (lf 64325255864341) (lf 123158993305676) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 1044920335634071572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248936113) (lf 1153035863748902932) (lf 17248936113) (lf 17248936113))) (node (node (lf 990895282651873428) (lf 918820090991370268) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543129) (lf 7379472334386467536924) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061571222) (lf 1071957876786708536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249001663) (lf 135251742343216) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 1071975469710950438) (lf 7305658333200028598407)) (node (lf 128105521225897) (lf 109964249645128) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933595545776) (lf 117659019165774) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 876645) (lf 8707908112678497615880) (lf 876645) (lf 876645))) (node (node (lf 783713206178758790) (lf 3514795) (lf 8707908146763358076998) (lf 783713206178758790)) (node (lf 97318524510375) (lf 95669054717996) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 738675560167014408) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059760200) (lf 1153018271159943182) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118209782145171) (lf 13423370312) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 711652309645639704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 44535523156041) (lf 13154607172) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153052362061512880) (lf 135249997512726) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 303139) (lf 819744752982736926) (lf 303139) (lf 303139)) (node (lf 499763) (lf 7896125283639350624284) (lf 499763) (lf 499763)) (node (lf 761931) (lf 1098987171132375110) (lf 761931) (lf 761931)) (node (lf 3227907) (lf 130855037943876) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 14497136710) (lf 90119)) (node (lf 1368227) (lf 107212987596830) (lf 1368227) (lf 1368227)) (node (lf 11584834534455200006170) (lf 918826693564137502) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 1098992668690514000) (lf 1810643) (lf 1810643))) (node (node (lf 9740205143286557491204) (lf 3359031) (lf 9002839867066505691184) (lf 9740205143286557491204)) (node (lf 8560081976655523119240) (lf 112163272949836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 565315) (lf 7527082324569524437036) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1153055654153191432) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 3178857) (lf 1044953874765250640) (lf 783713206178758790)) (node (lf 96218744414351) (lf 112161729380396) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502109321) (lf 1062934733338279944) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638012073) (lf 1062968268845580302) (lf 15638012073) (lf 15638012073))) (node (node (lf 6715326495144419672198) (lf 639043) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 900812294651969560) (lf 1499191) (lf 1499191)) (node (lf 1513262256791076936) (lf 1769627) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13651122103080490516530) (lf 8560027923010472411158) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 1089541) (lf 3162383) (lf 15973679214) (lf 1089541)) (node (lf 125906229502117) (lf 918841537910636588) (lf 125906229502117) (lf 125906229502117)) (node (lf 532541) (lf 810734799580200990) (lf 532541) (lf 532541)) (node (lf 761941) (lf 8707493781512778776584) (lf 761941) (lf 761941))) (node (node (lf 1138699) (lf 3178821) (lf 9002893914660080746552) (lf 1138699)) (node (lf 26941055131685) (lf 100065759117336) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907840344261) (lf 7527136368864564609070) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 135249326424076) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004497941) (lf 3539315) (lf 1153051262549065832) (lf 29139004497941)) (node (lf 11879702701) (lf 109963242962996) (lf 11879702701) (lf 11879702701)) (node (lf 13758980235) (lf 1062934733606715404) (lf 13758980235) (lf 13758980235)) (node (lf 15906726093) (lf 134150351650836) (lf 15906726093) (lf 15906726093))) (node (node (lf 101715094462601) (lf 783715955561054232) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669491) (lf 7084360455804573614104) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544308438262509879364) (lf 1071946881670430756) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 134706416615604) (lf 107763145932836) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 17181884534) (lf 11074117765)) (node (lf 127005338443943) (lf 963865988708352046) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592303) (lf 86867056377886) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 135249057988616) (lf 15101321431) (lf 15101321431))) (node (node (lf 9887652997285959254020) (lf 3539277) (lf 7674737355146901635140) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 112160655638556) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821735768159698950) (lf 98961684283444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676901) (lf 1153029266142167052) (lf 15906676901) (lf 15906676901))) (node (node (lf 810733705035423890) (lf 3383707) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16308936883) (lf 12885590080) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 1071941932995690510) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958063) (lf 7305793440084505690132) (lf 1958063) (lf 1958063))) (node (node (lf 1286299) (lf 774708756574732316) (lf 1286299) (lf 1286299)) (node (lf 9076653868811560468630) (lf 7084261378811794538524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 936845489918836784) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986815033) (lf 134151559610406) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 8707908128071660404772) (lf 4765048839)) (node (lf 128104984289447) (lf 100066497560630) (lf 128104984289447) (lf 128104984289447)) (node (lf 11806208975238779568176) (lf 1008905283852566580) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709890961617) (lf 972886380290555912) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1171471) (lf 3359067) (lf 1153051260133146692) (lf 1171471)) (node (lf 61026184060971) (lf 123155906297886) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259970569) (lf 105558754050112) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 96766553096206) (lf 16040927463) (lf 16040927463))) (node (node (lf 84023517546404981246148614) (lf 13087637548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 15033172052) (lf 101716973740197) (lf 101716973740197)) (node (lf 61028331806791) (lf 792718756635082774) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248919761) (lf 1153049057888632852) (lf 17248919761) (lf 17248919761))) (node (node (lf 10551816850382935736334) (lf 85767544659996) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719513) (lf 783712102706954268) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509721) (lf 1044942876092203076) (lf 123709622509721) (lf 123709622509721)) (node (lf 140753998954686) (lf 14497022008) (lf 140753998954686) (lf 140753998954686))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 134153707094086) (lf 1204357)) (node (lf 10773132750418740527108) (lf 98967322124340) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1548443) (lf 7084324430306089467934) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 130856380489838) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370119) (lf 3359035) (lf 972886382974910512) (lf 110511187370119)) (node (lf 1400875) (lf 117658683621454) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 864785691690139692) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1152999579327774732) (lf 1876131) (lf 1876131))) (node (node (lf 3422740499) (lf 3342697) (lf 9003056057440805912656) (lf 3422740499)) (node (lf 131403384938639) (lf 123156845821996) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 698139315498287116) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 1153049057485979662) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551489900678) (lf 688195) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772698647) (lf 6420241640352802766872) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 16375832692) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 7674674279463350894614) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 129757942218856) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 107213927120940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094009373) (lf 7527091324072197799966) (lf 4094009373) (lf 4094009373)) (node (lf 761885) (lf 81372987424776) (lf 761885) (lf 761885))) (node (node (lf 9597722763) (lf 3293509) (lf 9002947957855609290808) (lf 9597722763)) (node (lf 33538393350181) (lf 10201186328) (lf 33538393350181) (lf 33538393350181)) (node (lf 918844288368394372) (lf 7084369478396991160372) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852630117) (lf 8707601870102859120652) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801187861) (lf 3424633) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 117659824472116) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535388921925) (lf 698140415144149006) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 8560036929110215540756) (lf 15906676909) (lf 15906676909))) (node (node (lf 119307280490633) (lf 878307490654584856) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107859607) (lf 8264961083723387158552) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 792724804284579878) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023543) (lf 127554355527716) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 972874287541518372) (lf 13221798021)) (node (lf 100617059360903) (lf 878307492533633076) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 810742502201393196) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 1153012773199069192) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3178833) (lf 1153030369411907652) (lf 112710479093899)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035937878814244998) (lf 7527136373262611120182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041038983332) (lf 1062968268711362572) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 13422411848) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 698140415546802196) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936173) (lf 7674737328758622568468) (lf 17248936173) (lf 17248936173))) (node (node (lf 1286173) (lf 810733699330375708) (lf 1286173) (lf 1286173)) (node (lf 3825655861) (lf 783718704608559132) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 1071953478740197424) (lf 135804250415255) (lf 135804250415255)) (node (lf 206715971502136) (lf 107763951239216) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 1153018272770555942) (lf 13355786375)) (node (lf 101716705222821) (lf 105564055650368) (lf 101716705222821) (lf 101716705222821)) (node (lf 1441187619047669808) (lf 900825489865244736) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9445746397716005191888) (lf 972891877848776712) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 43433863536647) (lf 3490139) (lf 8560226107782356140102) (lf 43433863536647)) (node (lf 61026184060943) (lf 12886278208) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 963880277192065096) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 134149948997646) (lf 16577847527) (lf 16577847527))) (node (node (lf 87421443301511) (lf 12080144436) (lf 87421443301511) (lf 87421443301511)) (node (lf 103916265447589) (lf 756691609017630744) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232104501263) (lf 118757658902550) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248886961) (lf 101165136543766) (lf 17248886961) (lf 17248886961))) (node (node (lf 86441664369572064459407374) (lf 1008892084880957468) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101716973658265) (lf 810733700068573212) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008925627905540248) (lf 1107993270875504708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2105537) (lf 135252279214136) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 127557308317776) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 112163273637964) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466539) (lf 7895981169550786134046) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1099005862830047336) (lf 1663131) (lf 1663131))) (node (node (lf 110512261111941) (lf 3522875) (lf 1044953872617766960) (lf 110512261111941)) (node (lf 11745468587) (lf 123151745450051) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 900814488709169196) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 107761535320076) (lf 1892515) (lf 1892515))) (node (node (lf 12013723795) (lf 3309933) (lf 1062977069904658536) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 109962840309806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 747682759690207244) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 9002686729286012026900) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301653) (lf 14362894422) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638307581975) (lf 774702704026288152) (lf 34638307581975) (lf 34638307581975)) (node (lf 7718232147) (lf 747687708499165220) (lf 7718232147) (lf 7718232147)) (node (lf 958579) (lf 1062968269382451222) (lf 958579) (lf 958579)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 17181769832) (lf 2483200005)) (node (lf 30239724199943) (lf 819750800632234030) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559213) (lf 7527136360068471586846) (lf 12953559213) (lf 12953559213)) (node (lf 123160135041180) (lf 101164197019656) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 13624270987) (lf 3227975) (lf 1108004267937939512) (lf 13624270987)) (node (lf 59927477723173) (lf 86871887822876) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 7896071253637961613364) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 8707610877302113878028) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446912544936) (lf 112162400469046) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 59928820162629) (lf 792718756098211854) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 7305703368091958116372) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 89620398899224) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135801968418967) (lf 900803493592891416) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856248672326) (lf 118758397141030) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880279) (lf 17181212708) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543577607) (lf 3260709) (lf 972885282657959972) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 98961684193332) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581247) (lf 963864889532268588) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348688) (lf 1153022668803866632) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552835717) (lf 3424597) (lf 9002947964452679057476) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 98966650126366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120453701) (lf 918834384776822838) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1153049057351761932) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832447000599) (lf 10940039198) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286629) (lf 13690847308) (lf 33538930286629) (lf 33538930286629)) (node (lf 130305886822541) (lf 891797948303196180) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927441) (lf 8560226080294565445652) (lf 16040927441) (lf 16040927441))) (node (node (lf 103914386137229) (lf 864776894858919964) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953542169) (lf 6641602571436743295004) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 891813891691561016) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914457788476) (lf 129754184122416) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 11208417415) (lf 3211569) (lf 8707800042780114944038) (lf 11208417415)) (node (lf 128105521160357) (lf 918844288233209928) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197728441) (lf 109962437754952) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564909264) (lf 1044953869933412360) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9961593105864873598982) (lf 3408225) (lf 1044953874094161990) (lf 9961593105864873598982)) (node (lf 91276186993368266130636814) (lf 1376340) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614601) (lf 698136016694919176) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 972868788506902542) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782161559) (lf 12886237248) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025301) (lf 7379409281792660979736) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364581849158054887438) (lf 11141341222) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1153052362330144944) (lf 14496743446) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 999903581552459918) (lf 783715955963707422) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495894168) (lf 7896071240443822080028) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123159866572952) (lf 1044943975603830854) (lf 123159866572952) (lf 123159866572952)) (node (lf 3187075) (lf 14497120324) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 3178765) (lf 135253889826896) (lf 1335435)) (node (lf 99517145063557) (lf 810742501865848876) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548349) (lf 783713201815928862) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1108015261108060268) (lf 6510321741) (lf 6510321741))) (node (node (lf 900812293645844612) (lf 3440961) (lf 1153049059767681072) (lf 900812293645844612)) (node (lf 15772016811) (lf 11275534360) (lf 15772016811) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 7527082325669036064814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 127552744914956) (lf 1990819) (lf 1990819))) (node (node (lf 15944596496403) (lf 3285391) (lf 140753327816812) (lf 15944596496403)) (node (lf 167129056133164) (lf 117659421818926) (lf 167129056133164) (lf 167129056133164)) (node (lf 5302231115) (lf 891797947766325260) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 101165002326036) (lf 7315693645) (lf 7315693645))) (node (node (lf 1261038683667218440) (lf 15033983072) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 93696104730989123407855638) (lf 7379481339386699038744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089988771729391762) (lf 891802896575283236) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 958517) (lf 1153056754604359702) (lf 958517) (lf 958517)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 135255903092846) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 918841538044854318) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12684992669) (lf 900806792530427934) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 14496628744) (lf 6510338079) (lf 6510338079))) (node (node (lf 42333143932939) (lf 3391821) (lf 1153051259327840312) (lf 42333143932939)) (node (lf 97318390292621) (lf 98966515908636) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834057990151) (lf 900818887158333492) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 1153018271025725452) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190661) (lf 3441021) (lf 99516071190661) (lf 99516071190661)) (node (lf 7717969971) (lf 123157516910646) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947140) (lf 936833944174329870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958123) (lf 9002803822876323872788) (lf 1958123) (lf 1958123))) (node (node (lf 972878684850651272) (lf 963853888912908312) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925158) (lf 8265105198911463276568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248573974) (lf 1098969578946330662) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 108862791794726) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 8560181053094384680996) (lf 2617368583)) (node (lf 92919941079177) (lf 1008905283517022260) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819226783) (lf 95668786593838) (lf 12819226783) (lf 12819226783)) (node (lf 193520556802128) (lf 8560172030501967134728) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 918828891447050372) (lf 3424599) (lf 1098997069488488516) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 112160789856286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 8265042170506912530496) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 1153002877996924942) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650327047) (lf 1597608) (lf 30238650327047) (lf 30238650327047)) (node (lf 64324987297813) (lf 688206) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707800064226900869260) (lf 1071941933398343700) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040730801) (lf 1044953870738718740) (lf 16040730801) (lf 16040730801))) (node (node (lf 990895282651873420) (lf 89620667285532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288719541) (lf 7527046286976412385308) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 140749837656120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577847487) (lf 17181311024) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1122313) (lf 3309875) (lf 8707908129171172032550) (lf 1122313)) (node (lf 128104984289417) (lf 963880277192015939) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620231151800) (lf 6715398563727063498796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827427) (lf 1153049057083326472) (lf 827427) (lf 827427))) (node (node (lf 86871016292486) (lf 3539297) (lf 9003056051943247773766) (lf 86871016292486)) (node (lf 105015240155303) (lf 98967589650476) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311039013061) (lf 882790748243132424) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257865) (lf 9002839848374808018958) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985488007) (lf 13691543628) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 8264852997332330070040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412365) (lf 13288128539) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153051262549885104) (lf 17181098006) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 319523) (lf 864780749256523806) (lf 319523) (lf 319523)) (node (lf 499739) (lf 85767544750108) (lf 499739) (lf 499739)) (node (lf 778323) (lf 140750777180230) (lf 778323) (lf 778323)) (node (lf 3260675) (lf 134153572876356) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p32669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4abe28284b2a55b0bac11e52ab85c2041a954c8b9252e08f2953c04523f14a960d992a384f6028a950c9070df94a7e231929d8ca207d28a3c00b0036451a487c81b1132243c37e529b85960afc20e5299a32e22d294bc8f310c91726166855701bd17162e485c50c314a569078906a5270bb411e45e18d321e922efc5df0c1a1782948c07b234d4a3e3c486c90d454a363649216a517123c8a35277873649da755c02d00523aaa944c6e10b6a1312943c087250b23cc40c5283835201ac05043c58dea01bc26843c3878610441e25281807a494a93fc6bd0e1147ee0fe91faa4ef07fc93b527d90c220a64948828a4f717342685279801e002c0c352778db2018c11f44cb8922132a93ac1ff0216065c1c7823f02ce218c939c91f106549c6140851101450e1603a84ce87030e142058380a32b01ec8ca526f82e6193c2ee526d8b96132a0c7c45d0fcd062e0c78017031549ae8228fb706be3caa934c4490c7e47aa3d6c11302851ea63d6868b0f51453e00e80cf229d499e2c486310ac921ae492886aa4cb1b341195263815e036a930c7890f4d07de20784090c9607da92fc3ad074e107292ec4590779496e3f68676a4b32264487421383fa00cc15c8212a4af1c3439a5255815e0402929c0af01bd49463f78480a49f081c12cc6f704b149360808299015e0b7233cc32f090119de33c86050ced225e20388a5112d222e498888aa497123c36484b4a4930b5c16f829901b9077e0e381dea48f02bc06e5245839a071c06e5243815e03fa920c20905320092910c05b244148fe89c83f102850e461c8823ea47b006435151218dca130e24484c2a16f44843e490b6a477122403384c4a4730d0c20e50b38f8a42ca91bc40f08360b5291ac2070de61a8a919c105102148c608c85c50b3d48be13486f300da0952916c79f0f3a2cb2915c08510a7214c914c937102521e64948878a44f1bf411e9225820a241a911c93510e9488624484c3243f0214459c8b3126a204290ec017003a03fa90dc5a7243324fc46bc93111ad485e2478507008612ca90ac44708d1484e212846a925f24fc3e58807900e24ba250c48709414846428920f926a22ca906c60b0c2e1572905c007019148260fe8212a40f01ac04e5205953e0f74577520395662a9c0b18a9c8fa710b43e95201890e1aac27184a0a3ff208c42a51fd8f1618628fdc3590d5a00dc10a51f982260512072c65108c61fa2070c0e1001a03928a4c45b229147ae8f58658a3ef19343df87e6a3eb1f941d88318a3e70714226815303d547c60e2844f01e207b28e8c44723a147be21887230fad47b632d91eb88da47a647d88fd114107d60e481f4a3cf19243f891e588ae1fa28f1c5bb090b463c424414d865a1dda0a3c147001e0532241c20500821b2c1ba82750461029624284090905028e052800b01451fee02684ae8ff300243fd87f8a3c31c4c29544d380f2134a41ac9311069134e24885d70dea134a8efc6bf0959477610383af04d6095a42dc6ad042520b6248885a9007200c41651db8b9613428ecc2070dda099c12a51d7816a0c1c07e51d586860efa8e9c04d02914746213846c899b124426651cf891e08140278024a39b13bc8df4919926a24628e5cd470c314726366804f096122be47988aea38f24dc42951c58f121f028e1c34f07e513362e684f30999470627a91bf8dd646ea42dc5cd09e61342402c04b06f2052217fc80510b502e60e680b885fb0bfc17e841ca37b124426651bb8922133a8dcc6f123631be418951a7892246c2422d1a7108946de404884aa36b0c0414451b384b21bcc37b87eaa3631be426751af8dee095a8d6c20704b146ae0898186908318cc42051a98c7a188c2ba88c98cb623248d3c94711e9469614b8316a347124426951a189221be4269519f840e1be412c519d887212028cdc8ab104724a4411518d838e46328ccc947119122b609988ad1057247c415491592522452442c7890f4920364068884a32f24dc45451958df2095a46dc94711b5233641d88f6901320244665193927623da8c8c8db128e24e2471c8fd11c5463e40388dea31b10e40ef518b915e23cc42c51338c6a44ca8c4c883126220f28c3c8a9126e24228c2c1c9039a03fa8c1c79f085a1f528c0c297062545fe4058942a2fb02ec38b9174a2f724ec8b8c42b22e145e606a81dea2ef0824105841ca2eb0a5c16d51738f86408a407c80f110e0e7a8b8c62f0f3e1f528b7c445229945b68aa846aa2d7227441dc93d107545a68aa8468a2cf086421d82d4a2cb03ec0fb4881927a22028b1c493092a18628b0c33b06c5457e2c985aaa2bb164c2dd515b8686456614b843b0839455e0e1862f03a1455649d889ca2a710f409e81dca2a32d3c0788adca29f077c0ed843d0291453619d839ea29718bc3ea5149839205c40fa51478d9212ca480c851020b24d442e41038206005408248a3901a228a3fbc7f712021a12438c92510e121be4a3886ea28b044c0125143839207da8a0c21f051124ee49e893aa27f226c89ec9471089213647e884ca27702ec16d513987d644de21a847aa26b10ec16b5133838e0364420c43f03bd202e405884088e31a6434881c903ea05cc0b887c083bb071c0ee446f88e20fec23751318386188c21281d08cbf071431f844903d5197632f85f90cb944be38a841b0c31) (ReplayFast.packedGroup 6 0x4154997cb4f1dca4cb62b48fa8a0ab01ac82a522592124bf28c3c06b2379417e8c392fca0b3489497e5055a37a416482f84e320a94cae97e86ab007224248cb84a2a58f4b1c7d553298dae130a979c05f25e54c9636c823ca4fb1bc426840f780be0bac11e927d01ed4c7689091db25654c1e0358fad0352027296ac53924014b1e8de928ea0b3137426b9058a5533b947d48fa11f46018437282eb22df45bc890528f9f5e13747d45289a6521b94175916ea44f192c8a151f58fe202928d9c63303b545e63188674a2df22ec433823ca2cb0c0c82ec6f304a9415e82e84d720ad161e2c386530be942ce4158008928f1be4268493d8dd6134208cd163023124de1319306926b11748fa49318db2489a494c6dd25511b8603286e0924f081c8d94925891e4c92482c069263923f602a92f291f7016495648f380c64b1a478c48f251d23be244928891db019c96a48eb8f8642ca42dc1fd10b507460e181d083cf07140f341ed838a07b2474c63522f108460fe8210842f07f410b420f83fa083a10ac1fd0429074e0e181d283ab070c0ea449d890e127224fc487093d129624384a491cf0f2c8b741ef838a07ba0f5c1c503d507a60e281e8848307fc120423b83fe08ea262c489098908f60ff823c914b117c8b244c189121302263c489098d2236452888c909f22944274843914a210a41bc8a5106d21fe47e887e918b23f447d489991fa231240dc899103520064798800917323cc45c482591e62092056c9250159230e49288c2910724c4441487d927a21f240ec93d103922fe49e88be9123251c4484887928e221a469c92911a51ffe49b87fe852b24dc14a4821926e20823fac9350fe91e1e49387868d0b2414342460391e2180a44ac8eb0c05224e47686029123239c301487f91de180a43ec8e90c05101e44a840690d3224c203481d9122101a1a0c87f06811ffe43e8340852b21a414a40ad903a02b2004c7ff00111ff63fe80088feb1fd4004480190020022994c6e500ce15a426153278de2132a96bc06125ad49c60d99270a567019c959438589220e12932c20524c948be103922e84271acc1095231892a48c2890c0672241478624991e0a3e319148f847fb891e1fea266c0790999477e24791de905b01e441651d780e6475a420c1c71081046e0e5811a854708241514255840e0952129c20704a514ae249852a83b3071c0ec41db838e076a0f0c1c703c108ce102823284630814118422d840a08b2117c205045d09461038250895f123c25744b5891e12d2268c49109a10d36105834c8b3f12542cf422b840a08aa0f9c1c903e507e60e481f883e307240f8514b8866452a258c48f096112b624784aca35f01dc8d752eb8dea4baa8eec07723b9476603991d8a3ef11748fb519f80f6467a8e4c48f23913bd603080671de94c962a784b0a647105c20983bea6430fd421a83f685bf05a401242d985b2103416f531f89e246ea98ec27b01354c6e03791a28613180c203830911dd4c6603793178de246ea98ac06f234d0f1627d84910b960f12495c6c51255456e32585f4861b11648ad430991fa225212bc26900da081c91786f306120c3412b5313869e0522433c89910cd4c4630385d884af095c1d2c3a50839489e0ff82ed244d4c3e91286fca61b007408048df8c06237c2dd530b801a04028d7c207077646ba984d2950df94c1e103825704aa0e9417e514f8c6a453a95cc207257149b637a926c91ab24f446a53058d4e1bf2981c26323294c0637b83b1238904668fe86190232167a8d0c07b23414bfe08a86188947121c251423f83fe08fa962c1ff0db24b1297ec6ab0df94bee13183af07ed4aa60ff92d705ea4aa212cc077040e0eec12c52f98d8622128cac20723294a4e0ff9292a5ef06c42f952f58c06237e46f893111d546561d79194a5e71b6495652f180ea468a977c6ab25db1b4c37e52b98dee4ae292cd2591035175691980808ba317542e8481990320c7c479887aa4f701e493d52eb892201e42eb84d0a4eb018c93a52e98dd6133e248806f099d4b9e385873c922724dc4894827926a209a48ec92912394b9615a86b10a7a0eb2971c85d063d4b8608382e1063d4b7e00e8106a5bb06bc01f80a092471cf4433889912454abe35f92ae923f1fb4447c6490ce920ce4a3888f080d205e419891f102d4b6e22b9250a5b310ec1c152ad83fe4ab296bc6dd0ae2130a96ac38f25654b4e0d7803f01394b4624886eb09fa133a967c20723294b361ae8aa48967123c25952cb8986488e07a8829116d2176911885ca5931fbc05252bb8dda09b428492ba905f24d441752c78cfe19ec962c38f047d24ae247804912550da61b8836908390e460ff8390875b1c2c39243a7874e0eb494d52c38ede1d6407252c18216059a93dc6eb092213e493d51d98602476295fc6950d2e009294bc2e10201476e94b88b89257155c25845558aaa152430c45d18ba21862481c4910dd213e48ed43b98c9a1fa20d1c1a307e90ed61da83b908391ed649b89030d091b863708489251216d445c87b511e624aa95ec20704ad4aee35f870887231b8c1c8408b88c21072044c0890002022a95cc3b104ad4ade243802f09454abe24792aea45320ec42348a9a45222a295ac1ff0dc60e6c11f52af809a4aba959c1ff0dca08fa8eec6ed23b94ac623186510fcd)) (q (ReplayFast.packedGroup 6 0x505aa1bc627230550d61bb87a8a36f46dc2bc54338c964522a18c6f5099550be09381d0a85b48a40e8542b9276460aa14c41305ad509e22b87f109015096313879d0fa9508e3ce914aa843115c23f541f91ae169aa0ec633267d506e19d8832907f20fc0ea54198dda094a461c807127d20fe461883ea82f010405054158dea133a3e7c93f100e1f3aa09c52b0c3144de22883df226d50461218310a31b18cc8c6540f8c66077aa06c0792379502e22883e708fd502635c937c90d32abc55180f11539148e020822e872f015404042af83364dec0aec853011102b60fe8489102620448e38105241e482495984c3098a0abc1538397072a057443487f90a4602b28a2c0712289501e372823ca80b48ac9be5403846603640a3540180e6415a96fc07125be06429ffc6ad005a204c40891c7020a216c10a932508520a449fd53fd805a48ac9ef53fb8db20164992823f0676112c17d887110d14fe636c93f78d5a1bf29fac6490fcd4fce03a931699ab169466a4ee580e63b929f8c359041d4a6694c9120a78f1b349e353ef8d6e0d7c040885304294eae02593aaa2df1ae48b753ed8c9e450a9f5c6cd009e4d629f4c255061a4af29f3c04b0d960de411853e591ba16da9f1c049095d4f8627684b2a7bf1ab49be53dd8d9a013c25a53db816647829ecc6d709c200b49ebc6ad27854f560178086a7a71b5c37e53d18d5a1b4c9a6937ca5db1ab497653cf80524f3602a8084a32b09748ca53cb8b9a13b44a353c984de0dd411853c7809e12ca9e2c0290da64f0e4878084a78315142a593bf8b8e170430c482b905608529dec52d09414eee2758924a7731aac4494f838da6159c7c153b78d721284904852d054a494a9dac6bf0a0224929d9c04f26b54ec6026928a924b012449248938946128431285930a86230c44953af85620c7a9d6c04726b709849ad52938dbe4a4a9d5c2770d824ea61b98230a39b01ec8e653a78dbe23ea9d0c35b27414e9603c91bea7471ae425044f58dd613d29c9c6df00524e4a9d0c6b70429456e35c915aa73f1b74014856724414e762928714a7370d0c1e0482b905604ca9ccc6df04794e5e35f85050e114e5636f805927270bd49c8c085246608f227ac4f507094e3e37584f90e1124de376870885fb01dc9ad42c5845624dc3438231045e0d9c15e82fd083a0ea4128422b858a0dbc115538d8df209529c5c2bd08394e2602a92d71166020a167c36f059d4e1e03680a0a70b137437e5383903e0322903c1a9240d4e0602f890125594d2e9a584a0a6ff01a4057905ca6fb00cc1589208a6f700e49bcc35904294a0e288804104f24a0a9bbc063071e08fa9bac5cd26654dce2d588d711294dc63658230a6df0d0c22c83c0a6db18142ee536b8d0e46ea9b4c43b22e905b60b6811aa6cf09e4020806d26b54d96360822ea6c71be498f534ba32e4d2a167c2cf04554d862bf8aaea6bf1b64989535da69a216a9adc6ed0d824d6695e825504620c34117415182a21fd25a9cb531556055456e5357863a2a829aac41305b54d4e366822ea6a30104115534f8d5a4d368e3934b92121bf29a4d1c7079e08529a3c06d04ca026a42bc06f25a120ae4158856a68b010c284809ea68704f49a0c43d0c6a0772989c03b0d5a1bf44849197238e1284904852d054a4a0296ac30524a945be01d931304293e1636c8f848acb22241cf455f8abe18242b2505f8dca019c176856722dd41763728067020a4a5c11e5057861e1bcc8d64ee5861e4172388d05f19dd16762ce87910235161e2c38ee485870b0c388932c919f00d429c88ce9f5f196443e88f6919f161446888cf232e483c82b4fa980c24b5c17792229f4f0d0c1bd4cbd853e1a8a2c3cfa900c23eac2b4858725aa13547d786d71f5a130c283920f197a3e9a997d29925ad4cb605882a2a613115424052d58a223eb2966d32f19dd466e35880a9006a0ad4064919b09414b1e29b92009f53161c7d684fb1f514b1622e841ca513018c96250599156234c2c25055807a026a7d0c6f123453e1e02f92889f0b41649794f83a612130a7b5c4631e3319448a14cbd920e4bf261ec70d11e1161e7728fa1197a3dac7d59055197a3c647d0858700da251c61e8fa899df00d496a45879f0e01b44a38f830dae01842b484c3116e234c2c38f84987b3eac2b48c3d176d335635a84a2987b33bc0ab815519aa4b1c61e52a982ae13127d0cee5197a028c9998f191f423eac99692a89f434ccc78c90551f5609ec7d0528f8d5624c27b5c26d01451ff63fe80f49e3332f40518fab20aa4ccc9478cbd1f5a3dac1408829251a4abc1c08fa51e323ecc0cb92cca63b1ba43844fa19f5215a47b58fa5263a3e8299fc43903b94c761c7931ca67b09b4036809ea6772cac1ec8b44997b32f477253398c6a076a65ecfab197a4ce4999932d169d4ce699988299f52135c7d347fd90521ff299bc65103e54cd6132806d22c94cbe46988aa997b3b949978fab26663eb40d781b3251a0e047d48569197a3e9478c835d1f654cce03791bca6632bd42c08afaa65f4a3c02186bf09654b1e22d81f0a51f3eac963806f251d4c1e29380b8a30f367c30c515b8a72128282bc4a10cf6130a82ad05700d6415449e932f1f55415e0359055127a4c1c021800f1f56415c0d48189031a116c8ad9142a0ab461c7d593070086) (ReplayFast.packedGroup 6 0x259a6a2cda5039a0724a7689f51c3a0bbc07e8d4493eb53b40e681c9020e072c0e68e21040e009424789f4a9d70bbc0838d0c9b4b3694a758d269bb7289450e840f08360b6c30b81cb082a182c0e68563091e009410383131b9a3884a768da51bb6349a6d2c2b1056a3692710ce2105de0bac6de4e218c2e184430586151a6a0bb48e54dcd839a07240834a25943a103c20d82db0c2e072c20a860b039a07246e68d191b9e366451282b90ac6123c0128207062636bca7682f5020e34da50ec40f08360b6c30b81cb0c1607340e48a1d1b9a3464a7e8d99057228942b1848f004a081c34b89f31b5e282c71082131b8a21443728067020a08f41708107145203c469b4a259b320ae40e581cd144a14ec29e8dc71b86123c01282070d1e12c42818501050e282aa7ecd191b9a185c0e5860b039a08148e780250ac6370c29e8982a9eb36c41758d3a9bb7345c6868d1505d60acca764a2b83960734a7a4a1d943a103c20d82db1bb6072c0e68a2b05660ad468a820529fa0092a7fc56929cd53f615a81cd03960acc68a91cf0c16185c2b18d17083610548c283111a1a0bac3918a3ea9f748cc04254f5845e081434680249457103c20d82db1bb62874a7a860b0c2e158c8c28a2aa9f31d5c1434a27889211aa512c1cb039a28945138024a9ef53dc29d85371a3953de690853d1bc528ae20d81cb082a07340e4831129da27d40128a2913e653dc51249f5839228ac51389f529ef03c469d853d1a1953d6207841b05b6072c0e6848f29e7258c0124a1d839607346938a1d004a08146d282b1081e106c16d89629c4346ec27884ef050d387e1588962943b103c20d82db1bb636ec6938737039a072424784911bd237e401a86e500ce28746d282b10d72482470f8850943b36ec2488df900ce1b942478de9006a1a340e681c9045e287470982791a0e136c04288111c3f04149568e1e943b36ec2488df900ce1b942478de9006a106c0e081c7082a13643558e21115e22e425184a119de130c26286250a66164c320887d119615e407382eb0622272c0628a1c9c43019c37281cd039221949798e1f847a4aac6a24ddb8396073410380250d1a53cc69394f51b4a08bc12e82611bb6384c3e38e210fb6387aa7ac2b112cd53ce3058617091e158c24894f105661acc51394f31a3a347c01d94f51a4a1b5c26c935ca9eb182c30b848f0ac60acc51394f31a3a14dc3ab8d20a9e7123c29e853b1bc6123c3ad8df0a9e31a34248848f29e20ad44b354f18396071c68e8d1f1a2a1ac4117825d04be098468d8cf51a4a00bc273805b0dae1bf44869285010e064c0cd81451a1d53be6948d270d4e103c20d82db1a32072c20a81cd1a2e0c4c17694ed0566345410291cf004a34742488d1f00ce136449854ed8396073450e8a1b004953ae1598d14845b07340e591cf1a3a009c020804b19ea343c273932b0dfa16944868d2b250a1b2ca74819b1a36097411654e9839a07241cb80ff1a19539e8c28d0c83d305540f453eb8df201ec9f5422d86ea08b2a72c0c503a5538e12183e9051553863a291ba8e4f1c9c39686a2a9bf125424885daa9bb18848b687d6913f222c44f54db8e261862a6cc209040e0c42a6bc623285d53562c584a90a39534e0bd8181004953061bc94c08ab7123c249855aa9a3116c327818303e9533e34986870f55533628e85150dd6468aa65c57511c3202447054c98c9e05cc0fa54c78eaa0c4aa62c6c9276212cc06a81e0a98707b4877c8450cb1434e19594c29ce3434c73884db21dd530e12183148e1f1c3c29542bb88460c7415d54c18d9608ca297c3e904920a0a18cc6010a5e16a218ac31908260c52a4cc43d293147be30f943b23dd0aee14882baa97f164c44854bd8fda52e63a394b8a9771fb4339549d8f7e5272991c24326460c4a98ac3c3262a177aa5cc4610fd152de49d9422a96b18cc8a946718c8e179c33854b381e23bfaa58c4570fe25282a57c453062552b637b8252a95702ec0ec54a98c42460aa53c33523e9046e2cd811aa94b0fc4a51c33525915166319843903ba115c3f8864928b211faa50c43507da11faa4fc0c5057551eea3d893ea93b05dc1e0549b8c9219caa4cc13d03b1525e363822ea8870474a2154958f1e167aa49c43508fd5246497914aa91f18cc21c91e725b61d7c48f488f8fe2223a426c84d05f5222640e8889073921364268872a91b52048bf81d4a9171634318891ea91310e423f5487866a0292a42c61d0ca9520e229832d09015206391862b0fb10d8631591ee854f10141538360a8ff1e743e5547d8c8e19d2a3dc8d70b5551e6127925ca8ef200434254758f721ef4a39c72f0e521a8aa38c795229551be4a29422a8db0ccca35c45708f551a610c837aa8cf0d0c1bf54658d8a12ca43fc87f1285203640688d8a8c709241de54618676517e3d1944c9187189c3e588c30fa951768aa87d6a8b7184c2b0453f8a3e14fa09ac6331082077402280cd026a0092a2cc1b10ce5515e19d944d885a5132a2ac88b1091514e2f38676a8a31d1c230831300e60c5aa27c84311b107be32280f103dd51361b18883127e1f52a25c43706661202a24c4330c5e1c5c3eb5447827a0dfaa22c21906f9510e3ca837ea883191c2f38672a87f147c2bc5427886e509aa1ec43706664b6aa1dc9432873231432a541784ea))) (q (q (ReplayFast.packedGroup 6 0x35e430b86110c1618544fa951f2a42461c9e88dfaaa434f646d6551f9a2a347c9ecc05b27b127d61168751039607348e7951f1a3a34a468f802f25de016c4fa551f839a072c8e795211bd637ec36b951eaa4307340e591cf0da635f4a8fc02925fa2434942951d810a016c6c0551b9b0e08b43a8918509e635e420d840f082a106418b8af1162e388437c91ad128e20b42e583c104ba0f9416a8b41063a2c12a87c22d2a1e54463b38d0aaa1f543c684951119fe33d46818cef0a7222ac46985850ad6461467b551980ce24c2a8bc0a91f5315c47d4550faa1e08b2a8ac0612595544e2e591a2aa2333d46bc822d03960734a8853018b964c02a88d1cf19fa4f44684950f8e9e342aa86cd2d1b564ff49e8805900aa38946e08e1d1a9535366a687db1a95542e02d84c486f30de40a555098e1a48d2a83c6c52a0154160e581c90b9a0622a81c6c509fe54062a684b0a9ef138c38853d38c2210543b0874d0fd14afe0e581cd257d4b063488734a25f1d8c1164df98d7e141449b4ddf90a602020aec15d042508b61168d789b4b14e4583422d845a362a693c4f3262d321e02b81950101272e05480c8845b103c20d82db139608b46ef8cfb190e010c6be860b0c2e010c2b182b51a4d32266c084d91b11321e0138617081e182c20c8cf50086010401f85631a3a369468a8df91a4a1b9c644875729ee348c288927f01260a045ca8d1b06f60f6c6434c899a1e345468e840f083234ac1c18c889bf31ac442d8859238e22bc48492c71a42348c28693171a3e13649e94ddf9a2608b44e58027081e106c16d8ddf225e4b046fc94f129fb46146a154f180b61a9c27086d7278537e602d8489056a009c05494ef1bf2379c027804d1b4635740fe821310a2215442c87f510464a14063811f010137e626d8df8a9df1a9c27086d7121e4f3a960c02725820ad46fb94ef1026217c43b831f05c253c40268d571b9a34f497983971b6606540cd86f3235a35ac1d78dd6a9e3185c30585631a4e3782a77c6a70c2e072c308860b0c2a07348cb91c70426461c8e78de10a7a139c25052c18c2e182c37891bb09aa13ac27985632582461415a8d271a754b066fc8de4a25f377c15a89cb004e103c20d82db0c2e182c2b092c10a7653dc701804f1f5607f49ef885110aa216443c9285063e0b846e68d3f00aa53bc1cb4ddf845a272c8978ddea9df009c0e38b071576259429d94f7017e01343fa811f1ab144be897875725830ad4207841b05b6185c3058561160d466e6fa84df1c0144be35980270a76466c89784d50a0213bca02805b1be544be29691de9bbf08b415a89cb081e106c16d86170396182c0e692c1225e473c10f82770ac6466c643840f082a1d5423e8c8d07b2377aa76c4a129d722a404252c1845a44bc15a822d081e106c16d86170396182c0e691cf0ac6314c8cdc75729ed44be3aa8dac9c3b07340e48e13861e041a6fcc53d233537a648b88af094136ee07f8316991316941af8c889b37471c43b4d278a7a2c1a116c41b082a08b4683d185062d33e61d792789207072c0e48193033606546cd8d63075e061a116c22d120635d2512c63f298527d692c80849207240c1168d8d1b4a084c42a8879143a07340e481071a61240e4fa840f08360b6c4e5822d1b1a369430586110c2e185489780271a2a33d4359920910a2041451289031a2e288602c929292071c2c68a86b3004e48248e3890910a220bc0fe8011002633e469286ed04d646b45108d1d090e240c3fb87810e0a1a8a481c6db0dba34b468f89031a45288668d8d1503fa0044009840f0832013435f8d0f06f61a8c1ac878114421fdc36d87b91a5933e636986fd09aa139c2708d1d1a3e348c02693cb128e467c6878d1117bf16c41c38a3b80ae06549604a25881e106c16d81cd039253ac62649f59a26182c30b89cb0086158c207841b05b608b46c68da5039a07244fa821310aa245443c92e5143a03f469d4a1d85de0c7a4fac043039a07246ce853d19020bbc07e8d3290bb041c8e5422d845a3632266c6ed04a908b63058617039a072c8e785631396012c0208027081e106c16d870b10ba27d468e8cf51a1e1ac42668d1704aa1b44376822d1a4927d615a8ae890bb012c02081cd0396473c013821f13ea0ad450e8cff1aaa28946d882ed0dbe016418f885d047928960e681cb239e09741308dd51bce066c3698a25260a49640444a25882a106426a84e109d237846f18de5233e251c37c882d0b960f0250ec2b5038e14f435892e519022f7c643891705da22bc25084a5025e354c67c826109ce35724fac70b009601040e681cb239e009c68e8cf51a1e1ac42668d1704c23494369822c899b07340e482ed0dbe016411e886110ca2474942873d1a46041c6868571072e15ac68f81951a42133468849cb881e106c16d81cb082a073450e8a25040a08348e78a2b29fa009424889f513960ad4a788d291a3a347c68b94ef06260bb469282790e0e33d426d8a3a9397124430586170ac6106c0e384151a4e38746f48df91a0e0c4c6dd82ed147e03144e54d078dba00d412f82611a0e384c26d8ddb80b63516042925925f927d66c5840f08360b6c3058617039a072c51291cf0ac6081401294fd041a287420a94f1062627d2512ca1d081e106c16d81cb082a07345128ddb1a8a0c4c10380251b4a) (ReplayFast.packedGroup 6 0xb540e581cd29e6103c20d820d05aa12a4582485d9af244bc0a88e1114ea08b430b86110c16185442e9187273e29da42ec49f005235e4897822d02a2384453a86170396182c0e691cf0aba4b8450b82611b66016404288131022208408289cb2526217250bc1cd039608140e38c5317a6285c012804b044a355c632812f18f137f66f58dfd1a754b8602d912f039a072c8e7849f005235e40a88e1114ea08b4042939f102620844e592e110bb098442e52e18c2e44bc30592e09bfb3b946d8485d8e9a185c20d8611082a182c30a81cd03920c4c42e4d058ace161224fcd05102204144098d79056200a4897822d02a2384453a94fd093e4e7c53b939f232e00a430b81cb0c22182c30a81cd239e1d346f584a10cf648842b4867fa30a472a24fd19705620a9430b81cb038e182c0e68d9f239e15746f0874d090e12846fd867f0d6a4a4c6fe8db319ea09846ab8bd3017a127aa7ecd79225e05447088a750c2e072c30581cd00b601646d98d9f239e0984970c55d15e534166bc82b1054a44bc0a88e1114ea2fe402d805900ae36cc6cf8d6b04c228ac8ee804b1bae355c0cd808897f300a40424a778e9a369a53ac6170396071c30581cd1a4a34147018df70052137c244805b25c253f41588da3040a473c2ae85171bce2fe453a8a77017a00940258d5d093e54ce4098084893f465c3fc8123093d53f66928d051c0637dc970805b09be00a404288131042272ca7e52e180b6137c01481cb039a072429c8de7239e368c1588085280a205433d8879244215a49708d429c2305447088d88aa471394a9194089c2308b48df84f90ec23842a98c22d0ec2342aa97c74d1a5154b63a6822caa5701346ac53afa75e3672a94cd59033637622eac0590baa4a4aa91d18b22b544be0a8912f1b1154460e581c700960dcc0d88142a4fb13fc25651ff8dd21faa755cd171b7a36cca8b8d349b9b0c4c6e64ddb805200bc68e4d098dba4882680c6b9280933fe8ff80c899fb24049494cf7805a00a468a4cf580965302676c7db1c3505461168ced0ea205424fac4d5262e27d427384e11bb527d668084d919fd05461168ced0e1a27d426a8d790836072c20781cd1a5a1b148e782d502a233d467e8d03056200cc9ef84dd10aa340441193f319ee272c296873482a3103c20d81cd039627d469691cf05aa33b426a8d79039213a42708e011a423aac7d58df303fa0ac49ef93f324fa214442c8d3f0b9a4a144b28ad3015201546b68151072d33b64fa81cb039a33b468491cf1a5b34b427384e91bc534b668184e319fd342667689f51af207340e48d2d19ea342467e82b127be215443c8a1d063e4aac67b4d2d8396073427384e909c2378c7008d211d5638147d58df3091e0ac49ef885510b221e4942831f05da36d410393cb004a35b40268c871ab133b64fa84d51af208b4a91951109ce13846968ced1a3934b6a938d8d236233b46ce8d3b05624f7c6cd8a1c979f34b45e755279bc233b63628cecaa235444116552393ea08b4a919510aa4b031457e5523839a072c8e7822d09ce1d9c6f851b1883610540e681c9020e46c41c2551b90260202a87d2ef25ae34eaa86cd471abe35cc47e810b032a36f40b38387235953a670792ef1bc9469e02a80571a8220b46975057820a23f26edcde51a4e3782696d1a7050d344627f8ced8a9a12b263ad5051ad127d66bc950f045a27d4688802919da31d469686d727b248847d58569230a34ca696c6fb0c2e18443058615230e4ff49e8805900aa015c6fd8db31a7a35ac77290571a570ebc1464cbb9bc24f646ce4c7580521bec30b81cb0c1607348e7855d0a2e31d46f08de30dae48842b491851a7531d60148c751be61b5c6ed4c75840a072c0e381cd19de14e438888b114ee31d45fc86d71036009410f8089009632ec0938d5699db543c1168d7913ea344437d86170396071c30581cd092234ac7008d2d1b4208148e780251bca157428e804b19de14e46ad88b117f233b4094881b011134b69fe93d100b201547078db71c3a3502695c22d1af2543c6888d2b1aea27d41168d792a1e34446968d2b0922072c0e68205239e0094025950d1bd6355436994e90dfa1aa4a8d8decaa431a6439a551b845a07340e591cf25f237bc3e38dd52a270dd43d454e9805224244869197250a022464381932a0a53a2a86c4910052544c484890d232e4a14a868cef0112321c0c995051ad9544e97792fd0da21b54a898e249a5b34ac248802903960734386874f0de234b44099285232e24346d682050d8e473ca8686a31be233bc97e8cd50daa381c3c48e08aa1b072c0e68205239e00940258d5919de3552a74c1cb039a358c6b691cf19de35a2696c02901124f3c042819300b2015ca828d651c3a34ba695c2b127be4ff442a885900aa015c43c9285063e022417081932a0a37346974d119a46546c6968d150d5a00b46888813250a465c8e3890d042a34ac37e8d1d0da61b542768d292a1a172c93e4d2b869e345401686ad09461e843d48d2a9a2353a4042819300ae3442696d51b0922072c0e682050d8e473c0128d1d004e012c6878d2d29d2321c0c98d11aa0a3442696c813250a465c4868cd525de4bf46958d290daa1b643868d2d1a2e1e2491a551b8396073468f951f0dae016c8e78d1d1a8b00bc6a249f5aa1e546c11687670ea2)) (q (ReplayFast.packedGroup 6 0x35e40e581c701962834134825f078a217468a8d251a52347468d803b0d5a138c9778909238e08548fd834f1a1e00fc0a5485d9af2001c24f8207189e032c506826904be0f14207841b05aa185c305855d1456290c42e88d1147e138c50b485d8c2e35e4003849f0c16081c627855d01962834207841b04be0b5413483c5145621745844a439bee368c70a8de70ace0ac429c8c989457081c0e581cd09221be4012809723750f166908de31c0a380c6ec8fab27a213647008df3078a1f1c7044a0d9b06001c24f841b082a07340e48a0d00824afc6dd8254941b35e4003849f0196283430b860b040e313c2ae822d0836103c16a8a2b004e00fc632938d05c2290c6d28de71b3a4ebc6cd93de9487349468e84e31485319630b860b0aba315442ec85d1b4a28f66f085671bd528ae0e581cd004a1a3434d8734941b0a945158a3d141928ae0208a2a947b081c62788d1147a138c53acd250562368a51ec207189e23440e581cd147a28fc2488025004e00fc52182b11b46369c36987109487071c68a8d251a52343c35c86d326564bbc4848d23238e13ec10a812f17a128f662788d1142e34546928d290d723e0c03094e6942f0ac429c8da31b4e4b346824a0d9a420ac47d548d1941a3472065c41b082a127c376800704da032a40cc5670a72234224fca3d142e28f440c8007093e360440ac4f127e5127e6bc80071b062054207841b05aa2064a9686170c16157424f8d131afa36242718a42947f185c308860b0c2a347c1589186947b103c20d881505aa360c0038d79045a29d451e8e210e9a28fc1588c5727be21644578c6519de53d2632c963189d315e6a182eb1b7128fe6cb82eb1a6528f66bc8a75082a106c1888819081e205416a8007038e28fc34b8a1b13920ac40628d9f147a4c7c9064a3f9b06105420d83111032001c0e581cd093e28fc0124c4f839607342478043004929d620a841b062220646c180071af2347c68b8d0d05d612440e581cd147e25a40124a3f8c2e182c021855d16322c6c575857d012e2c5a40ccd831af2106c20a8a750622206468b8d0d0ad20bac58d4819882a106c53a83110c2e2064207881505aa360c0038d79045a182c51f8c570aba313c6328c7985623692632cd971dea34cc372856901520bac9654c57839607340218025130a15a46984c538ad234ca51fc4d7189e010c51f4c4f9b3a34ec6d882b10ad20bac6414a759032103c20d881505aa360c0038d790c2e182c6898a172a5a29d42ae8a4309ba135c6f34a43838e290c53b8bd3969a2b140628b0494ef025c55c8af3018a2ba2521c1cb039a290a53ac1cb039a010c521c0251c3e35d251fc4d528c9285e20d84151b9920668c28818941b0ac46ce4819883608b430b860b091e15746c18d79082a0c4440c8a0d1c421d3450b8db91b621b5c26e8710942f1b941758d3b09ae1c446a14a0d947e290c29c85691a75206668b8d0d0ad20bac52148159b0607340e591cf0c2e182c2ae80071a2607340e58205008200948e78d7d095314e44c1449f892236020a8c74f1c15001e6bc841b082a07340e4912f1c22001c6f9849f1c0a05441898db5020e0bb469f85711635054689780071a0638446f9805b14ee35e4690815114ea106c0e5840f039a081c25482d51f560ac440c826b1bb2283440a8025091e378c26d8d00902b016c40a804d09b6378a506cdd91ab254a443dcddf27e120667d582b11be61bb410381cb0c2218540e68a0d004a20648ee92b90bc635b470485b518ad20667d582b11be6016c20784191bb2205426a927f1c0e0df41ad8c4e902b0ac4042940510261ae48e38de327e254aa254cd79225e05447088a750dda127c20d841504c2032e6838254818f1b949104007942e29dc0658d7902a244bc7088a75045a12a400380c70a7253fc68f40c79bc2159c3a68dea800f032c50b8a77095215f46bc912f02a2384453a822d0c2e106c0e58611082a182c30a81cd0392123c8e7874d10ba20648c38dfb056220542b5887710f634f441091c7250a041c107808501120c4c0038207018e0094093804d1aad206630b86110c1618540e681c900b6159c2b48da723960ac4083808505c2206242ec85d1a3d29de0e581cd19ee473c6ed44a9942e38442548d1f09be35e4897822d02a229d491086dd2a5d12a650b80cb1af205448978e1114ea08b429c8a771bc2137c2544a77942e35e489780cb02a2384453a822d0836072c20781cd239e0b5429681cd0396473c35d86170c22182c30a8a77230e0ac462a8707095929de3b081cd0396473c26f8a77056236b253bcc970e0e3152468c4d7006a161446788d1000e208406440cb8196285e6bc8e1102a244bca988a74893f35e41168151225e38443a68a74819708b46bc8151225e384453a8617039618443058615039a127c26f84e52336347c6f092af239e355c8c382b1019620543a68dfa902b07340e48a1d063e4aac69e40cb805221dc43d8821238e4a1406480cb041e001c0938080893f35e489781511c2229d424f88151a3d21762b38d28902b016c0e581cd102a34548e78ddb1a3a02144099197094219eca7f9220902b016c116802d010a20544698d052a5d127e6bc8151225e384453a822d00522174a91849f1bc212a63a6939f1bd5127e24f885d081e106c10682d5160e123c207841b041a) (q (ReplayFast.packedGroup 6 0x3cc6e58da31a4a350c6b881fd280a0ac405487f90cf6300c0ad84c481e71224003805319ee02144088827241e1b5c26293d91a6634546b180a901e6056c0b18a110fe930f66fb8dc5147e216c6cf48d1800e23440298cf71b16056446980851022483c61e86d7244231349ec8d02989b362c3a893d918a63eaa61ec00700fe0a1c126807700a633dc6c5815911a60214408920f1026471c00c8dcb1b4634946a18d7128125014a8b88ef1bce1adc70a8e19187a385a469c0070016234c2708a439c1a137c70148d389aa37dc27484e72a4e37ca468ccf7246e0564003800b1b16072446892e3189e290c7068a3f1a7a234c6264e0d89c2136c70695031bcd290e0ac8cf725c6185c308800700a6182c30a80851022483c5758a431a06461a521ccf7189e48dc00380530392290c9fe82b111a6350a681cd3325ae369a627cd031b8a34dc6e58dcf0da615c49104a778ea2362a468d39f000d0566003807f1b1601ec03a8159050e234453acc4f14ed234603f800700f60564143841500ea106c18880530016362c3a88dd111a236e46cb8daf1a2e29d46d84dd189d6541a468c00700a623446e78e151b4e34a46f58a7589ce4ff2468ccf7246e001c0298dd310ca4a140428dd105ea313485988d109ce29d2859cdcb09ce370a6e9c6df252608f46aec2f51a6d0566003807500f601e4029807f1b164d3c1458d5d0ea2374c0ac8dcf1b8636bc69b8dcb1a32139c9c9415982b242cc6a38d431a6a4a3c69d50b39a2620449428105121a415c47e93a71c29415e6dc8dbd25de36c26e9c4eb265505666c584d52656376c6e8815909ce34046d88d692a2223f46aa8865250a321a0accdd11bb634946b88db918ae05626e8cd4309ce34ea6aec07f000e01ec9a7828b082a01d420d831100f2014c0058dd11ba635746a184e91a7d357626a807f1b163574a328d2c9abb34946b88db918ae00a40acc0a902b238344089511190e35726e9c07500f201ec0298dd31a4a35c46a18db918ae44ba6e9c05300f601e403a90b30392374c7108ad5162e2c6c2648b1f20ae34d46978d471a1a055401485d4a0af344c2b5881120ae36f2859cd3f1ada34846da8d13005202a417590b29ba700646c5870d0d8e006c37886a300ea01e403d80531ba634d46978d0d0db200a40428811250a041448692770dfa352c6a4c6a90f1235226e9c07b1a26204408292f31aed344e9e78d129ba3001c03a807b00f236bc69b8dcb1a32359c6e3802909d24e549e78dcf1022041493b8dd10fb6374a9a7c00700ea4d3c6e5938d273f4b8c53b538d9a32001c03a8d3700f636bc0298d8b271a4e4c9718dcea71b1354273932b1b854d3e003841500ea106c03d831125c63884575532b8a9a4722971cc4f1b154b866da82eb1a7d4b366e792cb8ea2371a93ec04724f94afe3df83c6a57305dc0dc52ab8342026a93ec6c705a608ba915c551248948360e381cd000e49148cdc73101b50b261649496a3171b2c9e4482b8d6e0d7c415512f80524f3c05490b382b2204270fc277271d08ee1758199071e0e5c919823a9c23214c8fd4e078d9249f2700c901241137f620d840f038e073406e80e1008e0b5a6f2c03d013d377e0e581cd040e01ec0124dd98d7200ec91592089b9b06640444dbb8dbe53da341c3af04a105660ff8827020a08f411d80f30d0605643fa4dad8bd6179c2654da589d21b649eb4d9ba57e46ea6b7c62f08661f5a68dd1f11a1f44fc2354d07883610540038073062634160e481029a07372c2708dc49a03139c6f24cef8ad615a46fd4c9980f64e32644c4e90d5a4f1263cc62f0fad319620a86110fd1315630b86110c16185469f91cb0ace34f2628c1551add313e3a78d9494ef072456886170836184420a860b0c2a0c5c57a8aeb01e234dc69f91cb1c42159c03d8d3c9487547c6924a2ba7be285e6cd831e941b496498248d3980603c462a485d8a7a3202388c4df273d127e17692e3252510668598132878b1b9493a422d80761ae442e940882a3379470684d91be9001e11680070ece3652065c6c50086140ca804097991235f2003c0070196054411640078c2e182c003849f040e313c2ae8d790836072c20781c70832073468983c504da09a412f82d50e221244012803f012e024c1bd8bd311a6138c4688d5515762a840938afe91a7379c63c8da28e231c446f38da31bee14e401a82b10d72482426b885da3161282388c6170c22182c30a858510ba33bc38888b10dae0bfc9ef918690bb37846ce86d709534d3c9ef43c5800e127c1038c4f078a2174254858589ba138c6f044a990ba0f1424f80cb0de609541708d130e6e001c1038c4f046a12a46f08dfd0dae01840548569259512a60e681cb093e081c2c280251a26185c3058007189e1574254458590ba35e41e2849f0c2e182c0038207189e15740658ee51a26106c207804105aa283429c8cef115622c446982ff0b0a4f7c69985691b3d21766bc83c5093e185c3058007040e313c2ae80cb0de60954689841b0396103c0e68491004a010416a885d141a33bc45882ff27be35d2506c041038e234453b8c5090bb1354a7043c5845a127c30b860b000e081c627855d01961d347728d791a26106c0e5840f039a379c29c83c50922009402082d51b460ac458343c59a8637dc2b48b568197001c24f8207189e) (ReplayFast.packedGroup 6 0x371c6e4821509e604bc5b643218df20c8403d849725de53a4702950d09e616c44a3439181ce0e422b7c4911bbe011402386ab12061be403d808500aa0c8470e8391a5de0912190c055234e34fa122c6170c22182c30a867e838303cc03e81c1048a002c0248045008e0e446bc856f1c3a224c355890325de4bf46d38d5f0daa0abc7128ddd0762493c1708929115622c443c881b05fe0c84044821508ca064c8e14929a5de3354711930129d1240e0058909121a465c8e39285094602140448057032623ec6a795051ab523ee4778902912707246ce8d550d5a37ac36986fd121224348e3928523f602246438dd5032633e46b4456f8092011c02284911b16224c6ce8d551a761ab402a808510264a148e3890d042a1bf41af86d50da637b46f7856f1bd5224e02380450922362c0e388fb240214b407082a51252204c94291c7121a216c97792fd1aa21b5466a88929253021402a8d3091f70724458919710362424042808925fa015402b81930daa34bc6a583bb24f123be09582149127369c6d58da90adf1c343c486c324690e46122800b038203cc1c880850112016402b81931aca54146db439180fa09140238045009200440e080f3250a24341c8856f00b236922b7d285121a204c8cb84911b1636c482b8d530e1a1bc466a92fd1b7e1b543618dc10f121a8a1c8cd9d1b2e1aac36c86fc848b0704079849100fa362c0e581cd1bbe224c29685570ade23bc04288131022465c0828391240236746d8820511fa009403a824491df072c0e6805300b200941028d968adf01f40e0889301e612446ef856f1b16155c2968813250a465c486920127f236c2449d24500f915be04280591aed0706079849100fa01fc6c581c7039a009c017802d0056377c0ac85571256038c27682d31b4105666ce8d550d8e49f4169823306e60a2a079c07d1b1603cc0ac8027005e00b40e085571af907060e381cd01c60b4c6ce86c5096905666c581c7039a15bc0e080dd2456036c41382a505a622c40ac8faa904f14b4469867c838315bc0e088132a39070605d8d8b0c2e071c308860b0c2a07348cb91c7104e35f4900852d01c60a94169885b0382461a413cd8b0d8a155c25a456f8016012402388930ade14b4413919711a632ea449c04700160a9441391c710b635d2413d533039a072402d805900aa36cc7098d3c8adf071c07041c18382016c36b808524422044942920f121a224c26243918a5a15442ab8dc72402370a0acc2ff10b503d60e381cd23360372079c07d0396071c0e480f3040e03d42b783911bf61b4c0ac92ef121a4a14042808900a6015c0c98d6b030e0ebc6eb819b254e355a0accd8b039607346f0848f009200940ac805327ad0e4605d8d8b0382071c0e6805b0dae4884042881310224a148cb91c7241e2434262882711de224c6f583910aae216c15280e29127190436b86ab270a224c25048ef8c821b5c05d81c10092011c6f58da70d564e8c9c288938a3e224a413cd8b0ace4bbc4138049008e32ea413c67d24891cf61698faa8cfb15442ab8de28adf081c6c581cb038e07340008027000600bc016802b072205647d4824500e600942478cbb1aaa0b4ca6080e31bda15443548f831bc5056630b81c70c22182c30a81cd230e05646f04391838e07346f581591b4d09160e381cd1a76056469940f581e601f46c581c7039a03d46278027048903d6039918481e7106c20a831301e6016407a8dc51b9e24a46828d36848b00bc0168dc31b3205662ab82d301c503d6079807d1b1a1b6402c8d8b038e073417692931262127c43088650cfa1aac152891d250a1cf4042802701c615442ab8a3d1bc503ce03e807f1b16071c0e68db31b7a016c9ec8d970d8e49f41698047051608cc07183750aa236fc6da86a91f0501f603e8d070e8e341403ec159000e014c6c580f300fa37dc6e28d3d1a3e02a41c893cf1022209c12280f505de15bc6fd4245800e002c122856f9b161d3c6ff439189d20e446f942459a3e34f46c58dfb19de37cc122839189aa139c9958de0848b362c9e79285121a4bbc6f095031be901f66c580f302b2001c029800b048a138436b807d072200a4042922110224a14907890d11f635042b78c551a8e540ca87456f80a601dc69788ef1a961b5c6c586c700361cdc386856f246a35249c248fb800e01dc6c585690ae215bc6b687511ae515be0298d8b11de15bc50888fb0ea2383a508ce051c121f6c70548fb8016362ca818deb1bde1f6c6f8456f8dae4bf21c8c6d709c2362c0e08d0d1a26204c4089197241e130c262856d0ade15a46918d212a06376c9dc8d1c80fb138400380531b1601f40148d191a1a345c4948f871a521d44690407d80fe001c03e86d709c2014c30b86110c1618540e480851022041490784c50b6223ec69b8d3525264acc8e58387031635340428811020a0e446a081ab1a7123ee27086d7000e014c0428811241e04149108d8b25ae15a496686d709c248842b48d8b25e63aac3a88db491a71aac2504245800e014c0058d8b1b9634946a18029148602144088105048a35c403b8db911a31b9447d42459b16372c6a18d25000e002c52195171c2a014c01480851022483c4778ced1c3103ce0ac800700a6362c20d8415039248dc67b88d3010a204c40891c7241e30f424488d105c20c441278077048a))))) (q (q (q (ReplayFast.packedGroup 6 0x864198840b07053506110828c9a7f0cac3a087769a7b129c3674d3b8686344244cc41705b91e663cc87b490db22644364d37866234da69cc43d03b934de04c8d3584320a323a2c43b064e089c14b82d68e831d043a286a29a670114a014d2f806e4fba467c4d7119d0b1612e82c486231374188423b80b208ea2fec6d926090c662fe83189a5b109ca6e42a788520a9a694c4dd1f05348e36b938485fb098417e4d2189c63e1268fc00d229d300e3648c029a3318ec8ae456f8d6e15ba68bc45d293914be046852e83d3190c0f44c878056321a68ac43d288d344e215942e9a2310eca224d0d8066456a2e4c0490b91342602f92ac8683080c1a047ff84061ffa14ac2010529314e2178c52925310cc4944d0780764e8a682c067280d340e034918499ab00e466a4d018862520267cc04d27c10b3e02382ce845709bc1154cf780f24f2a677c49124d933b622a9226997715c436e82ef25cd31d685b87c30f8e42d2474c1c711d122960e488a48a8f1b1c2a348278d92209a62ec4911bbd31660279352928f01ec4a34c57809e499262ac4552991314e31694e498a310cc317883b12760744a21914a989f189c094843303a13136121925c831f19240c74c3d8c6216343374c03895a18d4a624135887e04d25e7cbcf0d460d1c8ac4bcf848e1d148c04b6d8fde47925a9c63b14fb188c32c4a7987ba11ba53bd1e303d510660548031083129d6321815503d5290e3258a3f8fe619d251ec459282128460b8845b0779102e20b840b04320b5a4fac427284924a631781d292070134a3248fd88c21d1c3f244058c8a1f9c3f184430e6e46dc0f64389880a1114233838905ed154e0368265013d0b2602082710591151e02382d304650e8e2a385530c310e861d1840107411cee385873a91f719042c994cb0b7122ae02c93249127471c8b74827809a12d239ec50925d119fe01d86b9094518460358113034206322b7c35f042910563628d108623019c7c14151801646ea07ad1472375023e987823c80a7014c0478cfa812f0fc4141408f9b1622ac90680f5012e184430a806f00da0244047806900d6176c20a841b062207245758a9f15a22be40aa873d1acd03d604b8dc9012e03d4003841500da106c03483110cfe15bc03786110c2a01ac2ed8d8b0392315c0a8873d15e202345a9473d9aca0bac697415182a2032c44984dd1be919fe03786110c2a01ac2ed81c915d62c7c56a808d18a22a8a2b7c0f5000e01bc3088615012e01ac2ed841500da106c03483111b161d342b78e210e7a09e4575456f882a01b420d8069062201bc6e28daf0ade19fa39ec00700de01a420a806d08360c44710873d162e2c7c58d84b9147d03d66c588ab01e9025e413809700de13ec4558d9a905b054c6b04585813a027c0d98284812f014c67d88fb105a362c455809711fa001c49585851b02360c4818569230a34c2481c1cb039a29e453e80248b0b16146f984d91bc523f604b88fb105a362c20d8415039201b40348311120637cc69e867d11fa1612481c0691a6220b447d8097082a01b420d80690622072433e8d8b09b213746f188fd8d8a485a33ed151162d025e455882d0cfa362c20d8415019648ac003806d00d20c4447e80971af123f60348d30812f01b404b8d7705d62c5a47dc67d1b1122ae005803d000d20b60298cfb1b1614344168d8b000e02440348a7491274b846e3482d807a03d2413c05319f51cf620d840f15fa2bac13c82d48dab00ec35c92088cff37140338dcf039201a40358d371ba6359c2b882f510ca307c62e88b9011a131c0aa8ba28cfb4f4c6c5461784c249f2305c01b247915be36e86e51b79014e6c593d300a50e46122819b250e2162190c5671a110abe35c82ae848b1ae49bd41c183822a940948abe838304bc0958a9a80fb2144417816680a701fc6c5841b038e105403e805309aa24ac8598d8909c2139c6968d011bc2182c0058027008a011c4fa8d551b3a37ac8d883170d5a34ec02a82ef179e070404085d5102620446d891c7105e1be44a3919f042a20b42d883870242059c6b441c18326065463a405380a636220acc569244103ce8cb93bd01c5014e03e807f1b16071c0e680f3092207040298027005e00b40158ddf0cfa0564071856f0e79014e0e080f300fa362c02982450642185c6c584911bbe01243a88de2864301f4079805309220c846ef8049008a011c449432180fa03cc0e08053048a362c0e581cd0642473c2b78fab1c0a371c6da86ad07210c866d8918500b20c84042456f8d8a4eea190cdc31c4215ba122cd8b0cfa002c9224053838203cc03e8d8b06420914005805300ea48ac6e3867f1b69091619081c11b16091430bc7511b6a016430b8a77230a19fe69f94fb11f9185e9658d8a848b0c843558497038203cc03e807f0836105418982451b5e371c6e7860b008e0a1c6e484f32362357462c460ba456362a122d1851c42091402a80850adf20449428105121a4c9482b42459a6a09141c8c05912610c8603e80f30922377c02380450d5607046c589030642356497787511abd0c8607984911bbe01f402280470d56240c0e08d8b038e15bc4098811232e471c082882f104e128c1908a771f56216c15280e0864301ec2488ddf008e1aac47d804500fe106c0e3841507220c5c64c919f051a0fa41d783211b32) (ReplayFast.packedGroup 6 0x5ac6fd5215884e0f2ca1b91552429511e1f594929aaf193c6ab4dab887e36aa666c79d1999462619d9188a0df0bd483748e7829e239a0edc0d503b5511621387d6a8870b8c1ce460f8f524112293c60f0a4d10a6148842910394c2621c9308a85f11441f2847ea8370f2c6b152e3803e0064971517b885645ea10ec21d05b1227e1e5889ea823049c0a18f1ca31310ac8c4939e81fb007c00c80fca80f1ecc3e55403803a005c0804679886e19e29fcc71705b132e6225941a99634fe46588cb8a7f30f641e78cd2a7e30d2c1df53ef8646090c22c9180a7c313dc04e53d7803a003c06e53d3803a03729e8c7a30c4e04aca2653cba73e45fca1b53c987ae46c468953c5840a081c1425189825e462210dc21b01ae0b628abc03d01b90d5649c88390856455c1aa914aa6f718bc9bd53bd82aa06729ddc7470625383e22e8e0e86c704bc3d0836299630f4c658520d88b648326d2cda5107945ee8bd889d27730f64235435d88660d726fdc34918990c2e1858dfaa75f1fbc6f553a7908625148c153a38e2e157a9bdd37b22e10d7641d893b22ae0d748a5489f91ce227c233539f885618a409781d0a73b18bc097945ea72722749c6c44508d545f6219862f107624ec8be4d49889a35228bec92922fa1f5a9c5c1630c860e7ca2a81ea88fb0cb4229847ca70b1af43d35189a3120d8a9bdc9431016344a8a8c62f086645444945371808e4dc29b2c047008a0dea9a9c0e11d513aae9878eab01bd37de1f78df6a69f002c0a25325807e0a0a921c317062601cc921530f802a002c06f4553807a154a182cf6b08be0c1424050b7886a4c3a0f8c45f03e10c1618280e483e342dc07d806b03e14c6e0bf804106f54c3e19692da88f70cb423d5305853a033c9834c4b82ae054c62553018d321a443e0488d911a24ca974c6f70f814b9e104820706254b8e07f94d882ff0dec943822e82f305fc0bc80249bef0d0c6fb52e180160402966cd5b0139377623181831bb94b2e2cd86189c1310f40a08e08a55b108c23652a79092369641a819c91d310f40e38635268623a468f8da4a3fb0dfc94391fd0f4936966d28d38a51f24e4a12528786f61b2c1bf4e2188b63882435c34310d549e62189424a4db0a14146806d2359499601f81449c0b04fc7024239847208dca3b46018c82466446d85790c0216ea92ec45724931fbca505245a2aa11b291ed155229538661a18e18a46f14dc683522b8f82355290bc45522853ea60948fa8a41b193c0c181f8a4031ecc2c981630b7547fe19a946aa2a3210c8a851e3886a1fbc23f51cb8ca2458a8e1c6e723fd46c68b5846aa34f011492451a58f66461e2c98a778c8629da82ac629230d388e82a803d1c45466e3148425230f04a40e8417582ea51e216ac43b044a0b528c2c45508fd45be327818103f1456e21991569ccb1364732515986860ef2493c3e1124d356e0358d5a9b4f10cc6d342df886618bc16f5151928a1f628a7c1f500e2450a897c43b0282034c0ec50b78136415401f81d89fb33ee477382f51fb142ce3d2837ca0af00f404e4fc58dee01cc12a4fa98866455c7c2c84328dd3e0e21d822502820dea770c07300ee3b82755c00f0319389603692bc9c47005406e4e2182fe518a3a2c72f0e890b5606982d49c3b117c3a3874b1b4538660c183c09c2f18ac29d87d69c2b11141e8846a9b4f455c8a5811d1b4d249e3288463124d384e21387d49c1f1efc3f54e0d81ce434a705c21906620b62704c21f06f5381610f83808e9711843a583131c071bdc6aa4dff88260b726fdc73f054537de1218a109beb1cdc3d78d549be7118c3288dd49bdf06ac0fa45638c0e184c2b14db3841636ca6f6c327052e11843a388fd1b461bdc8c04deb8e8e039216fc7d722fe24a214dc29b083905be0b782de9b3b109c6ce846c9bcf01a404f4dab81b236aa6f1c7951a2137863ca8d149bbf072c1a291589bb718bc2198ddb03a12ebe07d8bae9bbb1efc1e048c38f3a230a6edd17f2295375e07393369bab373ca4c4dd3844a491a6e7d143015e35926e5c43b0e5e089c16e4dc980ee09526e3c651229137168a180b51ac9370e3d2837e9b830ae47db4dbf827205040124dbd8f4a0e0269bc7071a6d36e632291f29b6f44fc0f3490b92161bf26dad16b08d9355ea6981f48a4f149c6b24927924e01cc78c4cdd82ae067261ac4a71aad2efe20b840d083632f25bfcbbf02c62dfa5d7c0f900491e4e5d78cdd02aa30d21a3c3470f2536ce1a280249b6310ec8ac9177068e1a8a426d1f1089e21326d7d13d03d936ae31a81e09b5302ec0f04da78f2a0e0a6a9c7bd1aa5369609c80249b470c4c6cc8316997b45dc65e841c9b4311242228c349b3f011c9b24d9d913a366e49d89f49b3301cc95e4d9783be077402292529b1b3f147e487c31f8d35de10c82868c17182c3518021020135ce23091a49ae30d1c20e4d6d82c6079a6b5c68b0d0e1f0244cc899070535a648a88549acf10748bb829b0d4535960fa914300e204026b1d13f08cd358621d83672715357e02484b49abb00740c64d5b80d24cda6acc7a52089355e28e931b0a250a8e05a82a29aab194423187ea9aa71ee43514d5185364e726a7c44522d9353622481ec8e931d249ce486b88b6107215dc86b0575352e198821908160dea6a4c1631a8f190c0f54d438876)) (q (ReplayFast.packedGroup 6 0x3b4c333806925a61b5c03386fd011e241c170920f20ba040c91d800d003a02dc2d88de70b0a481c13a81f5082210248fe861904661a2c2cf4c9785664822108c83f0b1e4c642c680e11a3a1d443ad82112632349264ac043095d08462c680e10b1e15ec64a86ad192e1b645ee86fd1d1a242415991c70421325e3568eb71d6a0acc36b934d042132562c6858f192a3adc7468eaf17ba47243558ec4992b1a9c64a8eb51d162f7602f8bdc992b3a3c35380611d722f76175808e907f163c98c858d01c234743a8875b1a8a34947648eb30dae03842bd86ad0dfa24248e3821105663b62108cc9517ba325c10892090daa147c316842b006e20fc2a04d259d9213646924ead85663ab26a2c06d0082097c04f4d259a4a010c7634d25895e3b1a68ec75f0eb63afa463d56d0b1a03843ab87510ebe1d6c2c7857b1a3a349476686d700b601fc0708b05169e2d345628af10a3e10bc14391c91a8a18b42a08ec5118e53c4421802b03a93b362c6875b0eae038476b4d2589c23b5a68ec58d01c21d5c3ad858f2ade3b2437893170996005400591e11a3a34947668667277d347627395710cce12bc68e93beaae312bc761556f8b1a03843a8875b0b1e2c145a687231db155b62c680e10eb6163c9488ec90b1e16343ad875f0ea21d5c0708ed709c24f645788b05169a55b412e87231d5d55b603f828d23923b64a78802f1d8d55ae21c81d88987135c29b86b10986000425055698dd61c22ab3c70b05721c92047c6d9011d0bc622484210676119c178889a9b4b04a46d29054aacb112431f91ecaac70f4c9c655618252456c4668b52a6e3192c22a81f48d6f00bc35884a2842f00dc35b821690a70acc429437586ea4dc2905d20b0101557e73d90fb09be442a6cfc069013909ce1398d9eaabb00b4042555780b202126cfc2c71b3d48ee372923a9bd314f401a8de925c9553e6da91308c1b1834337534f802e4d3aa16c62f086650b26abc4551aad52160a9844d21dd4e8e05d93a2a453456c91481ea8fa324bc70945318f3a18ac2c9863b290a23d447b88d51276169c3ea87d107fe14c444854d788be19447b581f502d22ebaa62c46b23d219723f2c4610fc951ee37584caa77310849dc51b781e246da9dbc63b0cb14806a1b87a328f5461603984cca193190c9004d1f838e347a6b6c44d1ad905ae1f4816a9c0b0fbc70247498872461214fc29f0e9115be01b856e883710aca6b440f8836014c38b840f05b5426e0168faa815b019c056507d80764eda836c4252aad3c2622294c49df71734aa74e5da19239bc72e84e31ced3bde8368ef71e120bb477d506da0fa426c836555b88621f52aacc42f03a5555e8d881d282db04dc0b655398d7e54e2aaac79d13d145fe8bf8360aaa7112453a513b98a224a420b913aa4271124909555186c22c0aaa7c07909a12116422865aaa9b13a45784d5f8aae357aaa5c2a10e29226644c84aeaa6b432472e95351ced552621781d0aa8f1044204837caa8b19748f4846eaa8714f474d5541822a0512a9bc2052a6d374e21d82d71ba60b6aa9fc517091e129c351486b839221aaa9ecdbf03b954ee62888f6aa73012425950db884a074a864d0c921b6136c87b553784120b5aa9ac4d91ccd432627084e7219154ce38b805282db166c0b655318c3e18745ac552f82ee4562a96c36115a5178636185e10e6954ae35e86c106f954a6a6e8b42aa4f548c2574899809e2262a91c43d028201240ec55218d1654826d9c43d1b660dfc1be82051b7d547e2138a26aa3b053c87755119c7a405c80293d91f55543ea878ad285070814141550f956e314c56f550d92ee541e4b4831d12c50d1622e83bc82db0d140b652c18d0e4b02883cd5508c64bac0fa4d678876359a876c9f519550a0e10382829cdf43b488384e11cdd541681186d7200d540636284ac9abf1b146af54ff882210241c154fd807e0e0a9f8c45d0f724fc2a7dc0070c3153d60378041013d211642281eaa1df18fc87781eaa9e701046f352c586864b125c2cd6b11092e0e5c183d31709226621d8049009a2262a74d4c115b5539e20b840d07051a4e349859ea9cb05cc2f485daa9c31b0498e54dd96320c74583545fa8be2bba83ec2ef05d641f284dc2f52135536634986870f4942ce102820b2165491621392451c2542ce34f868f2165532e4fa842722d953161e88d2ca98724ec1b054c195a60c7456a504f9d760ae482754a18c7e1124a4ec65b108a07b293ac6df24e9525e31f84492985524e1bf87891b874a1c6e15481918a1972a2fd45f15d551de1e98aa6a8df18ec2db546387aa2cca6aec0151ab9517e18e8ae8a323464468c53f9802e002c0a542f1889e0714178516b98a645ac9565309889e29d290ec1c9022e07e263cc433107624ec4948c7901764fe21cec155254e29d20d1c1a326110bc689e88871066079c178839c96ff1ebc39b87e2869b48741a6479396fe1e4a666c79f19990e460178390a3af475c1da4853810e214c904545588725082625c6c70465045e08b841c96ff312c5bf43b781a604ec0ec4117876e045a44fc445113d068e9588439230a118c32881f507663dac07281c7022e1074185832f2536068c0ec52e1801a4b82a26c1a703e93cfe1ad83591e7d045e08b834d8f220d329c5c44d271537ee82e885083b718d409d81da82d7) (ReplayFast.packedGroup 6 0x18f44af8621066a4b241f589712876460a346c94f12f61fbc1a7868d0d3a1e9c4ecc79f208926d60e3863522c526be1d980a4929f253c4bd897108ae1fbc21a897512ab0f7c23f494f8026253cab889550c42071c31a91cb290a256a4a7d571129e26bc527934313b1253e3f7894f12e20fb44da4fcf82ae36927e5c45708393ef621c92da9e4709e43844e658c521e848af4e3ba73e513c2d54d958f4e1e7c7ed484d81e221326c7c747062d361e8aa8a269b07118ca644d599fc638dc2708fe899fb0cec1e787b32715325e2318d64953310b48b494368817102c6884a138f3a284a53ec4271c2929662bf91ee94271e7c52c49f18ebe03924dad45512a925f647b893b286d248e89f9562915b04047b548458b1e496a414c6470bb51a8632685da8d2b11549f646698c9618cc339466585624542331c2b30da9144e1588ece892b422426d908e892710d4a3544918c7e1134422448f8d2a1a740b9922a85bf004c346869d0fda0b7c31995551ab10b7e00993d5038e1a3434e95550f4a363a009c4910a26004c16f848f1b0e360426b897c891f123c16f8493092a199435086630cd21862350c4911052248c8f046658926125433284a58cd61862247ca1312fa40b216fc48f200635f44da8ff68027144c26a8491091e0b7c49184a51fe63fe42708e391fee267c32e88f71276452c00981b30f923f82009c01b00260272252c2df094a02ec35044a58a2627c426c82df1246135480b902309b6390453e8fe9206e006c0098e9f006a2a649699207013a3c8c7bc81930216129447b865d133d1296ab7835d115a24ecab7914b0d6a129254cc53d0ece40ba53ec01b002629f24f8c51305be248c26a84910036004c80484e71c76401c4f88fe314fb06cc04e49f18d1a1a743d2851309220b7c49190090f92403a491c491124640143b690129247248c26a84db14fa4084724868d0d2a1dc47ef87090ec609e41368757207a3edc7e590410d6227c253ec92309b6135434a868d0e121d543b6876f0ec2406c71e8fd3203209e413686b11f563f044f8c03b00ce33f464b4923891e400c3b68ff485bf144c26a86950d1a29f416f87089053135c80342df8a2629f45098491091e1dbc3aa87611246139416f84d7201638ec7e8900d0d6209e4414803b056627c464b492394fa12442478ff31f9e3ff47fd84df0ace1b743858e3904da3ef403382ed12464a4a53ec491091e29f47f984dd1ff129f626b84e32011284e248848f2006135c80949f19ad20eb24d8c4e71cc926468bf8c5293070f8ca9749678402080c40e455b864e4da2289c55b133e144c4b3897d9b2a360c4da902092cf264434e868d0f4a1e74814493388be07d2305c43506860f7c628455b8a2619742ad860b12fa123c47b883b127624a46b780bb0e2e157e2c5855e8ab7156c49988f7107624ec494853d1add24ce289865c8c17144c32e855b11ee55bc543455b8a26123c7fa860b0a26156c350c99f12521a6e41d88f70cb9182e289855b133e4ea43b3897d0c5e02ec2c589830ee6262431e865b11ea23dc89e860b23de259a305c93b0c5e460c4b889890d421a6c34a868d0d3a4da4305896b23e23dac4ad455b8ab64ea424786650cd635f48b1455b891e3fd2289c97d0ab624cc289848f13622a648018d7d136b19a4331916293631a3434e87a5091e1e747ff49338a2618bc499857f1c2e23dc4d885e9151a3ea44da49338c5e284c47b893313e1270621a84808ab70b7c4e0855b153218bc4f888f7142715ec247883b125202ec49d8d6f0e2e157c4c149f18cb218f4546455b8af6156c54349c185be25f4ab788f7126724cc289862f1f5227c42f489c10cb218f44da49f18c5e267c4d8d5730cb124ce289857b0bd6156c7d489b08a27144c2bd86770fda144e289899e8ab718c42ad48378a763fea289c57b091e144c53e88f7107624ec70b8929229635bc05d87170abe1e7454345138af6123c24885130df6145424a86390c7e18f4ab994df0bb2053c3d787070f7e20dca7289f0906f01fc4da883707aa284a41bc19f106e24cc3e655738c7a18ec5494e17886620ec49d8e17125155c64c4857f13050b7e29c853705bd55be41d893b22b616948a5556d8f2a04746ed53d58c92458a6cac66d1b2a198433391628ab7124c247855b0aba1c5c05d82dea753123c80153918b4a1292429c6b310a54dd627486ab005e128445492a8874b0ea41d252ab9a121a0439252a980aa13a4042525980ae496294cc105241e4aa411f5259805a066404351fd80b22fe44548d02845b14e41164d038d62340a8f0d023202a1374803516d8d66325a76cc4d7253248da251c03b094531760278c5d27d53b3619991369d9310cc8b68d6e9c531b647144ec780d64aaa762c059011d3afe17688aa9d7301649c84eb789ee53d275ac0610ad2233a759c0610ad24ca2681c0351a0518461c385b10c21237e28f862511bd3abe02d802b0336021a433c04b2751090643382409d1f00bc9634e8d91661302745c6ab09ce4ada714c6fd24b2555a692c047058e494a1bcc04f06f1347627693c69a0714f425048c789ce4f5241fc5cd281908ce27d9374842316343ad875701c23b5c463858d01c21d6c714858d01c21d5c3a8875f0eb6163c98c883f04223b640708d251a061a9c7648eb900ce023c17081030c96))) (q (q (ReplayFast.packedGroup 6 0x61c4164007a592025c104820b138e001c20e49c78d1e1a7c21c87a729c23ac450583f1138e3c9a758c011004606b40a14a1f943e0ae415a9050943f3ac41598ebc812f11dc3f79251014a10e421a809729ae1a3c34f82050f4e282c85282b320d5025e347801100461a7c1028097247e1e9c50f94e11fbe0acc7db4a1f840a42948358f690566271a4e2c79f29a511de029847722ed1996271934a88ef10e421a868f0d3e081423b89c5141e282c3d3879f0cc911de21c843508ee004400f8a1f278911de21c84350022008c23b923f1f6225b2332cfdb0cca3eca7d8c68f0d3e1e9c102926a812f081c1028096943f036c05287610d3e08147508feb1f623f5c9c28a1f06b640e2003c0110032007c0e380db000d26a6104820b086e54dca99841c934326a409789a09e2f055478b49e5824e27929c9cc79272555562228447146d550e23092e2940f50dc8aa8a06aa7b04a409589ccaa2b10ac9e448ad8032007c4565509aa0e0bac51c543ba87611baa72c45d22ed53863cf8a1ea9bf1e7c4d449c7943e269409389c6a9af1e7c5074fd7a9ae3ec41588fd6a9af0ae415a8fa2868b081c1058344a9a71e7452a5189879646223f5c7470fd5475612191d4a9372b842bf8adea5cf0c5c9738bae81bb005400580dca29b058c1e787b3089a4532687cd0f03d551e61a19478a91b0d0c1f1837ea903189c43e516b888e0c748b5547582aa43ba64bc651192d51ce391942aa27f126431285aea27344fc8f844538d7a2212194c453065244e2a34c36907e950e621c8633281e50e40ee545d8c7648d200ec01d002e36caa27c7bb0f6e1a8aa1dd1e90cb150e69b8925b19d950ae213945d08d94fb632487f108ae1f9a9f5c11d27ab20ec8ad53a9884218bc9e452a7a54e07aa9c5c3dd084e03a28dbd1b723e146c621283dd236241529b4c79f07b21f429aec633293538ee314812f1c75461e0aa91869c03139445442d1805a0164700823e85830b04168841ca6931ba43c886a2a63f00bc272805929d94bd615a80c8a4b702bc022801291df10240ef44a3806e465c8e388ef09453f4e0ca8fd2a48301d48de47ffa5e648cc1cb408180aa00a4040410f821e0e2c3ff883102cd48d630e8658a45707b420cd15b083224a2910c427284a455453e52018de60c0c1d28252a3971aac369853d269546ae96287c0a28b137c0444013802645128bfc01329ad355e0098d56a2d3004ca9e4db3802636ca6b3c0131acd36fe0098dbe82f3004c0bc416f802605ba474c01311d12ebe0098bae9b63004c6d84cbd802632f25dfc013177d354e0098d52a2c7004ca3a4bcf80262f3a8a8c0132a1104d60098134a25b004ca39474180261d0269fc0131a7d434600994d28e4f004c39350c580264902851c01324691a8e00986a2804b004c012507d89ca48da837c27729c1410636c8059005a410411f906f07aa021a837c6ad2692204a820c0590d5a00b442f8865238e4a1410a83db010d0b361669252a05f01649ff8e5aa03701bc98f500d80964d6a7fec25b27d53ade1388eb69fe7189c9004fd3805a015c0434efd8226068401f88929d97011483e4ec380da09b496e48a99a1a22a45fc4e5b80b25572341c3010d050bd617a805f011d1eb68d583e10f59396636b93f69c6f1ac401d82b326b937a601f806b034202726c7c433018a52326b1c417081a0dea515c2b11455318e7b78e37032a3c7a549c3db07ba318a001d51500064882546ca8d15263b2c29b8ec2952714ec29e90d0951b4424767853921b92a1e09e9468950311248774a6b8b6a401a522c57b287128be21295629427116c0b883e32735230646b88c0852b188414a4a0788420f5c23549bb8c921f8a4dac45d0fd125d62288974933f3bf483790a2932f3f2481f82f51de1262622a944a92f752044a1497587be4e6a4b5c79d2ab5257e8098567208111ee229847a92b71ac46f4494f89ba13a472c42dfa5ea4572009c01305be267a18cc59302520c6444848c99ac6554a34dc69b083522ee29c85371d411a3634688bb22561f1485e48bb8f861f24862468da18644b43e39128891f3fd4aa190188483090445d4407885e0ad40e94295884e47aa07fc623129d03a6aa9913f144d008631084272ac9006e2708e5a8027188400980e9038e18d48e589b50c9a0a543468021003603fc4ad8449132e525c87780f102c625ac4ba895f0e8e434a074c68d0c4203a454389f5128623144bd42958d1a2a4c14a93b681d318840748988852b23dc49d89f5151904462308d8e81d3004c24781c723961a3431e857f0cb623dc49d851f084e27d470987d723060d843cb8719140e18f432d88ff1146558c47a913d118a071422494a12aca07ac8f8889101d2044418f88770ffe0a54203448f8026123c346863d0afe196c47f88a311ee24ec47a913d038e109c4fa8e131376558c5038a1314d647c4186896a891f004c28f857f0c7a1a340e3865b11ee23fc49d88a3091e23245098e12919323244ddc9f506c228ba464c42713ea558c4dd8a6b07ba0c3423584471489123e7b580e708c618140fa863d2292123c39b88c90af1293e8f4846a93d318849db49e38afe196a009c0130d1a278c310863d0cb223dc49d89f513d125ee32c863d150125c6a1588f68d3b1034a35468d8d1a1a744bd494f8cae233420d469d9312) (ReplayFast.packedGroup 6 0x258c17382e286a70c6c23b8f1105d6420a173c437063654dc38b80530412082c7e542e392c60824102831b05c654dc16c9135087e036c05d89c912a10b8e4a5896312ee0b8c20484430e2e1cc44bf84270c561f5c4a288a308d60f241ec90b312d90b8e4b489e5087e111c4a8842503861c5c10382051ade3b2449c89430792202c0ad915b01b60d4c1ac883305c60b9c826874f2095279618d871700a645da4e4c62f274e24a24dec3ef216526ae0198cff241126a64ea8a4d0022008ca0889ac934b018c949903f24ee40c24d1c9a9000d2636224941b1a91253631e91ec92970c6c0b0c207041205824a4c4252a9d20b61e4846e86ef0ddc1f947a58b3e504a1deca63089628e21a2c4250c5a074206dc0db1499058623093ba81b7041c52f89510c46109406d82ad149611144a5816123d5036e4a8810714be1e941de80db29be0fa450740db877a25440838a5f0f4a036c1a2842508ca08140c983f913ca268452d844116a623dc4d2832318f10ef64a8810714be1e9406d834508b61194103820b040a0ef40c18a5b13422d4c22088f711fe31e4451831b08dd0d16103820b07920f7450894de81b725440838a5f0f4a188c06d8449105a0f24a8e8344905b041c52f89510f4a036c2248623084a252c93447a58c46109451a8943128a231445193b72ac6296c52589e5138e27ea0b0c63d14a1041e008802302c20514083882d138a1a3c34f87a51e4d041e4a8862f02c2041c4a489f307921a3c34f87a5004600440a28fb10bca12cc4a694cb0f3a11243e887af13452536317894d0b1a263476493a320d9263622484451f6e5344533494982c2041c4a88949137a2724103820b13563be44c682051406288c4c88c3d14c9280e2128445271a3e0450f49ab94060f741e989aa9407081c1058ef9131b10244c649f38d1e0044011869f040a05146de49c982c2376c4a849bd82c225446ed894902b625424c6c7bf077d25264a8810702c2263422189490c8e1fb43f349a382c225446ba8fb6931b0f24212846b143e22743ca883b1276456c08e8ddb1f62508c61e894d95062644516494982c2041c32384650022008c10582050f7e1fb41f983f7129205141c184090fd219dc1038011003208142c7809d0ebe53e24a4c68f0d3e1e920b0c10702c225444a483e3129a0f24212846b113a24ec4c6494d888653244e44949879227142128949143e110c22494c9140525262128a1f2796110c22494c913f505860b08949020d252e317831b084a08142358a1f1d9241b444e82b518f253824a4c20b0fda345c7f882ad87b20f4c5254161855a081c08390b3081254bca6489c912a208140b042ad820e42cc20494c9087607ee18d8f6c82c318bc212846d1f024912083c10712a20ab43f681fb14aa05841028949130a25a48f8895692931094423913d18f2226c18d846c855b29544b48951020e29543f6896302c218bc102831d23a250ac44e883b1b8224a20fdc6970d3e50cc3e092b082c31124222844713ee50cc51b415b88763be2083c94d12a2041c1ee84630d2e1a7c3f692b10f824a741d98ff0820f19243f68a5502b60f740ad862f084a070c34b820703f6006434f820b040a007c9bd8fb902c2252c4fb8447143e11ac8368ec90f2a1e5c44d889d1076456c08e8031023e0e0c7d8840913e61f9c15682b9017a468c08387c11066418477a8801070e0d020b0c42501d2289c523889b227a47c4547415b804600640c4842503f625244de89a30892190c7e68fb9144e532c687834f113622740ad8161227a20ec9154fcd87920f4c1a289aa9f7318bc2128fb9128a1f5406d94df089203a49e48a5a9f7310944518843144e456c4d1812713f5376e4e2882d1bb53ede5018fa913453ec6105820525b13e961f091d49f031e5444e93eb07013db697195069df3082c1028ebd86fa55b41bd4eb19d920ad4836498da84626326c3c7af1aeb1fb49584c3d8c92274252ac649297928c63138a298f3a1f424f6c62113bf109c1ec8d87230527463f68c3c8fbb188451a87ada3264eda141c9df1fbe0a0c1f783e10792081c008820900323ee478e8d7906e20da44f689d10fba26847ee87ad07363db24f6c46f27aa22724efc28307c20f241058205023a0e0c20f8a551f4611bc44e883b1276277c31789291ade0ae45118a31088a47ac31e8a2893bf27b44e88621088a277c31e91ea94ab1fb47ef49738bca19da141c283040a0e04011801f002200646d98144850708141c095470506081c10581a1035e0ef44b983d3210929261028fcd1f4a0acc9e28ff10ec23faa503ca0708024f4251ac6211c25287e91e846a934307244d04a0b82c646924feca31063a29224d2c8f711fe20ec451846b088e269451a49e588b6081c1058183257d273649d94a89393112422289fc872b11ac44e893b072a2734a5489ec872b11ac44e893b1076081c10281c30c5e3b244949171080e0ab415c8a4b103a41241ca8f80938f18fc4dbc6210cb126964d3841b139126862319176905b20b44d089b6905b54f44f28a5488ef1cdc4cf82ef05da3be2003c457000d036e3cf89fa800f20b421c8435000e11dc4e2868f0d3e1e9c0088205003e036c50f482d800e11dc104820b083a081404bcd75056635e2003d2c904120064011820b000e0fb489b8435134a288c20e81c913e6)) (q (ReplayFast.packedGroup 6 0xc5458d42b7a71240fa0acc4df02b1057615b815c90473f743b2c76f208d05760ae8fb5205614149e3420fa0560ac401b92bb1c8e016c6fc826b1fde17f443d415d9e5205747e491d91fba00dc35f902b0a0a4aec7238df904d63fbc2fe8359095a12cc29680491d4e0ac4107885510b2208c942920a82bb02b47ee815d06231dc480f42b78d7e002c8158505096505760568fdd047e40d415b8e47062209f47f7815d09aa137c808902b127a4fcc95785cd0b6240fc79492751ef9057611f9035015a3f7415b8e47062209f47f785fd005a016404388131022471c90793a120861d9479493b109de404482e9121015e05723b2c23f206a02b47ee831104fa3fbc15b8e47005a01642fe80871026471c1ac82150d6618463b2903a8bfb066c81592af1e510c4611f903506221726282902a82bb159c753903f02ba1842188c23f206a02b47ee82b71c8e0c4457844c38ade410a188c6bf09be40449c7902a856f01a413f9344847f02b47ee84c31d4e012415b8e4700d208fc26a809f205609ec94685511fdd08fe03480ad1fba012436c86ad0dfa242448391c7020a4dfc80884f1013e027413d8fef23f64ddc11f42b789863a9c0568fdd015e172481d86ad01ce364401684e90bfa3b14484890705c2471c082885b042a0adc15593fb0622404403a92548987039c0568d910986391c02c84e9191240ba261c4c32022019c3568d29207e02b47ee875d208d2056815873da51a15463e490428987010c40a84f1207e297ca32903a847f3ca40d08f7c815b130c800823f1c8e02b4808873d008613c4037831b041a08d42c2902a8987130c2a8901e8987130c778823f1c8e02b48088bcf207e4fcc26a84fd045a40d49af8ea6979f130c778823f1c8e02b480886df19ba08b4753803d262640d427e8bce99bb02b4808823f1c8e01bc26a84e3237e40d22a8c4c31de200ec11f8e47015a404427a89fb206a154442d8851020a2694119cf7d046640aa2a8c2a505660ac481d8ea70aa24a02261c23f1c8e00ec056901100de130c80f8d2125a240d2261c23f1c8e130c753805f05d6039c0569011063608d427b89fb207e0c549498b1710be471c8b6903b0aa22c6424c8b1c8987017c35c823f1c8e02b480882b1281202a442889ab020a14e4949901f093f27ec81f423f815a4044016849f2002337481a84c309ca407c27a823f1de1130e66e9035093e400435c802d015a404411f8ef109ea407c261931f207e14dc3084cdd893e400435c802d09ce38a261ed03b207e17563a8901e893f00b402c80ad2022127c81a86ad0db2175494992f3207e3bc49f984d51c511756016885f020a471c6b493df22da1354753892b2075127e81580ad202213bc35f86eb005a33e477d8f291efa321c0ca88130baa471c61e903e847f0bac11f916d2076127c81a874d0ec640fc80f84e50985127e36c84e7115604146b4423f80b2214442c8105250a4a4c97993cd207e40d42728757203d02b603380ad047e337472384df09b6407c80093b51d4e0ac43ab849f207d337611f84d5015a1b940338cdd200200ec26b901f205649c47f78d0910be471c6c74d09847a34249bb82e11de23df4034930b240d337605686bf047e1354254c043096508fe05680670952391c66e901f047e400406593b520763a9c1098851020a4a4c39cc757207d08fe05684a91c8e337480f850f0e7208fc7f78281034e028a254c0ad00ce36f480f84a91d4e258c35984c3207637063a6903e9b7b00b4056905f207e396c40991c7187912a601680ad095221446c7d16d1aa31d8c81d44a98dca019c082823d1a120b8477880af02064174038929e815b019c81a86ad1b1e12a47238963015912a681a8d8f0dca337480f84a91aa1363e81a86e50636083411a84d509c2137426c8e47203e40048158d51008616149ef806910a23bc40828d089aa340d475380ad09aa136480088d18a9e4f8a056cea70d5a1b940338d911aa2391c0168d69020a23444558ef105c202bc08080711efa4a6405680869ad31ab49504d518d5a1b949508cff820a4dfc9798ef099bb1b947c38ef119ba40d43568d230952241c9bf8ea699bb417c81f8755208d30f68b686118e9a40ea11fc23f1e520914428902b241e48ec2d881a90be508fe37280671dfa217c45a823f0c2248ea5e7c7390f33481c81547398e7249c481547399efa08d47f783c3071e2cd2261ce5b2466288224ec7c91fdd001629b870b0da6138c35584870ace1ce426192c71a0e127445a800500723ed43cc8f2927ce410a39cc5670e16229c48c8738977f1dcc8234a8f8a0a14448008e470a6e1ac4017805b29d9180e315851f0c052a0e00591bc94cf0c9c8ba492f8c421e7c497918294cb18649df86610bdd298e007800b0319297e29d86b3042635a4ab34097812e014a505c44d1415296e3168d8e94a304bc7324a4f80724e421d6c6a7075926c627189b0949701645fc4a4784164d2251bc03f1d8d1fae23087ea803b003c00e4a2d8a223b0a511c4dd1d65283e35e9260842f0d7c10b4a0388262efa395c72b1aa127ee27b9318847307fc11c49f38e8a2f3a4f2c05927fd0e261fe8388939335747554899aa0222624bfc43d22d1227e210889e92db0f5466e4963806650124a5c651220d11de326944f0fcd11d6527865885cf1d8423a93c485c7) (q (ReplayFast.packedGroup 6 0x4f3c7be8ef11dc21a0a109c0031fba031c81a8f29075a13a4418901f238e084a11ec0031fba08c47e482632056031c81a8f290ade2144417823d075a0eac72343ad89aa098c270901126064b3c4a38bdf1ef908f6794856f10b24a141188fc900063f741d68e471fa602248238f7d032611e497d4231875e012475382311f6a08f41d68e4700b22fe420ac0c7206a1ab448743af84623ed40639035047a0eb472380591e5200dc81580031b220ebc753841520861b2425984ed09fe404480f871102b227945fc4415818e40d435684151e510ebe1188fb5018e40d411e83ad1c8e1ab479483af208610569a6856e875f031c81a8f29006e40ac36484b50966153c276901f202208fe11f81591de10eb68158003075e3f7211ec2311f6a40ac0018fdd046a391c13d83aa846b13540639035046a40ac02c84e109d2404480f83ad001a002c0248d271d4e084c4288105047a0b840808996842740ac109841520750eb66e8903b075a0ae44688ea6875b374481d80c7206a3ca401b823500063f7442d885110aa041448a823d0ebe40fc4cb83ad09d614b434384b08463153411843ab89aa06cc051423180063f7402786cd04de08bc6c982311ac211cc8c590432056031c81a8f290756391c1d7c50725490eae35483ab121e02221d5c193032a0fdc1d58f7c87531b643698fc9207e01ec131916484ab4a447e4400384aa3ed41d4902b0a0e000c7788069009e027c0639035075240ac946904304aa3ed413a849c875309547da80031de2031c7948e4700560ea41d7901109de153626a93c689df01d47238fc900b240d436682051c521a9c042903b1022041475f88ab207e0b843a786f10e1a468c081846308ed0ebe72383a91f92031c81a8f2900561384277901f20be38a481f86a7075e40ea277c0c7206a13841d48fc91e5200ac277903f0ea253c481d44ef8db20bb475c43a9818e40d4794802b075240ec27794f1202113be06390350a9a40fc36983a920761a9c12a8fb500063bc479486f909de13ac37e901f121a4a14177454d875240ec063903504aa3ed40018ef11e523b9412e8fef0a9a404428093f28a9b138436b8a0d1d5d13ae275838487530ea4281d03f075f1d3c82343a9818e40d4794802b04aa3ed41d4901f09d20c848088d1d20550ea6027950320550bbe01584e90642321c04490111efa066c8ca8fee84ab000c77880c7206a3ca401b82550a0640ec36282ef1212471c9ef885b1d4e0a94024855724a50bbe723903505de0ebc80842ef815a3f2481a820d06361be427782ef0df201cc1038ee528021c3414683a923461d3c23b45039c8e02b47e49035006e083418d916d10b2471c9428909075e404437c84ef27ee3f4c3698f7d207e3b94695940089df13541c243af89c2396212ac0ad1f9240d40218255238e24241d790110dae20549fb8fef09aa09a46f343af80e64d8a12ad3df10b645b475382a52076155c9404003818e40d40018fb50d5a09541d78e4709e2140c808901f14464a5469143af84aa13540018fb5018e40d4794803700aa4f349fe83af10264a14753903b238e2434362855710b60a9492b82efa5da40fa12ac0031f6a02b47e480c7206a3ca401b84ef05c20bbc81f8255207615341d78e468a9b031c81a922f102a3fba1d7c0c7206a000c7da8f29006e45b442c9285015a3f2464393d91efa404467b902a84ab000c7da80ad1f92031c81a8f29006e13bc177903f0de60b84356831b0d8a24ac75380a927be0ac44d588590a5a4a14258800b008609548d68e47051a321c1d78f7c89df094481d892b14563a9a128d16d0566285a065d2912021000e07380c7206a3ca43668003000200c40158ea71c8e032c7e482eb25e6219445c82512022288c80f85031249032e366804f1b26097c0368c5d24fa4d64808903b0de640fc2b88cbb1a8a248426a88b92651000e366804f018e40d46c980031c8e032c12f806d18ba4d6480886f300c240fc2b88d4509aa4ca4a8b88b71d4e247493e8cbb2075032e0018e470d9a039c06390351f920bac979885f10ca208445c82512022288c80f850301964724492903b0a5a3a9c05492f484a30c6c80d84f10de20c5412884ef205613c441f44ef9fde3f2406390351e523df41e18197071e1f245ce9043251a06e2128c27529e9000e366804f018e40d4794820f033606547f78f7d00063f249798865250a555c26a84b280070ebc12e919500ee094495e901105c21b4437984e1000615c481f420f841e13bc808850189da40aa277c20f09aa0e5c408920f29e24e245118c3c841f0e5c408920f0ffe3f248e49291202253c4511903b0a9a407a063c7651fba031c80884ef239a3f24056815da78e3ed2063c7651fba05747788f29018e407c9da85011d4e00c42fe8fc90b9247241078fb48b934ed475380a90a5a15342e4903a8bfb4ed475380a90a0202b47da932b239240ec29685c9a5ea207c48c8757197640fa063c7651fba1afc43d86e70b92031c2fe8fc9015a3c8c7da45fd8d7e24da063cf2902ba3bc42b485c910f61b9c723802b09be031c7e4902b14be3fbc2fe8eaf02b22aac409867b036a471c49e4a5f84d64e5a49ecd9300ee47749d98fef26f23ed243dc5c902ba1d94778856910f61afc49e893784da24da49ecef10ad2391c26f8b4e90f73bc47ee903f05de) (ReplayFast.packedGroup 6 0x40ec30b8ea680cb00dc80f802b1efa015c001900109ca00bc08a8084805700ac2d886ed00ee01948d1901080cb364c03b900d1f6a044c0019001006e407c272802f00fe12dc02d8e011d4e011403280850a2a204c0d288928137204c8e3809a805700dc015409b800640043b887631fba198c81d40378eda411a015c003200200ac8c284cd193201b48088e4709b600da015c02b0196391c036803f035a026a079c567119d032e80f8003200200ac9d58fb50d7200ec8ee8f7d0dda364c02b84e501963bc48ec8d99060e3f741d28963010a37647538813054a02bc02281d701e5032e0019001203e13948ee8f7d00ae032c7ee8dd9056640ec57a856b1b81032e001900109ca0c0c81f856b0c2214dc82c923680cb407c00181fd200100ae00190010056391c03280cb203e07f62728af0819707f477880650056391c06580032002136c01793cd1022483c96b873883fb01940158e47000640046c9807323b23b948068fdd207e3ed40ae901f09ea1d8c808903b09b6016c36e8663242213120aecee5207e000c800802f09ca0c84065406580ca404427c902a822b204c8cb907d014f40ec3b0904680cb00ac723805b09aa000c8008d9300ca01cc8ec8ee5201a3f7481f8fb50dba1ae42628963116a3a9c8cb91c71d95019601584d5006e142c81540379de2391c02d8003200200bc80f85691d1a0212015ca3700da133417086ed1c4a11646c993671f6a00fc103800320023df41e08349004a029c01584d50a1e13f480f901100ca00dc77891d9015e3f7403ec22d1d4d00de2b49223098100ae01f933c8007000c0158036805b09fc13c8fdd015a3ed2015c02b005a391c283902a805b000c0168037a06a4abc815402d805a07f49ee8fb4805b00b47e4807d202200ac26a8003094e00dc80f81fd1f6a04540ae807300ee3fbc7788f7d144622cc6e641fd80fa4f648084037842600aa016c02b006e129c0fe8811020a22ac170802d000601341158fb510ce0dcc1378c571fba44cc979814b27f24c34778422b83fa4a1448686d9005613549fb4037805640ac27684ff27ba404480f80371f6907f601584d503fa083e72d8fb483fb00b401584d500061b341b98a4b1d4e4f746998193011100b601584d500063fbc01690411fba3ed410781fd1d4e0b1c67a8550841f000c408810525121f247be90430226209c67a913306f107f602c84d517f100b601584d51fde1bec03f8003063600b475381fd005200ac26a807d2022016c9fe8fb5022a01cc03b8ef11efa0664107402d80561354001822b00fa00b2115c31b0df601fc7f781fd9f920a2c8208fb527ce1542063cf7d24b63bc2016d0111fde00b408a807703f900b680880c7207e1b5c18d802b0df601fc7da828d005a3b947788159203e084e27f902a822b01f480882070006364c366815d1fde031c81f81151d4e00a4a78903b22a21f24821882719ea1e343c583a30fc20b0208ad011022a07f67be819920561b5c01584d509fe357c80f903b141a451208ac003009a044c012902b034a04549ee415d84ba219a063d02b00b600ac27f901f1a521c443538ea71abe40ea03ec5010057000c9d890430f9205747f780032762410c354804d005601f40638fc904c609a47ee8e47005a1feca32852d207645b41598855238e245448487250d021bf208acd1f23f1031e7f7802b015a3f7413d81fd00fb00ac0018d93018e3f240568fdd04f6391c27084e92056404480f81b100fa1fec08a85450a962992063c2690456391a015c02b1c8e031c7e4821304571384065421380064ec4821879d18ed031e00180c7036240aa063d02b018e00ac7238003009a364c3fd84b30d0e084c27084e92022407c9e084d0842700ac0fece4700b21b6401680032762410c35493c2818f00ac7238003002e01f4aa6901e80fb01348e987fb028a0dc42a7854b03bd00de36c802d047d00ae00181ad0145000e0158fef018e40d42a88003006e40440158fef2056031c81a8f29251a391c9e384e11d5e38447da4003806e40440158fef2056000c7ee80c7206a3ca426a850709fe391c80f805b1d5e204490793290ace411c3ae903e806f40ac276803702b9013e41f8f7c806f40ac0158fef018e40d401b873d1c8d00de01b802b1fde031c81a804f1f9208d4820404fa05613b4948403780563fbc81580031fba031c81a8f291b261b5c36c86d320223f2481f84ed1ffa33dc4a3933506063ed47be85b11c8e467c8fd8057032a042c1c3807c8057000c7ee80c7206a00ac36b83a9202100ae81580031fba031c81a8f291b2608c47e48263047a391c01b802b1f6a013c366822b1ffa0b14117901100e601dc15e84e11de23df49008195056d00de81582311f92000c7ee8263047a391c06390350d5a084c75383ab22ca40fc0fe803709da13fc808901f00b634a20fec0c7206a40ac0018fdd04c608f47238f29075a13a4418901f238e153c2b78e07208500de0018fdd04623f24131902b047a391c1d59165207e031c81a82131d4e24ac81d870b0d5a3ca401b81fd142a4fdc48491c70f6a15bc10a878120860d3c36487aa8757031c81a8f29006e40ac039807b00ee3bc48088f7d09c205647e9901f102613fc8e39147098508f6021850703664e1a109c0031fba08c47e4826320563ca411e9043251a391c10984151fa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144403b8f2900fa06cc24180a10e12410c03486e719aa3bc4997903e80fb0164723902b25063df42888065005a00ac7e48fef07860e3c635407780b2391c8158511005a06bc0514065805a0194815402d80b2391c015802d1f91019626a80771f6a1b0403295692021019603280591c8e01dc7da804109aa000c80084d7203e1d5c6f3903f1de215c401580591c8e3f247f792831efa0e3c1e18c6c80ef01947f784d500563f240019001015a3f7403b901109ae0c4203bc003200200ec02c8e4700de1bac93d92dd24fe3df47949043032e042c2d2882a80cb01649388e4680b300ac7e48003200201947f7805909b61394808902b203e1dc47ee80ad1f6a1b0470f405980ca3fbc0158fc90006400481580591f6a02b47ee827d0ee2407c03b903f00fa4e3c80885671db2184203ec02b1f921b7c00190010d7200bc0ff84870d761af481d904320fa1c2c45388b10fee0bfc3cd821480ef00ac7e480591f6a02b403e405980ee3df40328fef205600ac7e480590006400401786c1275609dc9c78f292022065404d8fdd010e204c4089197020a33545109043207e0dd43a68ea723fa40ea03bc0651fde40ac0158fc924f6404403b80831f6a1b0413b809b1fba288481f86e70e9a1c243ab903b151e407a04dc02b1f920164001900104e61dc4753901f0eb203cc81f408380563f2493d90110dca01947f781ab00b2000c800802f015a1ae47ee92b304fa1dc41c3901f07ea22a40ac834f1d4e3bc410a80af00e237ea03bc02b1f922194942820f10ca4a1442f919700563f240328fef000640049d582771e523354821837514963a9a032c02b1f9201640019001005e36440328fb5010601dc42f8865232e4a1445c80872056064c0cd81991e523df4089927b100a4044821923b22421ad432084a1256e147c31285a105bd020e0019001005e00ac7e484db09ca4044815901f24f613d43b880831ef901de0158fc900b2000c800802f29d601dc808809b1efa49ec815409b80ee40440328fb500563f240019001005e4ddc47986df094240fc3a6903b1a0614dc753901f04e613d4041cfdd04763bc203bc02b1f9201640019001005e487c03b407d8eb23f7203bc02b1f924acc1c38d0505c223b47be923b224216c403b903b0e9a265c6aa92de80ef19040019001005e364435886b70942164c46f406580563f2402c8003200200bc6c886b900ca0e447948077102620448cb91c7020a483c683867f0daa08549d0862506a20d5c03e901f010613d48088d05256648ec8908291071a164c320851f0611020e15280032002341c296867f241e04140158fc90d7207fc2438d911de2020c3a8903b1a060aac38e8ea7261e470480886e51a0a48ec3fb82f30b26225c3c340839f9240fc4cb939880fb000c8008d070a5a00ac7e480ad1fba016401788a920fa3a9c81d80450e9a0b3481f93951de101de0158fc900b2000c8008065005e0212032c02b1f9202b47ee800320021394188402b80064004015826d04c209ac7238fb51fde00bc03284db09ca4044815901f24f613d47be8ef10332026c1cb406580ca3ca40019001005609847da86b904da391c017826b1fde099c7ee820700ee404402d89631d4e020c40991c722da01f481d901f0e9a0c8481f40838006400401793cd24b2031a03ec003200200ac1308fb504ce3f741368e47005e363a03bc003200200ac1368e47005e099c7ee82611f6a01dc40991c722da029a03bc0651e52000c800802b04da391c017826b1fde099c7ee82611f6a081c9e692591de23df427a925b00fa407a032c003200200ac1368e47005e09ac7f782611f6a066c1228859250a0e5c7788065202213d480f84e5055d019626d8eae8057020c3b8807700ca391c001900100563ca401c8fdd01923bc406588b110360e5a065cfdd010635440328e4701923bc402a808300ee00ac79486ed000640046c986b12056142c93f9043149e3354697853d09b63ed47539011008e01ec9ad40c9810601dc0328e47000640040158f290072364c0398ee509ea40fc80884db00b6032481d885312b63ed49d68ea681931d8c041c07700ca391c001900100563ca401c901f09ca020c0648ee5207e05741909011153e13e40df40c9a03e01940418fef1c8e00ac7948003200213941578fb500ee364c778805515e22a7c0df81b509f20bf480880470ad2233c753408380ca391c8ee8f7d00ae000c80084e500ee00ac79480390dda020c409919719aa410c93f80c91d4e0dd47da907d207640ac3a684f9207e0c8480840c98006400468695131f6901de0328e4700563ca40cd81951fde47747be4065800640040158f2900721bb46c993671f6a01dc75380651de202a4065901f0a7204547ee9335207e06b406482b90c2106b629c86b9104a245cab38610822b3bc4753901f0006400429c80a90d720ac44d540cb8a1e1d8c81d82b90006400429e80391396209442c927f042e410a032c0771d4e000c8008d9326ce3ed435c806d0dda00ac79491d91dca3f7481f8065203e143c3b1903b0a7a4b9448b88af24fe293c82140658562000c800881900c901de01e933d0a2240aa032d2d1202100de99a903e805700ac7238a2d205500ae01b901f0006400401784e500563df402b80651f6a4eac9f38fef2086066435a80831026465c25085370a72) (ReplayFast.packedGroup 6 0x81c00c820500e6058451c844f13fe53443288a7323464524537809b07c20a143838a6d09723efc1748fd0813726b44ea8039040e00440118a4d1352050c09382e91e3501ce01c809b02c201ca04dc447134219448a4809b1436269c1ee8039000e11041f08a48813700e40b0408f811e00e415284430d2e1a3c34f820b05c635e46b38d9501b5023e01c84431345021ea1e8006810b44e48e840838842263203ec8bb1d2d01ee76090b10a7642fa03bc48f117620da039c447089227da032c43b258901863258a551ac9016e3f6935c80b3429c85d84e3215d00e601c833512b900e601c89690656257201dc43d137900e64bb80390076255a027d22d146900ee17088ac8073111c213831b08da226c89e91f1130900de310942a806b25dc4cd8957005b109c310926880570a2c0208284800b042c02e87f48007017405487fc800300ac81a8003200200042738e4709c6407c26c901113f640fc26a808700de00147da8eb71fba00b442f886112262474823876720764b947538de504be3f24176873a805b00ac81a8003200200042738e4709c6407c26c9011000a3ed475b8fdd13f640ac26a802d0b9a3df44d28064805b00ac81a8003200200042738e4709b2404426a9332800b00147f7800109aa000c800802b206a1364808808709ce391c037902b25223f249698f2923f621440829377009d001601590350006400400084e71c8e138c80f84d9202227ec81f806f2056135435581b32546415c7ee8ea7282e3ed49be80ad056221547e488790df228741c28ef0800300147e480011c8e000c800802f006e243494293cd1de201cc016802b0072145c28e86f9006900e60008e470006400401b890d250a00b401c901109e640aa01cc02f00b6021201bc037207600ac81a800320024bbc2814037a05600147e4802b206a000c80092ef207e1bcc0008e47005e00b435586fd0dae4044279807b203e3a3c458881b006b021402b91a30b9a3df2002c0011c8e000c800802f005640d43558e28800300b40308001207600dc7ee80051f9202b47da8041040a00ac81a86d900064004a7b80771a423a9c8088ef1015e151c169806f2502498c2ac897e800300ac81a80051f921b6401b8fdd005a000c80086ab0dfa2f7448489071de2465c0348d031d4e4dfc057901109ee407c9638001252e023a002c02d005640d400286d701050016002802d0006400401590350d561bf49a589070a5a483c01a901f0a6e53dc81d8ea7205613ec8088a231de24c4c94082d31f6900d602c802c800b00ac81a8003200200d401c803b1d4e3ca47da825f27ce49f4821903b000a127201bc003200200ac81a86ab00fa40ec5df901f0a6e00dc37e866529ee241c013803900763a9c0828f291f6a0b1c1389351146e0dcc7be8fef20564a240d793471f9100de01590350db21b4c01b8fc8800b00b46c982cf04ae40fc0028083a02213ec8154005805a0014030d01f00b314348154005805640d40018005200100b60309011010e000c800802b206a1aac37e890d250a0164821802d1c8e00bc9e68ef129b20e1202cc083005640d4001900100b2465c3e48cd520563fbc8238f290cda06c42fb40878056021c81a40838106411a043c6d904a9020e0168e47000640040159035005e01648cb88d3203e14e475392c720760184808852d1d161aac041903f0da61bf4483890d020a4a149548ef100ea02bc0438fb5040a151c0238d2505a6038c7ee8dbf1d7e3ca41778fc8810f471c0019001005640d435582150f42021c8214083800640040168e47005e01648cb802b206a407c963874f2075018601590350dae000c800802d1c8e40ac97e86d700b6241c486920f250a542c46385b1032617ca02cc909116a204c0019001005a391c017802b206a1aac97793cd207e3bc49f9901100b61b5c691902b098a231c80f85b1032617d43369046805b000c800802b206a1aac0168fc900b2404436b902b0106026c45a89091a464bbc80f903f1dca411c778866d00c213142d885ec8137000c800902b005a3f24036808325ba3ca401590350d56465c8e38cd52086026c7f781b309062e1c2518fb4813701b401590351b2647ec7da80410d9653649ac4083805a3f2402c901101063f7401590350dae000c800825f1f6a38dc81d82691fde1f248219225010f465c8e38d070daa14b415285e08107000c800802b206a00b47e49335207e154c7538035239640ec03ec769208d01966a28fc880b30954016c02d1f6a000c800802b206a1aac02c903b05923f7403290112a3240fc2ea8077805640d436c800320021aac691890729ee33fc7534065805a3ed402c903b05923f7403b80651de101de0019001005640d43558d2100be407c498849e80cb00b47da805920760b247ee802b206a000c80086ab27e640fc4988063046501660168fb5008200ac81a86d90006400435586fd120e041402c901129ea09d47f792890f323df202cc003200200ac81a86d90d561bf448491971a063a9c483802d1f6a33fc7ee827115e100b601590350db2000c8009225005640d400190010076471c42d919711a600b4391903a805b02b47ee802b206a1b6400190010d561d4c3b5903f203e36ec17a8ea726263bc2015c02b1f9200b47da80ad104500b6032802d00b2391c00190010d82010442b90112056)) (q (ReplayFast.packedGroup 6 0x10fca55854084c715fc4c3413b827a0814131813b0582121c2468489091618ec7d78d851af60af46bf426384c62a5a162c43f03b10b0610286210c562a2a131c26314c10af627684ae855f0abc11e42ad838a0ab2157c98f2686098c4b74275891a122413a42ad891612343108fae84c7189c1314283884e0a0a11ec2770c7616c4246848b0c4208f47d742ab8c421eb48c14283891a122c23a84031f5d09f61c4839e84ef08144ce423d840a121c2448d851afe35ec27685ee8467118c3288dcf2ad508c60a7929e840b0aac1188205046609dc4f5827d047909de13b82af055509f6a2c85f2847b08cc13e823126ba27aa119c283057a08f43148487091a08cc15642bd855608f41188129025e26fca588a5c855b0ab414182310556479c39b827711962a44244848b0aee19140738f6b14110ab614182310556479c39b81c304ee08f4246848909165204465857315210a0e1418643047a18a40e182bd05550a0e13b82ab05060aac67680e7047a122413b848b26e2053c47d8629090e12349f687af0b7a237446a85a9025204bc4d994b114a50a0e8f393ed0e6e1ebc1568a0084fb1fc41554277855615ec13b861b111d09de118820504fa29fc2bd82ab27da223c3d7863313b6070c13b81d684fb15ec155888f0c6618c413e82ab0506261c32082bda7da1ebc0eb428384622a242be8a9084fb070c4ee857d050508f611e827d12f10abe9f687af23ce1cdc4c382ad891a122424586410ae623842db41d7891a12240eb427da7da1ebc15789e70c5e115c0e182ad2962295c1188a95091a12243d4879f04fa281432181d684fb0814324848904fa50cc87c8a691bde0f3c85542ad855e1fc43248205046217cc339863105590abe11882050fe251642f9935c84630abc15582bd04610ade3ce8a5a846308c450282af0bce26e4155848927da1fc48fb85cf0b9629a40a98f72846308c415b42bda6e2173c9f642b7856e0af42bd82ab0c8e0b043198a3e85830af410289db0afa278215ec2b712a60aac243848d091618cc8c6933f017604744c786250a8223042d442b792a6260415586330c8e1fcc2c68674855f0aac3f8902c855b0aac3f886771302254ca1e91e512ca031410842ab847a25e2141c1c313c108d62468489046909f67b593f3129509de3208a7a84eb058c6a484850b71097e3f684cb2862097a139c5db04df1bd41c24267895e12b4005936a84c7121c24694370f46486a130c7af031d075e0eb93e484bf1d0c4dd425d808601bc04e4257950612ba12ac633087e210408a81dc848b1e8471d424186860f8c68b423f87a6532a102c205047b08244c74205840a08ee118898e846b075c46e85b8840b08144ac897901fa254a119c8d50b5108c63178487091a508c117c79d243508b632586330ce908ae18d882c842f0f74a8f421387ba532a107c79d248908161028844841722449474209890e12343ce8627243627d2103c4271c261f145134205838a17942f58205137e26e43218627040d08162f2820911aa082c321820511ca213caa9820f0c36085c538862b04262a1210bc1c5091a122ca4042138b12223a107c643038a075a105c487091a2a543ce86270b4d08262f288dd041217e41028627152908262f282090c8a190c548420991ba07141028a95040f121c246848b0f3a507c44a4205891a12240aa85b883ff10d491c41fd8b5a17ec2d741fb87360b420fcc0a103f1077e1ec8a0683af122c246887c8363116499141ad8dfe14720d5d4371fe6250c2ff88c52469061e1e983d5079e2e9a0bccfe11fd213647f1416f884e353c709407daa8e456203bc07700f9058602293d3028905761918a3c82b7192c06381f482b336d40e94143887e077a09ac0670482448201ac03d00d2491c01a9056800f001c23b4115800e496a083c007289d03f600394388027001c00940f3800e45fa071c0071aad036e003897e8197001ca9f40c9800e36fa063c00702f102b6003816e814f001c47440a1800e2eba04dc0071aa5025e0039162811f001c4f94087800e44b2039c0070e81018e0038d3e8077001c8684039800e1c9a01ac0070269009600388f08047001c351401f800e009200cc063256900462c78676800f007c008895d0046001c01c82070412006410280350c6601cc01d843f10820b5c48f858f0ec6415c1434073807201cc07e8ee7130a255c078896880e700e4aa1403b80720584a8640358072081c1048205006a0a9421f82e305ae05844b48fdf0e9e03f47ec4035800e00e40b0950d0069008e347895d00221a7c01d87a7007205840038207138a03f47ed8fc71dde0b8c1529508800f00e400382a505c610dca9b8fdf05ce268a008c039010e25444bb842512ba01cc047809b0072004400c8023040a02840a180db014e0b8c152809708822684a728187055a0e52053c425007208147d18f1d06b20d7c50f40a1884a026c01c8205014211b444e8c79084a026c050846d113a24ec01c947105050286212803905c60a9418e816113fa269c31183dd08ea18f4520408f811e026e0838976811f25dc00f807312ba023c4a884251336255c31789ed0c7e036c8f590b302b610240fd408f92a210941f783c908d6227449d917101b5007e01c801f08c619440b08d6480e7257404780730072001c0b09555077901ce01c80070d2e) (ReplayFast.packedGroup 6 0x356382832b01aa538a1a4c43f076d076e0ed80f2868f0cb47de432f8fde52e212ac63f04a90bfea4a861885fb0bf417f43238e8e118419382972486156a190d19306c10c4621b946c861320ec89d43079f7650647f4430588620b3213ec13d037104ee22483d102a6079c4258849227a21c4445889b04f9001609d8004800704ec00143038276106211cc13b0471002609d800885ff04ec34242fd82762002177c13b0ff101de03b848e81af117c0e4873108760a5c19387450ab635c406b82ee85eb4f8c3fd91b285e70a5c193845f039219443f587470e9610748c08791076a1f0216ac327052e10fc22f81c90e8a35c416a82ef80e6377c97342e99a6a249c6bb418d9bbe0c340c642098c7a0822173c63d17790b8e1ed892e857b35c48d542558c7a3122119c5f11fa908363108971138d056e3ce87cf28450116319940f03ba011422d815b015e489a075d12f293202bc05640d9908e212440e888b2885017e06c8b4901d6083456682bd041a2b3406c8b4900be03aa106c2e901d503f621d821906863af206cc0d915ca03ac07e8acd05c60834075c0eb16d218f45b040eb81b22b941198b690c9603ac56680fd0c662d24231929f1ed609541738b0c85d3036457280fd16924a7c7b58255161a192c319846305cf1fb452a948b123e1fa458f8b5b0ebe1d4418e8723214103ae1198b6905ce2d2407582bd961a036457282bd156618bc52a8b1f088e545459783dd1d9241b438b80bb1c162be2075c23316d2017e09d80d915ca0af45598463086618bc0e1864b13261fb452a87e9163e2d8439b8447063a0a44a8a91d12856491444d889d0e421c6c437883310760be417d878522b624a402f80eb0062047c400823906810b9e1198b6905ce0836106942685cf08cc5b480d915ca0b8e586899116b60b7e318858d14850b4e1ee954485530f7423a423384662d2421382cd16c908ce06c8ae50552068e21c8f6b0ca2118c0e487ef287a2db43a481a3060a0c2c1b48232859b50948c9923485532b34310865911ee24ec8a5879d16c908361978af8829b10d41a183df2a750366166814d041a2da415481c701b22d2422b918d283a1fc49f694592912509c19782bf074e51a2154cacd0866053452a8b1f089e0aa45a482d3108e44f441d893b113624a46b7846b01761c5c1ae8af91c162cba169ca5505a62c7a154d43d029908360a682a9163e0a5c10687ef064e2d24088844901ce0b766d7816e85a747c45b042d188c20a5c20e829708c21d1c19388fd2302490c3c886f7010e299a154cb6123e244f40b7420d8c42083458f8b61029a0a5c23081e30e8e0c9c47e94511ae6460407386f723460aa45a4895f29410aa63a38c6508c20c9c8c08d7311fa10dc33c91d71bd9083617081e305a22d820a6c2cd029a2da41698b49161a29541068b1e829b2c341698b49084618840b7814d24d105be47a89b6829b2c341698b490892188416e8b1f15f20b7c15489ed165e1d1c211814d038a44f4419865f03da0ce407390d3167a054c1e98ab302de0fbc6f042df8e8e188422494451a5a24e41e9913d167a38340f642dd85a62d241068b0c85a71fbc0a6845705a62c7c196919c85a72d843f782d2829b2b34586814d16920b343178449085e083458f8a5516d247ac3178449041a2c7c3a3842f038a0c6c167913d15f207b40f580e70222434c1478b3d10660e2c758420d863a08320a6cb0d059a2b3416e8b2f13222d6c3f78b6105c60b9c58f8a550e8e23f41968b6905d20b7c2268b3d0f7a1ee401c879f029a283c85242e98c5e23d432c42e7838a113c8f88847227a0d5421442e396c21fbc16e8b2f159a26445ad862f06360b3c89e91f1163e29543a388fd16d20b7c2268b3d0f7a1ee401c91710ef629144a142df96c244f48f88b1f03da039c088840d25b50b7621a87ef16c20b4ca418b1e85a7078c17082d181e2040c77942cf8c5e20e449c84071add0b363228b6081b3036459794b5156611241ee94cb16c908360428b6081b3109c1ec8a271136227489e8881127610fc216879f23061f4c315871716b603646d5811d16c20d948f8820d163e0a5c16e42bd8ca2452459e83d316ca1e743138d870fa108ee37a82bc827708ec09d42c9a3d2558a160c6c909590af68d184d300eb01d499b42af853a031a156c599068d0a0e09383db22c109de22494ca82d71fbc8fb40d5812605ac046801e819f033c06a801e84eb36a42a041d7879605ba09dc13b03ae265211ac63d14b108261ea844508e9075e13b823512b2263c244929f03ae08243f7897884c7118c3df8e18847b1efc3f542358c7e0ab2102c4272ac5075e95885cf0bae43ea09dc205091a122411e813b13de18ec131827513ae075c4e18455253e053c2dc823511ba0ffc49d87d50f3e49244e741d7827609d44eb8457038a098c10289ef0c7608f4246848b046a053c0b189d307ce075c44887af12724e6c8c189ce846b04ec131820513de18ec11a4275827608144f7863b057a09d44e9826308ba1124246848921de1964141814f11ea0f2446d946f0f5e0aba15ec13b138604ec131820513de118c31d848d09120a0c32c83c911ea236ca3785b90f5e053c1c989d3055f4e6c1ec89ce84c704ec102862113dd04ee11e82af058204ec13b863b1302098c243848b0caa47bc47b8965117e))) (q (q (ReplayFast.packedGroup 6 0x128ea49897489432daca118b8a893b1934707441d8b320e8a202c0b70e1d0f061ea83db18c10ea610c8d6322cd0e6612c85da86a34a44a0a83c285af460c661421b833238ba071c4550c9e07240fa80e3016e1712103cf21205216947fb41f99e7642140cb8f88830b147c0788404822752dc47b40d18c9e05cc0fc403b81e2289200ec03b003a2b0c05ccb47168a10cc23c4087a46a2334627407181e22d1201dc03b010e10ec1a8803b052e021c21d8395044a0c9c20e82d6807700ec1038621073100ee0c28731003a1884043843b0c9a01c408d81030cb223fc45184a101720d0c12087bf1c1e117424e87550eba00ec10c83e1043634d4036837b0782044c06841858c42021c1d48d83048206121d4c01d0c42021c32683a90236196447f88a3093a128405c8e0f0e9e0f1a250ca2f07a6547c55b449da40a547c56843c78876086419883e11c16469c2014399a3ee0614134c269256100ee1a183c7077e053c1f0803b15a1081e1038087205a01c408d864d0c42061432c87bf1c1e23dc0008755127645cc70940718c9a1cc421d8f6b08c64a7ca018071249a4b846e790c5044e0b6c1cc849e88e711142238b1288330fdc9028ff0840f081c00e8621010e0ea43df8184840f000400e8621010e0ea408d865911ee23fc49d88a3040e0ed2201c43b1a950ef625686c911310e663ed83988753193c21d8f6b08c61074a0192e1248e453c6b290c51b960b6c05b8419093d0e962ff923487331cac0834087803a021c5928ac3168a2d1c31e8399273d0de631e851f0afe15d2043c01d06f218f4043437995922d7c595939f1076227499d837927710e6641d88f724690e4e4bd9422871f1efc1e14377939a227211ec64d04790dd6311861d17e90dae2098d64860f1dcc4f842c5a78e0b62139c1730c9e09cc93742698b9e4a7a129c1cb259505e6021804d036d034e6ac804302f1034606980d1003d07060e08acb1562049c596401d803a360c12982410236021e310808684a700746c1843f226654c41a88184849b0fbc69b4185823602e432c88f511ee23fc89e893b11460ed406d813987a6547a08dc63f0c7a2b8206dcb1523e22d12045c2970115021e32c862111ee24ec1de922d1c2500ee8778449089e2c5200ec43f0c4206141a89133074a00743df87b70f760b1405c80870076036c2bd865d11ea23dc89e893b076a18fc0a9844d10d207b206dc62101720b1406683f7295a2bdc06d8fc1071e3f9206dc3ff290a488456d40cd8e0e0cc43bf87db0ef100ee08191330ca617dc2c883a91dd6409480a8ff710d214dca428ade803b061421f83510ca60e9489791330076193400080db0bee135400e83871c1e47dc22e939b075e1d54917875b07c2326428b93dd249612843e187831ef21b84804401d8ca600ec0c2843f06a20e9406d85f70002188408191330c9a0b1405c839b07260e64066801d0af6197447b893b076a12740a98868819b53640668fbb04a61c1c198821924d9033621f837706d607640ee811b0c0e0dd426485e2803b000400e83f7060e1f0c7f6401d855a000489791330e0e03346c6872f010e467c25a824d0a2e09a400e40b996722ccc589840315b1007600e912f017236ca066d12f1c161c1c6a18219019a04e400f84c90122544425087c308e63bb2250d0331f66403c9ec8e4488e71f0c3ce90090ad22d7a201c0f1292d036e08191330ca6036c77585910cfa40542c1858116ad0e960c2843f06a2040c329803b0c9a0e9423987a90806383c3df922d0e9e1d6c3aa85dd0bc640e4777901d206617dc27684fb1ffe391429b937488071ea40c383f3245a3fb20c2c03b253d05f6a3b8aa880970f74a31403b8c9a10fc0a7803b22660b1470791f7030a05f43a7875d06ea012c0ec42c58c42100c5408ae3153a488456c417b830e3f9a01dc43f02f600ec0c18181083a0b14025833107ee28dc24f85d70b9e0cc42509205217112863b9876f2266146c3fd8a8d1cba2d3224fcd550eba4ac2025c2db05b2012c86242c580760b1224ec63f293912460c383f31fc912363898487816e14aa239d1f7091a061e243818708e5121e0c38486891f27d4610448da3ee0fcc7f8448b84320cc489a44898c7e3102243c3dd07b22e92241c42708f318f416644779dca0eba239cbab07b632ba20ec4630e521cbc08380070e9e355220cc1070e7e1c5220ac3d518d1100e56d8b4316662d142bf849087ff4d8455640b9a18a02e206dc5df076e132406d8142877b2d1ca1b8b24876f181c9b643b595c627d456d43af86860f1a069c0d3003d0eb62ae89030ac10eae3ce85aa875310fc6018898803739c44d8801b218d00ee066803a83f3117c0fc41ab825606aa069d0c5260d00ee069803a86eb03341ba43a5887e181c2cd814303ba034c0a4439780de4f82034c09d240e01a40f943958c9e117c8a181f502f602821c8c79d0f3e30a21a8c327052e193423087470fd61edc3dd8350871b15fc5a240b9819a02e4304814281b7033406d438b887e2a1a1c4c017001605221bcc40127390566212815886eb034c00f4009a4e600221b9c12b03390dc60e483e104320d0c9628d631c423e0c14c8139003d0da61f894a686cb0f4c9c9435f86760f3c9ce435d876a1e449744349869203ca1abc79f0f3a332a1aac9ed19890d46043924314cd) (ReplayFast.packedGroup 6 0x2b5a19fc0c309a24ef207fc0ff04aa0cfa07fc8f511ee44f441d80ff1856106c5e640ff8c3e03fc2bf85f481ff18fc30f80ff23e217d66008d13199117be37782bc8b5b0a742d645df8c76111c15445db882e10341bf42af855e21aa2ecc34307c238240638c4c8bab147c5a245c98afe0d8458445a58c3e196447b883b0b1247bc2d7860b157514a62bf8e17159114560ab87b30b7503fe65180ff17d1143e1b08c8e891315fc67440c3889e51d200ec0c3003a2ab2167c89b059e4ab2104c63d09110076061801d084e143c3108208803b0cbc061801d09de145411e8ccf07aa193c64684310fd61ebc4618ce28a2b0cbc0618c37065e030c2878621290a333a104cb3704122d5a280cadf23e62cda1e6cd1316510dce5e48d13184908161e68372818714041ff84ef0a0200740618239040a18f455745018a0215fc00e8239047a169459c838d0e463c22280c01d047a14542778501084614a42228b390c7a1622280c4ef084e140458045158472172415285148b9308e42778b028b6f108c2108afe8b5f2aec6898afe818753440614501888a14a2061c0c3153a007431f80c3047208f427783ff040b187c32d850111fe228c8f782051721030e06184ef003a08e456d8ad3084608f456c956322aa54b2061c01d047213bc30f823d290a18fc5998449018516b622c923881872c040618b328b572adc0628ad28b530c6c53c453f893214fa2d3c36117b1143e11e801c867f187c32c433d8db602fa197c01d0473193419740e382a60f54953401d81c62c64310801c81db18f4182401d803a038c0768adf0c9e143c5ab8291086218f45b681a3000e05ac32c8737158e1a9459b88f511ee070c225886f106620ec49d833f047103b6071801d089e00ec07642f9993e344c5f14239867a55643eb80bd01821c6c15a823905f103b65dc87ef290a03b2071c5a701c600742bf83ff13220d843f78ac9127247dc0d1913d16722b8408d91f28b4f038c2d2c57f09de2c22071c4ef01c6168657e91ef0c7a2c6a2c4d1ef1601038e07184ef003a197447a88f7227a24ec0d1858923e254b22c4c11b0a1b47bc58440e38a1a007434a92e10b121a54329863701c5143627780e1003a194c08185890bee193422b87ef16da1f9c8108ea91de6172c3a887570a1a404c81e903729de39222c4c7ef2059160e80a8773205916068c18c2687330e642ec45118a222af22bbcac918a62c222b8d52515790dc621d8370806b00d4940406188c60182003c7ef000d13262bf84c8850710ac141427d87da09f21c5c3ef071504d6372813483ff11440ff44f189de017a12ec4f104b9057614b815c8ac311647d2455d87d61ea22acc42527250bc61e582f08aaf1124687408f8656023a29cc3d5280d14b622384491839143e2778b0683d7188422381ea88eb0f7422482d38c42109c23a40c388460aa200ec01d155a030c1698b568a17109c17ec62105510b4e31e821707f6111c1668caa842f188431e81eb884e0aa201bc4470c46109423a401d803a15fc06184ef163600dc584410f87a2143a061c38d003902fe8a58783004324a46b780c3017e1c6438f82fc803b142c00e8021021e1124296410f8c7e188432d88ff114623dc49d8ba1084e47bc3ea8b8f0f2a547c1e4842713da558c5cd8b9d1a762e02076d1f719ad0086310850b003a008431f865b11fe228c10b40218a1600742d884490c7e196c47a913d03d623fc45188f71276528407681c50042109c3ea951f13da0b9444b8797021d007628582d3003a2de429c8c1c803b142c169801d0cba23dc49d848e803b142c1698539006e00745b84037888e00da2a9c8a30a39142e16984ef15b618fc2858b428a8310ec63c85410611154631e863f1871150610c83f68a032ec48f78b9288e7187c30e8bba85a711cc16985010c4232a431e865b11ee24ec876450188e60b4c00e8539088e2e545dc862108460c744a64473803a0b4c2a885011636187c31e89e311ea23fc8cc88a308e647bc2a04501971e14045d14551803a0b4c223852d088e15445cb8037863a1c8c01b45518c3e18f44f188ff11461474550454d86c22f522a5c43b0611150653e8c7e8a73111c296c4270a530f74a62451d888e0c74956450f884a4e32285d1ef16050b4e1698ce10cba23dc49d8361003a323a169c6210c7a0b4c32d88f712760074646896b19c5140e31e89e323de23dc4e68c8485a7188431e865711ea466416984738c9e383c906873701ce13220a0c43d02820762169c4ef08e613bc1694473871a11cc2858621084e140a285c50f0719140e8f5942b0c7a140a169c51d05a654a430f850b0c7a278c47f88a323de2a8453e8b008a3b2d0c28acb450a022c0a169c47305a618f4310842723d90b4e1698aae8a23314c57e450faa5215fc285cb1b063a2c22281cb570e462c221c6c38d1685140631e91ee89ff14a4aa544fd807a4b32111c2230d9e010c14344b1850a0a2c020809c881f014c258840e861324ec18444f9a9522c4227bd4a915ad13ce63a911889df50f400e44ed96be2ce4564835f165513ae2288954896b010c25a4309a8920c22268cabd024e2c420fdc6e303f5001e39f8006899b39d47ca81951eb90d4e1a9899e899318f4a1f44c78e0a008a262c6e5098d130e3e19112800f115c00344c18c425212258c7171bf9)) (q (ReplayFast.packedGroup 6 0x8431087a920520d5c9db88f712761e7416b414d829a008410481eb186e109c1668c4283d70084104801d029a07ac310947507f611241668ce283d711d4672414d829a0f7c02a843d00421fbca17847d09ee188460380c318b50536010801d03d6089c31093b711ea44f40a682ab2aa632ca113cce506aa31120f5c02109ee18849db88f7127623d489e814d03d2039c0f584d0829b0aac612412b829a2fb40958bfa829b049c0948cc280ab008400e814d00be089c5f88621276e23d489e9553179223e440388350c760f74285844700aa2f8a113c2f9067a188400e8021029a017c9db88f9100e20d447b893b107618ec2198d6f044e0cfc1ee82a90632111c203805519010cfe0108b42844f0d0c0ae843b044d0be6310801d0042053402f93b711ee20ec6898cb3084e0cf447c8807106a18ec1ee82a9088e015417c433d8c420074010814d00be4edc47b883b1a2623d489e833d00424edc47b893b107623d489e863b086624a46b780bb0e2e0cfc2ad8345186e304415a8318868b554c5a1433fa76e23d489e863b067e30dc29682a8867f554c0618ca6867b32ccaa9837286330f74a1d414d8c42008400e814d276e23dc18c834307be2b1c21a8c508633188400e8021029a4edc47b883b079a0c620f5c7ef065a1d1c0f5414d8c422ff4678937b0c7a19640a68cc4864311343d98a7686330aac5f6411f9072047c41e420582ae055461641eb822224d434e411f91ae070c18c40ff87a20e82077c3e122b1008630f801d0042017c31d83210cb1008601080ef003a017c31d8427017f0b345854021803a03bc01084f7017e00c421f82f301de18ec21380d3859a2c7205fc4f701de187c010801d0c76196447a913d2aa623dc49d843f038e00c407f848e806318ec0f54021806203bc213861f003a081402f863b0cb223dc47c88ff127620d440388a31c2a0d7401083dd0a9a169c02ac6510fd61ebc11d87cb0f9a3dac94f86fb0d5203e40a783bb0766031c0cf8fbb01a63b12010c0ef00620074102805f06ba187c31d865911ee20ec1a2811f00aa0f7470b861f0c76196447b883b18a623e4403893b0ca21fac3d787cb0a1a25847b5851f0f2e039c01091a880ab187c31d865911ee20ec1a2811f18a6070c47c8835127623d446d9199190628641ee851f146a21f43cb833f0042067c1bc85bf00aa1ec405f4205806203bc30f801d040a18ec32c88f511ee44f441d95532a1d081610282550afe47bc23a8c16862f10ec4354031867a0c9c2308747052e0c4c18b861f003a03bc02f863b0cb223e441a88f7127623d446d8465288a1c5c23b8deb1aaa14a46e987af253e053c1dd85bf14c60fcc0c38491248e3a540ce819f0eda00c4a788fe888ef187c31d865911ee24eca228717064e1d1c2308297062e039c47a913d2aa611dc1558323178511de30f863b0cb223dc49d9445146a23d489e9553107645f470b913121b6344c21d811f0a6a16044fc91a90f2e008219ec61f003a03bc02f863b0cb223fc45185a90c3e0074077805f0c76196447b893b08ee0d7419e89f517cd0cf630f863b0cb223dc2328c79067a05742a0433d8c76070c30f865911ee24eca22883b21b614d47d785972262047c6898e1711f220d447a88db23323284519833f00420f740cf85bf0ae60de402a833c86bb187c1ae44778c3e18ec32c88f5227a554c56a835d884e177a192c65108c637120a1c29900ca357207fc29708c20c9c3a3808b2302490c1ae81430c0a1faa077c0ff003a03bc30f84890c760c92010c4bf097a008219fc14f0b664cdc0738378864b196447b893b2aa103be07f80ef064904965658c53161503be0d184f70c3e18ec32c88f9100e20d447b893b107623d48cc86510fde4ebc5b685770b924ac428887370a3e47bc2d287af099215cc55d815707aa25b43e680ef097a12e46b7871f033e04949e14325864a03fc19f84f68837055c0aa8ad8867f10d419f432581fe0074192841b08ee1226649823519d111de30f863b0cb223dc49d850f0afe187c281441b834610e400e805f067f187c31d865911ee24ec47a913d2a5a030c0f4948501ce187c32c88f712761fbc2e485890b420cb43a3893508f90c9607f861f003a017c31d865911ee20ec49d83610b5d081664e8991180103fe07f8205287a187c00e8b33290a2b6c0e484630ca24a7c8a78d5d031a3592102c0ff0c3e0074a1e805f0c76196447c883516662c940ab8205168d0a6e1868327081d03fe00e80ff00be2d1c1c68530844f24ec41d8da682bb086421d886b053211741a181c90536089c112809b018e355423b933681ff3b3430f801d01fe0cfc21f832509ee18ec32c88f5227a0bcc56d81e901ce05745774325887e0a5c192433f8c3e007420d833f0c76196447b883b0911106e07f8297086e0c9619287470fde51ac3f28c6524bd03fe07f84f7083617d61ed8b2489f3031c94f441b8836187c31d865911ee24ec30f84d089ef007402f40ff803a03fc27b805f05562c9227bc61f0346007402f863b0cb223dc49d84d189ee030c27c40ff8c3e007407f805f0c76196447b883b083612265618d131649106e21b861f0c76196447a91990ca20aac19987ef16da51ac59592b10e6e0ecc6eb84c8867f2fdc65b84890d3503fe30f80ff0c76196447c883511ee20ec19f8ab71a26) (q (ReplayFast.packedGroup 6 0x18d408e8031258907fe31d85932ac214545e241e1982a07fc606403183c2370c34c932c805b02d4085803b006210a417481c5088e18ec3108427136e0b4c016949711ee0f2418d831d05ca235449d8309103a5114709843b06721c5c3ca837f081604741a28b8a85d318ec2238621084e26dc16991eb11ee0f241e9831d12762dcc5b782e916e110a60858031016a2dd42278621144a03c45d940318076042c05a803115b6030e31080c2807700ec02f416b93220bf201dc16b24ba00ea17ecacb060a2aea0b5c4290076042c277844f0c7e05ac310842b144a10c417e442b95425214580411b95a62b8c08d8304885300ec05a84ef05ce2b4c1fec431076b302c23c8c0885cf10d41734399a33e0e621bac2cd16b10a5621982cc842f2c0c1828b468077042c10b803b09e2113c31f8621052a525c32c831d01e223dc6cd8c9a85fb03c41668b5e8077085c08584f10c42113c31f803b19ce0c146474217821602d402f8adb09de53048e8889d03d724ec1da416f96fa085c623412388621544166410b817e2c42001c623089218fc47a88f7227a20ec32f81ed2262436c09681230005034e58c83fd15f902fe05f943d016a2b5457e863f01a502fe05a81eb02162c54213863f089205bc89e865f03da0b3431081c503d6064c32c82d311ee0f241e9883b1276259c02e8a350f2a02fc21e813d28ce3292085cc1b084e308424782cd128a18ec4518c232ac60bf202ec05d021607421b1c01f037d0cbe198836285fb090460c41eb962202d40f58aa315aa1884a42843508ae1fbc23f83df1625034e21880d285cf0fac8ff42498c420b9c4db4231884e0b320f5c0b5162a2b5431f8449084e0bf455140bf859a2f9a05ac1eb016a02fc5928c5500be068c94f87ef157e053c95887af065e2cb20f5c0b503d62a9455f8fa9165907ae05a8aa5085207aa0a1d2e11b3d0406142802b189502e611d8fa11aa902d605c943d016903b6a118c7a816b02fc0a180b9087602d432884631baa360c02f8ac316662d1c3d98231065d02e60a180b908c6492205ac1c906860f8c0b88a13258a284499b80b51f8a092408040b9817e050c32884631baa02e4076432fa322508a18cc703186903b65f98bdb01da2fd20ffc5930a29050e0a187ef0ca23dac2318d65253e072419281ff1aba0cbc21a8d7125c20394958847f0902511c37784d30b9e0c6439f83072586032caaf8af0828702fc328846303924a7c1928d65168a0dd4277814286eb4a7c0e483751aba4b1421e842b15510dd631e84630ca2453c00e80a706ea196447b893b075e10ae5618fa9168d0ebe5da896b17250c664828f6a861350945cc420f87a6083a173c8f7063220ec49d830884c718ec173418388c6483424e82630f7e060c1d783e11dc902fe05f8427163618f40694309880e0502107c7b3146102fe05f8427165618f41668b2c817f02fc1078df309de017c31d844708ca0c22107cdf3041d0dc69709252841f111c107831d26ae085c584420f8c42083c5af821715610c2628582d3240a0f4c1b88aa6817f109c3108447017e13c421d863b08560c6c18440bf884e11b418e8b090c7a02fa236c4270c42111c23688a1118a083c5af863d136d0c2616693b711ee0b4c1e48309159510ae31d82948853347c64b440384262ffa1fec2351635079e0e2815301b2079c17582e511110fee22488c8822f072423180e525623dac08b929e879b0cec22584290ac907be22781ee878f45344469406861711643a393f114060c4a105c6270415045e185811687770ff440743ab82a60f546d243a194a22034101437987b2319a1b1c3e309160864201852f0532007a177d0c9090a35b2151c1c91ed6118c95880e5054617ba0acc62d02b1080e2158362826f0bbca8d401f826e04fc00f42018402080c419435d8fe6479c9f682110b9e19da1a2c5930755082e2c9820a844b089400f42bb8e460aec1b0433d8b260cf417d42bb857625021a0c641297d0a9e153889685d30d0c6f18e12808b0114a1e82e886071fcc4c442e9808a2ad4556948f0fe60c0a022cab514aa0114554422d88ba063c3f480970f721ef439f84c70efd011655a8345153e2a8c1a084470fda01142c7822d06622a6c54e80e522f61d443ab8aa505d213f4705422d867e2a72022c7ed088e0cc4022822d15362a9c8bd83d30ab20864552422d845a2a72022c4470fda0d7421f804515390dce49191f086830d04551435d9536063c8bd8097078e2a921a0c341108e24ec4fa8ab0868347c45574133909e180a086c10d0682200c09943578136063a1a2cab514aa0d1216bc2d709950d56a8091df0efd0d165568aa315520594550433f8fda4ac411686690b1e4a7c2e785f2867b16ec471887282cb111c18e862b28e5002600481648607089c9a942f9800245cc81442d7a4821bc4948831485531ea481c422795360314550410b82160c0a02ac3c92a3d00860108227003a017c02a8621276e23fc4518b3714fa2d0a113c01d03d6089c32881c9086a115c3f793af16da1d0c95883250579089e0108055003a017c31d8621276e23d489e850084131884a3a414d8f6624ba02ac0550c42007402f93b711ee24ec01089f516b1015602a833e82831884a224055829a01540e38f6b087207ac1a183df03fe02d427c9365028107ae00e86530be2) (ReplayFast.packedGroup 6 0x4b0ca738e1c80a304fc009816d012a008409187b70f7605bc07d80f9003e0fbc039813900a246ec1888af12a6a029c1838e6e814f1eec6f58e1d014e1b24a73405182461eec6f583c929aa038402884ab014e0c6c0b8838d1572109c237889d127603b431e813482e32ae41c98af682df117c0e4836f06ce08a465e416d9bd603ec00980f9003e04fc1f7812300e604e46b5888502da4c743b692c3299a07c470e416d8246004c03981391ad6221409f823b01f603e400f83ef02da539c70e83070a362bc41888e6e82db0084091801300e604fc11d83ef07921ebc62c95350a322d045188b50827f004c039813f1ed505ae1958110827f03e407d836282730d0c0b883e302ea4cdc0df80f9003d01ce0098dc700e504d6574816b06e901ce091865108be004c6f78f6b00e604d40798e050f121f048e18246826b025410f8e05110a114c8da8d4080e7008409180131ed603ec07c801f0ca2117c6f780730702358c5c281230bd21eec2e5927f110a1b2409a812480e7048c0098f6b01f603e400f865108be37bc039813923864b0c8e285db1c3904e603980131ed603ec05c8c590ca6048c07c801f0ca2117c6f78d6b0bda221428b85db026b0c1c70e407398b2004c7b582e90042048c22f85e9012a1edc3dd85cb045201cc501870901ca0c4c3b981258622197400d88f7127610a2091c6510fd503465468af2812b05b4068408f827e06ec04394f30701021e2f48095037500b60928b588043004c00ec43507da11ea009c34f005a0074043829b010e007427784f1004210ec1a7802d052e004c0c58461064e1d1ca2883230222103c1ff91810e5204d404782d127d21bdc3b3800101933dd42da9004810f004c00e834f010e00b2010c01d00260d3c0168021010f1cc4191401d810e0074010834f005a098c3a384730026196447b893b0192048c09c83af292e039c869842702820c243918b888273048c009808701920074010826308e608ca091c087003a008409140c9803a008413184730cb223dc49d821a810f021c310816f069e00b400982630cb223d489e88f7127608e409183af0cbe053ca4b80e711fe228c3a3813921a609249a093050192093ca3c822b06290926310865911ee24ec2504123802618841a7802d04c6196447b893b04720cb417391370c42196447a913d024635245c6423996e249e45be416f810e1884009834f005a08e411e816f0c7e08ce32c88f711fe24ec45183af027318fc09c812282df2dd45be848316f5048e5d683051721021e043863f08ea021c31f8233042d021e0098233010e4d0408e8621069e00b4091842707ba11840b781d90cb20b3447c8c33106a067412a83b48247004c60781231875076631e81d9047a30c2043c23300260d3c0168087084e05bc16a823d03b20b345e5824918290b565e28fa9186505be910844502dd021e2a88bc7010e30ea12ac243029e03ba119c34f216e00b2113c63d1825086e5bc836116e107c662c94e683b318ec12a40a788c21f6c3db80a6831b106c9014135a3724bc206fc4df21ed035e303945a814f280c6d14049808253f2015d2650701009e0cb821a80270d3c0168deb0056008401385b103920d3c016865300260c347b580f901f60ffc053843d1b2e176406485f107be18140f881d90eda16443f5823b0a32012406f40a7804216c432980e1155a089c2f88e9c802700ac01385b1069e00b405382d5087a3dac94f80f914c6004c4e481d8814f194c1a7802d0056008401385b108be072417083ff0ca21d1c3f5823b1ed64a7c45293011ad6298c0c6873524a62ab41138e9b1d463a64750876d0b221b7439d8e9f09aa2474353890a80570d3c01680270b620b8432985f11ed603ec015832d06561dcc3b7875d0602160c8138fc3014e0e1c05c900723c2159c09a40a787ee48147f3402b869e00b47b580f908be035c053824307c203bc063837f298e00aa053c0d7226e194c01385b1069e00b47b580fb014e17c411983df0ca21fac3de929f235e0ecc1858319062108ce2bd858b0eda197416b80a3204623dc8038e3f107613841ca40d78ca6009c2d88233069e00b47b580fb0be218ec06b83df0c42196432887470fd602e494f88f5204e1ebc803814f11b6159c68c8b5e81af03ec05385f101ae0b842c587670eda1d6c16b90252a0a409c32887eb253e1cec6b58a631236498c25989131d3a4b947fb442998de27d463b43fd9f2a42c40cb8f5c87bf194c2f89014872b2e1c6378c7723362f421bfc21f264a358a19cc7af29210c8632892168623194c9988af085d30c3c7018d98848f091c8a0429f9e1a43ec2b4910a826701e405c402780be0d3c016801d072a193c22f914301f207d44528027001e0b841a787470fd61eec3db85cf0bae00e48129027200e0a7c09986dd020e1cec114891b1f5a471c10a41338d621acc7fb91cf1f5900c609981ee805b00b40ff803085cb35240b1913d11ea4edc2fd8320806300c401d80b5153a0b9489e88f513d10b966a48aa6818710d42754031807600b408580b5018600c20ffc3df08a2478a0f0c7b31f3d00c60108621276e23dc46a84350fde0b9c0f0834307be314418883fd006107869db88f711aa23d446d85b10ca617c4010863b03163e640ab8c33059a0d140ff8431023a36ac0f04031868630545e08345038e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e9c0ba822481a3036c56d40bd81a206ac31082e329521ebc4a188c50cb218f40898123023602f42238cac8237023c5a241138c4252a44a188c50cb218f43cf820d011e30e405e81d7088e076460f40d1822613bc06841138c420024155879f00be044c05e81d7088e2a8c11e8aa6822700240478aa8822303c4564408fa87a023a07dcad709822c8a07cc0f1165503ce1fa80a48063071401840ed864e4602038cb1500e22b6a06cc00d095d029e21981550386164c0949055245220e489e88db068204440f440839a92058c0e2842101060f2c19d80a681a71e8c9b940cf8a3e0d0445e853e817f05cc0db401d803a227205ec3772771007e1f1801e815b189c1a240a98c8a46da053c44b01b10026004808f80061ea4916808e812b025482782b51d59025683185132131023e3f7904480bb04bc02e404f8f420f3c1e34009809e0024056404f811e18fc001804f13da48d4596404f800623dc49d804e811f002408d408784a6033a01ec63f08920b7201bc14b03964bfa004c08f0012360c02f8037007a371c0438094811f00f40018b2c810f021c66d8235191500f600480371b8e360c054805f253e053c7b580e7034618ec05a861d014e034c05e808f161200f459c40bd966e537490a40a9a53e053c6c1805f02461ebc68c918f11f2517201bd29f02d2118c328914f1b06072431a81db0a4e033c0998619267252540d281a1256235543ad87550a360eb2004c003015203b405f80a9032600dc7b580e70b6202d40f1862116162b2c4c58b1d07b2111c28e831d052241b44a4889b018202f4090886f05f60bdc39b8d55093a1ebc59d889f046e002201bc0bf016a02a402f863b15962c741ec8036817f000c05480bf01db2cb45a38c5501a30aac02f40bf815202fc0018621165a08f491681d7167502fe054805f00060aac59640a9817e034407680a9273e20ec47b80f281db03b406840f3874a0912076c42501da4e7c41e883b110622741ec846b0802080a076c00308f22caa068cac90c7a0bf205fc0bf00be044ca2e40bf817e03b405a40bf817e000c06880ed80be25f4a2e40d1a75e2faa05fc05f0c7602fc21282cc817f017ca2e88f7127650dc02f863b00062f5c21182cc8153000c62a8b24814f18ec5a1808f168902560438cd8811f15fc28f865511ea466446d85791bea3462043c3cf029901761e79460807b0c7490a403b86760f3c1d0402186760e82001c34f000600ec31d80b5017e0084310865911fe228c01e80952982474201ed25d002500861a78013000602fc01d805d00420f8c1a1803d0c760bf410b8d150f2a1f7202ec621069e004c1f68003017e113c01e803b0c7616c43298a2521de03c417e814f02c604f413e80a90bda02640538b388043008430e82e516750086227863b21de1964010816311fe154c599403d839e0d3c001803b0c7602d401e805d085e0b34571405d869e000c05a80f2807b188c1a78003007618ec05f8013089e00f41a183e300ba2d4c87788f711fe053c41d88a32a92147408e8217086a128a02ec1cf01da23dca5b8b0a807b113c3118b5321de23dc0b1893b28462cea010c44f21de058c580401d907644f40e281ed04020172001c03d003a00840098003027a10f404783ef01a2021c6068c33084607641664087807a007401080f90c42196431c846507a6021a07cc46503d623da054d51d03690076310801300064d0c07c801d0006017c009808f015204d4224832b0c7e04f432c80fb11ee530c59b41358892058c877401d8c42004c047801d01f202a4211863f0cb223dc49d82c9024b27d459d40f98006049402f86210c7e004c09e808f0656196447a88f7227a24ec6a480a9089203ec07c41258c42004c001813d087a023c1f781250c9a1faca4b949301ce105c0b54125811e0ca458140f993ea322a068c34329261582054c63f011e0ca410b401d88b203e2001c03d01a2000c60a803d044e00f414a8bc0800718fc06886210026007400180a917c1000e1a78013003a0b840c98003086618fc1668c90815308c45ed4003889210cc31f81c50cb2525c87788f7107624ec4b381d103a601743ea87d7000604b405486af0b460014a4089110a42147c39240d181a218fc17e8621085e18fc32c88f7107624ec3eb840724d20082088c1e50ada16e207dc01307c60d0c8778a25029e039c9b78111081a524a07cc243130503ce60a8bc10866089c16640ed96a651745f0408f811e008601e80210159034601e811a815b154410b40a7827a10f41a183e32635025661d8305181d023e047863f084e0b3457b408f807a2b42043c63d0c421fac62385510f5e28a200fc34302ea011c00f4073aa561c22023c1cd0b5900f67b581230026011c0288d5b0ca2117ca2680f9003e01cc0b98095010e024c01e804304e6023c44286c30ac6194c2c880d080e7011c6ad801301f2007c091865108be51340398df7012635ac05680a10b3a22143e083810bb609c43a54073808e356c00980f9003e048c328845f289a01cc6b58523110a0e02039cdc7002501460d4929e808f1944010845f0392004c039813900a210f4a4c8d83027a048c0798471037e35ac11d9523008e0fbc44294e70706387415e8a47060e06b409240519ed603ec00980f9003e04fc1f7812300e604e40b680950f6e1eec0b7805108a6) (ReplayFast.packedGroup 6 0x3dac08a929e80f313d499b92eb00f24c5c6aa416f892a39420b6ce51211e138484b40f3938203ca0b5d501058905a609482b682c714f4769415f91860eec496413782a60bc209ac5eb10890436196813681df03bc12d8fa681a7318c719819b1e25030621c92db066a0022047c15f0236058c1c3815f0792007c069834f02d2070c212862f0012023c09b8447026a04bc06a8291059e14746ce9245106622743cb883b1252456c060810c82d3090402f803d0245058e00f83d3027104d61a1843b065e08641268d110e623e9c3ca8134827b0d0c01e813d087a017c7d3949302ee4ae41e181b50bd235120afc3dd003d053635f86c50efd04d609e811d016a048c09a80f90c5244fc21988d911ae210c49f81d50fb202ec38b8e0a8297321c40b8a3a8283142425440458f5e4fb2001c003008904fe00187928273000c59f413780062c8209ac00316b904c60018ae6825f000c587412380062b3a090c00316c5046e0018ab4822748b40e08f6882171cbc10e40fb8be619da076c0dd1bc903ae3f691f6819318cc8a98012811b10249aa408b8c6634e2044c7ed022d021e535800080b34a7c3d988e6803b112431784252426155c00e889a8027022c009404f89e61e544758c752235004e0438059002600f402f87551b06000c24e8cb1199a013a02cc003002601641e4803d00be360c6668089009f000c5988b4b0b6e2c3c573804f16ce2cfc6d081c5127e251454c833b11060a9a044c003199a1ea401e805f00b2004c1f4823d01aa0cdc7ed405980b2021e0018ccd0c1d0166001803d00be022407587a9199a01640438cb12169021e0bb87bf2629016601e805f0c9a02240758013035e016402184af019218d499c8549011a021a02cc003035233343d4864d01da0324049808d01f632c407c90bb214e016426c8773215616142e587eb233d03ee68b849d071e0d2c3a7873f0d9e428a076c003199a1ea4326935104e235141c78cb101f242ec853908709b2035485585cb0fd503ae04c80c9800603ac3d48ccd1fd902260018089007a017c00987a9199a03246588fec8193000c66687a9047a1274076875d01920a32044c003007a017c009819309aa17a40de817719621ea46668e55011242ea07cc00316a902260449285121a31d43ed90c10da64fdc97e905318ae429a076c0eb28be0cdc84340eb80060de463940c98006315c3d48ccd01aa421c729908b19620324272849d0eb6424a06ac00316962c3c18e8b2081a7000c59883d9169503260018cdf07b23302009d43d0025013e001804f1661004e009808b807a017c2f3805a8027004c1a4843f007a017c0e3808b0c9a08f419387470fd60d346b9401380061ea46669133007a017c0c98b3113322c845a58b6716ba108400983d90c4e24e489e8afb16c6147c6c18ae702060714078864503de3bfc44883e90b2a2cfca2b8cb902be04c414981371e1606cc71540118bd6004201ec03d14aa0322068c62b13bd033e32181c50415032601e8347017a000c01e8afb011f1d1c230832b04860fa40d893f106261ef414e80d5140500f601e808f019252d458840c9811e523c04794b5007a2c94064948b1651032604794b5007a109c0648aff0c560aec1b080bb127e46cc46b811d245a457c59640c9811e52d401e8633087e44cc0ee8b29245a2cb408e862b0faa02b690c80ac817b000c5a580bd16cd023e0478f6b253e03249a1949901d60dc2064c003007a2cc2047c08f016b000c5b3408f811e02d401e81c7015e10f409e8343258a0f8c6e18699265a526205ac03d016a023a05ec003041e2cfa05ac45d015e10fc09e834307c652341c59493077e53646e4939a815f000c598408f80062b9c5058b3e807b00f402380031642023c01e8dc7000611941a78cb1167e1ecc5188b66811f000c01e834f1b8e4a7c0d18cd3029e32c4225833b0f660e7c443892d000651fc675404fa86e2d9a023d29f1ed6016c03081a5015e46ca01ec03d069e1fb43d489d8807b000c573803d00060d3c3d48ccd16422d9c1ec804f167e2bec0818b6307d252ca01ec047291e00f2023cadb007a011c5818b47038a18cc313948b123e2d0c2bd858f168a1c8c0678b40808f00f4319843f2266077408e8643038a2d1c5a185930c4e1754069403d803e000c573843900062c845b387ef16c6502c07882ef167d007e0018b4a8027000c8c194370c5633ca004cafb000702f40048003087613bc00982f30169004e0048003011e004c278863b09de10ec01e84610e8e377c1918745052e0c9c076801f0e621ca4a288d73081e46846d8819101ce0b4437b87670c42000432c88f5227a0324a4d8d4d071900f605e810b007a111c004800309e218ec3108427136e0b4c16691eb11ee0f2418d893b028228d438b879508162bda01ec0090006188427893b711ea44f404780d08013023c00480bd007a02d407d805f047a061c0238b2b164618f407c40fb808e18ec21382cd017a2cb2004c047017a00f405a8747001213bc1798621083e002427893b711fe228cab18b23001202d49f78aec81f31114169403d817a2b5c02380f9007a02f4089805f047a03ec5524113889202f41048aa4807b02f400480f90e8e0c9c6b980e7008e00f456b40f9817a042c0238ad70c4203e4a4b4047817a023c592401f88760f8c023801f0686)) (q (ReplayFast.packedGroup 6 0x147c086411f866a2bd2086c7230c5607ac43681e0802300243248010805b2c7455e8b1902d22bf2008c12d00121fcc008858f06660cb433a89730c3618cc02f802d163a2af458d8b1915fa164c0e186410f3a0432061cae315be2adc0b48ad2805b017c00486750c66000c016811f08aa33b49b88d6525c247e46ae80c3038b48b40e087a91e4d047e0708ae315be2b8455b950f0246190408f8e9a805b0024321930902aa211c424883b231e00b4022915c825b00243f9858f22f1029e58e8abd15aa2a8c58d86270c86029a067c633007a510402f40ab8792152a002c6430c5e11240e28427284602b406785931272250c09681dd227a08044058d4703da24a405580050a664e0a0f5c42f293d02b6056942483d351ec80941e7886610c455d41e588460fea0f0c0c50e46150a012c6ef0049077611789f483ab0edca2041d18bde1fa20d3c1dd2045021e0e88009034e06cc0ea933303ae19dc02f858d010e192464a81dd20464c743ab89b51ad50776803816b1fed075e3f6800883ab074400481a70366075c0ea41d9a882075e30383b7282a20a20eac6492975074600481b3108907360b7816b21ad03e627380f8837715f407c41ab89ca03e20cec4e301f105fe24d80f882fb138407c417189be03e20b7c4dd01f105b626d80f882d7136407c416589ae03e20aec4bb01f1050627480f8827f0cc40ea413d8bce05c2018c645006104e628291de82634f8c0b5410b8662042a090c6bf0281045e1518116823f189408f411b8fda26ea08ac0f902de477c0b64087810e3dda082c2b30d660bac18f887710ea244c08292aa81df191c0dd40df87ba17d2069c1b701a50356a6791ba818f12e407c40c188be46e40e682d7070a45ba05ec41d007102d652a8008815f1634004409b83562e0a025c04b02f9023e28d80df01f1006e28b801b01f10166a9a80f8803f126407c4009817a02bc08a80bd015e007c1f08008803f0304047801f00b204c422494cb0169016602c80af087a02f41a18121250e3e9c22e811b018237740ae85f1018e05fc04d8c4d01de03540fc40c7815e087c004409b815e02f402c81c7087a4b14060808f055e031c06a82a1210a026c24f4121823602bc05a811d017a1174060808f003e27d4518893f0f5e20d49cd814f0339045609e8058817b02f405a410f8b7e17fc2de40bd821e007c09c84450179043e3f780af00b2043c08d83ed28a9043e08787af027201640d18131089a054c09080b4821f115c02c81a3027202bc3f386050c9a454c02f813f0316078207ec33b08920f5c2108114815f02bc0608059003e004c08d81df016903e607c80fd168103e60e88aab02ca2b1407c8c4f16a103e607c87f1021e03e48f3845703ae076465f875f138107660b28f851589043e07c93ed0f5e043c0ec883d100e074433b85f3026e173c59a83d51efe51fc0a98c3e821f20e408780f883b753640cd410fa6e2059416f81db0606043a0edd3ed0f5e479c3f881d101f633b42bd873701ce4dc40a7805f0c022d3a0ecc0f903a2000c16f81d116ee20e489e80f903a229545db91f1173d075e421894502ca45c456241d183a20cd457841d181f247d41f68b2701f247d41f38b3507e20594562835f18ed059607e8b41291e03e207ec0f9291603f20acd38b00bd03f623280f901fa2b140648003067e2b740e88b17088e0f742138d1b169d03f60e88425162e2d34223917b02ca2c9c5828159063603f4578415983a22c5c5a68165160a111c8bd8b270c5a0564a1580bb0e2e382c57841d58fda192411640fd81fa08641b28b3483a3295407c40fd87c203f20dad48b0005066e891911d0f864492023c047067d057e303860c825f422477b809510ba4262091c5ab15bd034e0cd8002804f318c01380d282430f543ce815f0f95043e5e9835c8153147c054410d8a3e21fc68040c18182016602c81d5021d01660918059027202bc1af80b480b3016409791f680b3043c02c81d5015d016602f810f025e0164098812319fa04e49bd9171023624e489e83e7024247c4086412f8fde043e02c80b50262007c22480bd811e532a02cc0bd00b2075c047810f29a217c47f3410f9b8e02f60eb8059024602f408d801f02721114047862f27523b24087906d015e22740e8831b056a152c09740bd83ae360c05e805e80b3002409181d7003e1094047805907de046c94f814f036901660eb81d902460fcc6c1801f027202bc517889b110e016402f41d9824600241f483e102364dec05741d783ae1fbca43800883af075405781230c5e460c3cf893f1106075c09c828302360fc400441d787ca00220eac2e70011043608680a480231fcc00841d38bce06da0e8c01f0272111408d83d1084e11a444e893b13ea02d2093d1f1024e50b20dacda5016904f61f1813c81bf39bc06f81b51ccd07368dc91ba83971ae410a41bf8e02131a0ddd3110ce5069622381a4832b3e7473f81951ecd06c639981b0836b137473b41b1894e499a06fc4e901bd06b627d933280cb0afc03241ab87ba1052032c3f700ca0fe20c8c4091bfd006e0c8801b1362253a0d4cf7b1c86065479241a5889230120cdcf211c7e06547bb41918036064427284d71cd1064672f84df219505d66779327137505c61db867081ff0bb407f41378fe247da08ac1e7026d022e21e940f0116) (q (ReplayFast.packedGroup 6 0x11c563802100b6000a02ec009008e2b1c3f6802100064ac452a8b1900762d0c223805ba3622d6201dc011135e4dc2010c0211686002423194c928662cdc02f820f16b10086004803b160e118ca6481ef158e50cc59b805f086e52c41268b29079200845ac403b8012118ca6481ef158e50cc59b805f00b62d0ca588b2900762d6202dc00928662cdc2228465054a4a7c0a78463244e039ca64805f0c9629546ba87ed2a522c643d78b570fd22d6414886410e6e0cf2022c3db0f3e00240868b430c56460c49f88070a721f2c3d78b330fda063a01ec009000a017c01e8b03008a2a840648abb043e2c2ca1293cb128a2bfc4518241145e2c02022c03d1606001402f842707ba2c2ca128945114648840ef8a2716022bfc0c18ad2807b001402f8b0b007a2b4c0048045026e2c02022c6270012523c55d81e707562a84a58805d15fd00f600481a329a231540f38b0115420f5402288c2800b00145818b0b007a2bfc004948f29622aec55081e701590016004846500b62b4c9c58aa101922aec0028b0a80b70024213805b15fe022c55d8083154202b45854083801250cc580820f1615016e210803d16060f64004808301922a84074804715a500f602d8aa1007a020e55d9171127e235c5288b0a80b70f6c3cf8009291e4fb419c8aba803b02d40fc80090fda1634324801d0c66523c06780030106016c5a28b1b014e03ac0ac40a796ae000c0f18b3902a6029c07e8b2b2a4e2d7c00f8f70814f071c0c585cf0b8a1f8c3f393db11dd020e0048083089202ec04180090c9216343f681f90af6212c424913d1012463c44d80a71632147c054805f01d629f458940a98c8a0554063810f16fe15ca053d13d113621248c78083032600242c681f9014e02a4055805e815303ac53e8b36814f020c0c98009003a523c32487ed0af602a439b89b5009644f444d951e8107064c3228009003a523c31986490b1a1fb40fc857b01b62c545a188471096212422780f10a3e02a445f8809106a1cdc2ba87e9136a102459981530096038c315819f023a05b413a401d80121634053801d0006020c06d8ac3108e20ec6278b468107020c004858d003a000c32487ed0af602e45638abd022209540c291f10e6e1ebc42489b511162b040a980ff027502e622480830012163400e8003017202ee53a8db923e2017c0758b128173020c053801d0012163400181f9109244f48c7889b0156017c075804b242502ae3f681e30b620554063825f1ee6043c130818a8107029c00e80090b1a000c5a28ac9089210940418847107641545af408394ea017c0758b3907562d7a00ec0a703c6002408186490b1a1fb40fc857b003a1cdc3f487e3136a10242098443010602ac05d80db168a212c07888090172017c2f38eea817702ac00486490fda007439b89b501762ce48f888471276049205dc427001219243f687e908860dcc13140b98c8603c428f80b88157002432487ed003a1cdc4da87e9014e110c58a8b13047e2c72041cb5716862c645638b3723e21094423913d15e620ec44d808329ba0802041cb43066224a405d810b05b6459c3948b29020e020c02f401d814e078c00481030c9216343f681f9024e03ac4da818f04be017c3d7801d16ae094c127401d8c861d7c2bd858d04aa064c0fc862d0496096c054851f018e2c542b9936903ba232c00e80ab1621096e0fc8b4503ba2d7a125c57b0b1a095412d8210824f15ec004858d04aa029c004858d024e18b40c98273162a2c6c589844913be08fc1e9824a84e700242bd858d024e113c0548b451672098e11f8b5e824f2d5c5a18b19166e47c42128922814f00242c6857b23ce1cdc053943d06d2084412a825b15e5029e00493ed0f5e479c39b858d03c615ec001812700be029c227918704c5049e2bd80090b1a479c39b800308ae00443f680eb1382049a131cb5901522d7a093c255024e13b40548b1d16220d7c589412796ae2ca40938b1884b715c406280a9161109565638abd01522b22129cb5701e22c62127c0c71e05092e322801c807300e41258100836b17ac0da423da1c208f473d424d8fe25082124c01123e9091ea478008848b011c004418981ba4f5c0c44243881250a211ec16d21f5019e03384c48477171c265412f825e3aea11cc1ab1c8508de71c819d1c8108d672b90a9035642c2119c1ab1ff107961ee81e484130824118c23102ca05c473142319cda06ac86742099cea08247fa422fa21a06ac73e422d833a03e473941dd8c56007c2c981dc845748cc04042299c92400c0b69012844f39e4112d0dd01f2445a0e8c1d10fcd087e2128423157507b60f68e3c843b44740a0910a8437438488581ab1cf50866801902123be325481b81411c91085e13c8380841b400c81081652025082e8019037033a40820edd1bf03b646ea099cfe31fc205ac7f440b9818e15d203ac13300ea02e2104c16d21e9080e086800284030f4c23341f98b1e00220f8c4f50eae0c52027d4d9009d00060008fe70f8e408a0f7c03d00bd07b680b80f91fe907ae1ab873f136907a67ff900f02d640ca0f0c3ef010d05a60af8828825b002c259411fa042400c0ce816503d240da056c12901590156423913d0a96226c02a4011865a0cd40088aea821b522c0044011823e00440048333066a0c6ca47948b15d22ae457982910376) (ReplayFast.packedGroup 6 0x4e2c63e4057894e157a014c02900ae390c0b89018805300a48054109821a04e206ac057005203547358e7302de39f206ac0d5028205c487e40d5a21a05f4878400f815e03240938083095a12bc3458689001a003c3d240ab815e020c46881b880af409406d903c80670324093861924621a2c25640298052125c019822700ae036c74180f901b6449a02bc033005208b41174033805200cc11c901880671db401480330dd60e1494880af0eae1dc401081f1003e0d4c58e4033a8f604dc2d893a5237e4a44375802901fa03a46778159018a40ec9a78e83035641dc7c98f590736052a014c0ab0066015c7fd80d5252241fc6c59117049a20fc6778f9b20760e6c00c885f10c6471c939824b0b6204dc2e08a3b0aaa4f1c7b18ed520ce33e401486a50d0e08548dd834f071103560268ffa8157099c7fd4081920215ba02bc0331cc239f4026c6bf025a46fa019c04d1cc239e412585cd00661fec0d482488067092c9e38e4b0d5a173471a85cb2076170409b8d8b0aaa389c94880331c9a006442f91c7042a0d3c3e18e81228e0352026c225204a092c02681411b16173402b82412031015e3fd81a8809b050402b9109009a251c83d940d2862095c9208f972076153c783801904563b3a026c14100ae4424133929120f6234476781370b62362c05d85450c3217442e9903b1f2e0e6c00c886310ca49cc9428a3b01023d84783804d01560e1202bc1411b160924120824d049616c42e585cd278e40ec7c98fab21364a4402b86ad20ee0e6c00c885f10c6471c93982151476059c1a78f590212474a125d1bd0496132a126c08302b246f4125c68702590926001808304ad090606481270a8a18642e0823fa37a132c00b8692844b050437d822521aa036c873421f8a0e3252109c0a3096e087c79c8f3d04260a0413c8f3b251a010c7d18f330702367c79f8edb0ad23d045d480ff07ba32d210fc4b7014609fc132827104f63cb47ab8f2f1e8a05943728f5f251a010c90383811eca367c78a835b1dba4ddc2b488651172019c99b8c2702aa2ea210bc16b02de3d247aa8f39251a4a947ad87c91e8505960b2816f033a3d1a0b2cf5102ca3d2a109cf3502ca3cda108d101028239b2107c3dd07aa33420f0d10b1cf605c487d41cd895e05420dcc4ad095e1a2c344800f0b3e049c064800d001614aca7d41959c7e408c07c8ff682db39ec88e80f921c105460a89101219e03e473641198c2a04620a8c15102d605f473141519cfe05b487240e780fe13340a08194808b011459240938126039c0ce816521fd039e866816f21c5023e0478f5681332b5458a8b1d0892084a049d10f039a43ca047cf4f02d63d22043d1df095a3254257868702a2023a035c3dd168d013e0dd8020800304dc041819f009e000404c8093095d013e03580010132021ca0a8083009e07843d482f8809f020c04c804e810f01ac00080990106069a035c1e30eda215c8094001810601ac00081de80d7020c09b806b00de1a8430381d701cd00060418087041e00fc0dc82110bae215c00042118106401a107c1f9013d08060068015013d07fe6128ae3186e30bc8c48bc883ef0884382828883d72b64222823e83cf2cb456b8b25089236720f1c08303bf075c07e40b181c202c489a404f899e50540274009a8a6002201dc03b00110776124800883b31294004408981120022075c0eb0011074e0e98008836b06d400440cf819e00220eac1d9001104d609a800882d305a400441cf83aa00220e3c1eb001103be07780088237046c004413f827e00220afc15f001105d60ba8008838751f400441b792e600220d8c1b1001103ee07d800883470bd4004419f93a2002201ac0350011064e4dd8008831f097c004406180c200220c6cd75001106169f68008830708440044179a6e200220bbc18f001105666d68008829f247c004413d83ee002209dd1e7001104de3238008824f198400441258bca0022088c5eb0011043e325800881ff1fc400440fd8cee0022074c6750011039e339800881c719bc00440db8cda0022064c667001103163198008817718c400440b98c920022056c6eb25220e1418a40ab8d0e12ca054d22d0551029e91690c281171ea40c5922d031a3e4202cc51900b101769fa800880b7115c079404782ca05c40b790a91cae42f494692af042d00de36284b4802700248fb805b02ee191c2f3866b011601741a892b9105200fc1208613006e011c009408ba3ee016c33585e702ee06f41f183e70eda004c04585e7036e191c41480590c2605e401b408b8bce05dc0db81bd07c60f9c00993f9262e1272042d0df21f205ac88c40838bce002202ec3e9010d016e0bb87bf027a002202ac1cf0012479ca1e8211018a00f2023c3e7049100860108adf00b62ca40238b43048e2b1c00494b1000610cc0ff8b3707562d62023c047158e119402d8b2900422b7c0048a5516322d5c04291f106360154a94404780b62ca400494b500060f740108adf0892011a02dcb5900b62d0c1ec802104ee2b7a02dcb590012016ca478ac680b7002402d8b37085a509449f88d714a204dc02f405b80120cec1e7948f273a2b1a023d4cb16b100860048a5516321fb423192b1008e1ebc56381c300ba2cdc0108b4300220c0c9b880a513822c1c0a783c9079a2ca2010c00914aa2c6402e8b370896)))) (q (q (ReplayFast.packedGroup 6 0x3408d817700ba1d4c936844329fe0f2408e801500060e74061400d800a00b401d92c10bc254840008003001e049402f80b500461ebc3e083e106860df421e802101860034012400b83f20004025841b001500ee0078125000a1b1c0eb80b9038e548496092570f82046a016c0b5004600140eb80b9000200b439781c7083100b619b945f1fbd00ae0868734804b2d1c010803d005a45ac565402383ae00140c292f9048e115c09d801103f2000407e81b7021a512c0ee89c1036a017c92b81471ad60ecc01d922d03823c5c0614005800a075c05c8703038e008c072818d0e7e041c015402383ae02e40028703038e1c1c00080230792026c008820309260f02011c1d70172001438181c7000200c40c58707004a008c1fb8f6e8047075c05c80050e06071c0008707004500c60eb81f9036d00960eb81f9036e075c05c80050e06071c3838001004a077402f80b5000a075c05c8703038e0004101815702aa08145718c19088e532a012c3f70047004402d400b9f163a447c78f8d1d6a3b8a002c10d001607e40eb8023000a01ec010400b8016008c0fc81d70efe003c092805f002202e405a80010096071c00980570f5e000c010806b001a0f7456d400d8b260554321915d11ca213caa98b1500622d12005d29f021a07e40eb877f00160cc40078125002200040018061001a357414c8025062e2a4a012c1f9001e049400280230016091400091f90002000c12280b500560c9474a8fe51e3e3fac18b853b0255002e0c680b504b207e40eb8775001e04941228023000a1dfc008873f0172000419b8f6b2806043401581170882071c005802500ee0082011c02300e207e400a40358002061c045402383f200540fc81d70efe0cc4002800f024a00440008023036a04340b08e2303124814631402383f2075c3bf82bf05960b1c00781250eea1d0c39f80b903920634231929b02ce1e443d4921d00464b5469e80dc800b003c09281f903ae1dfc00887750e861cfc05a80b90002001401a81c9048a063403a8083019a0192041c33701c209ec065801b0f1e155201ac00f036a00140fc81d70efe003c092805f006a0cc400a8071821a038202cc3e124be00542204035816a040c1e4801100020fdc19b8013074e1ebc02c8d30800b0f240fc81d70efe003c092805f00220c6c3ba8737017202d4000800507f20fdc19b81c700260ecc0d88dcb0f5e000c147929f025a2bbc0d28035230e213462f405980e24e2c01aca3115c500160fc8005002b03140a74005821a07e40eb877f001e00141f087a90029001619883c9024a004418d800480570004015400580be0004002802ba53e00266ae8060800b000c004800503ca0102007c1f903bd002e110802b03ed00265998ac3168e10cc7e74001826a003c004800b0ee21d8c057800123924ed402c4001806a0004004800b28f61d8c3b681ef015e008411e90e1223e03b40b1403580020024005947b0ee21d8c3b680af004200d4170823d21c2447c84e827902fe0944832403580120004005947b0eda08f400480af0042529400587710eae1d8c00081ef04f209b402c80e122ae00d412180b11e323bdc5888ad501a22c5202cc2d90119002e000818f034e002400580af1929002e00480af00b2002c028c0d900c1004e0eb817680170004004805f003a2b8406381d721f5002600781de800304dc041819f000204d40d18001010604d409b8c950ff602540eb80b5010e002c04f8009003a060c5b6400b800204d4160808323be075c64a87fb012a12bc05a800b0026066c9279501010e4f8c8e4828700a21f7c3ba801d15c6048c3ce8ed0813f12bc005950123be3254a2f8337022a4c5c3bb4095810602fa046c0950079021ea8093e3239204c40c8805187721d7c04340018002075c09a8051010605b2000c051010604d400084b7034d01460f1813501061db4028885703aa03bc0b981a108a600741038ae280a3020c09a81e30eda08f4041813503c61db406787710eae1d8c057929109ea47049d280ad01ba073c0e981bd20de4fe41f683ef05b2517c097404195c607ac56d401fa9962b2a00ad22d004202a480e853b1d49003e00f81110106003c0ac824d237a51ec11f817d0d2200540b28127019202bca09400f83ae010424b811100a2043410c8111001e1d7c6324051822202ac08683548083007c08881a901b60444114801f810607bc08881b3035e077408f80db024e02bc10f8041003a01440c987e9136a2b8c2088409170a524c1c881ff003e3ffa020c11f0ebe1d4405781110eae02cc04181ad043e032409380db036606bc0f7801d00a21cfc0c182d9011a103c020805d013e042c1d48885072207a204fc201013e14ac00b82fe830702bc09181828167020c08f80af0192049c06d81b303de044407680e127ae455c0598331081e18642cf94950f1606e43ab868c8373047c09380c9022202bc04181ef01da0384198840f22ae02cc30c93d7292a036c3f1411f83ae020c088810d043e047a0d4c1d7041105f60888083049a51ec0be4171a20a44540b88e8882fb07b40be823682d7398c0a090e482cb36246be816b01f236040d68cfa811f04a40474069808601a2047c165011d05f60f681410465059e05c81d08273059c108813902e239fa0b3d11121ea05f473a413982de0842096cc711812) (ReplayFast.packedGroup 6 0x840a0911529b2130a010c6fb02721bd474494d900371f0c74340199efe006473a8e7f00361bb437386eb0dd2393c7428e6d02e2159c2da839b0059006e00c8e7f003639d40178e6d070a006473f80210e9a3a1473a80371c59008600c8e7f003639d48ef8e63005214dc010402f896e477c118401b803239fc01a8d0b1cea02ec01782311cda1afc00d80250b8604dc30c8525020d00be01a80bb0071006601a80312222042400c401b809a009409b80bd0036178a00cc001040600d41048cef222a4a4483c91bf21b200bc0008f7f0332133400c82350712217c9d5834f238e072c7d54031806a3dfc018803b04120004375823b035637c400381bb252246fca3d8cef070a41cc00b85b10b8243ac780839b0ad643a43a68759005242340a581051e9a416c9a7838927562014062843d06da0ab403994db037d00ee08691de807308ec07440378ad6001a018c1ab000205ac01880030ff6039a018c1ab02d604e401a8f7f02ea386c09c81370b9617042aa93c722560e8c76b9069252200c406a4035801200ce0f0821b0066087473d4033a8f604dc07180bb23bd00c684086b3057207ea012c02500bd00b695991db00cd00ae02390b0804f02049594025818e001a011c00503ae03ea00eca27089236da00dd53901ad003e00085f2800f003c008800d03ae002400080230276061422b85f3000e33bc8fb814d01e60b9c382801b0f521e7c049401b8012075c0078011001a000401185f30276001c0a6818519de091c1738705028e331c5d4808f17dd003e0868009002a003c00d80b517ca111c00084030005006e00080031f522d7a007cbf3000a0004001800d03ae00242f98ce723ee083c00740138176070a007c1290f3a508c0ad893f11ae07f40ce90b1222650d47ae400d83ae002e07e800980120c1c0048463001202bc78c801b080a003400480db002607e408781f5107e02bc005807f0392003a00dc01303f20034004810f03ea20fc78c80db015e002c03f81c90eee1234007c03302a10036057800b001a07e400781d700fe05b4010807f077a540401e8723005100360fc80af001601fc3b6800d23be08f2007c00f0002051c0e2400b80120914005400f848a0022005c1f90002002c3b88011001e028c95182710656050c00d800103f2002408781f31e3204f46f4841108b60dec0bd401b8012043c00081f900d207cc78c813d107e37a4208845b06f6061c099400f80161dcc724400b801602bc0fc8013001e006c99982570329003e0058009021e072405781f9003600942e9818125d6003c8dd813d0d220072012c009021e02bc0fc8001266e24cc137814325c21774aa080d2801f006c0fc8009039202bc005810f0ba6060497591bb0d22003c00ec48703b2076a007c01b00120604a6880091e3210440fc91bb015e099c94880130016003c00094d9032a028c1cb84b100920fca00dc0090026002c05781f900a207e40d3401380121d5c3b680e4801b00240fc8078801700247b5800b0ea2002406d80e48017003c0648009021e07e40e480130c32006c0068001003a002c06d8777004a24cc03180a1061e171408c8222804b07e406d800f002600343bb93f3000202bc0a192e10399006e00081f9003a002c004810f015e000c0518024801b00040fc80c90012043c0e48619003a002c05780030eae1d8c00d800d004b17cc91894d112660fdc9708145004d0036000801d021e00340df871509fe0daa00ec5990be5003608781c90002003200dc10f039200040a1800d801a24ca009c0091ed602dc030400f8012043c05781f901fe0294190845509021034009800f016e121c2468d650e1e1a2434894af0eee09ac384401388aa03fc240840d13820c840528001028e070400992e1018238c40518c950502157491680848027367c718400f801205e40e481f900020324006c5c50be5002e2cd85f2801302d4004801d0016091c56d400b803a2b5422380af0002002c0014009803a002400080af00062b5456d844700170f74a658ae2801302bc0108055156d00160fc800103ae0014011800d036e002c1f983f900121c5c05c81d7136a1d4c029813f002602d4161805880130004006802303f2075c00481b700160fcc1fc8707000a02e40e380b5020626d43a9801307621b1c14385870e5a000c1d987af0d8604fc02f922d007a0084022862b001e4da40f3400fa9d20ac40aa8e92801700140058753023602e40eb89b5005a0cc4980802a801700b43838009001a008c00281d7016a07e4000877d0206003c14281010516151c398813f006e0244018800303163e84005805e801f02d40eb80b903f2003c09280eb02be0e62007c009001a008c02f8035005a1c1c0eb800d0046001405c8001038e004c04b87b900721b0c00180df014d00260028245001a008c004872f08820222004c1d70172063494f800101ca1cfc0e381070011003600281d7017207e40078125001a03940c6846300ea1d3497c8025038e1b14363801b00760e041d9929c8077118c1228001007e47e494e4025804a075c002800d031a039439f800f024a00ae6b5802a804b075c05c800d001e049423181c90876074414c8060801b0434007812500be00b40eb81f90002000c006813f0316106c7bf400d8002003c092805f016a00b4383800503ae07e401d85e12582)) (q (ReplayFast.packedGroup 4 0xcc00585cf001d000e0068003002203fc0528001000a4b6c0c2800f0f7e4c82001c103000e00240008005021a000c0278ee915a2004e078809880170024000800b000602ec0e180fa801700640058f7f01fa0834105806f24e24b4c7f881971e55002e00093c70032002402180a304ba02746cf806d001609ec140801b002e004c01090fa80271fec00992f68043002400c825d02d2009200dc0190086451c04e4017802e41847a990751e06440c880801b2121005e00b816f1e0a3d7483c91131f56425400dc08125e5005e8948f0f210241a47b3909f0ade1b949c0400b8032010c04e806d04ba028c9e380091efe005c00585b102424a2c142831b003600841099081078a42f2010c0191efe05bc10b90b1078a41e2005c0170032010c04e806d1b3e09749e380091efe161c005928d0702017c01083fd02ae05540138edf1ea63cc4063815d02de03dc1094027832e42b4861802720e100860128f53215a0d6455240178032010c6cf825d27624f1c0048007002e4abc14f401780320274036801701460a14008801b004a05a40a4802b00fa012a00dd0ad22021f248814019801200d400c86fb027200840148e75033a398c37d8139000217cc2e58e892376451c00d402981f2050486c8cef222a1f0c07a91128043006437d81390dea) (q (ReplayFast.packedGroup 2 0x2e400380ff0006528c00480e90aba000406283eb028e044a003c0010406001400583d3088a0e1c004814f016a075c06280fd04d2010400f8153084a001c009801c801700240028b4700022aa41c3814f03ae031407e8ac304d210cc1d58040800b00040048022800702d40018009000200140eb818d0146) (ReplayFast.packedGroup 1 0x600240028001002a2b02000c003000a00045538fa91675001607580048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32669 : (runProg 6 (evenMask 217) (s32669,get4 s32669 0) p32669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h60 h62 h64 h72 h80 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R (R Z7451 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4223 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1473 29),(R Z5166 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),(R Z6602 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3564,(R Z7622 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨Z1035,(R Z4592 u103 103),Z1035,Z1035⟩,⟨(R Z1656 u80 80),Z5422,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2495 49),Z6875,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3765,(R Z7786 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1180,(R (R Z4801 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1856,Z5994,Z1856,Z1856⟩,⟨(R u120 Z2661 120),(R Z7136 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z556,(R (R Z4015 u8 8) u72 72),Z556,Z556⟩,⟨Z1357,(R Z4938 u20 20),Z1357,Z1357⟩,⟨Z2035,(R (R Z6314 u16 16) u80 80),Z2035,Z2035⟩,⟨Z2893,Z7308,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z924,Z4319,Z924,Z924⟩,⟨(R u29 Z1501 29),(R Z5228 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6686 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z191,Z3618,(R Z7681 u64 64),Z191⟩,⟨(R u93 Z1088 93),(R (R Z4736 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1735,(R Z5513 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2520 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z465,Z3824,(R Z7830 u44 44),Z465⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4821 u8 8) u72 72),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z1885 45),Z6070,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u62 Z2752 62),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z593,Z4050,Z593,Z593⟩,⟨Z1384,Z4970,Z1384,Z1384⟩,⟨Z2144,(R Z6374 u44 44),Z2144,Z2144⟩,⟨(R u60 Z2962 60),(R (R Z7398 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z962,(R Z4390 u103 103),Z962,Z962⟩,⟨(R Z1552 u126 126),(R Z5277 u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2393 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z264,Z3674,Z7727,Z264⟩,⟨Z1128,(R (R Z4756 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1787,Z5612,Z1787,Z1787⟩,⟨(R u113 Z2552 113),(R Z6991 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z502,Z3877,Z502,Z502⟩,⟨Z1278,(R (R Z4849 u8 8) u72 72),Z1278,Z1278⟩,⟨Z1946,(R Z6142 u44 44),Z1946,Z1946⟩,⟨(R u120 Z2817 120),(R Z7237 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,⟨Z1409,Z5058,Z1409,Z1409⟩,⟨Z2217,Z6442,Z2217,Z2217⟩,⟨(R Z3049 u124 124),(R (R Z7415 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,(R Z7538 u64 64),(R u1 Z101 1)⟩,⟨Z1019,Z4451,Z1019,Z1019⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5340 u20 20),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2466,Z6843,Z2466,Z2466⟩⟩,⟨⟨(R Z297 u72 72),Z3721,(R (R Z7753 u44 44) u64 64),(R Z297 u72 72)⟩,⟨Z1148,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1148,Z1148⟩,⟨Z1828,(R Z5717 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z530,(R (R Z3989 u8 8) u72 72),Z530,Z530⟩,⟨Z1329,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1329,Z1329⟩,⟨Z1974,(R (R Z6234 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u120 Z2877 120),(R Z7273 u44 44),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z722,(R Z4159 u103 103),Z722,Z722⟩,⟨Z1441,(R Z5095 u106 106),Z1441,Z1441⟩,⟨Z2240,Z6534,Z2240,Z2240⟩,⟨(R u127 Z3257 127),(R (R Z7434 u16 16) u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R (R Z7455 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4231,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),(R (R Z5200 u20 20) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6622,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3574,(R Z7645 u44 44),(R (R Z166 u8 8) u20 20)⟩,⟨Z1039,Z4599,Z1039,Z1039⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6883 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3794,(R Z7798 u44 44),Z406⟩,⟨Z1187,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1187,Z1187⟩,⟨Z1860,Z6014,Z1860,Z1860⟩,⟨(R Z2678 u124 124),(R Z7154 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z560,(R (R (R Z4020 u8 8) u72 72) u103 103),Z560,Z560⟩,⟨Z1362,(R Z4943 u20 20),Z1362,Z1362⟩,⟨Z2067,(R (R Z6326 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u113 Z2921 113),(R Z7336 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u1 Z36 1)⟩,⟨Z929,(R Z4338 u103 103),Z929,Z929⟩,⟨(R u29 Z1505 29),(R Z5240 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R Z6730 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3633,(R Z7696 u64 64),(R u1 Z195 1)⟩,⟨Z1099,(R (R Z4740 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1751,(R Z5551 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2524 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z472,Z3854,(R Z7841 u64 64),Z472⟩,⟨Z1232,(R (R Z4829 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u109 Z1917 109),Z6086,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2764 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z600,Z4070,Z600,Z600⟩,⟨Z1391,(R Z4983 u103 103),Z1391,Z1391⟩,⟨(R Z2158 u44 44),Z6390,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7402 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,Z7489,(R u65 Z68 65)⟩,⟨Z970,Z4402,Z970,Z970⟩,⟨(R u29 Z1556 29),(R Z5286 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z270 u8 8),Z3680,(R Z7734 u44 44),(R Z270 u8 8)⟩,⟨Z1134,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1134,Z1134⟩,⟨Z1800,(R Z5626 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R Z7008 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3899,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1292 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,Z6158,Z1957,Z1957⟩,⟨(R u127 Z2828 127),Z7249,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4134,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1413,Z5064,Z1413,Z1413⟩,⟨Z2222,(R Z6466 u44 44),Z2222,Z2222⟩,⟨(R u60 Z3067 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,(R Z7556 u64 64),(R u65 Z115 65)⟩,⟨Z1023,(R Z4487 u106 106),Z1023,Z1023⟩,⟨(R Z1628 u64 64),(R Z5352 u20 20),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2473,Z6850,Z2473,Z2473⟩⟩,⟨⟨Z315,Z3735,(R Z7765 u64 64),Z315⟩,⟨Z1153,(R (R (R Z4784 u8 8) u20 20) u72 72),Z1153,Z1153⟩,⟨Z1837,(R Z5726 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z539,(R (R Z3994 u8 8) u72 72),Z539,Z539⟩,⟨Z1336,(R (R Z4889 u8 8) u72 72),Z1336,Z1336⟩,⟨Z1984,Z6254,Z1984,Z1984⟩,⟨(R u120 Z2881 120),(R Z7291 u64 64),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4164 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1447,Z5109,Z1447,Z1447⟩,⟨Z2277,Z6550,Z2277,Z2277⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7438 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R (R Z7459 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z905 u20 20),(R Z4265 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1489 93),Z5213,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R (R Z6650 u44 44) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z177,Z3591,(R Z7659 u64 64),Z177⟩,⟨(R u29 Z1044 29),(R Z4627 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6921,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3810,(R Z7807 u64 64),(R u1 Z421 1)⟩,⟨Z1195,(R (R Z4813 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1864,Z6038,Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R Z7169 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z564,(R (R (R Z4024 u8 8) u72 72) u106 106),Z564,Z564⟩,⟨Z1369,Z4954,Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6341 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2934 113),Z7350,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,(R (R Z7475 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z933,Z4350,Z933,Z933⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5250 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2357 109),(R Z6757 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R Z7711 u64 64),(R u65 Z226 65)⟩,⟨Z1107,(R (R (R Z4744 u8 8) u72 72) u106 106),Z1107,Z1107⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,⟨(R u49 Z2528 49),Z6956,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z479,Z3861,Z479,Z479⟩,⟨(R u120 Z1240 120),(R (R Z4833 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1930,(R (R Z6110 u16 16) u80 80),Z1930,Z1930⟩,⟨(R u120 Z2776 120),(R Z7226 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z607,Z4088,Z607,Z607⟩,⟨Z1395,Z5003,Z1395,Z1395⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨(R u60 Z3007 60),(R (R Z7406 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨Z87,Z3488,Z7509,Z87⟩,⟨Z983,(R Z4438 u103 103),Z983,Z983⟩,⟨(R u93 Z1580 93),(R Z5317 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6822 u44 44),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z283,Z3690,(R Z7741 u44 44),Z283⟩,⟨Z1139,(R (R (R Z4768 u8 8) u20 20) u72 72),Z1139,Z1139⟩,⟨Z1815,(R Z5655 u103 103),Z1815,Z1815⟩,⟨Z2575,(R Z7019 u44 44),Z2575,Z2575⟩⟩,⟨⟨Z513,(R (R Z3978 u8 8) u72 72),Z513,Z513⟩,⟨Z1309,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1309,Z1309⟩,⟨Z1966,Z6178,Z1966,Z1966⟩,⟨(R u120 Z2869 120),Z7259,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4142,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1419,(R Z5078 u20 20),Z1419,Z1419⟩,⟨Z2229,Z6486,Z2229,Z2229⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7425 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R Z7587 u64 64),(R u65 Z125 65)⟩,⟨Z1027,(R Z4527 u106 106),Z1027,Z1027⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5365 u20 20) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2483 u80 80),Z6857,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z320,Z3741,Z7771,Z320⟩,⟨Z1160,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1160,Z1160⟩,⟨Z1848,(R Z5790 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2613 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z544,(R (R Z4000 u8 8) u72 72),Z544,Z544⟩,⟨Z1345,Z4922,Z1345,Z1345⟩,⟨Z1996,Z6270,Z1996,Z1996⟩,⟨(R u120 Z2885 120),(R (R Z7297 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4192 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1456,Z5139,Z1456,Z1456⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6566 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u127 Z3300 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R (R Z7463 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z920,Z4313,Z920,Z920⟩,⟨(R u93 Z1494 93),Z5223,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6666,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z187,Z3613,(R Z7668 u44 44),Z187⟩,⟨(R u93 Z1076 93),(R Z4656 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1723,(R Z5473 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2515 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3818,(R Z7820 u44 44),(R u65 Z447 65)⟩,⟨Z1199,(R (R Z4817 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1868,Z6054,Z1868,Z1868⟩,⟨(R u62 Z2742 62),(R (R Z7188 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z573,(R (R Z4029 u8 8) u72 72),Z573,Z573⟩,⟨Z1379,(R Z4959 u106 106),Z1379,Z1379⟩,⟨(R u109 Z2121 109),Z6354,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2952 62),(R (R Z7382 u44 44) u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R (R Z7480 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z954,Z4378,Z954,Z954⟩,⟨(R u93 Z1529 93),(R Z5260 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,(R (R Z6783 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z244,Z3649,(R (R Z7717 u44 44) u64 64),Z244⟩,⟨Z1114,(R (R (R Z4752 u8 8) u20 20) u72 72),Z1114,Z1114⟩,⟨Z1770,Z5603,Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R Z6970 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z491,Z3873,Z491,Z491⟩,⟨Z1254,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1254,Z1254⟩,⟨Z1937,Z6126,Z1937,Z1937⟩,⟨(R (R Z2808 u56 56) u63 63),Z7230,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4095 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1404,(R Z5021 u103 103),Z1404,Z1404⟩,⟨(R Z2211 u44 44),Z6426,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3038 127),(R (R Z7411 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,Z7525,(R u1 Z91 1)⟩,⟨Z988,(R Z4444 u106 106),Z988,Z988⟩,⟨(R u93 Z1590 93),(R Z5330 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6839,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z293,Z3715,(R Z7747 u64 64),Z293⟩,⟨Z1144,(R (R Z4772 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1821,(R Z5673 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z7030 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z524,(R (R Z3983 u8 8) u72 72),Z524,Z524⟩,⟨Z1321,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1321,Z1321⟩,⟨Z1970,Z6202,Z1970,Z1970⟩,⟨(R u120 Z2873 120),Z7267,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4148,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1426 60),Z5090,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2236,Z6502,Z2236,Z2236⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7430 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R Z7611 u64 64),(R u65 Z129 65)⟩,⟨Z1031,(R Z4558 u103 103),Z1031,Z1031⟩,⟨Z1650,(R (R Z5383 u20 20) u106 106),Z1650,Z1650⟩,⟨(R Z2487 u80 80),(R Z6864 u44 44),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z340,Z3760,(R Z7779 u44 44),Z340⟩,⟨Z1170,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1170,Z1170⟩,⟨Z1852,Z5962,Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R Z7106 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z550,(R (R Z4007 u8 8) u72 72),Z550,Z550⟩,⟨Z1353,Z4928,Z1353,Z1353⟩,⟨Z2001,(R (R Z6302 u16 16) u80 80),Z2001,Z2001⟩,⟨(R u120 Z2889 120),(R (R Z7301 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z776,Z4201,Z776,Z776⟩,⟨(R Z1465 u124 124),Z5148,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2297 45),Z6582,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,(R (R Z7447 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4226 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1475 29),(R Z5193 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6606,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R Z163 u8 8),Z3566,(R Z7629 u64 64),(R Z163 u8 8)⟩,⟨Z1036,(R Z4594 u106 106),Z1036,Z1036⟩,⟨(R Z1657 u80 80),(R Z5423 u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2497 49),(R Z6877 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3767,(R Z7795 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1181,(R (R Z4802 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1857,Z5998,Z1857,Z1857⟩,⟨(R u120 Z2666 120),(R Z7144 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z557,(R (R Z4016 u8 8) u72 72),Z557,Z557⟩,⟨Z1358,(R Z4940 u20 20),Z1358,Z1358⟩,⟨Z2041,(R (R Z6318 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u49 Z2895 49),Z7311,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u65 Z31 65)⟩,⟨Z925,Z4322,Z925,Z925⟩,⟨(R u29 Z1502 29),Z5229,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z6690,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3619,(R Z7684 u64 64),(R Z192 u72 72)⟩,⟨Z1091,(R (R Z4737 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1736,Z5515,Z1736,Z1736⟩,⟨(R u113 Z2521 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z466,Z3825,(R (R Z7831 u44 44) u64 64),Z466⟩,⟨Z1228,(R (R Z4826 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u45 Z1886 45),(R Z6074 u44 44),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u62 Z2754 62),(R (R Z7196 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z594,Z4054,Z594,Z594⟩,⟨Z1385,(R Z4971 u103 103),Z1385,Z1385⟩,⟨Z2146,Z6378,Z2146,Z2146⟩,⟨(R u62 Z2965 62),(R (R Z7399 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R (R Z7486 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z967,(R Z4392 u103 103),Z967,Z967⟩,⟨Z1553,(R Z5278 u106 106),Z1553,Z1553⟩,⟨(R u45 Z2395 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z265,Z3675,(R Z7731 u64 64),Z265⟩,⟨Z1131,(R (R Z4757 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1788,(R Z5618 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2553 113),(R Z6994 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z506,Z3878,Z506,Z506⟩,⟨(R u93 Z1281 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z6146,Z1948,Z1948⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7240,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4123,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,Z5060,Z1410,Z1410⟩,⟨Z2218,Z6454,Z2218,Z2218⟩,⟨(R u60 Z3054 60),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,(R Z7547 u44 44),(R u1 Z102 1)⟩,⟨Z1020,Z4470,Z1020,Z1020⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5341 u20 20),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2467,(R Z6847 u64 64),Z2467,Z2467⟩⟩,⟨⟨Z298,Z3722,Z7756,Z298⟩,⟨Z1149,(R (R (R Z4777 u8 8) u72 72) u106 106),Z1149,Z1149⟩,⟨Z1830,(R Z5718 u106 106),Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z7057,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z531,(R (R Z3990 u8 8) u72 72),Z531,Z531⟩,⟨Z1330,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1330,Z1330⟩,⟨Z1975,Z6238,Z1975,Z1975⟩,⟨(R u120 Z2878 120),Z7278,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z724,(R Z4160 u103 103),Z724,Z724⟩,⟨Z1442,Z5106,Z1442,Z1442⟩,⟨Z2241,Z6538,Z2241,Z2241⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7435 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R (R Z7456 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4254 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),(R (R Z5201 u20 20) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R Z6626 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3575,Z7649,(R (R Z167 u8 8) u20 20)⟩,⟨Z1040,Z4603,Z1040,Z1040⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6892,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3795,(R (R Z7802 u44 44) u64 64),(R u1 Z408 1)⟩,⟨Z1190,(R (R (R Z4806 u8 8) u72 72) u106 106),Z1190,Z1190⟩,⟨Z1861,(R Z6026 u64 64),Z1861,Z1861⟩,⟨(R u49 Z2682 49),(R Z7155 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z561,(R (R (R Z4021 u8 8) u72 72) u106 106),Z561,Z561⟩,⟨Z1363,(R (R Z4945 u20 20) u106 106),Z1363,Z1363⟩,⟨(R u120 Z2068 120),(R (R Z6330 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2927 113),Z7343,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u1 Z37 1)⟩,⟨Z930,(R Z4340 u103 103),Z930,Z930⟩,⟨(R u29 Z1506 29),Z5241,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6745,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z3635,Z7702,(R u1 Z207 1)⟩,⟨Z1102,(R (R Z4741 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1754,(R Z5552 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z6951,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z475,Z3856,(R Z7842 u64 64),Z475⟩,⟨(R u120 Z1234 120),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z1920 u103 103),Z6090,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z601,Z4074,Z601,Z601⟩,⟨Z1392,Z4991,Z1392,Z1392⟩,⟨(R Z2159 u44 44),Z6394,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7403 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,Z7497,(R u65 Z69 65)⟩,⟨Z971,Z4422,Z971,Z971⟩,⟨(R u29 Z1564 29),Z5298,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z6801,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3682,Z7735,(R Z273 u8 8)⟩,⟨Z1135,(R (R (R Z4761 u8 8) u72 72) u106 106),Z1135,Z1135⟩,⟨(R Z1812 u103 103),(R Z5632 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),(R Z7009 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3907,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1293 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1961,Z6162,Z1961,Z1961⟩,⟨(R u127 Z2831 127),Z7251,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4136,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,(R Z5066 u106 106),Z1414,Z1414⟩,⟨Z2223,Z6470,Z2223,Z2223⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R Z7565 u64 64),(R u65 Z116 65)⟩,⟨Z1024,(R Z4488 u106 106),Z1024,Z1024⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5353 u20 20),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2475,Z6851,Z2475,Z2475⟩⟩,⟨⟨Z316,Z3737,(R Z7768 u64 64),Z316⟩,⟨Z1154,(R (R (R Z4785 u8 8) u20 20) u72 72),Z1154,Z1154⟩,⟨Z1845,(R Z5733 u106 106),Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z541,(R (R Z3996 u8 8) u72 72),Z541,Z541⟩,⟨Z1337,(R Z4905 u20 20),Z1337,Z1337⟩,⟨Z1987,Z6258,Z1987,Z1987⟩,⟨(R u120 Z2882 120),(R (R Z7293 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4167,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1450,Z5116,Z1450,Z1450⟩,⟨Z2286,Z6554,Z2286,Z2286⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7439 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),(R Z4268 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1490 93),(R Z5214 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6654,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z181,Z3594,Z7664,Z181⟩,⟨(R u29 Z1056 29),(R Z4628 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5458,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6929,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R Z7816 u64 64),(R u65 Z434 65)⟩,⟨Z1196,(R (R Z4814 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1865,(R (R Z6042 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2719 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z565,(R (R Z4025 u8 8) u72 72),Z565,Z565⟩,⟨Z1370,Z4955,Z1370,Z1370⟩,⟨(R u45 Z2084 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2942 u125 125),Z7372,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R (R Z7476 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z934,Z4369,Z934,Z934⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5251 u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2359 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R Z7712 u44 44),(R u65 Z227 65)⟩,⟨Z1108,(R (R Z4745 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1762 u106 106),Z5599,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2529 49),(R Z6958 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z483,Z3864,Z483,Z483⟩,⟨(R u120 Z1242 120),(R (R Z4838 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,⟨Z2779,Z7227,Z2779,Z2779⟩⟩,⟨⟨Z611,(R Z4091 u103 103),Z611,Z611⟩,⟨Z1396,(R Z5004 u103 103),Z1396,Z1396⟩,⟨Z2204,Z6414,Z2204,Z2204⟩,⟨(R u60 Z3009 60),(R (R Z7408 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7519,Z88⟩,⟨Z984,(R Z4439 u103 103),Z984,Z984⟩,⟨(R u93 Z1581 93),(R Z5318 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6826,Z2435,Z2435⟩⟩,⟨⟨Z290,Z3691,Z7742,Z290⟩,⟨Z1140,(R (R Z4769 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1817 u103 103),Z5658,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z7021 u44 44) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z518,(R (R Z3979 u8 8) u72 72),Z518,Z518⟩,⟨Z1310,(R (R Z4862 u8 8) u72 72),Z1310,Z1310⟩,⟨Z1967,Z6182,Z1967,Z1967⟩,⟨(R u120 Z2870 120),(R Z7264 u64 64),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z695 u16 16),Z4143,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1420 60),(R Z5079 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,(R Z6490 u64 64),Z2230,Z2230⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7426 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R Z7596 u64 64),(R u65 Z126 65)⟩,⟨Z1028,Z4530,Z1028,Z1028⟩,⟨Z1637,(R Z5368 u20 20),Z1637,Z1637⟩,⟨(R Z2484 u80 80),Z6858,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z321 u8 8),Z3756,Z7773,(R Z321 u8 8)⟩,⟨Z1165,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1165,Z1165⟩,⟨Z1849,(R Z5797 u106 106),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z545,(R (R Z4002 u8 8) u72 72),Z545,Z545⟩,⟨Z1347,Z4925,Z1347,Z1347⟩,⟨Z1998,Z6278,Z1998,Z1998⟩,⟨(R u120 Z2886 120),(R (R Z7298 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4194,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1462 u124 124),(R Z5140 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6570,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u120 Z3310 120),(R (R Z7444 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R (R Z7464 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z921,Z4314,Z921,Z921⟩,⟨(R u93 Z1496 93),Z5224,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R Z6670 u64 64),Z2329,Z2329⟩⟩,⟨⟨(R Z188 u72 72),Z3614,(R Z7669 u44 44),(R Z188 u72 72)⟩,⟨(R u93 Z1077 93),(R (R Z4733 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1725,(R (R Z5481 u103 103) u106 106),Z1725,Z1725⟩,⟨(R u113 Z2516 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z455,Z3820,(R Z7821 u44 44),Z455⟩,⟨Z1201,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1201,Z1201⟩,⟨Z1869,Z6058,Z1869,Z1869⟩,⟨(R u62 Z2743 62),(R (R Z7189 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z579,(R (R Z4030 u8 8) u72 72),Z579,Z579⟩,⟨Z1380,Z4966,Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z6358,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2953 62),Z7383,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R (R Z7481 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z957 u20 20),Z4384,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1531 93),(R Z5261 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z247,Z3651,Z7720,Z247⟩,⟨Z1119,(R (R Z4753 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1773,Z5608,Z1773,Z1773⟩,⟨(R u113 Z2549 113),(R Z6975 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,⟨(R u29 Z1255 29),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,Z6130,Z1940,Z1940⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7231 u44 44),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z615,(R Z4096 u106 106),Z615,Z615⟩,⟨Z1406,(R Z5022 u106 106),Z1406,Z1406⟩,⟨(R Z2212 u44 44),Z6430,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3042 127),(R (R Z7412 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R Z7530 u64 64),(R u1 Z92 1)⟩,⟨Z1016,Z4446,Z1016,Z1016⟩,⟨(R u93 Z1591 93),(R Z5331 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6840,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z3716,(R Z7748 u44 44),(R Z294 u72 72)⟩,⟨Z1145,(R (R Z4773 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1822,(R (R Z5680 u103 103) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z7041,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z525,(R (R Z3984 u8 8) u72 72),Z525,Z525⟩,⟨Z1322,(R (R Z4870 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1971,(R Z6206 u44 44),Z1971,Z1971⟩,⟨(R u120 Z2874 120),Z7269,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z719 u80 80),Z4151,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1429 60),Z5091,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2237,Z6514,Z2237,Z2237⟩,⟨(R u127 Z3242 127),(R (R Z7431 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R Z7613 u44 44),(R u65 Z130 65)⟩,⟨Z1032,(R Z4559 u103 103),Z1032,Z1032⟩,⟨(R Z1653 u80 80),(R (R (R Z5390 u20 20) u103 103) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2490 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z343,Z3762,(R (R Z7781 u44 44) u64 64),Z343⟩,⟨Z1172,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1172,Z1172⟩,⟨Z1853,(R (R Z5970 u16 16) u80 80),Z1853,Z1853⟩,⟨Z2628,(R Z7111 u44 44),Z2628,Z2628⟩⟩,⟨⟨Z551,(R (R Z4008 u8 8) u72 72),Z551,Z551⟩,⟨Z1354,(R Z4929 u103 103),Z1354,Z1354⟩,⟨Z2030,(R (R Z6309 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u120 Z2890 120),(R (R Z7302 u16 16) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z830,Z4202,Z830,Z830⟩,⟨(R u29 Z1468 29),(R Z5158 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z6586,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,(R (R Z7448 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R (R Z7453 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4227 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1477 29),(R Z5194 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6614,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3570,(R Z7636 u44 44),(R (R Z164 u8 8) u20 20)⟩,⟨Z1037,(R Z4595 u106 106),Z1037,Z1037⟩,⟨(R Z1658 u80 80),Z5432,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2505 49),(R Z6880 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3773,(R Z7796 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1184,(R (R Z4803 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1858,Z6006,Z1858,Z1858⟩,⟨(R u120 Z2667 120),(R Z7151 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z558,(R (R (R Z4018 u8 8) u72 72) u103 103),Z558,Z558⟩,⟨Z1359,(R Z4941 u20 20),Z1359,Z1359⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R (R Z6321 u16 16) u44 44) u80 80),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u49 Z2902 49),(R Z7313 u44 44),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u65 Z34 65)⟩,⟨Z926,Z4334,Z926,Z926⟩,⟨(R u29 Z1503 29),Z5238,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6694,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3620,(R Z7686 u64 64),(R Z193 u72 72)⟩,⟨Z1095,(R (R Z4738 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1737,(R Z5525 u106 106),Z1737,Z1737⟩,⟨Z2522,(R (R Z6943 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z470,Z3830,(R (R Z7832 u44 44) u64 64),Z470⟩,⟨Z1229,(R (R Z4827 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u109 Z1905 109),Z6078,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),(R (R Z7197 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z595,Z4062,Z595,Z595⟩,⟨Z1388,Z4979,Z1388,Z1388⟩,⟨Z2156,Z6382,Z2156,Z2156⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7400 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z968,(R Z4396 u106 106),Z968,Z968⟩,⟨(R u29 Z1554 29),Z5279,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z267,Z3677,(R Z7732 u64 64),Z267⟩,⟨Z1132,(R (R Z4758 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1789,Z5619,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6996,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3879,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1286 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,Z6150,Z1951,Z1951⟩,⟨(R u120 Z2820 120),Z7242,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4126 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,Z5061,Z1411,Z1411⟩,⟨Z2219,Z6458,Z2219,Z2219⟩,⟨(R u60 Z3056 60),(R (R Z7417 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R (R Z7551 u44 44) u64 64),(R u1 Z103 1)⟩,⟨Z1021,Z4478,Z1021,Z1021⟩,⟨Z1606,(R Z5343 u20 20),Z1606,Z1606⟩,⟨Z2469,Z6848,Z2469,Z2469⟩⟩,⟨⟨(R Z299 u72 72),Z3724,(R Z7758 u64 64),(R Z299 u72 72)⟩,⟨Z1151,(R (R Z4778 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1831,Z5719,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z534,(R (R Z3991 u8 8) u72 72),Z534,Z534⟩,⟨Z1333,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1333,Z1333⟩,⟨Z1976,Z6242,Z1976,Z1976⟩,⟨(R u120 Z2879 120),Z7280,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z741,(R Z4162 u106 106),Z741,Z741⟩,⟨Z1444,(R Z5107 u103 103),Z1444,Z1444⟩,⟨Z2273,(R Z6542 u44 44),Z2273,Z2273⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7436 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R (R Z7457 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z883,(R Z4256 u20 20),Z883,Z883⟩,⟨(R u93 Z1486 93),Z5210,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R Z6630 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z175,Z3579,(R Z7651 u64 64),Z175⟩,⟨Z1041,(R (R Z4624 u103 103) u106 106),Z1041,Z1041⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5455,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6896,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3799,Z7803,(R u1 Z414 1)⟩,⟨Z1192,(R (R Z4807 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1862,Z6030,Z1862,Z1862⟩,⟨(R u113 Z2708 113),(R (R Z7157 u44 44) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z562,(R (R (R Z4022 u8 8) u72 72) u106 106),Z562,Z562⟩,⟨Z1365,(R Z4946 u20 20),Z1365,Z1365⟩,⟨(R u120 Z2070 120),(R (R Z6334 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2928 113),Z7344,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z931,(R Z4342 u106 106),Z931,Z931⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5247,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2338 45),(R Z6747 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z218,Z3637,(R Z7704 u64 64),Z218⟩,⟨Z1105,(R (R Z4742 u8 8) u72 72),Z1105,Z1105⟩,⟨(R Z1759 u106 106),(R (R Z5559 u103 103) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2526 49),(R Z6952 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z477,Z3858,(R Z7852 u64 64),Z477⟩,⟨(R u120 Z1236 120),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨(R u120 Z2772 120),Z7209,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z605,Z4078,Z605,Z605⟩,⟨Z1393,(R Z4995 u106 106),Z1393,Z1393⟩,⟨(R Z2160 u44 44),(R Z6398 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7404 u16 16) u44 44) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R Z7500 u64 64),(R u65 Z70 65)⟩,⟨Z972,Z4426,Z972,Z972⟩,⟨(R u29 Z1565 29),(R Z5313 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6813,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z281,Z3684,Z7738,Z281⟩,⟨Z1137,(R (R Z4762 u8 8) u72 72),Z1137,Z1137⟩,⟨(R Z1813 u103 103),(R Z5633 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),(R Z7016 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z3974 u8 8) u72 72),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1304,(R (R Z4859 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1962,(R Z6166 u64 64),Z1962,Z1962⟩,⟨(R u120 Z2867 120),(R Z7256 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4138,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1416,Z5067,Z1416,Z1416⟩,⟨Z2224,Z6474,Z2224,Z2224⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7423 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R Z7571 u44 44),(R u65 Z117 65)⟩,⟨Z1025,Z4514,Z1025,Z1025⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5355 u20 20) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2478,(R Z6855 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z317,Z3738,(R Z7769 u44 44),Z317⟩,⟨Z1155,(R (R (R Z4786 u8 8) u20 20) u72 72),Z1155,Z1155⟩,⟨Z1846,(R Z5754 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2605 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z542,(R (R Z3998 u8 8) u72 72),Z542,Z542⟩,⟨Z1341,Z4911,Z1341,Z1341⟩,⟨Z1990,Z6262,Z1990,Z1990⟩,⟨(R u120 Z2883 120),(R (R Z7295 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4170,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1451,Z5118,Z1451,Z1451⟩,⟨(R (R Z2289 u106 106) u124 124),Z6558,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R (R Z7441 u16 16) u80 80),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R (R (R Z7461 u16 16) u44 44) u80 80),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),(R Z4275 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1491 93),(R Z5215 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6658,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z182,Z3595,(R Z7666 u64 64),Z182⟩,⟨Z1065,(R Z4651 u106 106),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R Z7817 u64 64),(R u65 Z441 65)⟩,⟨Z1197,(R (R Z4815 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1866,Z6046,Z1866,Z1866⟩,⟨(R Z2731 u125 125),Z7182,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z567,(R (R Z4027 u8 8) u72 72),Z567,Z567⟩,⟨Z1374,Z4957,Z1374,Z1374⟩,⟨(R u45 Z2090 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2946,(R Z7376 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R (R Z7477 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z936,Z4370,Z936,Z936⟩,⟨(R u93 Z1527 93),Z5253,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z6774,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,(R Z7715 u44 44),(R u65 Z232 65)⟩,⟨Z1111,(R (R Z4746 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1763 u106 106),(R Z5600 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2530 49),Z6962,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,⟨(R u120 Z1245 120),(R (R Z4839 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1934,Z6118,Z1934,Z1934⟩,⟨(R Z2785 u126 126),Z7228,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4092 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1401,(R Z5005 u106 106),Z1401,Z1401⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨(R Z3025 u63 63),(R (R Z7409 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z7522,(R u1 Z89 1)⟩,⟨Z985,(R Z4442 u106 106),Z985,Z985⟩,⟨(R u93 Z1582 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6836,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z291,Z3708,Z7743,Z291⟩,⟨Z1142,(R (R Z4770 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1818,(R Z5664 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z7022,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z519,(R (R Z3980 u8 8) u72 72),Z519,Z519⟩,⟨Z1317,(R (R Z4863 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1968,Z6194,Z1968,Z1968⟩,⟨(R u120 Z2871 120),(R Z7265 u44 44),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z696,Z4146,Z696,Z696⟩,⟨(R u60 Z1423 60),Z5088,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2232,Z6494,Z2232,Z2232⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7427 u16 16) u44 44) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,(R Z7604 u64 64),(R u65 Z127 65)⟩,⟨Z1029,Z4553,Z1029,Z1029⟩,⟨Z1639,(R Z5373 u20 20),Z1639,Z1639⟩,⟨(R Z2485 u80 80),(R Z6862 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z323 u8 8),Z3758,(R Z7775 u64 64),(R Z323 u8 8)⟩,⟨Z1167,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z1167,Z1167⟩,⟨Z1850,Z5954,Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z7082,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z546,(R (R Z4004 u8 8) u72 72),Z546,Z546⟩,⟨Z1348,Z4926,Z1348,Z1348⟩,⟨Z1999,(R (R Z6294 u16 16) u80 80),Z1999,Z1999⟩,⟨(R u120 Z2887 120),(R (R Z7299 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4196,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1463 u124 124),(R Z5141 u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2293 u124 124),(R Z6574 u44 44),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3317,(R (R Z7445 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3366,(R (R Z7465 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z922,Z4316,Z922,Z922⟩,⟨(R (R u93 Z1499 93) u125 125),Z5226,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2330 45),Z6674,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3615,(R (R Z7672 u44 44) u64 64),(R Z189 u72 72)⟩,⟨(R u93 Z1082 93),(R (R Z4734 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1733,(R Z5482 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2518 113),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z459,Z3821,(R (R Z7822 u44 44) u64 64),Z459⟩,⟨Z1203,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1203,Z1203⟩,⟨Z1870,Z6062,Z1870,Z1870⟩,⟨Z2744,(R (R Z7190 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4031 u8 8) u72 72),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1381,Z4967,Z1381,Z1381⟩,⟨(R u109 Z2128 109),Z6362,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7387 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),Z4386,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1532 93),(R Z5269 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2384 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z255,Z3671,(R Z7722 u64 64),Z255⟩,⟨Z1122,(R (R Z4754 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1782,(R Z5609 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z6979,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,⟨(R u29 Z1266 29),(R (R Z4843 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1943,Z6134,Z1943,Z1943⟩,⟨(R Z2810 u56 56),Z7232,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z616 u80 80),Z4098,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1407,(R Z5030 u103 103),Z1407,Z1407⟩,⟨(R Z2213 u44 44),Z6434,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3043 127),(R (R Z7413 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3498,(R Z7532 u44 44),(R u1 Z99 1)⟩,⟨Z1017,Z4447,Z1017,Z1017⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5332 u20 20) u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6841 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z295 u72 72),Z3718,(R Z7749 u44 44),(R Z295 u72 72)⟩,⟨Z1146,(R (R Z4774 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1824,Z5693,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z7047,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z528,(R (R (R Z3986 u8 8) u20 20) u72 72),Z528,Z528⟩,⟨Z1323,(R (R Z4871 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨(R u120 Z2875 120),(R Z7271 u64 64),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R Z720 u80 80),Z4155,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1432 60),Z5092,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2238,Z6518,Z2238,Z2238⟩,⟨(R u127 Z3244 127),(R (R Z7432 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z139,Z3555,(R Z7614 u44 44),Z139⟩,⟨Z1033,(R Z4560 u103 103),Z1033,Z1033⟩,⟨Z1654,(R (R Z5391 u20 20) u103 103),Z1654,Z1654⟩,⟨(R u49 Z2491 49),Z6869,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3763,Z7782,(R Z347 u72 72)⟩,⟨Z1175,(R (R Z4799 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1854,Z5974,Z1854,Z1854⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7117 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z554,(R (R Z4012 u8 8) u72 72),Z554,Z554⟩,⟨Z1355,(R Z4930 u106 106),Z1355,Z1355⟩,⟨Z2031,(R (R Z6310 u16 16) u80 80),Z2031,Z2031⟩,⟨(R u120 Z2891 120),(R (R Z7305 u16 16) u80 80),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4206,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1469 29),Z5159,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z6590,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3321,(R (R Z7449 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3333,(R (R (R Z7454 u16 16) u44 44) u80 80),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4228 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5199 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),Z6618,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3572,Z7640,(R Z165 u20 20)⟩,⟨Z1038,(R Z4596 u106 106),Z1038,Z1038⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5434,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6882 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3793,(R Z7797 u44 44),(R Z352 u103 103)⟩,⟨Z1186,(R (R Z4804 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1859,Z6010,Z1859,Z1859⟩,⟨(R u120 Z2673 120),(R Z7153 u44 44),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z559,(R (R (R Z4019 u8 8) u72 72) u103 103),Z559,Z559⟩,⟨Z1360,(R Z4942 u20 20),Z1360,Z1360⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R (R Z6322 u16 16) u44 44) u80 80),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R Z2916 u61 61),Z7314,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨Z35,Z3382,(R (R (R Z7470 u16 16) u44 44) u80 80),Z35⟩,⟨Z927,Z4336,Z927,Z927⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5239 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6726,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z194,Z3632,Z7694,Z194⟩,⟨Z1096,(R (R Z4739 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1750,Z5533,Z1750,Z1750⟩,⟨(R u49 Z2523 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z471,Z3841,(R Z7836 u64 64),Z471⟩,⟨(R u120 Z1231 120),(R (R Z4828 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z1906 109),Z6082,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2763 120),(R (R Z7199 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,⟨Z1390,Z4980,Z1390,Z1390⟩,⟨(R Z2157 u44 44),Z6386,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7401 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z969,Z4398,Z969,Z969⟩,⟨(R u29 Z1555 29),(R (R Z5285 u103 103) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3679,Z7733,(R Z268 u8 8)⟩,⟨Z1133,(R (R Z4759 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1791,(R (R Z5625 u103 103) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2555 113),(R Z7000 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z508 u106 106),Z3881,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1287 93),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,Z6154,Z1956,Z1956⟩,⟨(R u127 (R u120 Z2822 120) 127),Z7248,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4130,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1412,Z5062,Z1412,Z1412⟩,⟨Z2220,Z6462,Z2220,Z2220⟩,⟨(R u60 Z3061 60),(R (R Z7420 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,Z7552,(R u1 Z104 1)⟩,⟨Z1022,(R Z4486 u106 106),Z1022,Z1022⟩,⟨(R Z1627 u16 16),(R Z5347 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2472,(R Z6849 u44 44),Z2472,Z2472⟩⟩,⟨⟨Z300,Z3733,(R Z7762 u64 64),Z300⟩,⟨Z1152,(R (R Z4779 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1834,(R (R Z5725 u103 103) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z536,(R (R Z3992 u8 8) u72 72),Z536,Z536⟩,⟨Z1335,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1335,Z1335⟩,⟨Z1983,Z6246,Z1983,Z1983⟩,⟨(R u120 Z2880 120),(R Z7282 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4163 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1445,(R Z5108 u106 106),Z1445,Z1445⟩,⟨Z2275,Z6546,Z2275,Z2275⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R (R Z7458 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),(R Z4262 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1487 93),Z5211,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R Z6638 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z176,Z3589,(R Z7653 u44 44),Z176⟩,⟨Z1042,(R Z4626 u103 103),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6900 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3800,Z7805,(R u1 Z420 1)⟩,⟨Z1193,(R (R Z4808 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1863,Z6034,Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R Z7162 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z563,(R (R (R Z4023 u8 8) u72 72) u106 106),Z563,Z563⟩,⟨Z1368,Z4952,Z1368,Z1368⟩,⟨(R u120 Z2073 120),(R (R Z6338 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2933 113),Z7345,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,(R (R Z7474 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z932,(R Z4344 u106 106),Z932,Z932⟩,⟨(R u29 Z1508 29),Z5249,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6749 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,Z7709,(R u65 Z221 65)⟩,⟨Z1106,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1106,Z1106⟩,⟨(R Z1760 u106 106),Z5587,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2527 49),Z6954,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z478,Z3860,Z478,Z478⟩,⟨Z1238,(R (R Z4832 u8 8) u72 72),Z1238,Z1238⟩,⟨Z1925,Z6106,Z1925,Z1925⟩,⟨(R u120 Z2773 120),Z7221,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z606,Z4080,Z606,Z606⟩,⟨Z1394,Z4997,Z1394,Z1394⟩,⟨(R Z2162 u44 44),Z6402,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2999,(R (R Z7405 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R Z7505 u44 44),(R u65 Z71 65)⟩,⟨Z979,Z4428,Z979,Z979⟩,⟨(R u29 Z1567 29),(R Z5314 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R Z6817 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3689,(R Z7740 u64 64),Z282⟩,⟨Z1138,(R (R Z4763 u8 8) u72 72),Z1138,Z1138⟩,⟨(R Z1814 u103 103),Z5654,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2574,(R Z7017 u44 44),Z2574,Z2574⟩⟩,⟨⟨Z512,(R (R Z3976 u8 8) u72 72),Z512,Z512⟩,⟨Z1307,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1307,Z1307⟩,⟨Z1963,Z6170,Z1963,Z1963⟩,⟨(R u120 Z2868 120),Z7257,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,⟨(R u60 Z1417 60),(R Z5074 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2225,Z6478,Z2225,Z2225⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7424 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R Z7577 u64 64),(R u65 Z118 65)⟩,⟨Z1026,(R Z4522 u103 103),Z1026,Z1026⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5363 u20 20),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2482,(R Z6856 u44 44),Z2482,Z2482⟩⟩,⟨⟨Z319,Z3739,Z7770,Z319⟩,⟨Z1158,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1158,Z1158⟩,⟨Z1847,(R Z5762 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z543,(R (R Z3999 u8 8) u72 72),Z543,Z543⟩,⟨Z1344,(R Z4921 u20 20),Z1344,Z1344⟩,⟨Z1995,(R Z6266 u44 44),Z1995,Z1995⟩,⟨(R u120 Z2884 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z750,Z4171,Z750,Z750⟩,⟨Z1453,(R Z5119 u103 103),Z1453,Z1453⟩,⟨(R Z2290 u106 106),Z6562,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R (R Z7442 u16 16) u80 80),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,(R (R Z7462 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z908,(R Z4280 u20 20),Z908,Z908⟩,⟨(R u93 Z1493 93),Z5216,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6662,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z183,Z3596,(R Z7667 u44 44),Z183⟩,⟨(R u93 Z1070 93),(R Z4655 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1712,(R Z5465 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2514 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R Z7818 u44 44),(R u65 Z446 65)⟩,⟨Z1198,(R (R Z4816 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1867,Z6050,Z1867,Z1867⟩,⟨Z2734,Z7185,Z2734,Z2734⟩⟩,⟨⟨Z568,(R (R Z4028 u8 8) u72 72),Z568,Z568⟩,⟨Z1377,(R Z4958 u103 103),Z1377,Z1377⟩,⟨(R u45 Z2095 45),Z6350,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7378 u44 44),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z953,Z4374,Z953,Z953⟩,⟨(R u93 Z1528 93),Z5259,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z6782 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R Z7716 u44 44),(R u65 Z233 65)⟩,⟨Z1113,(R (R Z4751 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1765,Z5602,Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6966,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z488,Z3868,Z488,Z488⟩,⟨(R Z1248 u72 72),(R (R Z4840 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1936,Z6122,Z1936,Z1936⟩,⟨Z2787,Z7229,Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),(R Z4094 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1402,(R Z5013 u103 103),Z1402,Z1402⟩,⟨(R Z2210 u44 44),(R Z6422 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3037 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3493,(R Z7524 u44 44),(R u1 Z90 1)⟩,⟨Z986,(R Z4443 u106 106),Z986,Z986⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5321 u20 20),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6838 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z292,Z3710,Z7745,Z292⟩,⟨Z1143,(R (R Z4771 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1819,(R Z5672 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2578 49),(R Z7026 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z522,(R (R Z3982 u8 8) u72 72),Z522,Z522⟩,⟨Z1318,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1318,Z1318⟩,⟨Z1969,Z6198,Z1969,Z1969⟩,⟨(R u120 Z2872 120),Z7266,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z714,Z4147,Z714,Z714⟩,⟨Z1425,Z5089,Z1425,Z1425⟩,⟨Z2235,Z6498,Z2235,Z2235⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7429 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,Z7607,(R u65 Z128 65)⟩,⟨Z1030,Z4556,Z1030,Z1030⟩,⟨Z1645,(R (R Z5375 u20 20) u106 106),Z1645,Z1645⟩,⟨(R Z2486 u80 80),(R Z6863 u44 44),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z325 u8 8),Z3759,(R Z7776 u44 44),(R Z325 u8 8)⟩,⟨Z1169,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u106 106),Z1169,Z1169⟩,⟨Z1851,Z5958,Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R Z7100 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z548,(R (R Z4006 u8 8) u72 72),Z548,Z548⟩,⟨Z1349,Z4927,Z1349,Z1349⟩,⟨Z2000,(R (R Z6298 u16 16) u80 80),Z2000,Z2000⟩,⟨(R u120 Z2888 120),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4198,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1464 u124 124),Z5142,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6578,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3318,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3372,(R (R Z7466 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z923,Z4318,Z923,Z923⟩,⟨Z1500,(R Z5227 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6682,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3616,(R Z7677 u64 64),(R Z190 u72 72)⟩,⟨(R u93 Z1083 93),(R (R (R Z4735 u8 8) u20 20) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1734,Z5512,Z1734,Z1734⟩,⟨(R u113 Z2519 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z460,Z3823,(R (R Z7826 u44 44) u64 64),Z460⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4820 u8 8) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u45 Z1873 45),Z6066,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u62 Z2751 62),(R (R Z7191 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4032 u8 8) u72 72),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1383,Z4969,Z1383,Z1383⟩,⟨(R Z2133 u106 106),Z6366,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7397 u64 64),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,(R (R Z7484 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),Z4388,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1534 93),(R Z5270 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z256,Z3672,(R Z7726 u64 64),Z256⟩,⟨Z1124,(R (R Z4755 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1783,(R Z5610 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2551 113),(R Z6981 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z499,Z3876,Z499,Z499⟩,⟨(R u29 Z1267 29),(R (R Z4844 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1945,Z6138,Z1945,Z1945⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7235,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R Z617 u80 80),Z4099,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1408,Z5042,Z1408,Z1408⟩,⟨(R Z2214 u44 44),Z6438,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3044 127),(R (R Z7414 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z7533,(R u1 Z100 1)⟩,⟨Z1018,Z4450,Z1018,Z1018⟩,⟨(R u93 Z1593 93),(R (R Z5333 u20 20) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6842,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),Z3719,(R Z7751 u44 44),(R Z296 u72 72)⟩,⟨Z1147,(R (R Z4775 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1825,Z5712,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R Z7052 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z529,(R (R (R Z3988 u8 8) u20 20) u72 72),Z529,Z529⟩,⟨Z1327,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z1327,Z1327⟩,⟨Z1973,Z6218,Z1973,Z1973⟩,⟨(R u120 Z2876 120),(R Z7272 u44 44),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4158 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1440,Z5093,Z1440,Z1440⟩,⟨Z2239,(R Z6530 u64 64),Z2239,Z2239⟩,⟨(R u127 Z3255 127),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z141,Z3560,Z7618,Z141⟩,⟨Z1034,Z4567,Z1034,Z1034⟩,⟨(R Z1655 u80 80),Z5419,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2494 49),(R Z6873 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3764,Z7784,(R (R Z348 u72 72) u103 103)⟩,⟨Z1179,(R (R Z4800 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1855,Z5990,Z1855,Z1855⟩,⟨(R u120 Z2660 120),Z7125,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z555,(R (R Z4014 u8 8) u72 72),Z555,Z555⟩,⟨Z1356,Z4932,Z1356,Z1356⟩,⟨Z2032,(R (R Z6313 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u120 Z2892 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4210,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1471 29),(R (R Z5165 u103 103) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),(R Z6598 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3323,(R (R Z7450 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32669 ok32669)
