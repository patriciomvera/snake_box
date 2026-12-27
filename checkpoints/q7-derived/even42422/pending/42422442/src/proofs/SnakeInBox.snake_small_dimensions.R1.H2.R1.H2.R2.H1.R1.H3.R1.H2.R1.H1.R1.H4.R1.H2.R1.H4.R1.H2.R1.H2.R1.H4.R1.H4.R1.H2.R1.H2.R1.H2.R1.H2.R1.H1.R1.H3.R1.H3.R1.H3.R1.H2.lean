import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s22451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963870386285101110) (lf 57349) (lf 57349)) (node (lf 91277957943849737030778894) (lf 137998239399950) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327403610181) (lf 1107966880113098772) (lf 64327403610181) (lf 64327403610181)) (lf 1024123)) (node (node (lf 9597722763) (lf 123157516566568) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 1130512370469748792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925349) (lf 7969822198936891752496) (lf 1925349) (lf 1925349)) (lf 3178821)) (node (node (lf 14429642899) (lf 7896125293534955274286) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 5534689829625983565832) (lf 1581247) (lf 1581247)) (lf 1080992019110461640) (lf 94568940011564)) (node (node (lf 31338833174565) (lf 123158724771912) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 9003056017858387312648) (lf 44535120437257) (lf 44535120437257)) (lf 141303419363565) (lf 131954281570416))) (node (node (node (lf 1597587) (lf 109961632776264) (lf 1597587) (lf 1597587)) (node (lf 3288719401) (lf 1130533258775068692) (lf 3288719401) (lf 3288719401)) (node (lf 119311441649815) (lf 1153012775078117412) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544365527102)) (node (node (lf 918820095354028164) (lf 1080976068271767592) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651826838) (lf 1130538759554515012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852597349) (lf 8781695110963702595632) (lf 7852597349) (lf 7852597349)) (lf 3375445)) (node (node (lf 466965) (lf 900818887158333492) (lf 466965) (lf 466965)) (node (lf 9445602264933595545776) (lf 7969732104954111623176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68727060930605) (lf 12886237224)) (node (node (lf 57728186064937) (lf 15033401428) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906181) (lf 8707529812508821061644) (lf 128107668906181) (lf 128107668906181)) (lf 16577880275) (lf 10939760724))) (node (node (node (lf 11074183301) (lf 131956428996720) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 137999715794980) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509769) (lf 8560181053094384680996) (lf 123709622509769) (lf 123709622509769)) (lf 3187075)) (node (node (lf 401423) (lf 7527082324569524437036) (lf 401423) (lf 401423)) (node (lf 499763) (lf 1044953869060997208) (lf 499763) (lf 499763)) (node (lf 16443547845) (lf 9003074058645175894072) (lf 16443547845) (lf 16443547845)) (lf 3244397)) (node (node (lf 1556630) (lf 1144019870683217974) (lf 1556630) (lf 1556630)) (node (lf 97926681115941660810297348) (lf 792708306576998408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1080994217999302828) (lf 819749701120606252)) (node (node (lf 90673421238059478307651596) (lf 1130500272620437512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 9002983962463372509196) (lf 44535388872717) (lf 44535388872717)) (lf 8523800691) (lf 112160655638568))) (node (node (node (lf 11208351879) (lf 123156979630120) (lf 11208351879) (lf 11208351879)) (node (lf 134702859493557) (lf 1130534359494672422) (lf 134702859493557) (lf 134702859493557)) (node (lf 137453719142602) (lf 9076590809066900946982) (lf 137453719142602) (lf 137453719142602)) (lf 3506473)) (node (node (lf 12013723795) (lf 1008923975818592300) (lf 12013723795) (lf 12013723795)) (node (lf 1126004373065187498) (lf 1130538762373087342) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15638257863) (lf 140751984590928) (lf 15638257863) (lf 15638257863)) (lf 3473785)) (node (node (lf 1026919682631049378) (lf 1080976073640771660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503794375) (lf 882780299124572168) (lf 15503794375) (lf 15503794375)) (lf 9372026984762366017710) (lf 95668451377198)) (node (node (lf 8707709976289488486564) (lf 1130500272888872972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040681615) (lf 8560036929110215540756) (lf 16040681615) (lf 16040681615)) (lf 1144050110474928310) (lf 1144008873822109740)))) (node (node (node (node (lf 1138821) (lf 109964048957512) (lf 1138821) (lf 1138821)) (node (lf 131403519221903) (lf 1130534357884059662) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632900) (lf 1153055654958497812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056427)) (node (node (lf 13624270987) (lf 15033958440) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 1130533261190987832) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 1153029268558086192) (lf 1925351) (lf 1925351)) (lf 3162439)) (node (node (lf 118209782145159) (lf 1080959575597416494) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 666607517010395144) (lf 17114325175) (lf 17114325175)) (lf 7449976939) (lf 112161126056012)) (node (node (lf 26940786663433) (lf 123158993207372) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333810761) (lf 9076861008551869251592) (lf 57730333810761) (lf 57730333810761)) (lf 141303419363505) (lf 918844286085726280))) (node (node (node (lf 4630585349) (lf 123158993797196) (lf 4630585349) (lf 4630585349)) (node (lf 7583703085) (lf 1130493676490096662) (lf 7583703085) (lf 7583703085)) (node (lf 1108004270019068102) (lf 792723699739787300) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1153061709118619838)) (node (node (lf 1171471) (lf 131948912214056) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 1130533262130511942) (lf 3825655861) (lf 3825655861)) (node (lf 7315693637) (lf 9003074054247129382960) (lf 7315693637) (lf 7315693637)) (lf 3424599)) (node (node (lf 729097) (lf 123157382594612) (lf 729097) (lf 729097)) (node (lf 1153027620096901296) (lf 6494001586253917896712) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 110016382146554406048989228) (lf 112155286634531)) (node (node (lf 1400875) (lf 1144037465016746070) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258756) (lf 6789149493632830849036) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 68727329415253) (lf 15033720956))) (node (node (node (lf 2617319431) (lf 783720896249823272) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 1130534359360454692) (lf 1482805) (lf 1482805)) (node (lf 15034163400) (lf 1071946878650286116) (lf 15034163400) (lf 15034163400)) (lf 3449251)) (node (node (lf 3288440841) (lf 7527091331768779194412) (lf 3288440841) (lf 3288440841)) (node (lf 417835) (lf 1130537661385048152) (lf 417835) (lf 417835)) (node (lf 1892455) (lf 7969885260326791331908) (lf 1892455) (lf 1892455)) (lf 3309935)) (node (node (lf 319523) (lf 918834387863830582) (lf 319523) (lf 319523)) (node (lf 125907571875973) (lf 8781442887394336833544) (lf 125907571875973) (lf 125907571875973)) (lf 110621361578709332567834670) (lf 123156846370860)) (node (node (lf 95119232770189) (lf 137997836746760) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 1153055654421626892) (lf 130305886871749) (lf 130305886871749)) (lf 8523800631) (lf 10469998632))) (node (node (node (lf 13356032135) (lf 105565196288040) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 1130504673351368752) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305037) (lf 8560118003799113007142) (lf 15101305037) (lf 15101305037)) (lf 3408175)) (node (node (lf 5704425491) (lf 9372026947921477763116) (lf 5704425491) (lf 5704425491)) (node (lf 12953559221) (lf 140754334695542) (lf 12953559221) (lf 12953559221)) (node (lf 16040911015) (lf 1099008059235991632) (lf 16040911015) (lf 16040911015)) (lf 3391869)) (node (node (lf 30239724216359) (lf 12885917780) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 7969885227341442498568) (lf 44535120453701) (lf 44535120453701)) (lf 62129856946225) (lf 1080962877555081268)) (node (node (lf 8707709976289488437388) (lf 137998105182220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15973564558) (lf 8560081965106489327636) (lf 15973564558) (lf 15973564558)) (lf 7986913337) (lf 963865988238589998)))) (node (node (node (node (lf 1138823) (lf 15033958556) (lf 1138823) (lf 1138823)) (node (lf 7010555477762724118670) (lf 1130494775867523092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 1153018271696814102) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050138345532)) (node (node (lf 95118293049483) (lf 109956800512040) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107859607) (lf 140754334187576) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990891) (lf 1062946276331094064) (lf 1990891) (lf 1990891)) (lf 3293511)) (node (node (lf 3825393685) (lf 1144037462332391470) (lf 3825393685) (lf 3825393685)) (node (lf 106115691389105) (lf 9002677715489687502856) (lf 106115691389105) (lf 106115691389105)) (lf 16040943819) (lf 15033983132)) (node (node (lf 57727112241161) (lf 1080987069562355788) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 6493893502061884063756) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 141303419314353) (lf 109964250021960))) (node (node (node (lf 4630814725) (lf 117658213859412) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607919) (lf 1130533258909286422) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777753) (lf 8781442902787499622436) (lf 1777753) (lf 1777753)) (lf 141304358904001)) (node (node (lf 11745222791) (lf 1144031961552699432) (lf 11745222791) (lf 11745222791)) (node (lf 466997) (lf 140754334302278) (lf 466997) (lf 466997)) (node (lf 6778560549) (lf 9076897059339120836656) (lf 6778560549) (lf 6778560549)) (lf 3162467)) (node (node (lf 121506572181645) (lf 1080962874937835572) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 7969741112153366380552) (lf 1630403) (lf 1630403)) (lf 132507057823949) (lf 15033720872)) (node (node (lf 15772000427) (lf 1144046255204171888) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258696) (lf 7969786150348663422988) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 68727329169461) (lf 131954482577520))) (node (node (node (lf 2617434119) (lf 918828887084204072) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 1130500274633703462) (lf 64324987297813) (lf 64324987297813)) (node (lf 778315) (lf 8560262117887677497380) (lf 778315) (lf 778315)) (lf 3277079)) (node (node (lf 5436219405) (lf 123158188621868) (lf 5436219405) (lf 5436219405)) (node (lf 1548459) (lf 1130534363923857512) (lf 1548459) (lf 1548459)) (node (lf 7047274535) (lf 1107993268392165444) (lf 7047274535) (lf 7047274535)) (lf 3441009)) (node (node (lf 1466531) (lf 1144037462869262390) (lf 1466531) (lf 1466531)) (node (lf 1026930679425286276) (lf 7231952413996934955016) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175194343) (lf 107213927448620)) (node (node (lf 130304007577765) (lf 1130534357481406472) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 828740402130911246) (lf 121509793800333) (lf 121509793800333)) (lf 69826975031351) (lf 105564660269100))) (node (node (node (lf 4899282953) (lf 963869282075574312) (lf 4899282953) (lf 4899282953)) (node (lf 9002857884217955877012) (lf 1130522265537675312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 141302345474265) (lf 1044926379995037734) (lf 141302345474265) (lf 141302345474265)) (lf 3375413)) (node (node (lf 85771907383428) (lf 900825490267897902) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685058205) (lf 6789032397843495747592) (lf 12685058205) (lf 12685058205)) (node (lf 1908841) (lf 8781713156148537688168) (lf 1908841) (lf 1908841)) (lf 3539325)) (node (node (lf 88859811120682653817520134) (lf 1144031965982212182) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 1044909887320621064) (lf 48933703852103) (lf 48933703852103)) (lf 62129722695761) (lf 1080963977066709046)) (node (node (lf 61026184060943) (lf 1130534357749841932) (lf 61026184060943) (lf 61026184060943)) (node (lf 7583965261) (lf 1153018271562596372) (lf 7583965261) (lf 7583965261)) (lf 7852597337) (lf 918833290499686452)))) (node (node (node (node (lf 1204363) (lf 109961632448584) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 1130512368053829652) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 747687703466000420) (lf 119311441748167) (lf 119311441748167)) (lf 69826975227967)) (node (node (lf 112710479093893) (lf 1144024264971190312) (lf 112710479093893) (lf 112710479093893)) (node (lf 7010591510958326464662) (lf 1130531062973005892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990819) (lf 8560262124484747264048) (lf 1990819) (lf 1990819)) (lf 3391821)) (node (node (lf 729111) (lf 963875885453852724) (lf 729111) (lf 729111)) (node (lf 141300197728441) (lf 6493992579054663139336) (lf 141300197728441) (lf 141300197728441)) (lf 68727060930667) (lf 13087506556)) (node (node (lf 31338833158153) (lf 1144026463994871884) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 7231790286609372577804) (lf 110514274869385) (lf 110514274869385)) (lf 7986913395) (lf 112163273277516))) (node (node (node (lf 13221568645) (lf 123159664885846) (lf 13221568645) (lf 13221568645)) (node (lf 1080969475564880044) (lf 1130500274499485732) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5973385289) (lf 828752496758816804) (lf 5973385289) (lf 5973385289)) (lf 141304291786944)) (node (node (lf 5435940877) (lf 1144046255204073512) (lf 5435940877) (lf 5435940877)) (node (lf 12416630964) (lf 138004682096720) (lf 12416630964) (lf 12416630964)) (node (lf 15638241445) (lf 9002902921859335503928) (lf 15638241445) (lf 15638241445)) (lf 3178857)) (node (node (lf 120958896808076) (lf 963875885588070454) (lf 120958896808076) (lf 120958896808076)) (node (lf 46734412161093) (lf 1153012773199069192) (lf 46734412161093) (lf 46734412161093)) (lf 1080994218402152652) (lf 10939760680)) (node (node (lf 59926672416805) (lf 1130484879457419272) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 828739302619283468) (lf 13758980235) (lf 13758980235)) (lf 134706416615604) (lf 98966515908648))) (node (node (node (lf 10134560903) (lf 105564793585704) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 137999850012710) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056413) (lf 792724799251415078) (lf 2056413) (lf 2056413)) (lf 3162407)) (node (node (lf 663601) (lf 1008918478260371500) (lf 663601) (lf 663601)) (node (lf 2056383) (lf 1130534364192292972) (lf 2056383) (lf 2056383)) (node (lf 7986798631) (lf 1044943972181082182) (lf 7986798631) (lf 7986798631)) (lf 3375481)) (node (node (lf 88255274414894044026257412) (lf 109964048695368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 8707691939896383438856) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 17114718443) (lf 918829992434565166)) (node (node (lf 130304812884133) (lf 1130481581190922252) (lf 130304812884133) (lf 130304812884133)) (node (lf 990904631520952460) (lf 6493992585651732906004) (lf 990904631520952460) (lf 990904631520952460)) (lf 1144050111280365782) (lf 963864888726962220))) (node (node (node (lf 109960357789828) (lf 105565330522152) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424767508503) (lf 1130537658700693552) (lf 65424767508503) (lf 65424767508503)) (node (lf 17181712600) (lf 8707908129171172032550) (lf 17181712600) (lf 17181712600)) (lf 3424567)) (node (node (lf 1237015) (lf 7527172397661583638574) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 8707493781512778776584) (lf 8523341879) (lf 8523341879)) (lf 108807456308923179341512744) (lf 3473791)) (node (node (lf 1035923583015338118) (lf 139650862661756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 8560262102494514708488) (lf 48933166964745) (lf 48933166964745)) (lf 13577312605488510992432) (lf 12886237268)) (node (node (lf 91277957943850287122169894) (lf 1130500273023090702) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309215443) (lf 891794095449096212) (lf 16309215443) (lf 16309215443)) (lf 1693418338862694456) (lf 98966516498484))))) (node (node (node (node (node (lf 548871) (lf 123157517402166) (lf 548871) (lf 548871)) (node (lf 97318524510351) (lf 1130522263255973902) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 9002983966861419020308) (lf 48933972254741) (lf 48933972254741)) (lf 1040507)) (node (node (lf 11476770955) (lf 1144014369366392872) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 138001057972280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 8560118009296671146032) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 12282159239) (lf 1008918478394589230) (lf 12282159239) (lf 12282159239)) (node (lf 17114341567) (lf 6493920521460625080328) (lf 17114341567) (lf 17114341567)) (lf 128108541542600) (lf 98966986522676)) (node (node (lf 22542605918217) (lf 109959484964936) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 9076842994153359736840) (lf 57730333745221) (lf 57730333745221)) (lf 132507192107185) (lf 12886237308))) (node (node (node (lf 7158066364012550996100) (lf 1144024266984898632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688745) (lf 1130537656821645332) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415255) (lf 6789194542823244169252) (lf 135804250415255) (lf 135804250415255)) (lf 141304358953199)) (node (node (lf 918828891447050372) (lf 112158508154920) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653868811560468630) (lf 140754334285892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 9003056039848619868208) (lf 7047258181) (lf 7047258181)) (lf 3391829)) (node (node (lf 729109) (lf 1008918478797242420) (lf 729109) (lf 729109)) (node (lf 1153027620231151800) (lf 8560027915313891016712) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 62129722466349) (lf 109955994943523)) (node (node (lf 57727649128457) (lf 139653010145364) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502109321) (lf 6493992581253686394892) (lf 119310502109321) (lf 119310502109321)) (lf 9224480056519836713138) (lf 123159665205334))) (node (node (node (lf 13221666949) (lf 15033663612) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 1130522264732368932) (lf 12148170899) (lf 12148170899)) (node (lf 123159866687688) (lf 972867685371740196) (lf 123159866687688) (lf 123159866687688)) (lf 3195139)) (node (node (lf 663567) (lf 1008905284120641580) (lf 663567) (lf 663567)) (node (lf 499755) (lf 1130531064315183192) (lf 499755) (lf 499755)) (node (lf 16443547813) (lf 9003083065844430651448) (lf 16443547813) (lf 16443547813)) (lf 3309933)) (node (node (lf 1556622) (lf 900819989354315830) (lf 1556622) (lf 1556622)) (node (lf 97926681115943859833552900) (lf 7969786148149640167432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1957999) (lf 105564660326444)) (node (node (lf 97318390292645) (lf 1130504670667014152) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 9003074034455920082956) (lf 59928820162573) (lf 59928820162573)) (lf 7986896983) (lf 10469670952))) (node (node (node (lf 13355835527) (lf 1080959575597105192) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 1130537658029604902) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 1153018272770555942) (lf 1810525) (lf 1810525)) (lf 3375405)) (node (node (lf 14161207443) (lf 1080987067414872108) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 140754334629998) (lf 4094074925) (lf 4094074925)) (node (lf 15638257831) (lf 1062977062656868432) (lf 15638257831) (lf 15638257831)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 112163071950924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 7969876220142187741192) (lf 127008023060679) (lf 127008023060679)) (lf 1974385) (lf 105565197197364)) (node (node (lf 8707655931444491223180) (lf 1130504670935449612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040648847) (lf 9002758786880050085908) (lf 16040648847) (lf 16040648847)) (lf 9372058511608756486326) (lf 105564794486830)))) (node (node (node (node (lf 1204357) (lf 112163072213068) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 1130537656418992142) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400632852) (lf 1153056754470141972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347548)) (node (node (lf 909820592747806859) (lf 12885917736) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015777091751) (lf 1130534360702631992) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990887) (lf 1153030368069730352) (lf 1990887) (lf 1990887)) (lf 3211591)) (node (node (lf 963870385950048390) (lf 1008923975952810030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564847) (lf 7969660047360073564168) (lf 1564847) (lf 1564847)) (lf 7449960491) (lf 112163273539660)) (node (node (lf 57727649128487) (lf 1080976068271833164) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852041) (lf 1153051256106614792) (lf 48933703852041) (lf 48933703852041)) (lf 141303419347177) (lf 918844288233209928))) (node (node (node (lf 2483134469) (lf 1080976071224852556) (lf 2483134469) (lf 2483134469)) (node (lf 7583703081) (lf 1130500273559961622) (lf 7583703081) (lf 7583703081)) (node (lf 972895731106496662) (lf 7969786163542802956324) (lf 972895731106496662) (lf 972895731106496662)) (lf 1153061709118554302)) (node (node (lf 11745222795) (lf 8322187304) (lf 11745222795) (lf 11745222795)) (node (lf 3825655849) (lf 1130534361642156102) (lf 3825655849) (lf 3825655849)) (node (lf 7315693605) (lf 1153051258790969392) (lf 7315693605) (lf 7315693605)) (lf 3490135)) (node (node (lf 729145) (lf 1008923976355463220) (lf 729145) (lf 729145)) (node (lf 565315) (lf 6789149491433807593480) (lf 565315) (lf 565315)) (lf 132507057873101) (lf 112163272884264)) (node (node (lf 3154485291) (lf 131956428734576) (lf 3154485291) (lf 3154485291)) (node (lf 972888033719779464) (lf 7969741114352389636108) (lf 972888033719779464) (lf 972888033719779464)) (lf 8389566549) (lf 15033983100))) (node (node (node (lf 4764803079) (lf 819749693805658152) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 1130537657895387172) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 1098968476817162276) (lf 778333) (lf 778333)) (lf 3482023)) (node (node (lf 5435924489) (lf 1008906383632285740) (lf 5435924489) (lf 5435924489)) (node (lf 94905178124558540946620442) (lf 1130538760896692312) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7449944167) (lf 8560181070686570725444) (lf 7449944167) (lf 7449944167)) (lf 3342703)) (node (node (lf 1351843) (lf 1008923976489680950) (lf 1351843) (lf 1351843)) (node (lf 125907840311429) (lf 9002803816279254106120) (lf 125907840311429) (lf 125907840311429)) (lf 13503521126143666995246) (lf 123158389948460)) (node (node (lf 130303739125925) (lf 1130522262853320712) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 6493992582353198022670) (lf 112713566560397) (lf 112713566560397)) (lf 7986667575) (lf 783720903631814700))) (node (node (node (lf 1122313) (lf 900818886352863272) (lf 1122313) (lf 1122313)) (node (lf 6936804533563976614036) (lf 1130511270421233712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101304989) (lf 8707691956389057855526) (lf 15101304989) (lf 15101304989)) (lf 3440943)) (node (node (lf 5704687637) (lf 1144008871808827436) (lf 5704687637) (lf 5704687637)) (node (lf 12953559213) (lf 6051162634893771505672) (lf 12953559213) (lf 12953559213)) (node (lf 16577781959) (lf 1108015258624950352) (lf 16577781959) (lf 16577781959)) (lf 3416479)) (node (node (lf 30239724199943) (lf 123159665180758) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964805) (lf 8560181037701221892104) (lf 48933166964805) (lf 48933166964805)) (lf 62129856913489) (lf 98966986260532)) (node (node (lf 1433647) (lf 1130522263121756172) (lf 1433647) (lf 1433647)) (node (lf 15973531790) (lf 8707655917696434176020) (lf 15973531790) (lf 15973531790)) (lf 7986815065) (lf 123156980531246)))) (node (node (node (node (lf 1204359) (lf 131954281513072) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651750) (lf 1130500273425743892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254295) (lf 6494001601647080685604) (lf 65426915254295) (lf 65426915254295)) (lf 114852565098911132447113276)) (node (node (lf 112710479093899) (lf 963880277192015912) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669479) (lf 1130512371275055172) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925315) (lf 1071953475720052784) (lf 1925315) (lf 1925315)) (lf 3342663)) (node (node (lf 5972877333) (lf 864791196093300788) (lf 5972877333) (lf 5972877333)) (node (lf 141300197744825) (lf 6789077433839769534472) (lf 141300197744825) (lf 141300197744825)) (lf 16040943787) (lf 131952335356016)) (node (node (lf 31339370061861) (lf 123158993535052) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485861384) (lf 639588118269378572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1085498367919587504) (lf 112155823800355))) (node (node (node (lf 9463472261) (lf 15033663572) (lf 9463472261) (lf 9463472261)) (node (lf 132504104607917) (lf 1130534358420930582) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973401685) (lf 9002803831672416895012) (lf 5973401685) (lf 5973401685)) (lf 141304358772929)) (node (node (lf 1171591) (lf 131956428636200) (lf 1171591) (lf 1171591)) (node (lf 466985) (lf 138003205521488) (lf 466985) (lf 466985)) (node (lf 15906709733) (lf 1153056756349190192) (lf 15906709733) (lf 15906709733)) (lf 3195235)) (node (node (lf 103364630315148) (lf 900825490804768822) (lf 103364630315148) (lf 103364630315148)) (node (lf 1663171) (lf 8560036922513145774088) (lf 1663171) (lf 1663171)) (lf 132507057823917) (lf 15033983016)) (node (node (lf 8633859947400709554314) (lf 137997836312584) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 8707655913298387664908) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16443654372) (lf 139648916504700))) (node (node (node (lf 4764917767) (lf 123156845396008) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 1130504672680280102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778267) (lf 9003056033251550101540) (lf 778267) (lf 778267)) (lf 3178789)) (node (node (lf 401417) (lf 7527172396562072010796) (lf 401417) (lf 401417)) (node (lf 2056381) (lf 1130537662458789992) (lf 2056381) (lf 2056381)) (node (lf 7449927751) (lf 8560262135479863541828) (lf 7449927751) (lf 7449927751)) (lf 3457393)) (node (node (lf 29140078370853) (lf 918844288031883336) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878448541828) (lf 828737103596027912) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507192058031) (lf 1144008874291871788)) (node (node (lf 103915728511117) (lf 1130537656016338952) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1107963581578215438) (lf 130305886822541) (lf 130305886822541)) (lf 140204310421687) (lf 900814493943660588))) (node (node (node (lf 9195012228) (lf 123157382332456) (lf 9195012228) (lf 9195012228)) (node (lf 1499191) (lf 1130531061630828592) (lf 1499191) (lf 1499191)) (node (lf 140752589652184) (lf 140748629082150) (lf 140752589652184) (lf 140752589652184)) (lf 3391797)) (node (node (lf 98966516703378) (lf 963875885051199534) (lf 98966516703378) (lf 98966516703378)) (node (lf 12684992669) (lf 7231754255613330292744) (lf 12684992669) (lf 12684992669)) (node (lf 7584161865) (lf 9003074085033454960744) (lf 7584161865) (lf 7584161865)) (lf 3359103)) (node (node (lf 88859811120685952352403462) (lf 131956429291632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 1062924286098538504) (lf 57729796874311) (lf 57729796874311)) (lf 62129722695729) (lf 109964049014856)) (node (node (lf 61026049810471) (lf 1130537656284774412) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965257) (lf 7969822183543728963604) (lf 7583965257) (lf 7583965257)) (lf 7852597305) (lf 98966516170804)))) (node (node (node (node (lf 1335435) (lf 963880281889751112) (lf 1335435) (lf 1335435)) (node (lf 26941189365801) (lf 137998642053140) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804250415315) (lf 7969741127546529169444) (lf 135804250415315) (lf 135804250415315)) (lf 14093884496544902529118)) (node (node (lf 112711552835717) (lf 112155823800360) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925158) (lf 1130533261996294212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 9002983982254581809200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178833)) (node (node (lf 3825393673) (lf 123158188687412) (lf 3825393673) (lf 3825393673)) (node (lf 141300197728433) (lf 6789140484234552836104) (lf 141300197728433) (lf 141300197728433)) (lf 68726792478797) (lf 94568939094056)) (node (node (lf 57728185999397) (lf 123159664312404) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906183) (lf 7305577262904345001996) (lf 128107668906183) (lf 128107668906183)) (lf 16577896691) (lf 1144026466477916236))) (node (node (node (lf 10000375941) (lf 1080981568782991446) (lf 10000375941) (lf 10000375941)) (node (lf 131954281685166) (lf 1130504672546062372) (lf 131954281685166) (lf 131954281685166)) (node (lf 5973385289) (lf 8560118002699601379364) (lf 5973385289) (lf 5973385289)) (lf 141304291655872)) (node (node (lf 122889) (lf 139646433460264) (lf 122889) (lf 122889)) (node (lf 12886417590) (lf 138005084799056) (lf 12886417590) (lf 12886417590)) (node (lf 16443613413) (lf 1062950674377605176) (lf 16443613413) (lf 16443613413)) (lf 3211625)) (node (node (lf 990895282651824268) (lf 123158188703798) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681115943860034904130) (lf 6789194527430081380360) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1080994218402152620) (lf 13087244328)) (node (node (lf 59926672416781) (lf 1130485978969063432) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663115) (lf 8707691942095406694412) (lf 1663115) (lf 1663115)) (lf 134706416615604) (lf 100066027552808))) (node (node (node (lf 11208302727) (lf 900815587817930792) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 1130522264866586662) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728715) (lf 7969786164642314584102) (lf 1728715) (lf 1728715)) (lf 3211559)) (node (node (lf 1204243) (lf 8855355984270085161004) (lf 1204243) (lf 1204243)) (node (lf 1466539) (lf 1130537662727225452) (lf 1466539) (lf 1466539)) (node (lf 6912794663) (lf 8560262136579375169606) (lf 6912794663) (lf 6912794663)) (lf 3408249)) (node (node (lf 99517413499013) (lf 1144024269400817736) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 9002839845076273135624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943791) (lf 123156980588590)) (node (node (lf 130303739076749) (lf 1130484879725854732) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 738671708118220820) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1144050111280365750) (lf 123156846313516))) (node (node (node (lf 13422895238) (lf 900819985864507432) (lf 13422895238) (lf 13422895238)) (node (lf 65425170161703) (lf 1130538758212337712) (lf 65425170161703) (lf 65425170161703)) (node (lf 876645) (lf 9003056034351061729318) (lf 876645) (lf 876645)) (lf 3473719)) (node (node (lf 5838921751) (lf 900815588623450158) (lf 5838921751) (lf 5838921751)) (node (lf 8523341871) (lf 9076428662987640897544) (lf 8523341871) (lf 8523341871)) (lf 132506789404873) (lf 3506559)) (node (node (lf 1035927981061849222) (lf 918844280784126024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 9002983960264349253640) (lf 57729259986953) (lf 57729259986953)) (lf 13577312605488510795824) (lf 117660630409302)) (node (node (lf 91277957880799342247591950) (lf 1130504671069667342) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430134419) (lf 8560181044298291658772) (lf 14430134419) (lf 14430134419)) (lf 1693418338057388088) (lf 105565331357750))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080963976596946998) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 1130531059349127182) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327403610133) (lf 9003056024455457079316) (lf 64327403610133) (lf 64327403610133)) (lf 2089211)) (node (node (lf 13624254603) (lf 109964048269352) (lf 13624254603) (lf 13624254603)) (node (lf 93696104703966975552176150) (lf 1130522266074546232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1876163) (lf 9002839867066505691184) (lf 1876163) (lf 1876163)) (lf 3227973)) (node (node (lf 14429642887) (lf 8855355985369596788782) (lf 14429642887) (lf 14429642887)) (node (lf 12819292335) (lf 6789068426640514777096) (lf 12819292335) (lf 12819292335)) (lf 131957033582792) (lf 12886237340)) (node (node (lf 57727112241189) (lf 1080973870054113352) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 1153049057083326472) (lf 48933166948361) (lf 48933166948361)) (lf 141303419363561) (lf 139650862964862))) (node (node (node (lf 1089541) (lf 112160655704140) (lf 1089541) (lf 1089541)) (node (lf 7583703087) (lf 1130538756333289492) (lf 7583703087) (lf 7583703087)) (node (lf 118211661586583) (lf 7231916400593078714404) (lf 118211661586583) (lf 118211661586583)) (lf 141304358887615)) (node (node (lf 918828892453707914) (lf 1144026463994478632) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515577) (lf 138001997496390) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 1153049059767681072) (lf 7047258149) (lf 7047258149)) (lf 3424597)) (node (node (lf 5972860937) (lf 8855355988668131672116) (lf 5972860937) (lf 5972860937)) (node (lf 1153027620231151792) (lf 9002749773083725561864) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 68726792233005) (lf 109962102112296)) (node (node (lf 57728185999369) (lf 1080987070233444438) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 738667310071709708) (lf 128106595131529) (lf 128106595131529)) (lf 2007157) (lf 131956429054064))) (node (node (node (lf 13221798021) (lf 139653010391166) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 1130531060825522212) (lf 16308936883) (lf 16308936883)) (node (lf 15034163414) (lf 1044925280483409956) (lf 15034163414) (lf 15034163414)) (lf 3318163)) (node (node (lf 5436219407) (lf 8855247897879028072492) (lf 5436219407) (lf 5436219407)) (node (lf 516147) (lf 1130533263338471512) (lf 516147) (lf 516147)) (node (lf 15369543845) (lf 1153055657374416952) (lf 15369543845) (lf 15369543845)) (lf 3162479)) (node (node (lf 12751913102) (lf 9371846809433940754486) (lf 12751913102) (lf 12751913102)) (node (lf 125907840344261) (lf 8560081958509419560968) (lf 125907840344261) (lf 125907840344261)) (lf 69826572574767) (lf 918828892922937388)) (node (node (lf 97318390292621) (lf 1130511267736879112) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 9076861010750892507148) (lf 59928551661581) (lf 59928551661581)) (lf 7986896951) (lf 15033663528))) (node (node (node (lf 11208417415) (lf 95665833492520) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025317) (lf 1130538757541249062) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369941) (lf 7231952430489609371686) (lf 8389369941) (lf 8389369941)) (lf 3457325)) (node (node (lf 945853788350218387) (lf 123156846051372) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8389107765) (lf 1130538762775740532) (lf 8389107765) (lf 8389107765)) (node (lf 16577847527) (lf 1071984262045827152) (lf 16577847527) (lf 16577847527)) (lf 3219847)) (node (node (lf 1026919682161262724) (lf 117660629778516) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 8560172030501967134728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129856946281) (lf 98966985932852)) (node (node (lf 8707709976289488486540) (lf 1130511268005314572) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15973564614) (lf 6789194534027151147028) (lf 15973564614) (lf 15973564614)) (lf 7986913385) (lf 900815593455288366)))) (node (node (node (node (lf 1335429) (lf 12886179924) (lf 1335429) (lf 1335429)) (node (lf 131403384971407) (lf 140754333843470) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 6493992586751244533782) (lf 1761367) (lf 1761367)) (lf 14020088513050675347516)) (node (node (lf 1155085) (lf 139650862661672) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 1130537659237564472) (lf 105015777091735) (lf 105015777091735)) (node (lf 1892547) (lf 972874282441506864) (lf 1892547) (lf 1892547)) (lf 3227975)) (node (node (lf 188437) (lf 1080987067549089838) (lf 188437) (lf 188437)) (node (lf 17114325167) (lf 8559955857719852957704) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 13087506516)) (node (node (lf 31338833174537) (lf 112158508220492) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 9076897037348888281096) (lf 57729796874249) (lf 57729796874249)) (lf 132507057856689) (lf 109964249694280))) (node (node (node (lf 4630618117) (lf 112160656031820) (lf 4630618117) (lf 4630618117)) (node (lf 106114751783085) (lf 1130522263792844822) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108004270019068054) (lf 8560081973902582349860) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1148555360443678910)) (node (node (lf 1171595) (lf 123159664312360) (lf 1171595) (lf 1171595)) (node (lf 3825655849) (lf 1130537660177088582) (lf 3825655849) (lf 3825655849)) (node (lf 7852564549) (lf 9003083061446384140336) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 5973155849) (lf 1080987067951743028) (lf 5973155849) (lf 5973155849)) (node (lf 581699) (lf 7305658325498614562824) (lf 581699) (lf 581699)) (lf 132507057873069) (lf 10939433000)) (node (node (lf 11745468587) (lf 1144046261780856944) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 1153012773467504652) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8389566517) (lf 139653010710654))) (node (node (node (lf 2617368583) (lf 105564659351592) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 1130538757407031332) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 1107975676206120996) (lf 761939) (lf 761939)) (lf 3547567)) (node (node (lf 401421) (lf 900825490133680172) (lf 401421) (lf 401421)) (node (lf 1564861) (lf 140754334449752) (lf 1564861) (lf 1564861)) (node (lf 7986815079) (lf 972885277557784644) (lf 7986815079) (lf 7986815079)) (lf 3375473)) (node (node (lf 1368227) (lf 1080987068085960758) (lf 1368227) (lf 1368227)) (node (lf 918844288368394372) (lf 9076590792574226530312) (lf 918844288368394372) (lf 918844288368394372)) (lf 16175194347) (lf 1080971124496269356)) (node (node (lf 130303739125901) (lf 1130531058946473992) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 738668409583337486) (lf 130305886871693) (lf 130305886871693)) (lf 69826975260727) (lf 810742501396086828))) (node (node (node (lf 335881) (lf 918833285130780712) (lf 335881) (lf 335881)) (node (lf 9002857885867424759972) (lf 1130512369932877872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832738461) (lf 9002839861568947552294) (lf 14832738461) (lf 14832738461)) (lf 3457327)) (node (node (lf 99516339626131) (lf 1008905284254859310) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559197) (lf 6124949611188743929864) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 140753863868496) (lf 16577781927) (lf 16577781927)) (lf 3441021)) (node (node (lf 88859811120685952419553314) (lf 1080981571198910550) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 9076689871766028861448) (lf 57729259987013) (lf 57729259987013)) (lf 62129856913457) (lf 105565331415094)) (node (node (lf 26941189316623) (lf 1130531059214909452) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855441318030) (lf 9002803822876323872788) (lf 130855441318030) (lf 130855441318030)) (lf 7986815033) (lf 105565197140020)))) (node (node (node (node (lf 1335431) (lf 12886179964) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651726) (lf 1130504671472320532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426780905495) (lf 6789149506826970382372) (lf 65426780905495) (lf 65426780905495)) (lf 2089087)) (node (node (lf 112711552835723) (lf 1080973869248479272) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669463) (lf 138001863278660) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925283) (lf 1107982273275887664) (lf 1925283) (lf 1925283)) (lf 3457353)) (node (node (lf 188425) (lf 900825490670551092) (lf 188425) (lf 188425)) (node (lf 141300197744817) (lf 7969669054559328321544) (lf 141300197744817) (lf 141300197744817)) (lf 9224444023324234301610) (lf 131954482839664)) (node (node (lf 26940786647049) (lf 1144037464345657420) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125765) (lf 6051198665889813790732) (lf 119310502125765) (lf 119310502125765)) (lf 1153054011731837104) (lf 123158994116684))) (node (node (node (lf 10000343173) (lf 131951865233492) (lf 10000343173) (lf 10000343173)) (node (lf 105564995961004) (lf 140754333909014) (lf 105564995961004) (lf 105564995961004)) (node (lf 5973401685) (lf 9076590807967389319204) (lf 5973401685) (lf 5973401685)) (lf 141303419248833)) (node (node (lf 1433743) (lf 15033401384) (lf 1433743) (lf 1433743)) (node (lf 106115288719541) (lf 138004279394384) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443580645) (lf 882806687403638840) (lf 16443580645) (lf 16443580645)) (lf 3309923)) (node (node (lf 120956816359564) (lf 918839889314283574) (lf 120956816359564) (lf 120956816359564)) (node (lf 1728707) (lf 8707610875103090622472) (lf 1728707) (lf 1728707)) (lf 132507057627309) (lf 131952334995496)) (node (node (lf 1417261) (lf 1130480481410842632) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 9002803818478277361676) (lf 1679563) (lf 1679563)) (lf 134706416615604) (lf 94568469332008))) (node (node (node (lf 4765048839) (lf 1080958476085461032) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 1130511269750145062) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 1153049058962374692) (lf 1810643) (lf 1810643)) (lf 3195173)) (node (node (lf 663561) (lf 900814489111822380) (lf 663561) (lf 663561)) (node (lf 1564851) (lf 1130538761970434152) (lf 1564851) (lf 1564851)) (node (lf 7449927719) (lf 1153055658179723332) (lf 7449927719) (lf 7449927719)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 123158725656648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 7969822176946659196936) (lf 1630279) (lf 1630279)) (lf 17114734831) (lf 819750800632234030)) (node (node (lf 130304812916909) (lf 1130538755527983112) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629901) (lf 9076861011850404134926) (lf 130306960629901) (lf 130306960629901)) (lf 140204310323383) (lf 918828892453175340))) (node (node (node (lf 109960357789828) (lf 98964368425000) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772698647) (lf 1130533260654116912) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101296856) (lf 8560262118987189125158) (lf 15101296856) (lf 15101296856)) (lf 3424565)) (node (node (lf 98966046916740) (lf 123158188638254) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 630578719991365640) (lf 1564735) (lf 1564735)) (node (lf 7584161833) (lf 1153055660864077932) (lf 7584161833) (lf 7584161833)) (lf 3383707)) (node (node (lf 819750800901554310) (lf 15033958524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 1107960283043332104) (lf 44535120453641) (lf 44535120453641)) (lf 62129722499121) (lf 109964250579016)) (node (node (lf 61026049777679) (lf 140754333827084) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271052884082760) (lf 8707691946493453205524) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 7852466233) (lf 123157383184436)))) (node (node (node (node (lf 1597579) (lf 123158725361736) (lf 1597579) (lf 1597579)) (node (lf 3288719405) (lf 1130522263658627092) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748119) (lf 8560036937906308562980) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902529086)) (node (node (lf 112711552966797) (lf 963882476215304232) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925142) (lf 1130534361507938372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 1153040263674527792) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 5972877321) (lf 1080969475765698612) (lf 5972877321) (lf 5972877321)) (node (lf 141300197695665) (lf 7305649318299359805448) (lf 141300197695665) (lf 141300197695665)) (lf 68726792478765) (lf 95668450738216)) (node (node (lf 57727112224777) (lf 1080981565829988436) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 666609716033650700) (lf 119310502125705) (lf 119310502125705)) (lf 16443662547) (lf 15033983060))) (node (node (node (lf 11074117765) (lf 117658214170710) (lf 11074117765) (lf 11074117765)) (node (lf 131954281685164) (lf 1130511269615927332) (lf 131954281685164) (lf 131954281685164)) (node (lf 729173) (lf 882795692287361060) (lf 729173) (lf 729173)) (lf 1157564758318907584)) (node (node (lf 3288457225) (lf 864786797509853228) (lf 3288457225) (lf 3288457225)) (node (lf 12886417588) (lf 138005219033168) (lf 12886417588) (lf 12886417588)) (node (lf 15906676933) (lf 9002983986652628320312) (lf 15906676933) (lf 15906676933)) (lf 3309929)) (node (node (lf 12751913102) (lf 1080969475899916342) (lf 12751913102) (lf 12751913102)) (node (lf 97926090784102505085681668) (lf 7231916385199915925512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1080994218401956012) (lf 139648916504616)) (node (node (lf 59926403915789) (lf 1130493675550572552) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 972854491232206860) (lf 1679437) (lf 1679437)) (lf 16443539636) (lf 12886179880))) (node (node (node (lf 13355786375) (lf 918829986595848232) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447589) (lf 1130531060959739942) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056403) (lf 8560081975002093977638) (lf 2056403) (lf 2056403)) (lf 3309863)) (node (node (lf 10134659219) (lf 9371864818334892130348) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 140754334613612) (lf 2056371) (lf 2056371)) (node (lf 16040927463) (lf 1044953867785797712) (lf 16040927463) (lf 16040927463)) (lf 3424633)) (node (node (lf 125906229502117) (lf 963882483328925772) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 9076626821371245559816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040911023) (lf 123158389964846)) (node (node (lf 130304812884109) (lf 1130493675819008012) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097464460) (lf 8560027921910960783380) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1144050111280234678) (lf 1080958479038808108))) (node (node (node (lf 13422895236) (lf 918834384642424872) (lf 13422895236) (lf 13422895236)) (node (lf 65424633159703) (lf 140754334122032) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 1153049059096592422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035)) (node (node (lf 10256777044238822162438) (lf 8855337970971087274030) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953575607) (lf 1152998479547695112) (lf 12953575607) (lf 12953575607)) (lf 1080992019110461640) (lf 13086556195)) (node (node (lf 8486322024707295297670) (lf 8855355999663247949896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 1153040260990173192) (lf 48933703852101) (lf 48933703852101)) (lf 13577312604388730732592) (lf 15033958563)) (node (node (lf 91277957943850287122169870) (lf 1130511268139532302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309182611) (lf 1044916484390387732) (lf 16309182611) (lf 16309182611)) (lf 1693417238545760312) (lf 900819991501799478))))) (node (node (node (node (node (lf 1106053) (lf 1144014371380248630) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 1130533258372415502) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135043605) (lf 1153049057888632852) (lf 64327135043605) (lf 64327135043605)) (lf 2056435)) (node (node (lf 11476787339) (lf 112163071557672) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 1130531062167699512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876131) (lf 1153022671488221232) (lf 1876131) (lf 1876131)) (lf 3293509)) (node (node (lf 14429905047) (lf 123156979941422) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 7305577260705321746440) (lf 1564855) (lf 1564855)) (lf 131957033566408) (lf 13087801500)) (node (node (lf 31339370061863) (lf 1144024264971616328) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259970569) (lf 9003074032256896827400) (lf 57729259970569) (lf 57729259970569)) (lf 132507192074417) (lf 918844280247222307))) (node (node (node (lf 2483101701) (lf 963882480913006668) (lf 2483101701) (lf 2483101701)) (node (lf 3288703017) (lf 140754333892628) (lf 3288703017) (lf 3288703017)) (node (lf 135804116066455) (lf 7305703376888051138596) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099734106302)) (node (node (lf 918828892453707908) (lf 15033073704) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655861) (lf 1130531063107223622) (lf 3825655861) (lf 3825655861)) (node (lf 7852630117) (lf 8781713125362212110384) (lf 7852630117) (lf 7852630117)) (lf 3359063)) (node (node (lf 466953) (lf 918833288352202804) (lf 466953) (lf 466953)) (node (lf 1153027620231119024) (lf 1153011673687425032) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 110016824881924623630630988) (lf 109964249595944)) (node (node (lf 89464347826477860678565896) (lf 123159664623702) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906121) (lf 9002749775282748817420) (lf 128107668906121) (lf 128107668906121)) (lf 8389566579) (lf 131956429316208))) (node (node (node (lf 1105927) (lf 131951865331824) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 1130533259848810532) (lf 16308953267) (lf 16308953267)) (node (lf 14564376776) (lf 1062939679261327396) (lf 14564376776) (lf 14564376776)) (lf 3416479)) (node (node (lf 106505) (lf 810742499248603180) (lf 106505) (lf 106505)) (node (lf 516139) (lf 1130534362850115672) (lf 516139) (lf 516139)) (node (lf 9003074085041038983332) (lf 891820483728162884) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3285391)) (node (node (lf 303139) (lf 1008918478931460150) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 8707655911099364409352) (lf 112713432342661) (lf 112713432342661)) (lf 13503584177088541573222) (lf 918841537910636588)) (node (node (lf 130304007577771) (lf 1130512367248523272) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 1153051256375050252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523800663) (lf 131951865233448))) (node (node (node (lf 13355901063) (lf 819754091852234792) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 140754334040102) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369933) (lf 828753596270444582) (lf 8389369933) (lf 8389369933)) (lf 3359023)) (node (node (lf 1220629) (lf 1144037462198173740) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 140754334679156) (lf 8389107757) (lf 8389107757)) (node (lf 16040911047) (lf 1071986461069115472) (lf 16040911047) (lf 16040911047)) (lf 3375485)) (node (node (lf 1368103) (lf 15033958484) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 891787498379329544) (lf 1646665) (lf 1646665)) (lf 62129856946257) (lf 123158390014004)) (node (node (lf 8707709974640019669132) (lf 1130512367516958732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13557612686) (lf 7969786154746709934100) (lf 13557612686) (lf 13557612686)) (lf 7986913369) (lf 918829991964803118)))) (node (node (node (node (lf 1597573) (lf 117660630351958) (lf 1597573) (lf 1597573)) (node (lf 131403384938639) (lf 1130493676355878932) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 738672807629848598) (lf 65426915254343) (lf 65426915254343)) (lf 14020088513050675216444)) (node (node (lf 5167751181) (lf 918844280247222312) (lf 5167751181) (lf 5167751181)) (node (lf 135802505339063) (lf 1130538758749208632) (lf 135802505339063) (lf 135802505339063)) (node (lf 1892515) (lf 1044931877553176624) (lf 1892515) (lf 1892515)) (lf 3260743)) (node (node (lf 1543675913) (lf 123156980269102) (lf 1543675913) (lf 1543675913)) (node (lf 2089151) (lf 8707529810309797806088) (lf 2089151) (lf 2089151)) (lf 15906726059) (lf 15033720988)) (node (node (lf 57728185999399) (lf 1008923977966075980) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 6051171644292049518604) (lf 57730333745161) (lf 57730333745161)) (lf 141303419347121) (lf 1080973874818842696))) (node (node (node (lf 4630683653) (lf 1144026466008154188) (lf 4630683653) (lf 4630683653)) (node (lf 132503030849709) (lf 1130531059885998102) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108003719927611542) (lf 8707655926492527198244) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358904033)) (node (node (lf 11745222795) (lf 1080981565829988392) (lf 11745222795) (lf 11745222795)) (node (lf 466999) (lf 1130538759688732742) (lf 466999) (lf 466999)) (node (lf 7852564517) (lf 1153052358302613552) (lf 7852564517) (lf 7852564517)) (lf 3514795)) (node (node (lf 103914386137229) (lf 123157382922292) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 747672310303211528) (lf 1614019) (lf 1614019)) (lf 130307900154029) (lf 13086916648)) (node (node (lf 11611234443) (lf 139653010145404) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 792710505600253964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7852433461) (lf 131952335093872))) (node (node (node (lf 4764852231) (lf 900814488306286632) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864341) (lf 140754334023716) (lf 64325255864341) (lf 64325255864341)) (node (lf 778323) (lf 140748494864420) (lf 778323) (lf 778323)) (lf 3383707)) (node (node (lf 663565) (lf 963875884916981804) (lf 663565) (lf 663565)) (node (lf 1548467) (lf 1130533264412213352) (lf 1548467) (lf 1548467)) (node (lf 7047274567) (lf 1044942872669454404) (lf 7047274567) (lf 7047274567)) (lf 3408241)) (node (node (lf 1400995) (lf 123157517140022) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 1153018270757289992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507192090799) (lf 94568939749420)) (node (node (lf 97318390243469) (lf 1130533257969762312) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 792711605111881742) (lf 130306960629957) (lf 130306960629957)) (lf 65428660084791) (lf 819749700650844204))) (node (node (node (lf 598025) (lf 98961684070440) (lf 598025) (lf 598025)) (node (lf 9002857885867424759956) (lf 138000521101360) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8523604055) (lf 8560181054193896308774) (lf 8523604055) (lf 8523604055)) (lf 3522863)) (node (node (lf 99516339626117) (lf 1008906383766503470) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 6493884492663606050824) (lf 12685058221) (lf 12685058221)) (node (lf 15503777959) (lf 9003074076237361938520) (lf 15503777959) (lf 15503777959)) (lf 3473789)) (node (node (lf 88859811084653856798556166) (lf 117660630089814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 972852292208951304) (lf 40136939708425) (lf 40136939708425)) (lf 62129856716849) (lf 123158390030390)) (node (node (lf 61026184060967) (lf 1130533258238197772) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448841) (lf 9076590799171296296980) (lf 5436448841) (lf 5436448841)) (lf 7986683961) (lf 900818891990171700)))) (node (node (node (node (lf 1597575) (lf 139650862907518) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 1130511268542185492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 7305658340891777351716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69826975227999)) (node (node (lf 95118293049477) (lf 109959484866600) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968320663) (lf 1130522266879852612) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990851) (lf 140749300170800) (lf 1990851) (lf 1990851)) (lf 3490121)) (node (node (lf 466967) (lf 105565196550196) (lf 466967) (lf 466967)) (node (lf 106115557171377) (lf 6125057697579801018376) (lf 106115557171377) (lf 106115557171377)) (lf 1941613) (lf 10940022908)) (node (node (lf 57727649128485) (lf 9372026965513663807564) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 6493920523659648335884) (lf 128106595147973) (lf 128106595147973)) (lf 1153054011597586608) (lf 1080976073842098252))) (node (node (node (lf 11074084997) (lf 10469998676) (lf 11074084997) (lf 11074084997)) (node (lf 131953275027628) (lf 1130494776941264932) (lf 131953275027628) (lf 131953275027628)) (node (lf 729175) (lf 1153018272636338212) (lf 729175) (lf 729175)) (lf 141304291786976)) (node (node (lf 122893) (lf 139653010145320) (lf 122893) (lf 122893)) (node (lf 105565532897460) (lf 138004547862608) (lf 105565532897460) (lf 105565532897460)) (node (lf 15638241477) (lf 8707746009480191049784) (lf 15638241477) (lf 15638241477)) (lf 3342691)) (node (node (lf 120958896808084) (lf 105565330767926) (lf 120958896808084) (lf 120958896808084)) (node (lf 1613893) (lf 9002758780282980319240) (lf 1613893) (lf 1613893)) (lf 130307497500845) (lf 131954482479144)) (node (node (lf 26941055082509) (lf 1130481580922486792) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 7231952416195958210572) (lf 15772262603) (lf 15772262603)) (lf 16443654324) (lf 95667980976168))) (node (node (node (lf 9597689991) (lf 819750793317302312) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 1130512369261789222) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810635) (lf 6789194543922755797030) (lf 1810635) (lf 1810635)) (lf 3309861)) (node (node (lf 5436219401) (lf 918828887621337132) (lf 5436219401) (lf 5436219401)) (node (lf 1564843) (lf 140754334580840) (lf 1564843) (lf 1564843)) (node (lf 7986798663) (lf 972886377069412422) (lf 7986798663) (lf 7986798663)) (lf 3252619)) (node (node (lf 88255274414891845003001860) (lf 1080973874617516104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858498) (lf 8560117987306438590472) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16175194287) (lf 105564794544174)) (node (node (lf 130304007577741) (lf 140754333794312) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097464516) (lf 7969669061156398088212) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 140204310192311) (lf 94568469659692))) (node (node (node (lf 109960357789828) (lf 1144013269854748712) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424767508519) (lf 1130534360165761072) (lf 65424767508519) (lf 65424767508519)) (node (lf 17181712604) (lf 9002983976757023670310) (lf 17181712604) (lf 17181712604)) (lf 3359031)) (node (node (lf 98966516703364) (lf 105564794224686) (lf 98966516703364) (lf 98966516703364)) (node (lf 4228309039) (lf 8559919828922833928200) (lf 4228309039) (lf 4228309039)) (lf 7047028777) (lf 3441023)) (node (node (lf 1035927981531652258) (lf 139653010686078) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745223) (lf 140746615816200) (lf 57730333745223) (lf 57730333745223)) (lf 62129454063665) (lf 112163072270412)) (node (node (lf 91276186993368266130636814) (lf 1130494775464869902) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5839167571) (lf 9002839851673342902292) (lf 5839167571) (lf 5839167571)) (lf 7047159865) (lf 1080962877085319220)))) (node (node (node (node (lf 1335443) (lf 1080973872201597000) (lf 1335443) (lf 1335443)) (node (lf 62125695688749) (lf 1130531059751780372) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415303) (lf 9002758795676143108132) (lf 135804250415303) (lf 135804250415303)) (lf 14093884496544902398014)) (node (node (lf 774704907278172292) (lf 123158993141800) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076626847213796245654) (lf 1130537660042870852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7315726437) (lf 8707908134668730171440) (lf 7315726437) (lf 7315726437)) (lf 3244369)) (node (node (lf 172041) (lf 105565196877876) (lf 172041) (lf 172041)) (node (lf 869299194305118384) (lf 738665111048454152) (lf 869299194305118384) (lf 869299194305118384)) (lf 68727060930637) (lf 100066497314856)) (node (node (lf 31339370061833) (lf 131956428636244) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147913) (lf 8559955859918876213260) (lf 128106595147913) (lf 128106595147913)) (lf 16443662515) (lf 131952334995540))) (node (node (node (lf 13221601413) (lf 1144031963566293078) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 1130512369127571492) (lf 3691421747) (lf 3691421747)) (node (lf 729161) (lf 891802891542118436) (lf 729161) (lf 729161)) (lf 141303352131776)) (node (node (lf 5435940873) (lf 1008901985585709100) (lf 5435940873) (lf 5435940873)) (node (lf 516157) (lf 17181925456) (lf 516157) (lf 516157)) (node (lf 15906676901) (lf 8707908139066776682552) (lf 15906676901) (lf 15906676901)) (lf 3342697)) (node (node (lf 1228942) (lf 105565331095606) (lf 1228942) (lf 1228942)) (node (lf 97926681079912863791333380) (lf 7305703361494888349704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1067481769849749676) (lf 810742501865848876)) (node (node (lf 90671650296583557193433100) (lf 1130494775062216712) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162629) (lf 1107962482066587660) (lf 59928820162629) (lf 59928820162629)) (lf 2023543) (lf 109961632350248))) (node (node (node (lf 10134610055) (lf 95663149137960) (lf 10134610055) (lf 10134610055)) (node (lf 103916265447573) (lf 1130533259983028262) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056395) (lf 9002803832771928522790) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 14161191059) (lf 123156845723692) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 1130537662861443182) (lf 2056363) (lf 2056363)) (node (lf 16577798375) (lf 1098997064119550032) (lf 16577798375) (lf 16577798375)) (lf 3449251)) (node (node (lf 810742502000967812) (lf 123158994092108) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430052551) (lf 7305793433487435923464) (lf 14430052551) (lf 14430052551)) (lf 17114718383) (lf 1080959579020197934)) (node (node (lf 6936768500368374268044) (lf 1130494775330652172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097415308) (lf 9076536755975767752724) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1112522164304265398) (lf 94568469987372))) (node (node (node (lf 1006739467) (lf 963870381587218472) (lf 1006739467) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 1130511270958104632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 828759093828583472) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 12282159251) (lf 918829987132964910) (lf 12282159251) (lf 12282159251)) (node (lf 12953575599) (lf 9076437670186895654920) (lf 12953575599) (lf 12953575599)) (lf 131957033582820) (lf 10940022824)) (node (node (lf 26940786663461) (lf 918844283468480584) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 8707908112678497615880) (lf 57729796874309) (lf 57729796874309)) (lf 132507192107241) (lf 15033983168)) (node (node (lf 91277957943850287122137102) (lf 1130512367651176462) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089988771729391762) (lf 1098959680724140052) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2056315) (lf 918834390011314230))))))
set_option maxRecDepth 524288 in
private def p22451 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x312a6ebc1731b87370c32f4dd584ce03d26e9c31d189d3746356865c8c830cfc32086809b5705240b88dab02de09cc62681eb09ca188c6c78dcf8922158220ec41d08c137365d586b89b970a546264dc983de05ba6e3c4910b65371619584ad08020d026e1c67f0d260d626e0c5f518950f261988399079136fe2cd84c1093536f626083cc9b770cbc6864dab84fa36aa6dcc5f70be230e41338c4a9b6f135c20a835a9b6b016403c42a189d601741b2429f853e0b541504db3806632426d8c4b50a0536ae0a48daa9b5f042c00580749b5b10841b24dab89a201440b84da9874e01f26d3c35f085134fe0348d3e9a970c346a54da5806601cc00880a29a1f052c01e815e8b7b0ed41f345b78b7a120c2db45418032024c687453d8a82120429e4da38c02119c0478d7f0a4a0704332c6ef0daa1992374c5ad0b5e25a2306c5ad0c1a1ba437786eb0daa1b3c332857b019e07026d0c1ab03f9367e2cd84c10b69367616681429b3702b40114d0b88fe324e2408560979f07f43018d0a975f36040a04155828e00ac0de81549727037407a4b9197222ebc5c980cd179d324604080a28bc3181431d45dd8bba122c2f04c8f9922324c2b28c8e9a3b34742304d9988d211d26cbc45707c93656197846906a5364e23584749b230a0c37b86798dbe19e26c7c4e50c46176a6a6c30b1a9936362ed85d9052e10aa5d7c0c1016e2eba6c5c08101412e4606180cf01b22e426c4c14f035e008a6c2c27702e11906320868906b1360e00a849a9933136c1acc32d06b12efe06a8bbe98eb0cb402a835a98a309041704c01808603c2322c14d09d2126a1aec65d0c8a1a441ae4bef81c610741ff4be989f205bc379c66f0d711a6e5d5869a8d431bcc37a86a0958329e43ddc5e514f51bc655d86dd8bca2af2352c38d06e6271a333c1ad0421193e546824b144519362d58a228c4b015c1f345a18b5621ba2cec6ed079f1b7c35243cd865e0e8c1e4c03906a1080624d86070b4211820eec32d0292196434481710b960d6a0eac4bb0b0214e40ea83cf079216720ecc4dd09fd075625d85810a762b04302862503b207540e382e10b3e16ca0ecc4bb0b0214e41e68ac10c4a077429d809d0a2e07640d482d1035a0ed41004649828e34d40ac46478dda17e42bcc6490db9080621885a50a860f6423184690c7e16f418f82b5054a1114224835f07ce02a43f5857904021f243e387bb0c160bdc373864f0cce08940fe420189ea211c402860b02d20bdc378864d040115e62fe86db0dba191c32486e90da2182c42387c9044615e25f0c32b067d0d5e196835697bb194c5d5c6e30d1107661e68ac10c4a181425d85810a7214ec0ec8baa977b09dc43d425b828e05520ecc4bb03b20b842cf825b0b692eae0ef82eb1ab618fa306c6010c190f5606380d501a62eba1e6c4bb0b0214e41e683d50b39182e300860a958307742c084bb0a72160431b84711ab612ec1e6859d8b66181c6c141dd8b0212ec29c81dd0c6e11a46c241dd8c4a18142c084bb0a7614e456081d7079a0f540e681dd08ea1184170863f0b3a0c7c12c85b49583189431186050976160429c853b013a169428b8d87091612642cf8d5908c611a431f85bd05d6344c17081c703960c7c1528267056a13fc0bb8bdd177a2eac2fe8ac118ea326462886db02fe191c3e486e90c152eae0678bab1762062c2bb87c697bf0cac251837f067d2ef664680cd17792f765ef812317c22f745f4817f087a229a5efc5eb1802048c5f78bdf0aee065c4594c01824630026c3c4bb0b65361623a86369b0716742304d8181ba03c2053c30f0c5502960528009014d35fe17385250c21340e233851f1a0535f6302863301ef0c0c31540f381e6002c07b4329829600dc261826502c90c9e19482cd064d01f603e800700f535ee02c807a9af3010c1a64d27845a349a6bbc4a502a935d60a6829102f535ce20f83649ae3053427181789adf12d427f4d6d89d6166c14a85de9ad7091c1704d6984820a6a6b3c04301e9359606e810a8c5b181431646c58dc61b126b1c4c5008a0d3a6b0c6ad0d0d195637286549abf166c2ef4d5d84920ada6adc4691ab30ed41ec417d8c0a05f427484ed0c59355e276817a9aab05340be4d5388d633da6a8c0b50429353e24885b49a9b02d40a14d4b8c0a157c3154d49829a13bc0be4d4785d60c8a360c6d70d8135162cd85b29a8711a41ec4d418dca1a0a69fc4ef02f534f636086d70d091a9e37a86a69a771a9c37a86e68d571abc35546a98c921aa269cc46d1a6f0bb409c4d358d0e1ab432b4d2185d6348204ec46d0139189e30286269a671a0c37286ba9a6316b4172860e9a5f143429d46d38da615ea696c1ad0425141e23f85da8a0b141423f85069a5713942ed46d38de61bd4366464b8c961b4a694ccfd0dcd349e175831e9a4b026409c4d23829e05441704d21835a079268fc64f0cee0a0a68ec0e3028119ce37586729a370ccc19a84609a3310cc1fb840a9a2f34042be4d158482344e0d682ef05c134461ff84609a1f04e409a82f101e9343626083508cdf1b8c32c464d8c9a19ba358c6410d6211f2685c6210df219b636a866c9a1307f43668d078dea199a682c0dd0045340e2bd86111a031b3c67fc6eb0dd133f637a86f299f70ba418f4cf988fa1ae437186b0813b027467bc2f30271) (ReplayFast.packedGroup 6 0x1a4c03d8e03899e0d62700ce0100f537de6fb807a9a7f053469f4e018bd63132057c0af00451046208835a9bef17dc61c4dc982923722688c46906ca004c1da8d10821f043c6074dc18842382269fc2911a7d311625184cb0ada13e21c8cb1f1c1a152c6078391187201ec27880dd088e0eb402180f504ce312c6228dad8bca3132622c2950576042c18086af80be050a34bc59b0982384a343c0d3163d19862768e008a97045458f4391824e2c7a1aec10b01ba3832167c4bb0a1a14e20d3c57309f101ee622835d09c201ec1b38db11896069c62182cf181e38e470b42cf80f60d9c6e08b1f06ba017419e8bdb1c9a069e2a5807b06ce0b3c6e08b1f06ba0174622833d17b60e5c61e832b054a13841aa8431072201e434b80330d5e2e943308687034d152e622807b06ce0d742708dc1163e01746d88c4b0a96303c71c8dad189a179c621454b988a01ec1b385051c06014470a8df7188a01ec1b3835d09c2370458f850300ba0cf45ed8e190a0a158c701814910be155c6278c491ca213542a54df79c060d7403d83671bee311272bc0671b59394e0928bda9c730cc4033842706c9380e7018c189c2f179c6264e039b822c7c1678c4506ba138403d83671b62312c034814d02f60a4c62685e71ca53706037807a859f0b3c6218c391c2e3702167cc4506ba380c02e82ce9c072c7c1ae8e0300ce3822701cc39163e31141ae807b1c2e312c2f48c4d1ae6380c6214e1786ba01ec1b38c4509c236c2701c3851c2d0b3e61c84e100f60d9c6b982ce86bb380c0238c3f065a311471c8b1f00b2016c02b8c0f18322f340a484db1cae137426f8c49189a07d420a827d06b9395e03d8c451c722c7c61f8df9187a0dac729cda9188539462c2858b1ca138e6701807b187e0dbc61e8c4506ce12dc00b800706a10d761ae81729c3b0ed42304e03987e01ec1b38e0318860de41b58b1f187a381e01c80789c0731146d48e069bcb06ec25483c51c411a1e03d8367188a14142b18503093a12cc62381bb078a380c34386ad0d8614a42848de49c0f01ec6228b1f06de30f46f48e0c8a9705bc2a5865f0cfe1b2a6f4c4b71bd1380e25b8c3d093a386401783428cfb18bc23b41179872045c60742cb8dea19f416542cf989a36c471c40bd86ce01e203dcc4500f60b3c0318bcd00ba2c7c0338c0f1c0e0e6c05e8e1d1851375e2708e02859f01ec62282cf00b2303c6d48e489ba70c0c31883249b970f3461e42cf988a01ec1678b1f1b96306461f8e3b1ca630a402f8047000e004c08f8bdb1ba609cc6eb82b501e9375e26d81491bae2f340f581f51892161c11d4e5585de09c2729c05f017a2f32728cc490a12311a71dce09163d389e2cd85d89c3312dc25a8e271879372e58f80651c110b3e61f8de300b6306426d8c3900b2303c19680471b96016c02c83a7183230e41678c0e9b97310c208835b0d221ab432e8e3b1b95378e70c8b1e827b0c0409e4dcb84ea37ca03dcc451bc62c7c03d839f00f90cf601a807480f7378c58f8c45187e0cb47288da900f601cc62183a50016009401a8033187a2f6c5d284031caa37c46e58c1900aa136c729835b18521a2c3728683067a0d041de83c5093a311c2c684ff0913122429c4e559bc62c7c6228073006a2f6c6d48c430226303a728cc3900f601cc1d38e511885394e01980cd174938ee0c38e3a9ca300cc5d280cd1c75377e02a8ddf1be5393e0a68d3e9c9b044c62142cf84ea0b3a725c03500e538c602a8e309bbf377c32f4e498232310a723c079006a39160868bda9b9710342078dcb0215390e25a858503b1390618081429c7f0cbc1a84e3d806601e271dcc290bea17bc6278c4b189a164425a84df09fd38e62f48c4a9c230bb409942cf8a0a384460c8c391852061c43d82cf1109382e34186e500aa382a167c2fd05320b3c18f4de59bca31226fcc3a51bf1378e6f18c449c6f0a540854e3584ea05c2719c45b08510f46197803f07a1097e10182e084af0af415d830704be095c1704e319bba374426c4e2f876a0fa226cc14909b1388628485289bc701b46f14e1d9c2214126f1ce1d187e04546078de31b5b1384198839b1b5935c61028d709c3b012c7108c1901a630a40938c3919321a44356865d1c3a37ca716c32d04fa36dc6f98dd19ba21a42710ce211ae238ae10280bb17990f461e9834e87970f441e584609c0712dc7014e298846042a713c407189535ce19884df073635ca712cc491c47134c1ac4e2181a630a20e3c203038e021c0d94e1f891616ca70ec2731ba5386e18e86389c33049c61c4e17872e30f22cfc59f05c11ace37286b308f90e5e27083971bf138567088c289c27099c2dc4e118b22313a6e9cdd30575383e1338e0d823e2f6a705c68b1931382608a8c0e9c0f04746214e05896613fa6c2c1490092136626c8d849c070e5c27e4e01852605ea6f4c32f1bd137fe2c584fe9bfb371c29c4dfb884635926fbcdf703de31226fcc4b70a0537de1f18bcd03da30a42c385049b8b00a46e24df5896a16e26f4c0431bd137ce0a484db02e137c62718d749bdf31246f6c623189d37ae0a6817a9bd30e841a84de7823a303a6f2c585189d378e0948c429bc31a446e8816e9bbf19fc3498c989bbb0cb426b840f06b536ae6e18daa9bb70c3c0a04d0d800e005c68641d383a607141704dd99abe)) (q (ReplayFast.packedGroup 6 0xbfc693434180ca35d219fc6070b4506ce0a781b28633181431442d18c0a18aa0bcc14d02f105de0a6817682cb052c0b24161829605820b1c14b02c505d60a68174859f0cbc1a642a1865e0d4a147c6090a290a36198836484cf0cd41ff415f8296057a130c32f069d082e03286a283d313ac71c41c780ca37c20d3c14f038d043e0308d70814f181405340f780d2352203dc32f1ac500160d3807b187e001402a8c19021e03dc02c804f179a01cc0198ba503c608140668c2883c70534083817483bb0ae417482ba834f01ec61f800500aa306408780f700b201cc005810b0522099c61c407b81ee069c03d835d1885069e087839d188601ee07b807b0bee17ac2f88c39189a312c08bc4271ad903de07b811682f7016c0a6820502f105c60f182d103d103de087817100b6303c0bd8c43034e03dc00241a7821e05ec6218c0f00a630fc1ce807c82f7043c0b88dcb1c0105c66078c191c92043c028800500ba03de1ce8e47021d036e0c58be880ff0e74198841f05410016087807b187e036c002837706da310c6ab8c3c800b036c61f810f00f60a3c61c8005188617ac2f88c4d1896313c6e582950b3611ec60c4005851e30e403d80db034e30a407b8c4d0bca312c0878c4f063a0af413082bb05120a340bd8c19029219745ed8d57187a00bc3658059187e0cb452080731a2a05c40198589179a2e946248e2300fe1a2c372800481ef290421182950bba0aec6f6831d01ed069e06d828f187219745ed86cb00f630fc267832d021e0d0462685e5189636f461e802f02f630640c58be903ba312437186810d720cfc0d384f9077a311c2b182ce82f7036c1478c39021e01ec2f28c4b189e0164520814d05220aec15c817502f60c4c18c825909d2082a1a0c6cb051e30e406d807b187e133c0878dcb08460a5460c85dd03162fa46f7428f81b601ec61f84cf05660abc1338c191b8637ca133c07b0bee196462140db981e036c722417180f630fc267832d14820b8469181c7188e2c7c32040db821e036c6148267188605c41b3807c84cf01ec2fb8db918721afc627417181b630a40878035181e30fc1338c1902e230e46a28c4d189e0c7415d82bd04820a3c0878a4100e6345402b858907d5099e087803501fb016c03940db821e00d461f807b1482036c1b3837706da310c61e832f1b7a312c20d834c81b7303c61f807b01b630640c58e2d189a03f424e84a10d96312c621859b1b7216e207ecc3f00f6062c267832d1c1219fc32f8df301f60d6c34886ad0d7a36ac62740db821e00d46078c3f00f60d0461c8dcb1a22313434785e5082a1b1c62586511baa099c06d82b904e603f21a0c07b187e133c2fb8c4306823734365807b0be617b46c78c4b0cc231321a0cc3f0d12344461c40e9897a0f42002c02f0d06190c1a080e90009345611d8d1304790c161828d149a23043c6e58c4d00b601ec61f84cf065a0d6c6db840d181e0a44688441b888e112423485e5189a106c70e4dcb80b604726d5c07b099e062c5f484f91892158c6d54dc18cfe197a0d3c18b034d351603d85e51c5a313c625818b04ce30a435fc31d05791976087803500f6016406e8dd51896179462682951bf505c6365807b099e0cb42f985ed031e312c6268c4f0b3635146238171181e197432f867f0d261afc1ad84f9081a15946f08c4882e31b2c087807b099e016406e842302e237843718c490d7237026c7c1a1034d1a2603d85ed189a17cc625859b189e133c196835b081a378471246598bda31342768423052e37620b8c149065a1964344817106b609cc206810a8d97043c03d849d0946372a23dc07b1b1e312423d8e17185111ee0a484cf065a062c2b681ef17d205bc23d865f0cfe1a4c365835b0a9210347094de3876a0f7258fc10f14820ef41e28b1f174937862728e1497d305240f7856d17d136b637984f89aaf00e41d18db484170b8410583ea9a23043c085800b00e52c7e0e98da48d47053414b8d568d0f373427c46619a8a311a2a0c45b085d043e71d8687185201ec58f810f03223064032814d034a30e41488e2b02e9110e1da83e486a311b42a0411d829a1982087cb1f00f604741c38c3d065e0e3c621837b187e0d9c520810f008635e41a8848308fe13046258443083e36b2221cd110885043e58f807b023a0e3c621837b187e0d9c087835d8842111a087cb1f021e2f6a092c6eb0d450476092811d06ba310c58f807b0bd631342138de69b83159427c41259b820474206835d18862c7c03d8c3f065a133c025835b0d161b9434185f1189604945ed807b0bd6313434b8c3d094600a421e8340823b37041ae8c43163e01ec2f585f1189a312c627859b1bc630642688049023a303c14a8d5f1b1e13ac6248c3f1bc22f3402f8d651ca5104619684109bc713b41498d5e9b830d746fb8c428723373c2ec435d963e0d746e0839086bb378c58f807b06ba31342f28c4b1c1a152e13385b686bb0e442a58c0f00ce378c58f829506b9386619583409c1f05240b8465d8292134471a4391963e30fc0258de300f6133c1968391081a0d6c34886ad0cba1a1c6148e3b084631342f28c4b189e0c7470c8c19029205c41398e0f056d071e28781c69c330a4415d4e17863a0aea6f0c1491c4607d46f04e158c461762709c6150bb9376603d85f31bb1351625d8d449c13) (q (ReplayFast.packedGroup 6 0x30e62c78c3889fb163427184fc9d9f12fc0ed81628a03163425985009d4307447504ecd81520f9a765c065052205d2764c49f032213e26dfc0691b7d3b1e0f688489d8b09d442b4daf806212c46d78d3517c13b0e19883e49d83077c29e4ebf89c613fa75ec05501b5012e025835a9d7709dc43346c38d8635845f046c98b461b2275cc41f053935fe0bf871a8a63065c6bf8642860b13bc034830482c309940b0452b8a5614c424d43eb86be02d41f545118c1214442304eb7829e05341084eb5820204140114eb3865e0ccc1eb4eb1860e041c0a045b9891611fc2dc4eaf813204ea2a0c54107d93ab66678b7106de3362755c41907cd353e25d8d4f0a753aa631a84789d4f198c68381f682ef13b40bb49838b5a260a330c1ab043a1982129c5b104a53a9668386629d4701840ba46ab8d561bb2750c4bf02c5373e2458dce9d3f119c3084e9d8bf2396430f4e9b8c6611da74ccc3719563a5e25f81609d2b05a40fb4e9388d611da748c4690cf93a3627a8e8c9d1f151430e4e8d80da2e12745c2ff04620c92744c43d0bf13a1e29284670c25190623386409d0b0ed41eb4e75858a094a367c3f70866105a355c3cf081514b6299852d093511f62378e7488a31aac20b43c788fa15ec22883c70d9d3a0e2a286009d0308cc6e946a187ee10cc2e3840b0d42187a73fc5450c4139f6120826e8df711942fc86fb0c1d12ae17284aa9cf713a40bb4e798aae084a73bc18318b939d62e3861e9ce71b9c31444ab84a612ac738c6ed0c1d15f627a822b0af939be68b860a9ca70bac1168e529cdb05a414049838b5e260a735c061004539a61f886009ccf19b433d4e6588d6398a369c4650c5111f63698620878f11f41e34e638c6a11da730c3030c660c9272fc4650b56183a72ec525108d396e2fc8e598af21bda729c2ff064939462358bcc9c9b174430f428381f60a0a724c2f90b92187a723c4e302ed1bee2bc86ec8d571aac37d4e458986058271dc6ed0af217f271cc1df1c6b06c429c4e2d897616d4248853899f70bf415a8cfa9c5701040af4e258972058269bc46b1a6d388e0b0815f08fe001c0bc4e1788d604e26d7c4b11b5d385625c803702c5341602f8d049c27136c0b7420f80c2083a607c407181d1a6603086989c1b0b2c33181c09c13131402281629c0300f40b14de5808237926fdc4b903b10c16262804506090b3e01f82ce9bef0e5471f4df3898a011415045138a2606ca6f8c4a5099615b46bf8dae9b47037413180f484d301041348da29bdf13140228e3e883310642304ded83ea0f7a343c4cb0d0d379e2588be104b60ef40da8c909b77010c6dd4dc989aa37226f2c4b91bb3098c0b244af849a12ba6eac4b117c112be2578156851f0edc147450189c21402675c24105392f1625b83a10a052e266758bc501aa2e226e6c4e11b870e6c2814dbf89de05e20e1c1c305c136e65f08d3309f136de15881569b5f00ac0db825a9b57014413a8e0e9b47130c0b24d8f806e01e26c6c4b902c535fe32a86bb09f135e625b83c8985330a427c43059bd605e40b2830502c52f562628164978b2f145ea80c319d535de0e781629aeb00dc0af4d7180ba381a6b6c05d1ac70e7403c4d4980b201ca6a2c05d073e01da145c17505220a2c0a04d3180ae349e01b8072978b34445e280cf19d50a7e152829f04ea21fa692c031094a13e435d8d410caa2f8412d83bd036a36ca688c0570cbd1b8e26886e287bf13440c8816e87b70f6c22b83de9a07136c02a81ef0d25083e10784e91aa91a6610786988dcb0c1c0a0450f81fe008a208c6e50d8d014e0298410839b07342878082993315dc2b58c30989f09041354c4d89da05e2041c0830365312e180832498931374259857f09fd311e1398e1698870efc5ef46ad827e001402c865f0d5930fe18482e0987b0c742c4823a98730c7411e42898512042a371c6d70aee1b8a343c3590ad61a1a614c6b917560d4a60cc46907ad1b1e01686c6981f12b470c4261807212dc13043eb8aae0faa5f7c24104d92fa623f83cc97b7137c2814bcd85da04da072c24301c92f2e02d8076974b137c7134b8f88da04d258fc40712f5290602d869e8deb164428246f3896e38fa375c30702891b9669986d48dc71bcc36a46df8daa128c01786bb1a82386236bc04d03da13440b746d5894613e2365cdd106c91b1e1e08bde8d271a4c1a946bf88b60f9a35bc0dd0d211ad623581348d5b030c0678b8e8d271a4c6e0816e8d471614282469f840e1a6627481788d2b0c3c0a1469182161a3e183814289fb12cc27e468989de0a32341c0c301b22f2a33fc4ed1b19078e03281e28cef017c6d746018c02340a06dc4d101b519d624f8d8e872313941c8466185ce368a0eac50d03a905f60a6817c8cbf00cc039465d80ae01ca32cc5691bc919461978dbe8c87051c6bb46418c0235fa315c46d1a49184e300861282b3051c0ac4157828e055a19dc32b06750d0e195834282e705240b9435b865a0d6a0b7c14902dd05b60a4816c8c3b180c30e461f8c06187a30dc6030c3518a63008d308c1f180430746118c021842310c6030c41168e35686908a2b1b5434a44ab8dbe19d223ec6eb0d3111ee37a867688371b5c34f43ff8d6e11f21e8c6b508f90d9602a8df282ab12ac0aa4335866a2fba1a9c05519310d3e1978d78869b) (ReplayFast.packedGroup 6 0x3ec601980a09b2311fc2b0460381f636420f9c6030b9207ca7d7c9af121e253c30e89aa9f5b029c10486949e430c247904f6b89c2126a2dcc2fb12ed166e2cd85b90bb518467b588ef05f22442289c44b0c21083610685129b230be42e88d911c993eae25f81fe858f067464141ff806e05920fdc1ff058e07ea694cd2908f93ea625c817097ab01145ea4f598016004c0394e8387e23a0a7a1cf431eb221827d3c03d007609aa796cf9d1e5a028a7d2c5c91cb53e8e25281569f43001c0784f8b9b023e2a7cfc26f008209b27cec011000e028a5e5c03317953e6e34a830b064a0824053498186ce375221fc43f087a26027ccc4f51cbe10f42d58e3a889b14944c84417889a105a2afc0b5076a157c1f44f9780da22ca7cac8d1045225ca0e0c52103813e4e79e8e769f2312ec29d4f8f844e22227c6c14f029a084a7c5c26b195e058a2aec4bf0a75156e2ad855d09353e26081850e9dff181c77f4f879f0e214c11488b29f0f089c11588e28a27021c2894f858282016432f4f83887a266a7c0c5a70d613abe23682f11d5d3dfe2cd85070b653df621b896a8507172c1414e8f87f6118222dcd1b1d1d0d46178846d0c560d4422d8ee89ef711bc2e88e4d086a0fdc07d84509ef3346c23687949c0332bc700826a9eef172437d4caf84d6130c13746138a8a184c6858cae8ccb019c08546138a4215146558d2f195d070617381c10cca184a74fc2411d3d3dd6233851f0c253dce1738e5e9ee3119430541b383660b82165c1ab1d0d07ce17b8cfd08f607cc16542d186060b427b7c3bf1ba907f617d854503f93a1e1738e870cca15427b6c4eb0bb53dae17b82fb12a13da627685da9ecf2cac58b819b16650b4631882d0824b113c092840a9dc7137477143c787e2089417d8545078d3d7e444822b12e539de7af8c2d1cee2d127afcf5f032206746094f6591de2444483843d03b53d8e159888883b717242fc413b83b604ea30ec2f70c393d860368f4c84ab2d3c6318183186d072e177825503953d7e58c818516513cae177815b1e553cc6177815b1e613d7618083229eb713a42b04f59844208ac4864f578122022a7aac19f034606246344f53850204fa7a8c4591dd13d3e1b68b669e9b08840b48b288397072c17046af8d5e05027a5c2ef01de025c0994f4980e6197c01a81328b3b16743054f479e8a270c0d089cc9e8b270453481a514e53d0e112822111652d262a28b489e83076427f8ee389be18b259cc35f07c92c9e5938b3883870bbc0e181cf04c63b8a79fca9115ae066c527462789fe076426f86269e7b137c2ed426784ce118279dc2fb08f93c8e2a286cd8a3e0fc4300857b05861b340a18d071e453ce612182e09e6f01640854f3589ca373c2ed4f338cf20a12798c03303bd3cbe18183229e5b002c085407180e2275a689c46f1cfd154e1858d128a6714cc2a94d5186163542795c09703bd3ca607c81408a8301942a04f278d7e10aa593cb27030a2e12792c47b1a0e050c0a080a901f207dc164827e82fb0c3c0be4d9b9b36253a791c0a903f93c862eb862c9aa3155c6a842d585aa090c747c281028518762e48e8e83e707cc30e43b9877210aa723c1691c8d3c7e1af83aa9c8f315c7238c8285a315541684d9b916a05a448742178abe085a0d8c60903620b82140c0b31b3507ce16481f30501184667f86109e3b00f46484f1b8486344a057c0b1015d1bee2d5843d0df53abe0778eae9e3316cc1364f1780ca05e278ac5b304dd34f669e85289e2703b407780229e23130c2d94f0f880e1b7a786ceb5028105f60be806180c2050a785c26d04de01040b147498e921d2c24d4f098f4a1e9c24d48d98a422362186c4671051085e1868ef1035a02d4772820b042d3c1e12180229d1316ac7444eef8baa3bba22dc0ed00450ee622d83e4876f084c783821483670edc1dc81b29e0b04dc78281389e0f01846f54f058076028a781c139026e00ec6484f019aca09c277fc24505c13bf6241847f0bbd3b0e1998ec29df701cc1d641c385de09540e14ef98032042a77bc2c903f13bd604381b29de709541704ef1861e18b2777c5d3093515462928550851f06c41474eed852a050274fc30705c135de01e8d76934716ac4d14d178a3e0fc468b851f1d3d3bae0b881e7035a08ea2a8c08f038115362a6855109353ba617881368aa70bbc117815d035a07822a7c54f0aa6126a6e8c4db1ba13b561b98ed49dcf163c70d4ec989a23b22343c3730d0d10461bf84108dc70dfc371435180120d4273fc2fb1cfd37c60cb8df09bdb01246f6428981c20a22726c2f91c9937560188dd49da713947694e1380aa384a0b0c4c302c137161c28dc4981f00bc6074e8785ce3a1a6fbc0431bed1b5e0c586d684c30e94130468980d21a22726c46f1c993b9618580b502893b8e22c813a8dd7041c3754ee1861e0c62735c555014d0b161098215010239aa143c30f02890a1614382c505090f7e02483de9ba3014c6e88daa9bfb12ec6fe4edf849216da76ac0550d0d36b66a08ed482df36b40b74edd89460e0c06d4ed989623b62349c0550d253b660188ed89db700c4258825a9b07005c6c14ed997c234d412d469389b61a4a150c4bd007e0a8276bc04901b50a861e982a09dab128c5f04ed38a1a188c2c085609d9f00f47674dff896637fa768c0451d41)))) (q (q (ReplayFast.packedGroup 6 0x16419e424b849609346044e678302318a63ac1cf1c111b0e26d8c748cb30f1401686c30cb105660188158868735841a146498c920d0a369c0131f411aae1808f0c8c0708fc30141cb8da616c4355413b8396116409d46e383161b8a6f3c2ed1eb9371e0188de6858b3e3416246a188de1a8214fc0f9053d143e02f850e9323098c7a8825c84cf26441334c598842371a295c331029a14aa5e9cb6306fe2de25a0c26d1b7609aa307c2e70c1d067e0d0819f03262c8a38ccb4103063162386c70d0b561c6257fc0d501862bfa05dcb7501762f4a72cc45f07d1371e033828c9b3713bc24d4d5f841610a2638c19d030631c209dc2ef04c604ea590caef16c62c845bc4d299a9a08d2689c0190016028a64bc0df01e1324e0bf8195165d2cc60a58b30990739dc12e8a73138206445284c1b98363d1262dc45f07c930fe1c68df0983b0e1c6664c1b9e8e067c0d18a8691033c4c09b4245848a2202577caef19a60dbc66d4b31829e0782590c36d16d12bbe1bd8387199126b625f853e8a5713bc29549ab8976371c29f49a39c3e3c2a4d0c4b5097209b2400c5c91001184617880ef007e04ca1eac61107aa033c06c8aee84cf30ac62d8183168509167aa82450316068459542459eaa2ccc0c38b568487090c16e824504cd267e06c80d316dd26464c88b3102fe2c824c8c1950312306a4c4c46d07ad253e24384950a7d1b2666b8cdd06f62dba2e9c3090ba63eea2a3c6c90a8d251e02e8d8e84bb0974779492f8c0a090461f49299252251c4978185033a3d9a4a3c929034a063c7b3492f9636064460a4929925224bc0c081991ecd24be634818316ad24a661d8c1d031a2c8a45ec4c10b6522ce26584f89103220462b8c5d034a2ca2440c881168a063c59d488183220634641484d85e2348c78382e08f4b1e94110821d10991e9645e822710b1122e245847f0b651b460a581510932121c78c4671995e3c5230dc0111df1105e20b86288ab30ae419344539c123a5c68783da85ab0bf4192425383b2137464941f99a1e38ac09941dd898616d20e1c1c3134224ba0e1c5ad1251029e0ee80a7189607e47af830f02823b840e18f63052a321a0e1c0a703ba312c0fc86050efe0c3c35789731ec6321c15b82f11a460d444af83f1192d029e0fc845303f23b8405384e5061e077430282ed1a463d7434a86af0282186c7a48253013a070c7a58559015a0b542428f790f561e9c39986270a72147c03684f516fd0b5614a8eb505aa357c780461b9dc20bb47ae830f0282184e14a82b883bb0774408461187aa2bd40668b4083f707ec06780d515e107ee5dc80c716a507760fc81dd05d60c0c1918e53064a08641528ee1014e1a540a085bf0a8602a407c82950f8a200c3f5816903f6399c142460d9eb23cda2bcc3e30751114e6a5823a84a7352c11b41dd902207e41818ee10282210c0ee88410fb607e418187eb046e094c19282e90fe9094e05385430356148411482e70c1907767cd8fad064e0a540ee41f983f225dc0fc89af135a114c129809d132a0fc4233851f134622dc3058d010af9094e6a6825308a707e442242c982a62222156c169055a3bdc736427f8b922202129c237189507ce0f98e7283f307e44ba81f904a60b2413f82251a9a23d213fc1f9102209fc04e895f1a9a147c23383f111ea18442a2861a8593094c0fc881104fe02744af83071a9a23d47d985b91e4509fe6a681f91f2a184a129c97303f3094c2298e53116615e448782251ca6243c17d8545054a0c0445a86d1129e366c13f890f059219c40fc427f85f609fa368c2a51d62269c21b8d130b8e13d42fd461b878e39a42bd80b7058634222bcc2531166114c72982eb06020c9410c861b0f4a027430882a5128e218448183f10a3e241c2be85ab1eca15e4368494786020a947918947113e262421e85c909ea248e30e85fb9cb217ea3d2c61106020a9440187eb0f8a15140b4827f059207e433686f90c3909fe0a0814301f202a413f8e6703f5186e18082a51d620ad44c8809d0c3623b449182fb1e45186e17287a50c363f14481461b8a8a0bec791898f0b5a186a4c8c7f50fd615142d688390c3710dc23785c70c3522ce22982eb1eb91e964308e83113d19c633686f91f5d114e1298fc90602114c3fa82e91f8e0c92229c7c50fb63e1c1248fc708a5094e7e58e53121a3d0c17588b313560c04192832310820a94129892d056a267c4a681690b923a6436c8e8884a726ac04e899108ce0a941808f97121a0bec7a182eb11660b94694894d02d208fc74c86710f4a04cc0738253133d1e963d387a5012e02447c28f0d121a22cc4a681690282050c3578ea3051226fc0e94d2993563ac44d28d290c513f2e4208fc998963f1e6a682369f8b13d468b4fc386020502792c18516e13a6617d8f2488a7054c74c8521108507ce1728cfd03e6114c7244fc19f3a38f2697c3ef067232d2100c4eb0401186e2fc8e590c35312e1768c4a9327002400c80f491b334bc2868d908c2723444ba897312ee23d411c8612889b11344c988e50a4626aa226c44d0a3e2362226c44d11c53efe691846d0c560ed468e845a9f7b12fc29c49a18b5e2682494c5ab12513eee123829a9d6f0c2c05a8eb69f73006400580a09f6f006405044ab8b62119407584aa83e708fc0f94fb581d620ca7d9c22512e5) (q (ReplayFast.packedGroup 6 0x3a0c01e8a229bcb1824303814b1d9e12fc4f6849b09f614e267cc3c11136101c56d89b918922b4a2aecff31e2212b42678cf90782104444d85770ad6101c53c8adf0aba2b6a67cc4ad1fe63c44267807b0c9a101c44d83f10dbd22763228c5a90db22942e3889c90cb133c2b886d48c9b2b6c76789f28b5313ec31b44ad8c9a09a47f9835500f621b455d8f67095a27a42d483ad0e4516a61348abb0b52400455b45a9897218244ed8538895b09a455d84ad1fe601ec30482df0c0e0b640a58ecf156e404453785a9097237943918cf90e76126c27184dd14b2084c55c81ef10c933e63048607157e3d4427d849b0b561cba391c8910b56225a2d4c355065a2ad41d684cf0ae622443918897111e13e42d4851b19f140467f9835500f635dc0e784b9075a225c4478525109d3d9e7b3864ca01f073c6d25001878a3fc645185ab11353d9e02082d9195f3fc4039402d805a3d9a4edc58b157d21b632682691fe60d54304886d077e0f044ed84b9195e3a0c77cc5390afe316a741c4b900f61824303814b15b627bc6bb8a751d06126c27184dd14be340c56c4e838e4e1cbc1d38401158932be0208a238972288c7678d77139e035c53a4a23936a27bc75080d713c1276e1e083bf04d2276c51182691d9e2a2477c8ace9447278c4f985f313d9276e134835500f6376413184bf15b6276c801486d8c9a3fcc1aa807b111e226c4368de513b740041d6486d9fe6228c2d5864d1fe601ec134860910da2b4c26789db15b63b3c25f853913e6158c20849db8946133c2b884f90d761ae46a08bab1d0526e61aa8c5a90db2a3439586090c0e0b6416e814b0972126c27184df0536298c572827710f919367f98a1b137221b444d88a303ba19324dcc3bf0782288476789da90db3fcc50d886d0c0e16cc50d82d305ba09bc0b28037007a26e406589da90db0b4c16e84bf098632bc5108a23077e226c45185b110d940362f885f71519402e2078a64a0132eac30486070e4e126c276835314a9401e0c48a72981f303c54c50058c0e181427682930bb53bb62068eed0bb93f463458d411fa1303e607868117564014276835314b9401630386050bb2176c20682930d8629727fbcff709f1400e44b88910b6221aa800c0371eb3098c07acf5901e93ffe16c81409ffb17343594ffb882a09e443f4ff98c1218141038f5a9fef275c0c88a669fa32b9c5518fd1144d37660208dd89feb2b5c2f28ae69b0b06346c24d8f94ce062453e494783de216a03dc3671b1e3fd403d89471fee0dd41b78a949fef27241b489c4928f363c1b38ff500f6251c4e38a9307022a927fac3671bde3fce22f845907b23b3c1eb46a58d4a27241bd8aa49b1f0b646c78ff180ae01640a243ed88be0fb27f5caa715320da455a4d8f86ce363a7b2c38906e22a9a4a3c3671eca251c7f5415f85be0b4c0af8165097e0792431c1ef10c53fbe7b58f4315313f167b58fc49fcb117c22c8ed118ea0f727b2cfef1ed63f947b28a989fdf3f941b3838f1bde3f2e3038605152e3fb47e58aa09fdb17b42f28a7f03ba2a7a294c5090aca14a27f5cfe51eca27127f4c5e513a53f8e4e889bf05be0b6410989c103163f8a7f2cfe506fe0e1c1b3894713913f9e2f98a8282e705242cc827d07fe37040b94fe59ed63f944e68367128d3dae0a584b91ed53f961c08ab49fc707bc42b4fe185b2050a7afc6070c0a13ac7af4eb99c9e3ae43444f979f2e2a342f88a849e1f2a1c53f8a8d142a15c47874fdf8052310a6cdc6090c0e0cc46cd4fdd94fe2a642f98a9e9e23181c7884fdb8c0e181427682970bc53f66303860509da17626d1c0411b453f567ea8a5b03ba298c7eb85e514c93f5e30386051f953f56198860908be11640a585eb14ca080426185f114c53f4e06b8a589edb181c3028f6c9fa30db46074fcf83ba274a7e6c9c90712272a7e5c4eb083e17626e4c38715291b5e53786d71b923f2655c8aa507c628020eec60703b91a1e253804914da1a1c7e48a788d0f12842f28a7b09ca29dc3438a6e9f93131430382650b75077613281dc9f8f139c5534fc594e6035c55a4fbb819229ca2aec5830ab93ece30386050bb2176c20682730d953ebe2e38ae88d971b2c3614f6b8c12181c1988f6a9f5b00f40e78c909f43182422f845915422a4c19882009f2f17dc2f98ac89f2b17cc55d4f878c0e16ca7c2c5ed17113d9e1e28be08abb18240e8855c9ecb0d9c6f74f5f883e178a7aacaa306de275a7a8c2d305b218147a3c31f0c713cf630386051e793d167a28a9706fe2aca779ca8506ee2a02547cef3151e17cc5724ef38bda3bca7a2c38307122a527a1c4c507913cde55e8f238bda2a0a78ac5ed14fd3bde54885ed15d13b8677b8ee09e1b3c341b9837f15253c36552836d15293b867708a848bc311d42f04677873a108433b4f0794ee15ac53744a78c12181c0a5832f098a126a19dc4a708020efc19d4f019e02294c53f84d10daa15dc5414f018662182422f860708b2052c78082010936139c78385ed15413c1e62285ed15c13c0625f84c31e0213442f98a629e0319d477cc5f315b53bde2fb85eb151d3bce2f28a8c9dc317b45654e9994b629c436b8a029d2f01340c581ed02dd3a0e1b483bf09520d640008be082df13440b74e7388d211da736c2eb04660c92324c4b10c9137460c08dd09cd3) (ReplayFast.packedGroup 6 0x2724541852994b2372c36e44fb83ca12b455a804106aa117c3268a590322272469880b714010586251807b08be130c2bf8a6f03a235dc55b89e9078a00b434286c102c206d42948ab90c9a29640c8818f09f50586261816302c200dc54181a5139115fe0d181a109f727241948a82895b0d5462d81e5097207642c28abe83cb01047f986090c0e052c4dc84ad097213746c1849b001e363427d81d905be0b4c2c3858503ca29f40628a0d0d32363c32f89d689f718242bf8538895b057c25683bf078213ec5678ecf13d913ee36f89b902be12b41df83c109f601047f9835500f6117c0e885890c9a2b3c4f78a5f039e35dc7d6818f1a1e130c5038a8904c63f4402744fb9fe60d5422f851b159e27bc391872e895b26e40af8ff306aa01ec2cb851b0e4e2b3c27d84ad14e615d44be8d31075913ee28d8acf095201ec7fc8a5d09f63eb439489ec8e4f165c7f9835500f61c9c4be83ad006e197427d47279372165c36f8ff91fe6146c020835508be15c452f8191139e34c41f346df8e5e26e22cbc9b91fe61b7c2cb8ecf03a227b4395872713b1165e4dc80410b2e162439b8a73018a281434c8a5d031234c44e647379372165c2c4872f86aa117c1f3872780821a643938a51034634c44df4727808206440c58d311381165e36f89b900823fcc1aa845f0b2e1934393872b0e5e3eb44ef81911a6226d2397c2df05b227dc4ec818f039e27ec687899101491cae1aa845f1d991c9e1aa845f13da1c8e01e81cf19220f9a36fc5631372057c020835500f6117c36f80d10e4619343938acf14ba12a4394ce0b00591c9e22f8355137219340af80b90d8e350435d815f0946133c03d8a0d1a623fda391c0b900f6181c2c48a7514e627e4254802d0d321a045288bab0322063c36189c114d210341948de115811b7e4dc85811fe6074425f89b900821b7c53387230322401a391ca67008229f40c589cd008201ec0c58187150e0ca46ec8ad31fea287c6078ad48dfb28144fc818b13ed1b7e1aa85cd88be193228dc6091f79057e7f983550c12057c54c84b90a363be454d451b82be2a6454a83550c12117c302851b0ac6159c2ba8a9d14d6157626e856104120f9a28dc9b909f6145c0af8a9909722a547f9860905be181c169814b09ba126c00781630a3627940f283c30b0e1e5a28dc15f153212e4303860909ba1a6452a8d83008235dc53581891a4e271227dc355095b117c1f3415f82be3f820e8c609097e074429f415f80820d5469889c50322295434c8c5a808312b454a804101b229aa027c04f1c050106256804113ca3b3c54d8ff3039e36948084041895a13ec54c851b142e010454a8ff306aa057c5358ea115360f0c2b888a11546162462d415f811a13ec256851b142e09a4020821902be098c7ee44fb895a3fcc30484b909f62a6c2ae85388a3712b47f983550c12146c54d84bf0a72316c2c08aa28a3712b454a8ff300f6182430386050296145c27d8a99099e127c2b884f90d7217343938897111e225429283c3109e27940e785930dbe40243228aa10a36295236fc07b098605748018a9e8b9b12b427d8a99099e01ec54a8355075a173423f84c30dbe2a8437e8fb314a91bf654f8a9901ce372c2f98f0e8dbf12b427d8a99093e133c03d8a950ae213e435c8ff306aa117c302851b13722954326c69907cd173627d84ad153217342e7cfed1541146e5d5866f065a05241b286c30b9e174435888bb0a3622922e6c4ad09f62a6424f8a950c12181c0a585cd093613b42728a551daa2a722e6c4fb095a2a6424f84cf00f62a542b884f90d723fcc19686070e761bf4395851b0d62169c2e0c5b3153d13ee2568ff300f61824303814b097217042ae84fb1542137c24d873b0e56147c39b45c186aa18243038727093616a626e8c5a89f7052c03d84ad0972157454a8ff306aa181427d83c313ca35dc535857511723afc2e485c70d9629522aec355154614662c28c5a89f716fc30486070c0a1174395886d093610a422085a9154512b67f9832d00f618243038605029612b4017855d0952173425c864d077e223c451872b0e5222945f0849b0d02132426e84df09f622842b3851915c21704358464d8b9a12e42ae84ad1fe601ec0a58f870c12181c55d8723080e3fc4455872f0a3e126c27d88a88b9b1574256802f1fe601ec2e684c30c9a133c4328abb080e22ac44d851f0dbd21966218d3310c9193655a8ad3077e101c44d45cd8aba12a4256802f1fe60cb403d86090c0e18140a5864d11222ad41df88a30e561ca44528be11142146424d86810ace13243378ad10d6219142728a5d15aa17341b248918c9a15747f98891077e15c44504891899e157425484ad005e3fcc196807b0c12181c302814b112235dc4ed89e90aca0f140168ab911461cac39488a50d02146424d86b109ca170455e4891899e1574256807b0c0e29bc2b988908c9b157425484ad005e01ec30385631446133c27c86df0d76101c6a08c430c99288e2b1855d095212b40178ff306aa01ec303814b156a0efc447872b17c20eb434280370d82058c0da8e210a9a2b424edc4a9099e13e435d8d41188600b44f4455d895a3fcc03d86090c0e157455b84bf0a72158c4ed8ab5099e224636f84070c9b16cc55d455d895a3fcc03d8f110aba33e4326840711221cbc6f28acf13de))) (q (ReplayFast.packedGroup 6 0x10602080b91ed600b41318ff3017e032c5028fad13d90106014802d04c63fcc03d86090c0a15c424f804114aa0644764857f0d7207ac33781a1078627946bb8fad08fe27f46f68a9d0ac2162455141a181723dac016806b1fe601ec44783b308623f2a020c263005215c405c802d00f63f7c6a086bb1d9201040d28fd514a5010603d802d0052098c2b88fdf1a821aec76483bf1fe6228436a84cb14ce16245304029805a098c7f9802900822a6c1e089ef01ae29d47d680bf140d010601480b91ed60cc401682631fe601ec303814b1d9e12fc0e8851b03ca14b46cd84e700820f044f689f113c2277c2518ed68083052c05c84bf1ed601042568a98805302e47f982df05b2052c0148a9b0dbe12fc0e885431b3629ac0d0821314aa07bc42e402983b202e47b58331005a3fcc0148acf03a23eec6f24029805a00a403580b91ed6098c0ec83b31fe601ec30284a317be1a046a0866f0d76077445284fb0a361c9c2b188b289f7077405c802d09f6297c26880491c1e09cc2e48f5f171113ee05c814b1b36130c27d41dd817200b47f981a1034a074454481dd09f5076605c8f6b005a3fcc03d845f111e06840e88acf0322297c6df80690d3e08141f441a1834202e47b5802d029629cc53a8191097e366c52841a181723dac198802d1fe6181c0a581a303122b3c52e851b03ca13bc29640b9805a01ac1318ff3008201ec54980b9154e0eb40d08aa91d9e07444f38a6d0782068c44741a180822a4c05c8aa70946098c016806b075a0cac7f9807b08be0efc7ef897f0f0e223c34081a503222a0452b81dd0c9a2ab4555850909963e0205cc02d00822a4c01482631fe601ec0a584b903422aa425483bf17c21a1436080b9036a165c555855d0ac607622cbc5671c4102e60208a9304c6068455483bf005a00a403d84a917c21a0433784b906561824303814b1c4a3634007849b09be138c2cb8aaf14ae2ab46c28265150100b61318ff30082052c05c84b91ed62a4c01681a115520efc62d855d8c12181c26e849b0f2e161455841a180823dac7f9851b0b162ac2016c04101723dac0168a6d04c63fcc2b185750a362aa2016c0b900823dac4e38e15036a2a4c25c82631fe601ec304845f0c0a052c0e88d771552279c25483bf005a1a1436081a10ac6159c2ae8aaa834318243038e21155613742c38797093502e613180410172271c0d080cf13cd14a622f8624834306847f9900e8343098c0208a93154e00dc53681a114ae1b8c32e89fe8343173462d40b984c63fcc0a580b9034214a44e789c51d9e12fc0e8851b0e4e26d46cd89c10ac6132c39189be8e4f0cc41318ff30c12181c0a58ecf097e074428d8d9b0936158c26484e713e229dc53087238316104236fc3310c12181c0a58a9b153a12fc273849a8a5314a41988ff30c0e052c78886df0be217ac56d8ae50a360794275852c8dbf0cc4304845f08b2052c5628ac9097e17941008aca8a5300dc16c839d06c736d40a041a181720cc41318ff300f6182416f860705b2052c5678a99139a3b3c25f81d113da366c24d8a73078229742738ad1042607bc47c839d06c62b0c480843511fd02e605c852903421ac456841a185b206842d38a9c8343017401b86df1b7e35b40d086fd8d3e1b761028e588343052c36f8d9b0986068456f86991fc1068636f8263077e15c428b8ff30342164c36e8ac6834300dc37e8407080228747ac82d305b2068418f88868dfb36fc2ab898a834329c40d08a848dbf098c1df8571006e145c1988ff300f61824303814b0dbe1bf4273849b09861c8c53187270be2296a393ca6300ba0e7419e8b1f14211c8e02e8723031629e42f88d6314e11c8e26883bf0ae2127c44784f9073a1aec35c8d410cde0f8c74c833b14f2031450546fd94c229dc2c9818b11411b7e35882631fe6030c0678a091f5a27c2358c2d90b4f0f8c0a1452981720cc43048607029627344e884e70936130c293c9d3023b17942f889d51fae272a05cc2630a12159c36f89cd138a127c26583bf023a270429489b508221b1c34086850d82149c05c89b70b4e26fc1028dbe8b4f27141958149031e1ac44e185a71f9d14a62a18ff31f5a396208ec2630dbe27141df89cd0ace150c28b8ff305be0b6410c85290b26241445086fd0426306c031811d03ba3fa44ea46df806e1b7a37ec8a10432150c16f82d9042a36fc48281f10df91b7e02e80728dbb10044c545978992137426f84e315562abc52b85090b320524358457f832201240b7452983d607bc6df89be89f72b6c2f28fd7171112b67f68fa084c701045528f6b156a05840208aa51ed62ad4198860908be11640a584c30402077479b41e58c1226b20b0cabb02bf17942f88abd1fae2aca020c3551fe601040af81e5095a2ad40b08abb04c627a427d857f14de068c0c58529139115fe1aa845f0e4513ee54181a5034227248078a6e84c73fcc020815f03ca12b455a835502c22aec2bf84fb156e133c196807b0b2e38ac1318fe68b2f128c0168d61078a2aec50d840711ae1e4c4c6851d0b4e0f422bfc1d10afd13ee0da815f03ca12b455a84a300f62adc27d8ab90a1215942cb89e9078a34f4016459783ca12b455a83551fe601040af81610b2e2aea27dc1e506aa3fcc020815f095a2ad40b08abb09f627a42cbc1cf0aff29bc0d181a10316) (q (ReplayFast.packedGroup 6 0x62c1198b4a89f7005c27d800f00e513ee39984fb0e2201b4073800f003a1d9c1788ee902661dfc236851b06020504051879d0f5612342428497088a16cc2d58eb108462e043b78b8d09fe172474087ac8a37121424b832f0f3a048c5b184070b662dea286c76709f703ac3ce40218042005c14a8e2889d730cc60f8189164909be12082b504dd131612082b505fa0a6225fcaa306d22afa05ec475097e02f419884790b0a365a261c3f10e2912fe05e848d090a13fa256c63308f1129e23581e4881f08b469040bd881e02f4198832f075102f605e8774881f3aa46cc840f017a124c2428331092e0cbc29c83a90f1e1e443c5851f0b661e342d58cc119e617dc67744a189421e5c292874c8943147c2908746881f02f424984850662125c19783a908f218d418e87910f1e11d4234878d0b661e2c29c85ab0a3e33a4654857719e5077617f8666817b003c00b80bd03b90dae5778379071e0e14665432986d60ddc5b241dd83ba0ca21e4c0310c910dbe249848d090a125c78487950a3e1eaa1a9c38316d50ca6198832f06522d8c5b4836916dd0ca6198832f06520dd41c08cc886530cc41978ccd06de335a182cfa51c910a4e24284970b6509a6185814284c711a475941dd83ba0cc4197826284cb0e1c7a7426384c62d7c1b88b6084c70df41b58b6683bb0e140ee420185d20c920f2c6051a350776198832f07160de466341d981d61f0a0d0c05b0679061e25284f882770f046d7411d86d2382c7b740db8a1a364429c40bf80623862022c4eb0ca100b61828029808a00b45598029094e2f5406d8a8304ca2aec2f885e7017d036e2f785f7017f2af426f8ab4812b2a442fb8ad680f717cc8068ac8808b01ec0168045156901ee01483a11bdd0116022802d15063c447ca4045805a00a42538bd504ca011427686f10052129c02284e300f501160168029094e01140ec8ab4808b01140168029157a2f5413285e5157501ee0168ab4808b00a45ea8265034200a425384e509be13ac016807b14de2a9455d8a59156a2ae42508ebc80832b142fb8a88805b011401484c5065e182430383c9113a00a426280450792316c0148df31fca131402283cd0792010401684a71c12181422e84e5085202545628a7114b62b2c29a8577031622bc2e388b8812b00a4262804507920f3422e84a709ca10a46f98fe5008200b47048095027604741348dd92019025601484c5008a0f241e6845d094e13942148df31fca01040168e09065e01ec303814b01b60ca405f854d012904ee01484c5008a0f241e6845d085237cc7f28041005a382430384050b6604ea05fca6d14d2294405f8a7a823b28645098a21144a0474508413b955a2b6c53c8ae514c6047629a8577081e062c45740db8be22b6c53c8535012b15dc454899d0316402c52b4041808a00b401484a717aa1314704832f05b2117404a8041074a0e8c5678aa715863b4406d83291bb204ec5698a1f1be6101429a811d030e139456a8429081e20c20c3ca5d14e60b7c16c821315a215bc0f78908823b1824303889c81b701140148041074a00b45678ed114e60e8c5618095154e129c262832f00f618243038a8701b6227452e40db830e38c46818ad509ca2b4204ac029066e3fba022c029012a036c0148bd503ba099402289c713a63dac08e89cc83bb011401484a7098a0cbc304845f05b2116416e814b03ba07944e389c31ed6366c10084e7139a26fc14d89d504ee3f8a0f2c0db03bb01140168029098a0cbc304845f08b2052c7688aa915123dac10081dc808b068402241dd9f0a2b3a022c3550c1200a41978607098a227401484a7008a036c1aa85a91399011603d804501b627044df89d10316340a06dc02d01ae032c53a8ecf13c1011602280db1fa6294206dc02917aa13c406d84a709ca0d5406b8a7b0bda1a1c53440458052129c2728bd513aa17b44e182651fd100b601484a70992131403d845f0296145c01681a103ba01144e689c10ae2127c0f289c707ca13a44df818b185107964e089cd05be0b646cd84e7137e164c4e882130316218a022c1e50052011422f865d07cd07967a1802883bb00a425381d99ed616a20e8c4590bc102fe0c78e3080d73bdc56b402d805a01ac01484a7017e06847e285a9076201020d0c095005102fe02084f1005a01ac01484a706c20ec2016c029005a02567f28df2805b00a4253809509d201041ca83a109922f5403d802d0ae2127c06d84f90d722eac06b8a6d06a62942016c029017e129c04a84e509d201041ca83a1005a01ec3028aa714e6297456a8575031222e445785d11bbd036e03582df05b2306c0d18c82817f00a404a84c5065e181c0a5854c817315c42b38ad0812b00a4020839518b501066f78028805b00a46f780291c1237cc22f84590a2e0f7404a84a7008a0cbc22e814b072a316c2728eb5085d00a605c80411b7e01a437e80b91ed600b413180bf029602e40208d9b0986393c0148f6b005a01ac1318ff300f6036c1df80d714f2068460d82930f75068644785e507663f5c53d40db829602e40208d9b09863dac7ee80b90082393c14985ce808300a405c8f6b005a098c03d8041017e15c424f81a114d6295474b804913fa036c1f18a9c8343098c014807b005a02e47b58041017e15c47ef8d410d763b2452881a31faa3c0205fc0d714e5) (ReplayFast.packedGroup 6 0xb6416e84b5096e2b9c55184af0cae35846e28acd1ae6316414e410f801e04240a686090c0e043c56b84e303da126a087ca9100d6275c0c98109052e3bda084c273152200a4527806b13ae066401382d90c0a0b74533829b053207a455883650cb61954257812d15ce2b340b3842302ae2e942528ad6808f2a440148a4f00d6275c0cc802705b2181416e804704e6043c13c8a67053204240338ab106ca196c32a84af15ce2e940b38fa315ad09e616c806083db2a440148a4f00d6275c0cc82d305ba12d425b89a115ce3d54126886a821f0b6416e829b00ca0a72023ca910052293c03589d703321174023806900ca2ac451a810f15d210bc7fd410f8c0e18147b44047808e2ba40878f6d1561043e53384db008e2ba45488029149e01ac4eb8199004e181c302812d159a043c57384af0ca619bc7098dab146a017c2118a0d0bc607d42728ae2821f18147bf404794ce011c5488029149e01ac4eb8199004e09dc26c865b0caa12bc57381ed00ce2ac40878dde83db2a4403589d70327046c51a410f9a1a3d52035ca910052293c16f82d905ba043c53e819300d6015c02d8059141a08445338a35053207b4762406b952201ac13c8029149e043c53e819305a60b741258ae704da168443a424b8c0e092a13cc029149e181c124824d1bea2b9a125c4b50b6501ae548806b02cf00a45278249049a16dc573406b95ae059c035807f1562133c0148a4f094a2a440878a7d0326092c6de8aa300620db40ab86570caa358435d8be109f219d41de85631bfa2b72125cad7152217cc573416795222b3413c816714ce05341258d9b021e0a7c2598c4d0a0a155c2ca429f812a2b32125c6070c0a1174125867f0851092e5668fff15223f6c13c4167959a00a45278a91021e092c51a8167156206f46e8416785b20b740b382991eda28d40b38acd0052293c5488a7d03261174574842d08260a7a125cacd1522092c0f4827884972a440878a7d159a059c16982d906420b7c558833d04962b8c10981ef037a23c219ecacd152209e62f78ae8849700a45278a7d032613947d981bd86e22afa087ca910052043c1258f3f15ae3bdc0078abf0c12181c13c8a67029a2f2c52084ed093627d40de8ae3097a132c2b58411154509e613c85f7159909e60148a4f094a01fc5588ed515c613947d9424b801e043c5488029149e182430382d305ba092c53381810e4a09e457484df093612d44d0900315cd09e616c82dd0b7e0a6c5de424b979613f40de410f957e2a440148a4f08be0b6422c82dd021e299c0c0833d04962a8c1be8369159a2ac472b807f0a0228d414e8ae915ba0f5c13c83bf10f9092e55f810f067a2a440148a4f14ce060401c824b159a0dc46a28ab0849712dc5488029149e0b4c16c82dd1bd236f46ab8bdb04d6092c51a829d15d209e4433433d95ae0dcc1c48ab1159a01fc77b410f957e0b6416e8a41021e2b5c1b9838906fe2ac45668aa31aae3ae2087c45f021e0fa20d0c029149e0cf454881990302068219ec029149e0cf44eb819d03062b5c1e1ca67038e3ffa19ec45f067a017431241a193ae068453341bd95ba2afc0148a4f05be117c169845907ba27d40f383c3037a234a06fc0df1a3a0b3409b45cf88d6364c20e81408b9b0c0c31645a98a7a12f41ec455d8c0a18e2296c2b110d107660ec87b88a1b16ac23286a08987116423b44a78b561a82251ca77032a2742250c2b51ad1125e17f822d1a59113e180844e89270a24170432f8052290c51e84011495098e0148005037229ba0b1c2df0ab9003e0078ec2803b0dcc1c68b5e802f00146498718801f058c197846b1a3611dc0b1832f08d60b4c09c802905be005c007801d0b1216040f082630145123623283f701d6072a197c163065e11a400b82630b0211da197c32f0e1512160ca817f032e2cca197c48d002e058c3838635090a125c19785b30e1a33d466a83bf19d9123600b81630e0e18d424984850a7e0cce1808e6c8663305461181891635079661b80bd98aa062c6104021894600c40cb8db8802f005c2868163094e008413184c30e15008624984850a7211a40f240178a1a008400b81630926121429d849703ca11a405e85b30e1a33a205ec4a10f621d442918798804314342538332802f143405e8021094e005c22440218a1a02f40b187070c660c0c17583230c660c0c18c80211f85005e24684850662005c007832f0a59165e1758e608abb00a40f0452d89fe3bea28dc02905be0b4c11681e08a1b124c2468d4d0ac113ee11681dc889f0bb418f40bd817a058a1b7c37b16c10a4e14a832684df0ad419141638f561e742d5843d08ca1dfc0b183330c621eb413782930dce1bb467e83cf1a32102c3d1844f1d6239243b742938efe1eac3ce85ab08ca0a4c0b183330c621eb4249848d090a005c00784970c52183c3b38749046633ec3b785db0e6601cc2e4806d17190cce0b186370c0a1e9c3d587110926121424b81e508da3de429c836f0f3a16cc1f885ab19d1058e00b800f0f56029c27d873300e601b4246877f0e220bb4745801702f2003c119848502c61ccc3a5875d06660cbc3308b270f2a16344c444fb8efe312c388426f8e22143407387ab023e13ec249848d090a005c0078497003a0bc477481330f3a16cc23685ab01461dfc137873300e637ac27a8b371e12))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6432183bd0ca6036c29c866f03d612ec1ef8147957604b62f2814680ef01dc01482df08be0b4c22c83d91d81034602e852880ef00cc16c836280d7017403b402f8432012c01482df05a607840178a3d15322a6c0dc8197109e01ac23f8a9905b23c347a28c59028101ae54c860701a201ac2e040d1953200a451e8197153606e416f821905a60784427406b9e1a3d147eb85e5154100be22c845f07ae012c014806b005e131c068812d02ce001455d807102be3c320b3c00f025a15cc10c80290c12181c1df837f12fa01c43c485931496126c27285e5149904b6007802905be086416981e10c12181c5228ab503720efc2ba88d311b61d141b485931f8e126a068c00f08b2117c1eb802905be086416981e10c12181c264849b01a2291455a81b9077e1d12068c14d099a13440968a59077e1e22017c04b00d6116422f83d700520b7c10c82d303c2034401784cd09a204b40a383bf11a606e45269005146d051e55e900514b104b61bf8f0d1e8a3f5c55e40d180520b7c10c82d303c2012c16c8a45156a06e41df857511a6236c1b485930b4e2a9a017c45908be0f5c01482df04320b4c0f0802f06fe3c341c380051392065c02e80d1078a38f44f440d18432098c428402f8ae612a40148071000a0efc46981bb13ba00bc0d1818b137a2f2c51b402f805236e4017854b141d01c62b984a9006206e4298406b80522adc5238acf0aee00c4258819706fe01ac03886d50d76195476f815680e313342688b89200a297a035c00f159e00a43048607098e2b6c03584c909a2126c0a68a5e80d700a452384b100621b5435d8d410caa02fc2d7815680970b6402581c70281012e02380710d46138422f845900960e5c2828dff1b620f5c2c8806b14e229bc53a8a6b14f20efc1be840112f501ae16f82d904261384281849d00520b4c0f0845908be0e5c1eb8355025a0fa40548db301a201ac0028fc9028e2962035c02902ce29245308ad900d62a740bf83bf10a1059e014816703de051c1978a47147a0efc47f416794be29544ef837d0cb1051e0bf81ef10b610e442f40d1956603444f5412d85be0b64109802905a60784096814702ce05cc5598381139505ce1c2837d1391059e0b38173037204244a38a5e82e700a451b832f03de23ea0b3c84f11aa0424197414780520b7c16981e11492128c4e88ac7157201ac1c5884e80973f5c16e82d91cae0a8c270802905be0b4c1cb86f51bfe36c428183b703c212740a3804b149228dc5238a4d145228f452581ef09aa1424028832b02e5012e22c845f07ae0b7416c82a30c0a012c52c8a6514be29540dc83bf11ba1724464404b82fe059c025827d01b22af2025c17f1466012c518416790ae212c0f7806a828f116422f83d705ba0b64151802914a229bc53a8a3914ee29ec5358a2b14f2052426a8509077e00c4195827d0b3225241e885ab068504b654a80d71389043e5288a6f14ea0474535410982fe06544df40958052294451c8183138101c602385190a0901ae0148a4903722b62025c1ef03722122023c06b00962b5c0238029149e01f44eb8183078501ae038804b15ae01ac558804708ba042426f8f3d012a0a54087842a821301c40358ab108ba0424214842f097e355c4eb8375157d043e5e284be821301c40358ab1088e06f456640958c0e181426f85d880e3181404a840d00e2299c7ec8faf113101c6007804b15ae042457184dd012a10340358ab10052293c30486070c0a1c9444b88991b62126c573849d096e2a8c038865b06ca09cc2e885e315d10426035854318b502560358c5b001e224c0258ad700d62ac40238029149e1824303845d09ba1c9444b8db109362b9c24e84b7154601c434586c314ce071c802842e80e300c46a08655017e16c40ab404b80e2011c084900514ce02540358ab1099e00a452782d90c0a009c1bd8fb308fe1394571810f1dda012a087c029149e182434585a30caa1af43218187036a158c2b2853b15b9042604a806b15621174574807d13ae0dec0848a35085e1054449410980d62ac403e89d706f600a4527802715d2025426784a509e20cb40a386050212299c7fa812d04e6043c1b286cb15ba196c6e085c70b8619541ff89870a3a190a096c06b15620dec0148a4f004e133c2528605025a05ec2e5816700962f7412d417b8d96171c4a24167836a13c47fa837b0052293c01384cf094a0cb40a385cb0b8a012c34585a30caa1acc35e81570a3a061c1248add0ac6353a096c605130e17244a1410f8c0e361a084c06b1562011c302829106f622642e4887a812b00a4527819d00e301f44eb406b8052293c22f809500d62b5c0cb8185033a29f453389d7148213bc0bd83e880d702540d08a2700d62ba40148a4f05a60b742708db115ce09c412881091546101c49085e7159a36a40384109801e289c0148a4f15ce094416e82d304e2182430384b7178a126c56684050ec9025616c8141012a0d745664095812a2a8c084837d157d0426007806b15d217ac56b84e10c12181c08487250935042625a85e715cd02560358ae9072e17ac56b406b83d23ffa023c047152201ac79e8ae90bd2092c573406b9522181456b85f31dee3dfc57340478212043c5588689008e2b5c04a8ef7083e2b32023c109029a043c5588d9b09de011c5488029149e01ac4eb8199004e) (q (ReplayFast.packedGroup 6 0x524545807b1be2278a0a4ca6914fe00a416f845f05a611642c08a83151207841eb81b9077e234a03dc19700f504ee0cb86090c0a3d6c47e8a8b03e2132c6f889fb1a4a278a096ca69032e0b4c16c84590c0a2a0c2bb813b13c601ec2ab819280f72a2c72c84cb1a4901c653489c301ae2a0a027c5f7021d0136001810f008201342d28f96809b05340268a851de62a341c18d9b098229fa026c5f715923d14007814d0c12181c260849b09da3b82020c10f02f604b4026810f000600a40bd8605008e0b4c16c82dd1dc23e5c02780411e8d013e6dd826b1b3d01062b180410bee272c53880d7156501067708029150a28ec53489c314a629fc252857f09a2012476e807103d62a2c7698040809b043c001802902f605b4023804f02de158c2c78589008201ec5428a3b1386294c541900d009a3b240658dbb13f61aec4f18a7f1a82195401d8dc680f7010422f845900f617dc6dd8ab3152e0f5c0a4416f808e181431b845908e9013e0878003005205b40d0404d89a2061c35c8bab0cde1294026816f1c1e2a2c13b8275009e2b8451981e9155505b601481bb02da28ea0ddc0290336063c51b41a185a60b74135886b0b6e03a20c9c31f08ea18f20bdc00300520b4c16e817b1ffe39a413585b682f7000c7cb810e82db066c0c28a5282d72a141268ac882cf00a45468a4b0302298a0b0c16102ce230428f88c482cf1494290892482c3249c4638523126105564ea8029137a270c16c82dd137e0a6c0c08eba821f058402386f5021d05261df888e821f011c001816105b20b4c18f845f1ffe043c2ae8e570b0a0f92087c2d905a60c7c0e840e9805203a451d8a4b049e283a074c64f049a094450a40d1896601aa064c10f14d901ae2c5853a80c70c7c442404b8102050a017ca41019100ae0148197031628da001c04700521814017817b0006129424f8a391dce291a001c003008e00bc074804b00d603440bd80510056018c13980290292055435d86b90caa2eac0b3816d02d629320b6c0290c0a3db42ee840d0d8628fc0b5c0271aba055a0b3c31d01aa29ba0aac4d10c0a13e42b18639063a3c1a0a4c0e901a205ec0018051005618140b3406381aa2962028c0290322067451b402b800605ec0688047009600bc074806b005218140158a771492298418e84d10092383c33786390d72158c0c3402b800605ec068802f008e00a430284cb00a20124707802b0cde28e400286b9063a15ac76486390b1e291a028c0e914b20354001402b8996383c33786b90c0a061c2b1856b1c3629ba001c00f032605ec0688047009600bc074806b005217fc4e089c9137e27444de89b3063a13442b584a5030a061c76a86bb0d72271c6a086550cde1b140b789b700c600ac046808102aa000402881570c8626ec0da81e913aa000c0b6893303d608e4083858f051a273c2478f6f0a1e00fc4e2400385c6000c0a4816b04f608fc0d08ffd0a91068628585091c19055601489bd030a13440c386b90cde311c707402b805226f4304845f08b226d401581550c86273c0da858f0b5214ea0b7c1f5009a05ba0c9c2d91af605020bdc04b02c32ad403e80d513990346025816102f601f406889cd022a0d74517417b956a2b0c1be838b1eca2a646b889cc82c301f40b0815f02e705cc1c6837f138905ce6e489c882c31a94293838d02c1057e30388bc80d7057c5398a6f02e601ac1c6838906fe27045388a6b1fae36f4560417382be29cc0148a3914a206142688a6f0c0e1ac4536817306ca1b2c337840d0d7237840c38a7b0ae2179453a81d514f105ce0af8a73005228e452881850c0e18141398d2b14f6059e2e4889882bf0c742c4855c825b3f341c6838f156503a607482d902860b641078291028103a662d82d91a7e050206dcf0d1fd503463528ab5139a0dd455340c98dba36fa035ca7314de0dcc536402f805e01ac70380d100d501de0cb817f14b901ae10c802f00ee012c01480c901b601ac00280d7137901ae03586a5032e213a06dc02901b603a40968005137a032c4ee412d836e04b44f440db8432051c06b8166819300bc02580470192036c0af8167805226f40dc89ce82bf0864023804b005e032406d80d7028f098c55b40db86aa0864014806b028e00144e48197004e036c321414780d600a410c80770192035c4de81970aee051c1f1859310a9051e0358029043201dc06b89bd032e051c4db821905be0b641088ec7137d051e0078e590c12181c32284c10a4d036e329866f01b629640a68d9b0982051a06dc0490dad032610c80770c12181c25e80e90a7614fc2c0852b00d6036c4e480c913d1036e10c82df05b2084c0af818b01b5057e01489bf146e298461f89de81b700a406d815f137a03244ee415f836e04b606b89b481b7213c424838d03de2742035c06b156901de01482df05a6077c074816280d7035c4e6402f809600bc06c8ab4805f00bc10c80470052182406c8005152a00c4258819700ee2ae4265856d00d6036c62280210d760ef432a853f02ae12ec4c18aba81b73c34303815f1b0e2aea035c029000a065c54a803104320b7c16981b503be190c32a86bb188a3c341c389c9006601aa03bca950052001430486050b0201dc4e4838701b606d429e88d91f220ef40f58abb1baa1a0433783df0259036e1c385810052001401886090c0a) (ReplayFast.packedGroup 6 0x9961bf826485c70df419d42df854e180a162c0351a910ab617e84a082b312c40ac41bd837a20120ffc4b903fd0a3e297828e853f00a451b429d8052291a14dc02914950a660148a48852f00a44de428380522912140c029147109ee0148a4e84ef0bdc156425d8c363cb208dc2f10235096e1578282848f0b9c2a84207805209720eec247067d013613d8277029a053c10c81dd009a0b341758e790ead0136006801f0432081c12d8281009a394a140c75b0c6a312a12dc7570432053c6a84207966214d40a7814b03be003400d80a0809b0bfc026825a83bb09ec13b8219050207743af822b0e39077610381dc85033adc3ab427b84ee09ec110872084f708641758b3104f60364180814d043209341928581157207bc52c427b844a088439a4279829e0544302830305c1084e2358475026e11043bc80e7094e1dea0eec1eb029a00340a7814b092e096c17581dd0a36000c0ef8d8b06ce0ef41e983e3042605340a582790d2628dc76c8a5484f328fc76c8a9284ef0864010874283cb05340f2817f18c60614652417f82fe065c63e4275829a052c198817f032a2caa126c24d0041096e17f824c8497110423a423f965a06145b5402b966237fc015421385d6053424b822d05fe2cc41268c49005506e63178e6a836f06144df4147888211e2068c23f0955032621b85cb0bf101de302830f1a4501ae0a6814b186e399c64340218602121c24c825b0c0a0b4c03585b500ee032419286370ac607b40018367092a05340a58a4b14c629e40db81b913e62b6c4a780d1077a0f4c5698a9f09a20082064c25b05a60c9403b806b090e126412d85b5092a18d429d821301921ebc0a3857503da29e2109c487093216d40f68ada8193121c24c85b5029614841258a4b037229e203bc14b00d6121c24c825b0b6a07d45258a79029a35fc531406b84b60b4c18f827504b60ad403b825b00d618143a98227019101ae24c8605091e176c24384ff029a052c064806b14ce05fc527406b892a121c0a6814f02961614035821304ee292451b8a4d03de17243aa4277829a05fc5328a5f0b9206e43a040c9891e121c2818495029a052c51c809514fa37e41cf806b019101de15a807684eb096c0158cfb00ef0b4c36882a504e900ae0a6814b005629cc51c818514a100ae0a6814b005601dc52242758c0a1ce4396873d0e361c7c139c2e71eed062e0c58b22842313ac1088c5f03062d2a136cbe317da062c60241e5829a052c0f242639676060c62b425b9a460bb4006801b013e0f540068cae84a318d4739424f8b5a1c5a126c14f02a20bac170424b8ed216b43d74211832a05fc59b41198232048c094812b1609046608c8b5502422c2a08cc127023e2fca08ac1190422045408f8bd684230464585810d16290466091812902322c02103c495090e02741798539166107c6380808f0e1107b60f881ed0ed507c62d681f083eb1cfc2d6874e83e316bc3d041ed8b561d920eac08f0fc107461948b5e82c708547c68060809b00a416f816303be160402641a7834e124a0e5c30b02e506f649e8771129a06ee176846b1c2e04dc0d0cfc302d639020c9c3011f7d061e1af842a82f718cc181831882e7050c007814082df0dcc1fa869b1c0505ae040803b001d055e0a182cd027102fe2588403017d02ee57f80ba82ab18141878d1c82930d1c04c83d88277177c49785d8801f003c682412d801e1aaa08dc00f1101043e007884c81d3003c78940db801e3e22062c00f1ea502be007855a80f7003c1a84071801e1532031c00f0501018600780ae809f003c777404d801e0b12024c00f0a9d011e0078eb4808b003c6c44031801e126a011c00f0045009e26880490332009c1578e0e804f12940cc80270cb619546db402f8c6e029a001c003021e00bc018804502da00a422f82d305b2181416e8047009a07a462c8421053611fc27383e90cee05cc6fb826b02be03a4433815510ee21c41c685d11579013602382d905ba0a647af804d02be013c55e837f1541013e027837f1e45013e0af8f14809b011c16c82dd05323d7c547404785ba1a9427880db1b7a181c16c86051aae0a645478be90bb50116001810f006205b4017872505b205040a182d308b21efc00781370272111c01d80811d6900c60188003005e00a416982d905ba0114136848b00c235547588446808b000c08780310b6e0b643578c4d151d00c6001810f005e00c403e86a5000600bc022807d021e13c40018c1b05a60b6403140458062081c10283ec808311940e5403189de0b7416c8c591d7100be08780030c1201040a6802f1dc23e5c022804e805f0134020814d021e000c014804714862a1454b819b009e366c01886bb1dc207a4516811b139600bc5388c45158e0f8c55980c5140500c60148a4300622a140cd84a51a8219540ab816b09762b146218ab2808f01040878003008e013e303860508ba19fc7704047821e000c01480470bee28ea023c041009a043c0018047009e05346cd802f0bee127453f89c300620674038807b0b1e16245448a8315160efc2658db880f700c4038849d130a3fe454584cb0be21b546dc8a8d0d7612ec32a8a890a4a3b6a038c5631ff22a2c2b285f1151212ec546404f808201340878003008e1824302804f14fe29a4038812d00f6158c2b68f5b151501ee5348a7f0276))) (q (ReplayFast.packedGroup 6 0x8be10e81ab048d0856058880e82ab0b3c1a786b481633534055807111e602c40388155119e0b9c330895d1d2236644b88071042a0ed44b284470df605242e480db0d1e24e210ac071055e0ac449c891902c70bc40fa415580e211ac179809d026e07d44ae80e7037224e423389711b2610c42e48965055e16ac7448305024a1b6a058c0ab00e223cc038896d08d602c4467866112ba39cc1da863902aa1814187803101323abc35a80bf9ace356a058c07108d60bcc04e8cf7026e25740468091012e119c28f807b078e0c3c4b840ab817e25aa010c22f035a0bcc18585331dfe3cac010821502c602c4055824f1e3509561dd8f56849f116403141e59a9a1fa205fc9a703ca0b444d280bf11c220e404e899b131e11942d583f10a3e182c377864b0afa22b2126c0eb180502fe30288391a9a242c33080bf131d07964d48d4d134e0c0448582fb10720bb412689a50a8a08940f288e1013a1b344c7424d934e242c41c8301049a08cc0a086af0286266c222843d0b56093c49585b701d6326c60180cd001a2f02127c90b1e9633ec4568073129605d47b0424d85da0c0447081e58cc207944c742139dfe04ea0fec5b11d0d07de6348ee309fe12cc25a84b7097231ac6368c65182a147c2d685ab079104f62d58e6e80cb3a8c0ba8065027907d62358e17026e00ec025c3070096037a0f8c3090bae072a0f6c63f014d079e04980990029079631580db0285053e30f86210b7e150c0a740db815a036a0e5c3190c5a155431f40e587f6040407680e482370c2c08d41938b8e064a0ddc16905090686223847883270ac42fc418185e6354c0488137012e02ba0b9c06f16dd05b6220863908f105ae23582f31aa6059e006813682a30d7c21583b91e4e0fe41fd85850af2011c1a4802a829f0d7c7198b38829b2ce43118da682970ba4628412d8392081a08dc0270289043e17b8169044207da078c039074a1bca074c03b1f6e03c206fc0530281036e1da846d0056031416c82d30282003c09b40c581be118205fc2ed03250036006816a815f00340e5407b801a05ca03bc00d034101c600681ba801f0034007406b801a04b2031c00d0235018600680e880a7003406d404f801a0312026c00d015d0126006807a808f00340384031801a116a015c00d00c5009e0068060804700340274021801a012200fc00d008d006e0068030802b008c006c01b002a053c006814d004e01dc010801f0056014c0398095057a0c1c0878021003e1c12015c021003e0aea010c0770566003400a8077004e01cc131401f803e01dc013848f00420bac015801f004e0c4c126401f804e007c01081b500ee05340068015029601340398254803f007c029c077044e013200fc01f00ee009c035401f803e009c0a78a7d04ad007e0138bf100ee0534013814b04aa01ac0f28c63186e123c2438015003e140c6fc8367074e0e7c6448c9d191602fc02a84db0d022eac029835b1bba30442068e37196502e617d8bce80ef1c843988027092a123c01081b505d6165c39e8301049a0c9431a804d1d6e1cd42b0871d0a8a29da03ac1ab03f9009e243814d093201dc03a80b9063a164418d83150b12348c00186d10b7607b45468ad315760a6c531816715be009c2528ed513a62ab41ce8f96817301dc03a8233092a123c243800d0932006c05c87491cca39cc0b6809f03e20ba40fa85b3179102e603a830101720bb47498150817301dc03a8233001a006c04f80b902db0c04691845908ee05461978730817308cc243849902960ba438786ff0e0639cc2da8153049e07c45d340758efa1e0c05c870508d601dc23b859108d619f43c28431091e121c006814f002a126400d8075049616cc3bc877b0bb211942d5848d0b8e1d8c57282f1021e0bd410940758f0a123c243800d002a126403a877300de054475885b30ef21db42ed85ab0b922e320a8c7730f0a123c00a84990ef60a342ec85c716ea2e0c1b98b6c8173364c382407780ee1e0403b871300ee0bb439a879f0f5e121c0068015093201cc180806d1a4616cc2d589d280ef01dc3c180770f5201dc38b807705da34dc05c8301046e1d8413c87b30e72054413d81d281730bb42358495090e006c17f822d1a4614ec782845f1ca20bb4243801f093205444c484c30b660c747858d6680ef05b405c8495090e35343ab818105e6027429c877703ce147c233808d078e01dc3c2418181721c120b6c23d017302e418d82eb001a006c176809f05d2121c24a853b014e121c24c8e730b6a07c45e48bc70a4207d205ccd4d046e0c046918003092a123c6a682790ac206d40b6873d0e3a151405c8ad903ae27c40678ab881730a641b3845f0a3e3b6454e83e51572375c05c416d9a9a0c0469182790006117c22c8495091e15840a6829d02da09d419681810a3e159c198879b0a8a1d62198c45f08b20f941eb8dd715690cb624a8487029a052c29c81d707b20f946eb839912510a7618e832e84f70cb418e827a83030a7452f8181151109ee2478487029a299c13d818509fe2b5a197c14d001a348c533827b0282060c6a489d6865b1254247814d0c2a15842a28d2304eb0a64545818114c1079e0a7814b05e6079a131c14d02960cc413a82628657393c6af43298b8e11f421b85fa8017002c003810a84eb086413a414988da0522190c3790651) (q (ReplayFast.packedGroup 6 0x52649687f700e22472040c0811f61018e2e484f3124500c62208d98801325d46c9846b02aa25bc033896907ee00240318149026e0b3416982f31a2600c20a4c97500c6012c0aa84310292004400c8d65009d05264ba8063009624fc0aa896f00f60c3c0d8897880c711ac0ab86b51c2e02b4166807a801325a40aa896f12ea353447b8d93086211ac004800700c6247c14d85b702921ad46a9803507aa0fec11c867d12f105264ba846b0012001c031891f007600cc0758b1101aa2ffa033cd93088e0ed4235814901b604fc6ce85bd00ce1adc09b415592ea11ac12581551b320ed400185cf018b031475582cd0c5600aa0aac96312ea3ac449f846b049625644b48155067211d415783e112f217241f7841100de32d46688b61056e108c7e0833d048e3ba21f0c46b0496000c23a8695061e376c2e7842307c218b2208c97505e607d449f82af013a258c2358137088204144ac834f12d20adc697416b82d6376a207c46b1dd10f0e5e180c7170d0b6e468897512be198447a42c387860b0c20782db0702334a207c38d18390ef62db83bc85932344164891a88173e3c4684405880a22ac2d6886e880b16ac2d7887484ff09fc45b4403827e05041668f0287db034c5c6404187ee10cc020419383261b6436d8cfd0ce639d430f40998132036a0e6c3ed039904d66878e2b026910062e385cb12810ffe075880c87f70ac41b742158ba20852131c61504c50a162328284836311bc0d843d785ee0f5a161c431058501ae0358e4086ab0d543ff43f98a4226621f6c5c70b96201a1f4ceb10155085610a8e4c86d716ac1a9c6470c1d0b5e16b88dc8643317c5a5819119450a8e6c08e7c82ff171c44140bd876a0a8a044c089017a05fc04441d1964207441b5832106a50f961ba8cda87bf0e9c28243dd80c204ca137c2e904dd07de27a81f687b308746d043d78356086c74a43d38b561fca1e4c2ed0791098e2e3826287a316ac3e141db855e076a1e4c46d179a01dc09c41b388be06ca146c30f0dd63c842eb810705190f1e2d685f90db21b6c3538cff082d037e18380de834b06945928c530322307a1e1c2c307850f165ac811f17e906960d28185033a2cda0d2cc7b03062e020c6c3c5031a063c0d28b34831b31e40c68b7e85870f1c16182da878f0df41c4838b16c90f1665f8b59032231aa1bbcb710d920ddc5b343c397a62dba1dec1c319890ee606e8c0084eb18741118274876f137c6ff4391922225440b488b6870f0acc194c4f506510e1621b836e85830b0468f4383886e3e0a1b7c5c71cb63cea198c3091ad233ac198862c86db05ec319842308f107ce15481f286cb11bc2e386cf1a76397a13ac54504e90d8e2ce8d1886c30d7c6cb824a850b0fdc142435d88820ea2123c0ed009d0536125844108aa115c0a68478816f119c28f8247016e0f1a13ac6f90cda1bdc33c82748047008c316433b88823c7a16dcccf19ba0e145b841d196420dac0e8418b83160b6c19d41c18cd619e40e042878fe203ac41241b19c9a03ec1ae41af856a313a0aec2eb02ba0ad45f7415d8c0a0bbc74f81af061209040d8815d02b6008c0298ef1051a0a1a12dc2c108f6096a1aec5d108a10d6e6b2814086ab023c3e74351856614b21a4c5231cb9087e29289b083830aac0dd408d811a06ac10f81c0866313a478b42cf8aea0b3a0f0c2b303c1052e17e814a85ff10d424641ad869a06b417f822d05d60cc2064c2af01910d0e1b48864867f007c0a0433d85e203bc09942d791d2147c475408b82860b5c045815684df0bf4137433b897609c219ac3010201047659f8b3d168e2ca408e8b1883030bf40c0403d845a06b4175803c8663081c0ef432f9dc613fc196c4b31f510c6e1808eb105720c7a18cc4830a0d078615782b110cd04060a08101005500f6207803d03c102266318ca5030a30da035c301028201ac044841c860b11fc24442f5991e0b3c671856d19cd0b3e2b4857319c9062e71c817082eb01b40c540f781ee3a8c73d817502ee15020c5ce77090a062c58b42c3871e0e0c5b042a7926e24d419c893285473a3c013403d807a362a146c69905190a7615782b112250a6e374891f0b56245a14cc2af10f10a3612082a2803714dc297801a850b16ac205427b9d5a09941b78cc684f3024404b801e8117115c045401581220052022c2d70d5e011213bc30b02860504080802684eb172413b425583be05c42598e3481a30a9c068410581ca3d2c027802b020a007c022825481eb00d407a4015812e0052131c9710b9224e212bc87f0b9222c2127c0270285090e31a8332842b3ccc37b41e7848609aa0f2c1e71a710736400883e815701d44b78075015601c441e41818c0e35aa05cc46b030102c617981f480eb02c410a80ab00ea09440558075104e18d41808e6d0fb219840f240758156093c055883b04ae20fc72080a91a9a1fa41128545039a1f641738521035601d405c85130cd10736739883b107e35343f485451b320ed47e1830108d20bac22388310b5607346e78391066a1184288856109ba122c5698a79063a2a3a0e6c46908860a3c1b083951d0a356c29b81d7039a006c53b859f1959095e3198e72849f20ec4138e410152093c41f81e5048f1514123424f9c8202a46be86330a86091c6a587e8848f147c1f882250c0215ec16182bf1a11) (ReplayFast.packedGroup 6 0x7041eb408b9a9a092c40880e501de013c015801f02860eec04582d90262118421286be8497092c17888108497204409b820b08da0b6a0f7cc6d198607bc64241df8c760ef20e5ceb1127625d41878ddb1a9a07b40e58555084e110c16d820b03be246a105c1051021077e068896683170bbc0b8818b03bd067610586990c5906460c88c6f030631020c8c19d0322305a123c22f06e62de211cc00518e23c94597422f844e08b41c4837116d508b61c6838b07c9089e1bb86c9071e0de466c4225849638fa109c3a10a09008e1848022803b084c13d82650039087e12b817f8b9605fa10eccb719760f045dd421384f6084c1c0836916d5084e5b283751995083e21e81c483fb11fc4d141f992c2003441540638562018a0f1c263080225c20eac2010ab1071615781e283630fdc0d8406388de171c21b83c6808301043ef81d50b5a09243eb80f30b6e10f412640418fae07143ed80411d6211043e787d300c61f420e2c1d5049207143f087d700823ac43e780f30b9216bc0758c0b0b363022020c7d703aa03ac3ec81d500821f7a0eac7d1038f1f6c3e681c7038a1f843ec846f1f8603e42e381fd0f9e09bc31a87dd03f207143f08e7f03a907f63e681c7038a1f843ec85c708de3f0c07c8e4d03f31bdc35486cf0fad071e3eb81c70fa63ac43e78fc301f20ba418081c50fc210ec0318323054a1f7c0f1c5c905f216ac0ed81e18df60b0436c4063887607143f087db0c6a1f74157806303ab35343e541c78fb63ac43e781c50fc211043ef8d990faa071c31a87dd0a7a172428f8b891a9a3cd41b041c7828e1f6a0e2c7db0c0a0c3c3e88fc30c6635f40bd8e4109ca1f7c10687d7038a16ac3e6826f05d21f3c1078f9b05c2084c19187b5087a1f2c12c842302d231da0e2c7db0fa21f5c3ef817b0b7e0b9415886fa831b00343e241819a9a04ca0abc2031e72009a099c00d0fd5020e24880830301040e2348e848197075441740b585ae02d429183f8816b087c4cb40ad8faa148441640718fba0d24415403585ba00a4135402f85aa0ae2007ce3b0c15003618086af05da3d240068071001e005c180814104f23ac408283d5063a07840fd40178666029a007c00f001a390405483c91d620c0403882ed002e029c19282d11d1608644ca895111ce26bc488839105ee06ac753822e802f0f240078071002e040c168844d0a7a02d400683010d5e390403880ad020200d4017807700c2032a081c99511ce19844d740cb838616dc1e1402f82ae0c7401740b5844a0874471402f97d6047c5a34017801e0f247208071016a240c48788bf1222190429282d10dde243432583f10afa2182007c00d1c82003c01a8334801f00bc00683c906021abc7208eb100e20bb4081800f002e0c8c0e280cb089a14f40ab80ad00c202d408ec90f11de034447640cb846216442c78903121e22fc03288610a4a063200bc2a5063a029c74588ef121e241c13988be801f003c03b83d4801f0c0400681410206113c099800f0842108c218802f038a185417683c91c823c0c23186af1d6201c47088c91007e005c08e80cb0b5622d2065c06d044e032a08ec5ab11c9032e58184071679005e15280cb091626ac6f581c700da005c06c811c838f09fc42983531169032e065827f00da08445a58b25038e065c5c041338602050472083c91b463c74708400f820604cc1808141089e071c01781c500e2003c429843d04cd003e00682ed1896185408183c91c823c0c18d802f00e202d44308227001d07160388d4d120d04ce30a810305da00341e48e411e06115422782a508c60c040a08eb100e20cac0998175114d04ce195817504fe214c45a843d06d5040e0068301028209e41ea802f001a3ac4038822d11de243c48380d1020a23b2017c61500e2040c0998233005d04ce180800d028209e47208101006a0f52081c301001a390408080351d6201c409988cb11ca237c06888c3020608844294035806a00cc7084133801a01c410e8103060239040808133038616dc5a5811f018e2fb401d8bb482670034038821d020607140d582ed07920c040f58141063a078c09941e595f2033c5b941e383c608dc0fc8591125107160068eb10572379a099c89f116a229c0fe887282070bb400683c91c823c0c22b830102021854038833d0c2236cc0078325014e040c224843f16fa0354670410386be0eb42c38b38801f0c040068e410202184403880ad0d5e018422b800f005e040c224843f17ce047c5a1410386be0eb42c28b38801f003472080ad06021abc030814100e20c7408c8421005e16246cb400d801a3f0c30d810303ca0bb41e4825d001e04ca081c2ed06020034081807103890796006830100160502081c6af0471032e1f68cb0801b0c040a080ff02061a4407f810303ca01c40068e11002a36cc0654157878a049c0908b0e819711141c18119056a070c2db8b7b023e300a006c10300e20bb4006813908b2032c123815700c1032e15a84450706070c2db8e4b16f62f040658cde848f0e0c2228b93038616dc01a8b7b024e32f211cc35b0265003e1808e41001e05020e2c0910602025c19f8fc300a61abc0858239038a03fc2228383048e036406a860d1685091e2228c8d0c1a267a11cc30105da39040a080e1001e0b8422c8bcc82af021c74f4155859e0bd42b7857719e1)))) (q (q (ReplayFast.packedGroup 6 0x94119818d05a221140208153030201040d582fb031a08642298005019e01cc0df88030cc63ac467e847d0155020e08e82e9004a08cc11880a901860bf4120826f056a06cc2c78e011f4e020c5d789891c1207441a28f18818702a4119800d0602050400b809e815304740c08025046234e40c680a90566200c032816901860c7463980cf1759030e63380cf175102a61808d3905d208cc120826f056a163c0a083db1f160d1c0e840738356033c06181bf1d4a043a023c00d1085009601281810466039400682191086010441985ab0595009611980e5001a08c410c802500821edc3e481ab07a23a1a012c63509860394119800d014a023c01283010d5e3f0c720823100da2bd41328147008e2bac7048af3031e0efc57881e5062e069a023c63501ca08cc00680a5011e00940368af504ca051c23c84c31cc60c043578fc31c8208c4023827f03f60e840c7404786020c5c765828915da0b840c2820d1dea2bdc6cb84811b9900967e182c506021abc31a8e6308f211546ab807d1a4e01cc0a383a7073a009400580a904de160c2db84c7008e077414a819302422e545ce8b9f17322e845cd819b0685063e5798af5077e2be42c68af7003a063c6df8aec84ff2bc40cd8af68177177405d40e581ca003441440e59d5210c41198e6505a2010441682e71f8603e4412882d105e03941b283e884f70d7c1ae427989223bd2065c2e7008102d629e80b501962eca139c36706b109ae1b3835684cf0d9c1fa400987260022132c3ef0011098e1f9800884b70e04004425986fe002212bc37b001109361ba800884970dcc004424786e20022117c369001108b61c68008844f0e24004422589ee002210bc4f300110066219821680030dcc00040138026006201ac2d30069053e220814e84430df40044173801201f41f7843b02e501be0378008827b1484232813c842f143414285ab08ca0afc1e78e7082ab0ba47ae413382aa0bd410b8132843b3654112421785ea15ac2b88ca6842b0b0c1d9800882df12f41e6400187ea05bc34e80011b59082e5fb811f16b50516306865d028907c62db81d9080a2fda04fc61b0016027a0f0c2b3053107467048b4083770ec40dd80088343211440182151071021e48d896b010e25da0c9c21d176e0efc5dc401d875a0074004412583a2002205bc43d03c102c617f83e880cf0ac421b85c708de064a024c2f9024900260d0800d12aa019c05b81f108d600344a989570372256c6a68475001223c42338661119a02c402481f3122a041422340b7816e07c6006895482d70acc7cc40b7801a254c4ac81f1016e19844ad88cd02d61a520f8cd4d11e1076e11d80b90479019e0018066824b0abc2e481db1d3a1b6c2258124818b302460585e5180d019e6c9846b03e20ed4062806683e30ed42e7806683df023c3f841ed811e20920efcfb50fe9068641081df101220740f688230c6606820f6c1df103620240f687ef086e0ba472083011f86000c0f781f102ae1f9440c85ab06dd07c64048301103a07b43f781df103607bc174832519f618d402487bf103e0be4194415782ae080c74f800a83df0acc3df41ed83be206c17f881883c30abc2d581e10bf1077e40e88091f86077c1b6882283bf3ac4024881910123f0c07c820e809324cc00687fc8033006417880491a260f720e5c2d1019106c61ea831d03f506be0d780d301aa32520d7cb4d01b22dd206dc0170bb901d617481ae809f200c0b487ea802b204417880db1276014c4b381391dd203bc076804f002a071c4bb801700ea3df40d841c79bb6017c34a404f80a604e47818f9d009e005c35b40db902201247578013076a013c00b80db0cca0f9a0e2c7c504421faa0e0c8030b92211208ec00d0fe90326420800d12e5021e16f893a808b0c1c74f814101fe0112029c811010e25dc00b896708da11644ba896b1efa06c417f893b12360bc408e83071d3e3d2c0a180530281021e4b3846d03da25d40e5896b05fe246c178811d1bb61a547b18f4b004223d4064893b125e014e0438052819316ac2e580c905ee1bec12d86d88377089c117822d048e2da20d4c5af106d062614f828103120a5a099cc9f0ace3282098c4691c3904766a682da82030ffc3f640f7901a205c3fd81c51029039641688250ffe071441740a99b2e11da045c5b911e9005e045800d1ec6005c20680e50c2a07c40f681c30b6e0adc2b18e6b0aaa330c07b836706be0fac65c817d015207bc2c78cc10a12134c2a3835681ef112421f8cbc81cb022c0068f63002e0af40ef408b9d62210c045883301a2200a054c11d120d023e047804081171fd400bc01701ca0a34124808b001a200c4218e411a9a02a43f582f7038e20cc17382af1cbe1bec37385bf1a0e17342a183d8802f039400b82d10395005e00b80f701ca0a3410b817d061e041410587eb100606340b4822100da210459484f51a220cbc62e4017820a0394146821702fa06d418788110266005c401818d063a05a4159884303ee210207bc69501cb09240458301001a39046a68eb1028202a407c884510061fac07b818d038e172407240f7811600346a687eb1d62200c0c6808b1d62353418080f71c8204040a080f9015200344228301056605a411082e90b9209d40dd867b0cda043c0d48eff026208cc420413182b631847988f9281cb) (q (ReplayFast.packedGroup 6 0x4064c08d3502b1029e053810117f609345fe4101814e04041168bf88207082c0908b10814f029c584410184ae092c58440ff9bde12e400e40e5896e039200dc10300350086010801a81e309ec00d4047808e006a013c027003500c6018801a81df306400d40ed8262006a072c21d0035037e0a3801a81b712b400d40d986c2006a06ac33b0035034e0a6801a819b053c00d40c98486006a061c251003503060b6801a817f06e400d40bb82f6006a05cce73003502ce261801a815f394400d40ad9d36006a054cd370035028e6ca801a813b35f400d40999ab6006a04bc4410035024e317801a812318d400d408b8c66006a043c4790035021623a801a810711cc00d407f88e2006a03dc469003501ce6cc801a80e316f4104844280c316dc3028405043e2b92029c477003501361d7812480930a5c0db89cc80770c14702402b804a0a4c7e1401b8026006a010c6331e5d007e344802a802b043402440138026005404e846d001a00ec00f862b1c2e07d409b8093015e0aec3d2823503c2008200fc0151b3a026400f402198fe035459d401f859a05041788015171e037405f4015802601c4010803b002a103c077816305e2385c235800d003e01340308f03014609740298143010a0b6420e4071802a058c0564021802a0bc470b840f01da0034077816300e2008400f823480e300340ed404d8f4a32441344015803e003400a8d4d0f49005600f8013007611ac00680711e0601340978073057a007c009846b026a003400a82350b6e0d44102820b12521012039c0130076007c00682bd002a08f42c88e9280e3007c009846b1b3a04dc4c98f0480c311ac2014059840a09a2029c053190204a459d4053824e04ac5a1404d802600ec00682bd06a207ea01dc03b00b20b1432f86b4807704fc0a08057059a3d2200ac015024e048458140159676047c5f24013803e0034009897500760bc46a68235002900ee006805300c204e200ac88911a223d410d891b059200147128e451aea388c19085b112cd004e00f800d0816004c029813905e2353409a82c9046a0012009c00d003e25dc02680730026259c4ba80e70076005475880830156022c286404d801a007c20582c91a1e34a4002401f801a005e179801f00fe025c048804d002e018600686951bb6014c0b34017802e037c043404d801a01fc048809712ea037c00a401f80c201340368d530122025c179846b026e01ec187800d015202e40fa809d0576078459d81cf1b2602cc5ae81e3003e110409f8b13069e3a8c5a88071165502ce2ee8177063211045ed892880c3354c048809705e611ac09b807b061e0034054809d017207d44438859111a21e4445846703e617244348061020a02cc05d404d85e600340fa804c815b003415d40a99a220b1409f40a7961a092c583407184fa0a9a033c1a90ff1019608080f305362fda031c0710082148c056404f804a1412015c4c503d20ab200dc811005600940538063063a210c18a80c91a9a006c401817d00ca1f14157804f03ed01966a6802b004a06d411b40639a9a018c00d88030f8a013c15580170341018e0158025014e0c54794402b80c6072c3e2802b0fea006c40182a91a9a1fac15c80c08057018c1818d4d0fd6006c40182e91ba61f14064804f044613d4015817d0d2a31747a0806d065a34447a6402b80c60ba46e980c910861f14065802a80c7006c0e08d4d0f8a01940e2804f01b63182015c16b1065008e031810d00cd006e00d8cfb0fea005c41c884305fe20ca00dc7c501860acc00d8025030207ac11b87c501860acc7588839086e032427a8843043220a4186851f1a2e003c17285a502ba1fd200dc025014e1a546ed80ff00560c7417e819d030207ac00d8623066202a200dc025030207ac11b809b063a174c17e862d051e1754011801b06960f6a061c02503023ac441c80c90f8a211417d8386809310f402440c189ea088c72340a98b6e077c07981c317ed02560c481090129020e183824e80ff20440298cf68043008408d827704b901ce40880531dd1015607981f0809b078415d80cd01b201cc5dc8d1100a9009e013813108860ff4026407381a603645a9405581822f42002c05500030004615808300e601fc00283a5185a000461585f10bd630cc34b8c3480e70004615812b184500160008c2b00fe00141cf8c2d0be230cc2f58c350bee308c08b8c0d0226152c5ec4005984a01cc002807f000230ac61383a9018609ac3458d41015230cc2f382e3186a30dc1db8c2e8153309c000807f0752030c039826b0d1a106c61284b50152158c70f8d6e8153001403f8267078202a434140c3800230ac26b84d309b630d46188c131b96308c2fa8c331c8630da041c12317b101fe0008c2b00fe309c123800480ff00140008c2b0442089c6128d79185901ce000843718550006000805581062c62000c073185a01fc1ce8c27099e1ab41d18c25000a34445d183c10d8e1a045d580010d320152054cd111745000664c800080ab304c02a827280ff01cc616807f163208b4002407f80e630b40028259049630946138dbd00fe30cc2f28c3480e7020c58c83a700e6309c002822f01e23092041c0d5000901ce1cd8083163201cc0024083873601f2039c25b072e3092023ce0918323b3c6a14025808e09440124047801a011c04182e50492) (ReplayFast.packedGroup 6 0xc047e18e41001a022c05d800f0846014c03d8081002a183413782951a8e022c0068069010e023c0f78bc6801f036c004c013001201040078079101a205421e80cb1ee616ac23286ed079e005c1f8880b006202ac1fb80190812205c19b855f013202343f14017808220547b986ef0c961bb41e786e719fa11942d58521087a08a42bd801706a60abc3fd81211a320fa200bc5430b7e3bc440b85c70c2e186406680aa801f01e41148263042e203409e88148013009c03d8017001202ac019806305de0094029802b012a0112004c017101a20542d58465087a01e401380311d6201bc13182170ff60abc00785fd0a2e1b8428a8009066e006a013c017004e20344058eb100f2205421e84650a3e1fec2d582af001e017410b4033901a20543fd85cb01f600ca013c0ab002e00f418386e5028601442d285b7091602241778241014a024c6278291009a024404087bd02ea009c01d4093802e039c406880b00f22054232851f06c5014637283070d5e005c04d82ef0482028414880a51caa03a47258091101a04140498051102a16ac0d240a585de00a40ad8044814309047cf82a28137005c031c80d0fda0bfc40a403d802e026c3028ddb038e042c07080a1007a154c2db80628143005c04d8ddb00160c3c0a2403d802e026c6ed86950016362c01e83d4813702ac40687fb1ef6205a02ec0d300b9025604d8071868e0262015c60500e1005600a802a812700541824091802a3baa047c01502c1022600a8dfc810f005429e4085802a0522041c015046d01e600a881280e3005431c406d824e040a034c08b017100ce157803280cb00fc1e580a080c70adc032405d802a030202dc0150c4d015e00a825280a30054702404d802a35ba025c097030d012600a87c6808f0054282403d802a08ea01dc0151a2900de1858156806702dc15f86fa8057092407985b70066042441680670056211a019c033106a209428f83f10492019c1728f750dde192c2be87c2806702c42d880eb049216dc07980d10ffe06f4015c3f117fd00962238072802b35340098015019200940618091064e0c0405286af0516021c0ea820100563ac407985b7088e0f541d38d75018a02240ec4015802a004c0828073010e202c04987e3102e0acc4068815087a05cc2d5838501563ac40a880f901ed005600984310f7a1f8c40680bf0566205c40a85ab070a02ac75880f7002a1fea017c44700fa013200cc5c706ca006408886fa805b0c74043402780920144141818314b9008e18e8052800b008c002807b004e0e5404240278006008c1da807b010a10642234005804601ec6ac800500ba00cc03c839d010900160138005023a24a400d807b1ab202e40ba81d71871009e03d801b004613842598dc30109008e2218023003631240164023888616f405c800500e600bc0138023006e01c47688c3d125100de2de8073005e008c15083d4804702e422180730046009e2c28212804716f4039802f088602e400280230052025449480711879008e03d8de3007e16f4039802f000a00dc71f8027004631d44944027888602e4039807b1bc600fc01b85bd004e00bc00283b5187a05d45ea80470392081c189804b057500de2de8073005e110c05c800500f60d1407f8447125208e408780bd187a043412581131ced00be03d8d1102de378a016c5bd00f63564688801c8047001403d8de3003634441d08244800b00bc00284ef1b7e0d047724005805e00141cb8005005e13bc00d84b31b8601ca002c023006e001403d802f00d200b46ac80331ac601ca016c3991c0d008e017802d02390016011819f000a06640cd8b44806f00bc6df80690d3e0814717402380462c6c00281a3187500be2de86990885008e0118b57032e2cea011c195058d008600687f88023019c108400781e610140ec8b1117da035c5ff4001800e1f043f880c91f8607e4416800100460d3441387e7020e09d43ff400785d600344178fc30176184c01040018ac608ac03680cf01be00045a7808b000e00344178e4109ea2d1401d803d0fce094c5a440078a7a2d1c00680628003037c067822b0ac6000429e8da50152001c0318caa800f3694054808b016a001c29e8fc3020e0a5405585c700c62e22003cda51c82015c72580a9011602d403e8fc301f2183404b811b011e0d5410781ec8003037c06785630002022c189802f000e390402b8d111c96062a003c2b9000e015c688800d1f86392c08f8171052238b4143806704d9001e5c8865f0022001c05080f5015d00be2b18d27006e015c02d84fb005e07fc7d581651a1604ca017c12d1721000606f80cf0456158c0008d2700ae3902000c2eb036a0004124802e800330dc03e80010112040407e80391911000613083a7073e322408080831b2e37ec00040cf819e037e009880a819f158c18e800d019e3a3403e80df015620b44128fc305fe183415a87f0819f01b401d8505001a0c4418e80b3010e037c1ef8b8b16ee018c0678fc30d5e2bf414481d2823f0bac12a411d80363b3c04c40e586be0392033c0670b5a0f4a011c5ad05ca008a08dcbb102462e5a047c08f1059045e16e82d302be09c2089c4851645019614e8064818f031c5df8afa821f064408740e583760eac02180e4818f033c0638b74821f08fc58e410d849a0642084c7f901d620da082c0130f79))) (q (ReplayFast.packedGroup 5 0x5fc0d781d30046073c3dc845f03cd004600a80070006025c00483010002004c03d807f002202ec77e805a802b001c00180970002003400a8605005217740088005002e045c03040178002001c001809700123f0c00680af002a1164009809f0c0a0044014845f0c0e0b4c18086af02160384077853703ae16cc18f8271057100560048fc300020c0435780070006025c08580e31c82003c00a801d07c602740768011800e000c04b80010bba002418086af1f86042c00680af001e3ee4008401580123f0c00083010d5e001c00180970216038c005861b001a02bc00780650026028c77e80bb0021004e00480070006025c000800d015e003c05685dd002307340634003800e111c0048fc3000e003400784210006011c0534003801200340578047003200247e180070842000c037800f170a048403f801d036200fc035400780e6002418086af1c82003c006811502320004057802d07aa3ee46c5803f0216085406a80468003004c00b8001002a002400985b71f860034057800f0522001c0078d0f07a9000600a801300123ac417e86af1f86003405782eb063e0a44144801100522f5417081c901320002008c5b700120034057800f000f004400340158026002400680af002a005c18e80b90001005e00d82a50566005a00ac0130b6e00340078015003601b4004800d015e019a00dc5b700120034057800f00ce082a00bc5b700120034057800f03b2015420281271621005600482fd0d5e3ac47e18e41063a0c5c14480b304be020a000c0150001004e0048eb11f86390400682e9056a01d4120803519f6052c01b80a504f219c2006c009001a03cc0048fc301ba390402f8301001a005c04582e90026042c15a801b0142122c71381791ad1006e0048fc301ba390402f8013021633ec12082b505d201dc0d6803700b2080c0fe860702760ab2009c013001e025c072401380123f0c06e8e4100be003400780130772006c023801d0842085200dc0090216007c67d804f005d005e00b8013802603ca00bc009001a005c00d8009056a1b4c6b28fc2803705540044017802e01bc0078047170a006610b82250091005e00780170772035200bc00f002e010c06a4017992e012a007c00f00123904006865d1a2200e404c8014801f0024720800f00fa19746888070801f0024720800d0102003c18086af1f8601f4162865d1a4e00e400c8087002e16dc04781ef00ce2f0a00bc00f0012390403e8fc3058a197418086af1a4e00e403a800b1a9a005a00cc0091f8600040d680750016005e078805701b10006004800d0042021400083f10a3e1fcc03387b90afa34047b8400f8012) (q (ReplayFast.packedGroup 1 0x362c007800504920ac415c8054801f001c001809700020024720800d015e3f0c00580111b1601ec05685dd013e0bac18086af02160384055800f000a) (ReplayFast.packedGroup 0 0x8009001a02bc0038e411f86000c04b800b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22451 : (runProg 6 (evenMask 217) (s22451,get4 s22451 0) p22451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h60 h64 h76 h79 h80 h84 h103 h104 h106 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u15 := (R u79 Z724 79)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s22451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5132 u14 14),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1174,(R Z6140 u104 104),Z1174,Z1174⟩,⟨Z2150,(R Z7270 u104 104),Z2150,Z2150⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z221 65),(R (R Z5358 u48 48) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,Z6500,Z1382,Z1382⟩,⟨(R u113 Z2507 113),Z7636,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩,⟨⟨(R u79 Z551 79),Z5553,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6748,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R Z2677 u84 84),(R Z4130 u14 14)⟩,⟨⟨Z991,(R (R Z5769 u48 48) u106 106),Z991,Z991⟩,⟨Z1831,Z6871,Z1831,Z1831⟩,Z2868,(R Z4538 u32 32)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5155 u14 14) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1207 8),Z6216,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2224,(R Z7500 u64 64),Z2224,Z2224⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z295 u72 72),(R Z5386 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1411,Z6564,Z1411,Z1411⟩,⟨(R u49 Z2524 49),Z7674,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3707⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z5610 u106 106),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1654,Z6799,Z1654,Z1654⟩,Z2749,(R (R Z4270 u32 32) u84 84)⟩,⟨⟨Z1007,(R (R (R Z5845 u48 48) u106 106) u126 126),Z1007,Z1007⟩,⟨Z1858,Z6912,Z1858,Z1858⟩,(R u113 Z2933 113),(R (R Z4666 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5183 u14 14) u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R Z6372 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2273,Z7533,Z2273,Z2273⟩,Z3318⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5434,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u29 Z1469 29),Z6631,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2556 113),Z7724,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3813⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z5662 u32 32),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1736,(R Z6821 u104 104),Z1736,Z1736⟩,(R Z2786 u126 126),Z4322⟩,⟨⟨Z1119,Z5984,Z1119,Z1119⟩,⟨Z1937,Z7019,Z1937,Z1937⟩,(R u60 Z3000 60),(R (R Z5079 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5335 u48 48) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1346,Z6436,Z1346,Z1346⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7576,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3514⟩,⟨⟨(R u65 Z446 65),(R Z5494 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6696,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2604 113),(R (R Z7802 u64 64) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3862⟩,⟨⟨(R Z931 u84 84),(R Z5721 u32 32),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1797 103),(R Z6840 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2835,(R Z4414 u126 126)⟩,⟨⟨Z1143,Z6056,Z1143,Z1143⟩,⟨(R u103 Z2019 103),Z7221,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z3050 u124 124),(R Z5101 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5138 u14 14) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1184,Z6156,Z1184,Z1184⟩,⟨Z2157,(R Z7291 u64 64),Z2157,Z2157⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5368 u32 32) u48 48) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,Z6516,Z1389,Z1389⟩,⟨(R u113 Z2511 113),(R Z7651 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩,⟨⟨Z558,(R Z5568 u106 106),Z558,Z558⟩,⟨(R u93 Z1592 93),(R Z6756 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2682 49),(R Z4154 u14 14)⟩,⟨⟨Z995,(R (R Z5797 u48 48) u106 106),Z995,Z995⟩,⟨Z1835,Z6876,Z1835,Z1835⟩,Z2875,Z4554⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5160 u14 14) u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1217 8),Z6240,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2236 u111 111),(R Z7504 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3260 u111 111)⟩,⟨⟨Z300,(R (R Z5399 u84 84) u106 106),Z300,Z300⟩,⟨(R u60 Z1417 60),Z6584,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2528 49),Z7679,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R Z5633 u48 48) u106 106),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R Z1658 u80 80),Z6806,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2757,(R Z4277 u84 84)⟩,⟨⟨Z1042,(R Z5856 u48 48),Z1042,Z1042⟩,⟨(R Z1865 u104 104),Z6960,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2952,(R (R Z4702 u48 48) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5313 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z6388,Z1307,Z1307⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7542 u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3333⟩,⟨⟨(R u8 Z365 8),Z5445,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1477 29),Z6644,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2575,Z7734,Z2575,Z2575⟩,Z3824⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5678 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z6825,Z1754,Z1754⟩,Z2809,(R Z4350 u48 48)⟩,⟨⟨Z1127,(R Z6000 u104 104),Z1127,Z1127⟩,⟨Z1956,(R Z7035 u64 64),Z1956,Z1956⟩,(R u60 Z3006 60),(R (R (R Z5086 u14 14) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5341 u32 32) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,Z6452,Z1353,Z1353⟩,⟨(R u109 Z2357 109),Z7582,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3538⟩,⟨⟨(R u12 Z463 12),Z5505,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1527 93),(R Z6712 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2614 113),(R Z7809 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3874⟩,⟨⟨Z941,(R (R (R Z5736 u32 32) u106 106) u126 126),Z941,Z941⟩,⟨Z1819,Z6849,Z1819,Z1819⟩,Z2844,Z4454⟩,⟨⟨Z1147,(R Z6072 u104 104),Z1147,Z1147⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z7232,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R u60 Z3056 60),(R Z5109 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5143 u14 14) u32 32) u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1195,Z6184,Z1195,Z1195⟩,⟨Z2198,(R Z7342 u64 64),Z2198,Z2198⟩,(R Z3182 u64 64)⟩,⟨⟨Z281,(R (R Z5375 u84 84) u106 106),Z281,Z281⟩,⟨Z1394,(R Z6532 u64 64),Z1394,Z1394⟩,⟨(R u113 Z2515 113),(R Z7662 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3649⟩,⟨⟨(R u12 Z568 12),(R Z5580 u48 48),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1637,Z6761,Z1637,Z1637⟩,(R u113 Z2719 113),(R (R Z4172 u14 14) u48 48)⟩,⟨⟨Z999,(R Z5807 u48 48),Z999,Z999⟩,⟨Z1843,Z6889,Z1843,Z1843⟩,Z2884,(R Z4584 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5172 u14 14) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1236,Z6276,Z1236,Z1236⟩,⟨Z2242,Z7508,Z2242,Z2242⟩,Z3299⟩,⟨⟨(R u79 Z343 79),(R Z5407 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z6600 u64 64),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u49 Z2532 49),Z7685,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3765⟩,⟨⟨Z715,(R Z5648 u126 126),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6811,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2772,(R (R Z4294 u48 48) u84 84)⟩,⟨⟨(R u93 Z1077 93),(R Z5871 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u104 104),Z6975,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2965,(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5318 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,Z6404,Z1327,Z1327⟩,⟨(R u45 Z2303 45),Z7546,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3427⟩,⟨⟨(R u8 Z369 8),(R (R Z5459 u32 32) u48 48),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1486 93),Z6660,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2579 49),(R Z7746 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3828⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5701 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1762 u106 106),Z6829,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u103 Z2819 103),(R Z4364 u126 126)⟩,⟨⟨Z1134,Z6016,Z1134,Z1134⟩,⟨Z1968,(R Z7120 u104 104),Z1968,Z1968⟩,Z3018,(R (R Z5091 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5346 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1358,Z6468,Z1358,Z1358⟩,⟨Z2473,(R Z7606 u104 104),Z2473,Z2473⟩,Z3563⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5532 u32 32),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1532 93),Z6720,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2628,Z7833,Z2628,Z2628⟩,Z3879⟩,⟨⟨Z960,(R Z5742 u32 32),Z960,Z960⟩,⟨Z1823,(R Z6857 u104 104),Z1823,Z1823⟩,Z2852,Z4498⟩,⟨⟨Z1158,Z6088,Z1158,Z1158⟩,⟨(R u8 Z2046 8),(R Z7237 u64 64),(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u60 Z3066 60),(R Z5118 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5150 u14 14) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1201,Z6200,Z1201,Z1201⟩,⟨Z2217,(R Z7493 u104 104),Z2217,Z2217⟩,Z3229⟩,⟨⟨Z291,(R Z5381 u84 84),Z291,Z291⟩,⟨Z1407,Z6548,Z1407,Z1407⟩,⟨(R u113 Z2519 113),Z7667,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z5602 u32 32),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨Z1645,Z6794,Z1645,Z1645⟩,Z2736,(R (R Z4184 u14 14) u126 126)⟩,⟨⟨Z1003,(R Z5816 u126 126),Z1003,Z1003⟩,⟨Z1848,Z6907,Z1848,Z1848⟩,(R u49 Z2895 49),(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5178 u14 14) u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1251 u72 72),Z6356,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u60 Z2256 60),(R Z7514 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u8 Z357 8),(R Z5414 u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z6616 u104 104),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2552 113),Z7702,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3793⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z5657 u32 32),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1723,(R Z6817 u64 64),Z1723,Z1723⟩,(R Z2781 u126 126),(R (R Z4306 u84 84) u126 126)⟩,⟨⟨Z1108,Z5964,Z1108,Z1108⟩,⟨(R u109 Z1906 109),(R Z6984 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2996 u106 106) u124 124),(R (R Z5075 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5329 u32 32) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1337,(R Z6420 u104 104),Z1337,Z1337⟩,⟨(R u109 Z2316 109),(R Z7570 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3498⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z5476 u48 48),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u93 Z1492 93),Z6676,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2590 49),(R Z7770 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3858⟩,⟨⟨Z908,(R (R Z5715 u32 32) u126 126),Z908,Z908⟩,⟨(R Z1788 u39 39),Z6834,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u103 Z2827 103),Z4386⟩,⟨⟨Z1139,Z6032,Z1139,Z1139⟩,⟨(R Z1972 u104 104),Z7203,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z3046 u124 124),(R Z5096 u14 14)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5352 u32 32) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1370,Z6484,Z1370,Z1370⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z7618,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3575⟩,⟨⟨Z512,Z5542,Z512,Z512⟩,⟨(R u29 Z1566 29),Z6726,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2651,Z3884⟩,⟨⟨(R Z985 u84 84),(R (R Z5752 u32 32) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1827,Z6863,Z1827,Z1827⟩,(R Z2862 u64 64),(R (R Z4526 u32 32) u106 106)⟩,⟨⟨Z1170,Z6124,Z1170,Z1170⟩,⟨(R u109 Z2121 109),(R Z7257 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3075 60) u64 64),(R (R Z5125 u14 14) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5133 u14 14) u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1177,Z6144,Z1177,Z1177⟩,⟨Z2151,Z7275,Z2151,Z2151⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z226 65),(R Z5362 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1383,(R Z6504 u104 104),Z1383,Z1383⟩,⟨(R u113 Z2508 113),Z7637,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩,⟨⟨(R u79 Z555 79),(R Z5554 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1583 93),Z6752,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2678 u84 84) u124 124),(R Z4138 u14 14)⟩,⟨⟨Z992,(R (R Z5772 u106 106) u126 126),Z992,Z992⟩,⟨Z1832,Z6872,Z1832,Z1832⟩,Z2870,(R (R Z4546 u32 32) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5156 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1208,Z6224,Z1208,Z1208⟩,⟨Z2225,Z7501,Z2225,Z2225⟩,Z3242⟩,⟨⟨(R Z296 u72 72),(R (R Z5388 u84 84) u126 126),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1412,(R Z6568 u64 64),Z1412,Z1412⟩,⟨(R u49 Z2525 49),Z7675,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3708⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z5620 u48 48),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R Z1655 u80 80),Z6800,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2750,(R Z4273 u84 84)⟩,⟨⟨Z1008,(R (R Z5846 u48 48) u106 106),Z1008,Z1008⟩,⟨Z1859,Z6947,Z1859,Z1859⟩,Z2942,(R Z4676 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5185 u14 14) u48 48) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),Z6376,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7539 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3319⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z5438 u48 48),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u29 Z1470 29),Z6632,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2557 113),Z7727,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3816⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R Z5670 u126 126),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨Z1737,Z6822,Z1737,Z1737⟩,Z2787,(R Z4326 u32 32)⟩,⟨⟨Z1122,Z5988,Z1122,Z1122⟩,⟨Z1940,Z7028,Z1940,Z1940⟩,(R u60 Z3002 60),(R (R (R Z5081 u14 14) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5336 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,Z6440,Z1347,Z1347⟩,⟨Z2329,(R Z7577 u64 64),Z2329,Z2329⟩,Z3527⟩,⟨⟨(R u65 Z447 65),(R Z5499 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1505 29),(R Z6700 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2605 113),(R Z7803 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3866⟩,⟨⟨(R Z932 u84 84),(R (R Z5723 u32 32) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1799,Z6841,Z1799,Z1799⟩,Z2840,(R Z4426 u32 32)⟩,⟨⟨Z1144,Z6060,Z1144,Z1144⟩,⟨(R u103 Z2022 103),Z7224,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3051,(R (R Z5104 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5139 u14 14) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,Z6160,Z1186,Z1186⟩,⟨Z2159,(R Z7292 u64 64),Z2159,Z2159⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z244 u77 77),(R (R (R Z5371 u32 32) u84 84) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1391,Z6520,Z1391,Z1391⟩,⟨(R u113 Z2512 113),(R Z7659 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩,⟨⟨(R Z562 u76 76),(R Z5572 u48 48),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6757,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u49 Z2694 49),(R Z4156 u14 14)⟩,⟨⟨Z996,(R Z5798 u106 106),Z996,Z996⟩,⟨Z1836,(R Z6877 u64 64),Z1836,Z1836⟩,Z2877,Z4556⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5161 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1220 8),Z6248,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2237 u111 111),Z7505,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5401 u84 84) u106 106) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u12 Z1421 12),Z6588,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2529 49),(R Z7681 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3722⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z5638 u48 48),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6807,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2763,(R Z4280 u84 84)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5864 u48 48) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u104 104),Z6964,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u60 Z2958 60),(R (R Z4704 u48 48) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5315 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1321,Z6392,Z1321,Z1321⟩,⟨(R u45 Z2297 45),(R Z7543 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3335⟩,⟨⟨(R u8 Z366 8),(R Z5449 u48 48),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1483 29),Z6648,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2576 49),Z7735,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3825⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5693 u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1757,Z6826,Z1757,Z1757⟩,(R Z2810 u39 39),(R Z4352 u48 48)⟩,⟨⟨Z1128,Z6004,Z1128,Z1128⟩,⟨Z1957,Z7083,Z1957,Z1957⟩,(R u60 Z3009 60),(R Z5088 u14 14)⟩⟩,⟨⟨⟨Z141,(R Z5342 u84 84),Z141,Z141⟩,⟨Z1354,Z6456,Z1354,Z1354⟩,⟨(R u109 Z2359 109),Z7583,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3539⟩,⟨⟨(R u12 Z475 12),(R Z5508 u126 126),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1528 93),Z6717,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2615 113),(R Z7810 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3875⟩,⟨⟨Z953,(R (R Z5738 u32 32) u48 48),Z953,Z953⟩,⟨Z1820,Z6850,Z1820,Z1820⟩,Z2846,(R Z4462 u126 126)⟩,⟨⟨Z1148,Z6076,Z1148,Z1148⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z7233,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R u60 Z3060 60),(R (R Z5110 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5144 u14 14) u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1196,Z6188,Z1196,Z1196⟩,⟨Z2199,Z7489,Z2199,Z2199⟩,Z3183⟩,⟨⟨Z282,(R Z5376 u84 84),Z282,Z282⟩,⟨Z1395,Z6536,Z1395,Z1395⟩,⟨(R u113 Z2516 113),(R Z7663 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3651⟩,⟨⟨(R u12 Z569 12),(R Z5587 u32 32),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1639,Z6768,Z1639,Z1639⟩,(R u113 Z2720 113),(R Z4174 u14 14)⟩,⟨⟨Z1000,(R (R Z5809 u48 48) u126 126),Z1000,Z1000⟩,⟨Z1844,(R Z6893 u104 104),Z1844,Z1844⟩,(R Z2889 u104 104),(R Z4593 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5173 u14 14) u48 48) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1242,Z6280,Z1242,Z1242⟩,⟨(R u60 Z2245 60),Z7509,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3300⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z5408 u48 48) u84 84),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z6604 u104 104),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u113 Z2549 113),(R Z7687 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3767⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5653 u32 32),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6812,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2773,(R (R Z4296 u48 48) u84 84)⟩,⟨⟨Z1091,Z5874,Z1091,Z1091⟩,⟨(R Z1870 u104 104),Z6977,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5322 u48 48) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1330,Z6408,Z1330,Z1330⟩,⟨(R u45 Z2305 45),Z7554,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3488⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5464,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u93 Z1488 93),Z6664,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2587 49),Z7748,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3829⟩,⟨⟨Z894,(R Z5708 u32 32),Z894,Z894⟩,⟨(R Z1763 u106 106),(R Z6831 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2820,Z4366⟩,⟨⟨Z1135,Z6020,Z1135,Z1135⟩,⟨Z1969,(R Z7150 u104 104),Z1969,Z1969⟩,Z3038,(R Z5092 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5347 u48 48) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1360,Z6472,Z1360,Z1360⟩,⟨(R (R Z2482 u104 104) u111 111),(R (R Z7611 u64 64) u104 104),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3564⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5536 u32 32),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1534 93),Z6721,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u60 Z2645 60),Z7834,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3880⟩,⟨⟨Z962,(R (R Z5743 u32 32) u48 48),Z962,Z962⟩,⟨Z1824,(R Z6858 u104 104),Z1824,Z1824⟩,Z2853,(R Z4514 u32 32)⟩,⟨⟨Z1161,Z6092,Z1161,Z1161⟩,⟨(R u8 Z2049 8),Z7241,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u60 Z3067 60),(R (R Z5120 u14 14) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5151 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1202,(R Z6204 u104 104),Z1202,Z1202⟩,⟨Z2218,Z7494,Z2218,Z2218⟩,(R Z3232 u64 64)⟩,⟨⟨Z292,(R (R Z5383 u84 84) u106 106),Z292,Z292⟩,⟨Z1408,Z6552,Z1408,Z1408⟩,⟨(R u113 Z2521 113),Z7670,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3689⟩,⟨⟨(R u12 Z573 12),(R (R Z5603 u32 32) u48 48),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1647,Z6795,Z1647,Z1647⟩,Z2742,(R Z4254 u84 84)⟩,⟨⟨Z1004,(R (R Z5838 u48 48) u106 106),Z1004,Z1004⟩,⟨Z1852,Z6908,Z1852,Z1852⟩,(R u113 Z2921 113),Z4618⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5179 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6360,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u12 Z2257 12),Z7516,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z5417 u84 84) u126 126),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z6620 u104 104),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2553 113),(R Z7707 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3794⟩,⟨⟨(R Z722 u77 77),(R (R Z5658 u32 32) u48 48),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1733,Z6818,Z1733,Z1733⟩,(R Z2782 u126 126),(R (R Z4308 u84 84) u126 126)⟩,⟨⟨Z1111,Z5968,Z1111,Z1111⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6987,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2997 u106 106) u126 126),(R (R Z5076 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5330 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,Z6424,Z1342,Z1342⟩,⟨(R u109 Z2322 109),Z7571,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩,⟨⟨Z406,Z5477,Z406,Z406⟩,⟨(R u93 Z1493 93),Z6680,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2591 49),Z7776,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3859⟩,⟨⟨Z926,(R Z5716 u32 32),Z926,Z926⟩,⟨Z1789,Z6836,Z1789,Z1789⟩,(R u103 Z2829 103),(R Z4402 u48 48)⟩,⟨⟨Z1140,Z6036,Z1140,Z1140⟩,⟨(R Z1973 u104 104),(R Z7207 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z3047 u124 124),(R (R Z5097 u14 14) u48 48)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5353 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1378,Z6488,Z1378,Z1378⟩,⟨(R u49 Z2491 49),Z7620,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3577⟩,⟨⟨(R u12 Z522 12),(R Z5544 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1568 29),Z6729,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2660,Z3885⟩,⟨⟨(R Z986 u84 84),(R Z5754 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,Z6866,Z1828,Z1828⟩,(R Z2864 u64 64),(R Z4530 u32 32)⟩,⟨⟨Z1171,Z6128,Z1171,Z1171⟩,⟨(R u109 Z2122 109),Z7259,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3077 60) u64 64),(R (R Z5127 u14 14) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5134 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,Z6148,Z1180,Z1180⟩,⟨Z2152,Z7280,Z2152,Z2152⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z227 65),(R (R Z5363 u32 32) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1384,Z6508,Z1384,Z1384⟩,⟨(R u113 Z2509 113),Z7640,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩,⟨⟨(R u79 Z556 79),Z5555,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1590 93),Z6753,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2679 u84 84) u124 124),(R (R Z4146 u14 14) u32 32)⟩,⟨⟨Z993,(R Z5784 u126 126),Z993,Z993⟩,⟨Z1833,(R Z6873 u64 64),Z1833,Z1833⟩,Z2871,(R Z4550 u32 32)⟩⟩,⟨⟨⟨Z35,(R (R Z5158 u14 14) u106 106),Z35,Z35⟩,⟨(R u8 Z1211 8),Z6228,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2230,Z7502,Z2230,Z2230⟩,Z3246⟩,⟨⟨(R Z297 u72 72),(R Z5389 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1413,(R Z6572 u104 104),Z1413,Z1413⟩,⟨(R u49 Z2526 49),(R Z7677 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3710⟩,⟨⟨(R u12 Z580 12),Z5621,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1656 u80 80),Z6803,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2754,(R Z4274 u84 84)⟩,⟨⟨Z1009,(R Z5853 u48 48),Z1009,Z1009⟩,⟨Z1860,(R Z6951 u104 104),Z1860,Z1860⟩,Z2946,(R Z4694 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5186 u14 14) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z6380,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7540 u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3326⟩,⟨⟨(R u8 Z363 8),Z5439,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u29 Z1473 29),Z6636,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2558 113),(R Z7731 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3818⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z5671,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1750,Z6823,Z1750,Z1750⟩,Z2796,Z4334⟩,⟨⟨Z1124,Z5992,Z1124,Z1124⟩,⟨Z1943,Z7029,Z1943,Z1943⟩,(R u60 Z3003 60),(R (R (R Z5083 u14 14) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5338 u84 84) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1348,Z6444,Z1348,Z1348⟩,⟨(R u45 Z2335 45),Z7578,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3531⟩,⟨⟨(R Z455 u77 77),(R (R Z5501 u48 48) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1507 29),Z6704,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2612 113),(R Z7804 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3868⟩,⟨⟨(R Z933 u84 84),(R (R Z5732 u32 32) u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1815,Z6842,Z1815,Z1815⟩,Z2841,(R Z4442 u106 106)⟩,⟨⟨Z1145,Z6064,Z1145,Z1145⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z7227,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,(R u60 Z3054 60),(R Z5105 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5141 u14 14) u32 32) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1190,(R Z6168 u64 64),Z1190,Z1190⟩,⟨Z2189,Z7308,Z2189,Z2189⟩,(R Z3180 u64 64)⟩,⟨⟨Z247,(R (R Z5372 u32 32) u84 84),Z247,Z247⟩,⟨Z1392,Z6524,Z1392,Z1392⟩,⟨(R u113 Z2513 113),(R Z7660 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3645⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z5577 u48 48),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1594 93),Z6758,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2708 113),(R (R Z4164 u14 14) u106 106)⟩,⟨⟨Z997,(R (R Z5800 u106 106) u126 126),Z997,Z997⟩,⟨Z1837,Z6881,Z1837,Z1837⟩,Z2879,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5163 u14 14) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1229,Z6268,Z1229,Z1229⟩,⟨(R Z2238 u111 111),Z7506,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z5403 u48 48) u84 84),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u60 Z1422 60),Z6592,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u49 Z2530 49),Z7682,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩,⟨⟨(R u12 Z585 12),(R Z5643 u48 48),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6809,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2764,(R (R Z4286 u84 84) u106 106)⟩,⟨⟨(R u93 Z1070 93),(R Z5865 u48 48),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1867 u104 104),(R Z6970 u64 64),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u60 Z2959 60),(R Z4708 u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5316 u32 32) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,Z6396,Z1322,Z1322⟩,⟨(R u45 Z2298 45),(R Z7544 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3339⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z5454 u32 32),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u93 Z1484 93),(R Z6652 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2577 49),(R Z7741 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5698 u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1760 u106 106),Z6827,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u103 Z2816 103),Z4356⟩,⟨⟨Z1131,Z6008,Z1131,Z1131⟩,⟨Z1960,(R Z7087 u104 104),Z1960,Z1960⟩,Z3012,(R Z5089 u14 14)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z5343 u84 84),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1355,Z6460,Z1355,Z1355⟩,⟨(R u109 Z2364 109),Z7585,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3540⟩,⟨⟨Z491,(R Z5516 u48 48),Z491,Z491⟩,⟨(R u93 Z1529 93),Z6718,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2616 113),(R (R Z7816 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3876⟩,⟨⟨Z958,(R Z5739 u32 32),Z958,Z958⟩,⟨Z1821,Z6854,Z1821,Z1821⟩,Z2847,(R Z4470 u32 32)⟩,⟨⟨Z1154,Z6080,Z1154,Z1154⟩,⟨(R (R u103 Z2029 103) u111 111),Z7235,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u60 Z3061 60),(R (R Z5116 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5146 u14 14) u32 32) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1198,Z6192,Z1198,Z1198⟩,⟨Z2209,Z7490,Z2209,Z2209⟩,Z3211⟩,⟨⟨Z283,(R Z5378 u84 84),Z283,Z283⟩,⟨Z1396,(R Z6540 u104 104),Z1396,Z1396⟩,⟨(R u113 Z2517 113),(R Z7665 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3656⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z5598 u32 32),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1641,Z6772,Z1641,Z1641⟩,Z2731,(R Z4176 u14 14)⟩,⟨⟨Z1001,(R Z5810 u48 48),Z1001,Z1001⟩,⟨Z1846,Z6903,Z1846,Z1846⟩,(R Z2890 u104 104),(R Z4604 u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5174 u14 14) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z6292 u64 64),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u12 Z2246 12),Z7510,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3310⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R (R Z5410 u48 48) u84 84) u126 126),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1440,(R Z6608 u104 104),Z1440,Z1440⟩,⟨(R u113 Z2550 113),(R Z7689 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3773⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5654 u32 32),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6813,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2776,(R Z4298 u84 84)⟩,⟨⟨Z1095,Z5956,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6979,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2994 u124 124) u126 126),(R (R Z5073 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5323 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,Z6412,Z1335,Z1335⟩,⟨(R u109 Z2314 109),(R Z7556 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3489⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z5466 u106 106),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u93 Z1489 93),Z6668,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2588 49),(R Z7767 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩,⟨⟨Z906,(R (R Z5712 u32 32) u48 48),Z906,Z906⟩,⟨Z1765,Z6832,Z1765,Z1765⟩,(R u103 Z2821 103),Z4374⟩,⟨⟨Z1136,Z6024,Z1136,Z1136⟩,⟨Z1970,Z7165,Z1970,Z1970⟩,Z3043,(R Z5093 u14 14)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5350 u84 84) u126 126),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1368,Z6476,Z1368,Z1368⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z7612,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3566⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5537 u32 32) u48 48),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1553,(R Z6723 u104 104),Z1553,Z1553⟩,⟨(R u60 Z2646 60),(R Z7847 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3881⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5745 u32 32) u48 48) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1825,(R Z6861 u104 104),Z1825,Z1825⟩,Z2856,(R Z4516 u32 32)⟩,⟨⟨Z1167,(R Z6100 u64 64),Z1167,Z1167⟩,⟨(R (R Z2051 u39 39) u48 48),Z7243,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,(R u60 Z3068 60),(R (R Z5122 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5152 u14 14) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1204 8),Z6208,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2219,Z7495,Z2219,Z2219⟩,(R Z3233 u64 64)⟩,⟨⟨Z293,(R Z5384 u84 84),Z293,Z293⟩,⟨Z1409,Z6556,Z1409,Z1409⟩,⟨Z2522,(R Z7672 u64 64),Z2522,Z2522⟩,Z3690⟩,⟨⟨(R u12 Z574 12),(R Z5604 u32 32),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1650,Z6797,Z1650,Z1650⟩,Z2743,(R Z4258 u84 84)⟩,⟨⟨Z1005,(R Z5839 u106 106),Z1005,Z1005⟩,⟨Z1853,(R Z6909 u104 104),Z1853,Z1853⟩,(R u113 Z2927 113),(R (R Z4656 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5181 u14 14) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6364,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z7523 u104 104),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u8 Z359 8),(R Z5420 u32 32),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z6624 u104 104),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2554 113),Z7715,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3799⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z5659 u32 32),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1734,Z6819,Z1734,Z1734⟩,(R Z2784 u126 126),(R Z4310 u84 84)⟩,⟨⟨Z1114,Z5976,Z1114,Z1114⟩,⟨Z1924,(R Z7009 u104 104),Z1924,Z1924⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z5077 u14 14) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5331 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1344,Z6428,Z1344,Z1344⟩,⟨(R u109 Z2323 109),Z7572,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3505⟩,⟨⟨(R u65 Z434 65),Z5480,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),(R Z6688 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2602 113),(R Z7797 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3860⟩,⟨⟨Z927,(R Z5719 u32 32),Z927,Z927⟩,⟨(R Z1791 u39 39),Z6837,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u103 Z2832 103),(R Z4404 u48 48)⟩,⟨⟨Z1141,Z6048,Z1141,Z1141⟩,⟨(R Z1974 u104 104),Z7209,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z3048 u124 124),(R Z5098 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5354 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1380,(R Z6492 u64 64),Z1380,Z1380⟩,⟨(R u49 Z2505 49),(R Z7622 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩,⟨⟨(R Z538 u15 15),Z5547,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1580 93),(R Z6730 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2675 u124 124),(R Z3910 u84 84)⟩,⟨⟨Z988,Z5757,Z988,Z988⟩,⟨Z1829,(R Z6868 u64 64),Z1829,Z1829⟩,(R Z2866 u64 64),(R (R Z4534 u32 32) u48 48)⟩,⟨⟨Z1172,Z6132,Z1172,Z1172⟩,⟨(R u109 Z2128 109),(R Z7266 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 Z3078 60) u64 64),(R Z5128 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5137 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,Z6152,Z1181,Z1181⟩,⟨Z2156,(R Z7282 u64 64),Z2156,Z2156⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z232 65),(R (R Z5364 u32 32) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1385,Z6512,Z1385,Z1385⟩,⟨(R u113 Z2510 113),(R Z7642 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩,⟨⟨(R u79 Z557 79),(R (R Z5567 u48 48) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6755,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R (R Z2680 u84 84) u124 124),(R (R Z4148 u14 14) u32 32)⟩,⟨⟨Z994,(R Z5788 u126 126),Z994,Z994⟩,⟨Z1834,Z6875,Z1834,Z1834⟩,Z2873,Z4553⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5159 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1213 8),(R Z6232 u64 64),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2235,Z7503,Z2235,Z2235⟩,Z3259⟩,⟨⟨(R Z299 u72 72),(R (R (R Z5398 u48 48) u84 84) u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u12 Z1416 12),Z6580,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2527 49),Z7678,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3716⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z5623 u126 126),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R Z1657 u80 80),(R Z6805 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2755,(R Z4276 u84 84)⟩,⟨⟨Z1015,(R (R Z5855 u48 48) u126 126),Z1015,Z1015⟩,⟨Z1864,Z6956,Z1864,Z1864⟩,(R u60 Z2947 60),(R Z4696 u48 48)⟩⟩,⟨⟨⟨Z88,(R (R Z5188 u14 14) u126 126),Z88,Z88⟩,⟨(R u93 Z1293 93),Z6384,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z7541 u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3331⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z5441 u126 126),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u29 Z1474 29),Z6640,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2574,(R Z7733 u104 104),Z2574,Z2574⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5675 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,Z6824,Z1751,Z1751⟩,(R Z2808 u39 39),Z4336⟩,⟨⟨Z1125,Z5996,Z1125,Z1125⟩,⟨Z1948,(R Z7030 u64 64),Z1948,Z1948⟩,(R u60 Z3005 60),(R (R Z5084 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5340 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,(R Z6448 u64 64),Z1349,Z1349⟩,⟨(R u45 Z2337 45),(R Z7580 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3536⟩,⟨⟨Z459,(R Z5502 u48 48),Z459,Z459⟩,⟨(R u29 Z1509 29),(R Z6708 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2613 113),(R Z7808 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3873⟩,⟨⟨Z936,(R (R (R Z5733 u32 32) u48 48) u106 106),Z936,Z936⟩,⟨Z1818,(R Z6848 u104 104),Z1818,Z1818⟩,Z2843,(R Z4452 u48 48)⟩,⟨⟨Z1146,Z6068,Z1146,Z1146⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z7231,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R u60 Z3055 60),(R Z5106 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5142 u14 14) u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,Z6180,Z1193,Z1193⟩,⟨Z2197,(R Z7312 u104 104),Z2197,Z2197⟩,(R Z3181 u64 64)⟩,⟨⟨(R u8 Z263 8),(R Z5373 u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1393,Z6528,Z1393,Z1393⟩,⟨(R u113 Z2514 113),(R Z7661 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3647⟩,⟨⟨(R u12 Z567 12),(R (R Z5579 u48 48) u126 126),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6759,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u113 Z2714 113),(R (R Z4170 u14 14) u48 48)⟩,⟨⟨Z998,(R Z5802 u48 48),Z998,Z998⟩,⟨Z1838,Z6887,Z1838,Z1838⟩,Z2881,Z4576⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5164 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1231,Z6272,Z1231,Z1231⟩,⟨(R Z2241 u111 111),Z7507,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3298⟩,⟨⟨(R u103 Z342 103),(R Z5404 u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6596,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u49 Z2531 49),(R Z7684 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3763⟩,⟨⟨Z714,(R (R Z5645 u48 48) u126 126),Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6810 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2770,(R (R Z4288 u84 84) u106 106)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5868 u48 48) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1868,(R Z6974 u104 104),Z1868,Z1868⟩,(R u60 Z2962 60),(R Z4714 u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5317 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1323,(R Z6400 u64 64),Z1323,Z1323⟩,⟨(R u45 Z2302 45),(R (R Z7545 u64 64) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3341⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z5458 u32 32),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u93 Z1485 93),Z6656,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2578 49),(R Z7742 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5700 u48 48) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,(R Z6828 u64 64),Z1761,Z1761⟩,Z2817,(R Z4362 u126 126)⟩,⟨⟨Z1133,Z6012,Z1133,Z1133⟩,⟨Z1967,(R Z7110 u104 104),Z1967,Z1967⟩,Z3015,(R Z5090 u14 14)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z5345 u84 84) u106 106),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1356,(R Z6464 u104 104),Z1356,Z1356⟩,⟨(R u45 Z2394 45),Z7599,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3543⟩,⟨⟨Z502,(R Z5527 u48 48),Z502,Z502⟩,⟨(R u93 Z1531 93),Z6719,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2617 113),Z7824,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3877⟩,⟨⟨Z959,(R (R Z5741 u32 32) u126 126),Z959,Z959⟩,⟨Z1822,(R Z6856 u104 104),Z1822,Z1822⟩,Z2850,(R Z4496 u48 48)⟩,⟨⟨Z1155,Z6084,Z1155,Z1155⟩,⟨(R u8 Z2043 8),Z7236,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u60 Z3062 60),(R Z5117 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5147 u14 14) u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1200,Z6196,Z1200,Z1200⟩,⟨Z2212,Z7492,Z2212,Z2212⟩,Z3228⟩,⟨⟨Z290,(R (R Z5380 u84 84) u126 126),Z290,Z290⟩,⟨Z1406,Z6544,Z1406,Z1406⟩,⟨(R u113 Z2518 113),(R (R Z7666 u64 64) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3658⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z5601 u32 32) u106 106),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1643,Z6793,Z1643,Z1643⟩,Z2734,(R (R Z4182 u14 14) u126 126)⟩,⟨⟨Z1002,Z5813,Z1002,Z1002⟩,⟨Z1847,Z6905,Z1847,Z1847⟩,(R Z2892 u104 104),Z4608⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5176 u14 14) u106 106) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6352,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z7511 u64 64),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z5411 u48 48) u84 84),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6612 u104 104),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2551 113),Z7692,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3774⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5656 u32 32) u106 106),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1712,Z6815,Z1712,Z1712⟩,Z2779,(R Z4300 u84 84)⟩,⟨⟨Z1107,Z5960,Z1107,Z1107⟩,⟨(R u109 Z1905 109),Z6982,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z5074 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5328 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1336,Z6416,Z1336,Z1336⟩,⟨(R u109 Z2315 109),Z7567,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3495⟩,⟨⟨(R u8 Z372 8),(R Z5474 u106 106),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1490 93),(R Z6672 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2589 49),(R Z7769 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3854⟩,⟨⟨Z907,(R Z5713 u32 32),Z907,Z907⟩,⟨(R Z1786 u39 39),Z6833,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u103 Z2823 103),(R Z4378 u32 32)⟩,⟨⟨Z1137,(R Z6028 u64 64),Z1137,Z1137⟩,⟨(R Z1971 u104 104),Z7181,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3044,(R (R Z5095 u14 14) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5351 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1369,Z6480,Z1369,Z1369⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z7615,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3572⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5540 u32 32) u126 126),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1564 29),Z6725,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u60 Z2648 60),Z3883⟩,⟨⟨(R Z984 u84 84),(R (R Z5746 u32 32) u48 48),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1826,(R (R Z6862 u64 64) u104 104),Z1826,Z1826⟩,Z2859,(R Z4518 u32 32)⟩,⟨⟨Z1169,Z6120,Z1169,Z1169⟩,⟨(R u45 Z2084 45),Z7245,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3072 60),(R Z5123 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5153 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1205,Z6212,Z1205,Z1205⟩,⟨Z2223,Z7498,Z2223,Z2223⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z294 u72 72),(R (R Z5385 u48 48) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1410,Z6560,Z1410,Z1410⟩,⟨(R u49 Z2523 49),Z7673,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3691⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z5606 u32 32) u126 126),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R Z1653 u80 80),(R Z6798 u104 104),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2748,(R Z4266 u84 84)⟩,⟨⟨Z1006,(R (R Z5843 u48 48) u106 106),Z1006,Z1006⟩,⟨Z1854,Z6911,Z1854,Z1854⟩,(R u113 Z2928 113),(R Z4658 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5182 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),Z6368,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z7531 u104 104),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u8 Z360 8),(R Z5426 u48 48),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1468 29),(R (R Z6628 u64 64) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2555 113),Z7718,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3800⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R Z5661 u32 32) u126 126),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨Z1735,Z6820,Z1735,Z1735⟩,(R Z2785 u126 126),Z4318⟩,⟨⟨Z1116,Z5980,Z1116,Z1116⟩,⟨Z1936,(R Z7014 u104 104),Z1936,Z1936⟩,Z2999,(R (R Z5078 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5333 u84 84) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1345,Z6432,Z1345,Z1345⟩,⟨(R u109 Z2325 109),Z7575,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨(R u65 Z441 65),(R (R Z5489 u48 48) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),Z6692,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2603 113),(R Z7800 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3861⟩,⟨⟨(R Z930 u84 84),(R (R Z5720 u32 32) u48 48),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1796 103),Z6839,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u103 Z2833 103),Z4406⟩,⟨⟨Z1142,Z6052,Z1142,Z1142⟩,⟨(R Z1976 u104 104),Z7213,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z3049 u124 124),(R (R Z5100 u14 14) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5357 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1381,Z6496,Z1381,Z1381⟩,⟨(R u113 Z2506 113),(R Z7635 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨(R u79 Z550 79),(R Z5552 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1581 93),Z6746,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2676 u84 84) u124 124),(R (R Z4126 u14 14) u84 84)⟩,⟨⟨Z990,(R Z5759 u126 126),Z990,Z990⟩,⟨Z1830,Z6869,Z1830,Z1830⟩,Z2867,(R (R Z4536 u32 32) u48 48)⟩,⟨⟨Z1173,Z6136,Z1173,Z1173⟩,⟨(R Z2133 u106 106),(R Z7269 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3105,(R Z5129 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22451 ok22451)
