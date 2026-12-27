import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s33471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 8707655911099364409352) (lf 57349)) (node (lf 90673421238059478307602444) (lf 1135006073083625524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 112162400469046) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 698134917183275016) (lf 1908841) (lf 1908841))) (node (node (lf 73735) (lf 3391829) (lf 6493929531958414721038) (lf 73735)) (node (lf 131953275027628) (lf 1117009268907638868) (lf 131953275027628) (lf 131953275027628)) (node (lf 5436465225) (lf 819749695013699628) (lf 5436465225) (lf 5436465225)) (node (lf 62129856700463) (lf 747682759824424974) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1225023082331209736) (lf 1335324) (lf 7674737329858134196246) (lf 1225023082331209736)) (node (lf 135802102669479) (lf 1116992771199516700) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950551) (lf 7822284277342989189172) (lf 16711950551) (lf 16711950551)) (node (lf 139104933028083) (lf 1130531060959739942) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960965571011592206) (lf 13691805772) (lf 9003056051943247773766) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 9150395795362336374814) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 9150539929242110165056) (lf 876645) (lf 876645)) (node (lf 2072701) (lf 1130538760359821392) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3227943) (lf 8560181037701221892104) (lf 1335443)) (node (lf 8707655931444491223180) (lf 963875879145463872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 138551351017536) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093924) (lf 1130511267736879112) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 8781478919489890746382) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 1135043458626453624) (lf 29140480991253) (lf 29140480991253)) (node (lf 131956429430988) (lf 8855355984270085161004) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946225) (lf 1130537656418992142) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283283) (lf 116559171977244) (lf 8707908128071660404772) (lf 117110136283283)) (node (lf 8120639541) (lf 1008918473160097820) (lf 8120639541) (lf 8120639541)) (node (lf 1810635) (lf 1116991671688085556) (lf 1810635) (lf 1810635)) (node (lf 9298276040562678857908) (lf 1130531061630828592) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 303139) (lf 783720904101576748) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7896125284738862252062) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 131948912164936) (lf 1990891) (lf 1990891)) (node (lf 1024121) (lf 5460866824533992112136) (lf 1024121) (lf 1024121)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 9076861008551869251592) (lf 11074084997)) (node (lf 97318524510351) (lf 117660831105096) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082829) (lf 14227767374) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930162339885) (lf 698139315498287116) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112161729912964) (lf 3178861) (lf 7231916391796985692180) (lf 112161729912964)) (node (lf 103916265447589) (lf 639004) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879316) (lf 8855247898978539700270) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192074449) (lf 828747553654112278) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615985488019) (lf 774708756708950046) (lf 9076861030542101807152) (lf 100615985488019)) (node (lf 417835) (lf 1117010363385823260) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 7822284278442500816950) (lf 6241820749) (lf 6241820749)) (node (lf 135805189939383) (lf 1130534360702631992) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026919682631049378) (lf 1008900885470511148) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 105564659515436) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 7896161338824648720460) (lf 6778560549) (lf 6778560549)) (node (lf 8121098337) (lf 8559928836122088685576) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 9002803818478277361676) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 1135019264605519939) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 138553498501216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 936825693675937804) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95668115988614) (lf 3309943) (lf 8560226080294565445652) (lf 95668115988614)) (node (lf 65424767508519) (lf 918829986595848220) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 963865983540903982) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662547) (lf 882795697320525860) (lf 16443662547) (lf 16443662547))) (node (node (lf 153935386165268) (lf 1080950779504255006) (lf 9076689904751377694788) (lf 153935386165268)) (node (lf 2056347) (lf 138549069316126) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 9150666024534118629430) (lf 6376054863) (lf 6376054863)) (node (lf 66528306077753) (lf 1044943975603830854) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154485291) (lf 1116988376039227438) (lf 3154485291) (lf 3154485291)) (node (lf 1026932878448541828) (lf 123156980039726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 1135039055815114830) (lf 7449927751) (lf 7449927751)) (node (lf 3211535) (lf 6789077433839769534472) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 7674674271766769500168) (lf 1106053)) (node (lf 130303739125925) (lf 954863187500105782) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 123157516910646) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 698139315229851656) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9195012228) (lf 3359063) (lf 9076473702282449567758) (lf 9195012228)) (node (lf 3691421747) (lf 1117010366271782998) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 864785691690139692) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 882790748645785614) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 107213926793244) (lf 8707908120375079010326) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 954868679756480540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644751572) (lf 9298023803242437673012) (lf 16644751572) (lf 16644751572)) (node (lf 139104933028069) (lf 1130534359494672422) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671546511) (lf 15033172003) (lf 9003056057440805912656) (lf 10671546511)) (node (lf 4362592311) (lf 7896026205547059920926) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 9298122889031309770816) (lf 942187) (lf 942187)) (node (lf 68727329366077) (lf 1130537662458789992) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 872488965) (lf 3375405) (lf 9076689871766028861448) (lf 872488965)) (node (lf 1433647) (lf 1116998268757762112) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 14362001480) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1130517864806744072) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167489035) (lf 3514795) (lf 8781587005880947834894) (lf 5167489035)) (node (lf 64324987297813) (lf 864777994168942620) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1135001672419491884) (lf 14295916691) (lf 14295916691)) (node (lf 7584194665) (lf 792718756500865044) (lf 7584194665) (lf 7584194665))) (node (node (lf 116560313360530) (lf 123156241842204) (lf 8707800042780114944038) (lf 116560313360530)) (node (lf 136902151184567) (lf 116553870327836) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056415) (lf 8855392017465150701620) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 1130534360165761072) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351843) (lf 819749701120606252) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 1116979577060179998) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 1080981565829988424) (lf 1990819) (lf 1990819)) (node (lf 991345) (lf 7674476113383164837896) (lf 991345) (lf 991345)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 6789041407241773760524) (lf 13221601413)) (node (lf 131403519221927) (lf 136352529055816) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301381) (lf 16643981390) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 1130493675819008012) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2080497671) (lf 3244399) (lf 7305739396888977145876) (lf 2080497671)) (node (lf 134702591025301) (lf 16107044892) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916693) (lf 8855256906177794457646) (lf 14295916693) (lf 14295916693)) (node (lf 132507057856689) (lf 936833944711200790) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782210711) (lf 878300893987373086) (lf 9076680890955053170744) (lf 118209782210711)) (node (lf 1548459) (lf 95668115193886) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 918834384642572342) (lf 6241755165) (lf 6241755165)) (node (lf 9150697582724241866934) (lf 936856485035114564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368103) (lf 1116987276527599660) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 8855401037858544992332) (lf 15638241445) (lf 15638241445)) (node (lf 14167657960940944228416) (lf 9076437670186895654920) (lf 14167657960940944228416) (lf 14167657960940944228416)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 8560226075896518934540) (lf 9597689991)) (node (lf 4362477615) (lf 117660831105102) (lf 4362477615) (lf 4362477615)) (node (lf 61028331806735) (lf 6641611587432091074604) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 1130531059214909452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435940877) (lf 3219847) (lf 9076861015148939018260) (lf 5435940877)) (node (lf 93694038668630720082395158) (lf 98960878764060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577650899) (lf 8855401021365870575662) (lf 16577650899) (lf 16577650899)) (node (lf 9224480056519836713138) (lf 1062939682415673380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 1134993975838007326) (lf 9002947964452679057476) (lf 237595)) (node (lf 4362575917) (lf 9150359766565317345310) (lf 4362575917) (lf 4362575917)) (node (lf 6375989279) (lf 1080969471201968192) (lf 6375989279) (lf 6375989279)) (node (lf 136905775554745) (lf 1071965573368102982) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745452171) (lf 819754099167117364) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 100067638165556) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 9298167936022699835476) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 8559964864919107715080) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 7305793433487435923464) (lf 1597573)) (node (lf 103915728511117) (lf 105557948653632) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 12885491776) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 738675560167014408) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1138699) (lf 3539287) (lf 6789149494732342476814) (lf 1138699)) (node (lf 16308936883) (lf 1117015863829921888) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 94563235069996) (lf 6510223433) (lf 6510223433)) (node (lf 1080995317913796782) (lf 936833944174329870) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161207443) (lf 107214597963804) (lf 7674674287159932289060) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 112155286896668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 1080962874132201524) (lf 761939) (lf 761939)) (node (lf 136905641074869) (lf 1130504673351368752) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14966579343) (lf 16107044899) (lf 9076861061328427384936) (lf 14966579343)) (node (lf 4228309023) (lf 8855301933377975222302) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 9150666030031676768320) (lf 1925349) (lf 1925349)) (node (lf 1139548161054572732) (lf 1130537662727225452) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 9002947931467330224136) (lf 1409392645)) (node (lf 61026184060943) (lf 112155286896707) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 16912449608) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1130533257969762312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 3228003) (lf 8781713106670514438158) (lf 42334217805837)) (node (lf 93091568025196665124454420) (lf 1134993975837704220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8929188018558074372242) (lf 9150539918246993887276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194609) (lf 891797948303196180) (lf 7584194609) (lf 7584194609))) (node (node (lf 1237015) (lf 131954482479132) (lf 7305739412282139934768) (lf 1237015)) (node (lf 136351858475188) (lf 138546787237916) (lf 136351858475188) (lf 136351858475188)) (node (lf 1728667) (lf 9150548929844295155764) (lf 1728667) (lf 1728667)) (node (lf 7986667575) (lf 1130538758212337712) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 918828892922937388) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 8855401012569777553438) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852597349) (lf 1117024657037197384) (lf 7852597349) (lf 7852597349)) (node (lf 925761) (lf 5460875831733246869512) (lf 925761) (lf 925761)))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 6493920523659648335884) (lf 7231862348606289805445)) (node (lf 105015105872015) (lf 954875276826345539) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 136353669906516) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 1130500272888872972) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43433863667727) (lf 3482023) (lf 9002839851673342902292) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 819749693805658140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 918829986596061230) (lf 16443416773) (lf 16443416773)) (node (lf 1085498367919587504) (lf 1130533258909286422) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963870385950048390) (lf 918823944785068062) (lf 8560226100085774745656) (lf 963870385950048390)) (node (lf 1564843) (lf 10603790366) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 1116992771199664182) (lf 16980386013) (lf 16980386013)) (node (lf 8121147509) (lf 1130533261996294212) (lf 8121147509) (lf 8121147509))) (node (node (lf 88859811120685952352403462) (lf 1135001672419401772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 136350985551916) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 9298276018015710412876) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 7231790284410349322248) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 9076734909961325903884) (lf 10134610055)) (node (lf 7583834161) (lf 138551552344142) (lf 7583834161) (lf 7583834161)) (node (lf 100948774286038799349235726) (lf 7084360466799689891884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855504637150434525356) (lf 1130534357749841932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288440841) (lf 3383707) (lf 9076590800270807924758) (lf 3288440841)) (node (lf 93696104730989123407757334) (lf 1080962874132037660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967038103) (lf 9298276001523035996206) (lf 14967038103) (lf 14967038103)) (node (lf 68727597867093) (lf 1130504672680280102) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269899) (lf 12080930868) (lf 9076843027138708570180) (lf 1269899)) (node (lf 4094074909) (lf 783713201815928862) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 9150503900445091135552) (lf 14967038111) (lf 14967038111)) (node (lf 16712114409) (lf 1044949473161969744) (lf 16712114409) (lf 16712114409))) (node (node (lf 26941055131685) (lf 918841538447507508) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821735768159698950) (lf 116560312827956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 8855446079352376918102) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 8707601867903835865096) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 8781532959386884407304) (lf 1597575)) (node (lf 130304812884133) (lf 105558351306816) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 117660629778496) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 1130500272620437512) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 3473755) (lf 9076590795872761413646) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 1135039055815114819) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034097868) (lf 1135001672419442732) (lf 15034097868) (lf 15034097868)) (node (lf 1974385) (lf 1062934733740933134) (lf 1974385) (lf 1974385))) (node (node (lf 3557007381) (lf 112155286855708) (lf 8707800041680603316260) (lf 3557007381)) (node (lf 66524279136309) (lf 131948912115740) (lf 66524279136309) (lf 66524279136309)) (node (lf 680011) (lf 8265060178308352278580) (lf 680011) (lf 680011)) (node (lf 9298276040563618513076) (lf 1130512369932877872) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1573022) (lf 16644595832) (lf 1573022) (lf 1573022)) (node (lf 516127) (lf 954849988058873886) (lf 516127) (lf 516127)) (node (lf 1925351) (lf 954875276826345544) (lf 1925351) (lf 1925351)) (node (lf 974911) (lf 1130537662861443182) (lf 974911) (lf 974911)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 9003056017858387312648) (lf 4630683653)) (node (lf 91277957943850287122169894) (lf 116559171977288) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 123158993305676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564993069) (lf 1130537656016338952) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112159649513604) (lf 3228009) (lf 7674521155976508391444) (lf 112159649513604)) (node (lf 134702591025331) (lf 12214255644) (lf 134702591025331) (lf 134702591025331)) (node (lf 51132995510293) (lf 9150666019036560490540) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129454063665) (lf 1044920335634071572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838725143) (lf 138549404860444) (lf 8707746005082144538672) (lf 5838725143)) (node (lf 499763) (lf 1117009263874179100) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 9298239976024551850036) (lf 6510321749) (lf 6510321749)) (node (lf 136905775440087) (lf 1130517868027969592) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 99517413499013) (lf 107213927071788) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 9298275992726942973982) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 1008918473160114252) (lf 7315693637) (lf 7315693637)) (node (lf 8389599297) (lf 6493893499862860808200) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 9076464693983683182604) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 1080976068271767619) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 136353804124246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 882790748511567884) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206178758790) (lf 3309941) (lf 8707745989688981749780) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 1008900880973791260) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 918829986730311726) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085497268139327664) (lf 1107970730551590934) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825393685) (lf 954852741804097566) (lf 7674737355146901635140) (lf 3825393685)) (node (lf 1466523) (lf 117658348077086) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1116992771199713334) (lf 6510338135) (lf 6510338135)) (node (lf 8121147449) (lf 1107993270875504708) (lf 8121147449) (lf 8121147449))) (node (node (lf 1035927981531652258) (lf 918829992434565166) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 11677532206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1080981565829988430) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 8707529810309797806088) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 9076861010750892507148) (lf 13355901063)) (node (lf 132504104607919) (lf 1080980466318344259) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412365) (lf 7896017206044386557996) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1130538755796418572) (lf 1957999) (lf 1957999))) (node (node (lf 1225005487863463944) (lf 3244417) (lf 7305793441184017317910) (lf 1225005487863463944)) (node (lf 105015777091751) (lf 100060390408220) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 7822239241346715402292) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187077582389300) (lf 1130512369261789222) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10478164998020038606860) (lf 589859) (lf 8781587036667273412678) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 7084360459103108497438) (lf 8389107741) (lf 8389107741)) (node (lf 1843421) (lf 1116998268757852224) (lf 1843421) (lf 1843421)) (node (lf 1121531563521933496) (lf 1071971070926241872) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 59926403915789) (lf 1080962877555081268) (lf 59926403915789) (lf 59926403915789)) (node (lf 126457193447558) (lf 136351522422836) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781959) (lf 9298240000213807661152) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 7231916385199915925512) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 9002803816279254106120) (lf 286725)) (node (lf 97318390292645) (lf 1135006070465912884) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 12214452278) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 1130480481410842632) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 73733) (lf 3424597) (lf 6789077437138304417806) (lf 73733)) (node (lf 131954281685166) (lf 1135023665269669972) (lf 131954281685166) (lf 131954281685166)) (node (lf 6510223439) (lf 7896026213243641315372) (lf 6510223439) (lf 6510223439)) (node (lf 7449927759) (lf 1130494775464869902) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 1597468) (lf 8560181045397803286550) (lf 1204243)) (node (lf 135802102669463) (lf 1135007169977434140) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950549) (lf 7896071253637961613364) (lf 16711950549) (lf 16711950549)) (node (lf 136905641320629) (lf 1062940781927301158) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777399830) (lf 1597518) (lf 9076843028238220197958) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 9297969747952281223198) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 9298113881832055013440) (lf 942181) (lf 942181)) (node (lf 8389566573) (lf 1062977065811017832) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1597587) (lf 3260711) (lf 8707754990291166740488) (lf 1597587)) (node (lf 8707709976289488486540) (lf 1080969474624847936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921869) (lf 13690830920) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355549880550) (lf 891797947497889800) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1155085) (lf 3408225) (lf 9002839848374808018958) (lf 1155085)) (node (lf 64324987412517) (lf 10603446300) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 9150503889449974857772) (lf 5839167571) (lf 5839167571)) (node (lf 7584211049) (lf 1107970730014720014) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136283269) (lf 116553870237724) (lf 9076861023945032040484) (lf 117110136283269)) (node (lf 8120705081) (lf 1080976068271767580) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 1135006070466002996) (lf 2056413) (lf 2056413)) (node (lf 8121147507) (lf 1062946279485440048) (lf 8121147507) (lf 8121147507))) (node (node (lf 319523) (lf 878297596391964716) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 9298077834343338311710) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 138546787237960) (lf 1925315) (lf 1925315)) (node (lf 1024113) (lf 6493884492663606050824) (lf 1024113) (lf 1024113)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 9076897037348888281096) (lf 13221568645)) (node (lf 131403519221931) (lf 131948912115779) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886871749) (lf 14362001486) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 1130484879725854732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 3195245) (lf 8560081965106489327636) (lf 1171471)) (node (lf 103916265447573) (lf 14227767324) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509764628) (lf 9297969756748374245422) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192074417) (lf 882790749182656534) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118208171532435) (lf 878296495940796446) (lf 7305793459875714990136) (lf 118208171532435)) (node (lf 11584834534455200006170) (lf 1117024657037197340) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369941) (lf 7896071254737473241142) (lf 8389369941) (lf 8389369941)) (node (lf 1117028513516142806) (lf 1130537659237564472) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1026915284114751620) (lf 1080958479508570156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 11543314476) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 8265096220299510841420) (lf 15906709733) (lf 15906709733)) (node (lf 8121098305) (lf 8707502788712033533960) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 9076590794773249785868) (lf 2617434119)) (node (lf 1450033) (lf 1135019269370642508) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 136355548954736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 936833944040112140) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 783713206178758790) (lf 3342711) (lf 8707800032884510294036) (lf 783713206178758790)) (node (lf 65424767508503) (lf 1135002771930857500) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 1080959575597367342) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662515) (lf 891802896575283236) (lf 16443662515) (lf 16443662515))) (node (node (lf 153935386165256) (lf 1116982328389730334) (lf 8560226106682844512324) (lf 153935386165256)) (node (lf 9224227824150015983770) (lf 6420241643651337650206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 918839882200711232) (lf 778327) (lf 778327)) (node (lf 8121032761) (lf 1130531063107223622) (lf 8121032761) (lf 8121032761))) (node (node (lf 11745468587) (lf 1135002774548742190) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276495052932) (lf 131953073193006) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 1135043453861691470) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 7231799291609604079624) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 8560117987306438590472) (lf 1138821)) (node (lf 103915728511141) (lf 1008906383028650038) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 131953610063926) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 1130484879457419272) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9195012228) (lf 3408215) (lf 6493992582353198022670) (lf 9195012228)) (node (lf 3557187603) (lf 1117010363385823299) (lf 3557187603) (lf 3557187603)) (node (lf 6510223437) (lf 7896071249239915102252) (lf 6510223437) (lf 6510223437)) (node (lf 132507192058031) (lf 1130511268139532302) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 95668450738204) (lf 9076861016248450646038) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 963875879145439260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644833494) (lf 918833285130944564) (lf 16644833494) (lf 16644833494)) (node (lf 139104933028053) (lf 1130537658029604902) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12819095703) (lf 15033720928) (lf 9076843033735778336848) (lf 12819095703)) (node (lf 4362592287) (lf 8855256897381701435422) (lf 4362592287) (lf 4362592287)) (node (lf 942147) (lf 8855446067257749012544) (lf 942147) (lf 942147)) (node (lf 14020088509751603462204) (lf 1130538761970434152) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 8560226073697495678984) (lf 1409359877)) (node (lf 26941189349415) (lf 1116999922857476160) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 15033172040) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1044920334828765192) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020136461) (lf 3539297) (lf 9076734911060837531662) (lf 3020136461)) (node (lf 93089501971846011145191444) (lf 86866653331484) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 7896161321232462676012) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 1130500273425743892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087049461892) (lf 123151745310748) (lf 8707908129171172032550) (lf 954862087049461892)) (node (lf 136902151184565) (lf 117653516173340) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826971) (lf 9150539922645040398388) (lf 1826971) (lf 1826971)) (node (lf 7986896983) (lf 1098975076504469552) (lf 7986896983) (lf 7986896983))) (node (node (lf 1368227) (lf 864785690951942188) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 1134993975838097438) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 1135024762163740744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 991329) (lf 8559919828922833928200) (lf 991329) (lf 991329)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 7674485122781442850828) (lf 11074183301)) (node (lf 131403519221903) (lf 138546787188803) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 16912449614) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630434348) (lf 747682759690207244) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3154370575) (lf 3285391) (lf 7674674278363839266836) (lf 3154370575)) (node (lf 103915996881045) (lf 16643981340) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 864786790799114286) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057660081) (lf 1130517865746268182) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 819742003734659206) (lf 819744752982736926) (lf 7674737348549831868472) (lf 819742003734659206)) (node (lf 1548443) (lf 98966650126366) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 100060793208886) (lf 8389369885) (lf 8389369885)) (node (lf 1117028512710705334) (lf 1130517868833275972) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10847144912193109418018) (lf 1116987273641484332) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1613893) (lf 117659287601196) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 9150548943038434689100) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 5534689829625983565832) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 8707800028486463782924) (lf 10134560903)) (node (lf 7583703087) (lf 131954482479182) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 7527055302971760164908) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 1062934733606715404) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3288457225) (lf 3416479) (lf 7674584207470803320854) (lf 3288457225)) (node (lf 93696104730989123407855654) (lf 918833285130780700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134423) (lf 9150548926545760272430) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 1130533259848810532) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 11544059948) (lf 9076734940747651481668) (lf 253979)) (node (lf 4362575901) (lf 9297933719155262193694) (lf 4362575901) (lf 4362575901)) (node (lf 778271) (lf 918839882334961728) (lf 778271) (lf 778271)) (node (lf 16712130793) (lf 1130534361642156102) (lf 16712130793) (lf 16712130793))) (node (node (lf 15772016811) (lf 878301994975412276) (lf 15772016811) (lf 15772016811)) (node (lf 47833655336967) (lf 105565196386356) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040927463) (lf 9150666041026793046100) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 8707538817509052563464) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 7674728314962298044424) (lf 1138823)) (node (lf 130304812916909) (lf 107215269199936) (lf 130304812916909) (lf 130304812916909)) (node (lf 12101424440460528091144) (lf 112163071557696) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13282196226605860044872) (lf 747682759421771784) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1006739467) (lf 3359067) (lf 9076545759876487626766) (lf 1006739467)) (node (lf 12282388627) (lf 1135030262339436640) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 954857684640268332) (lf 7583965257) (lf 7583965257)) (node (lf 131957436268718) (lf 1130517865209397262) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7748434236364146507923) (lf 105557613084700) (lf 7674728330355460833316) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 5235081244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 1135006070465953844) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 882802294390292528) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014031999119) (lf 16107462768) (lf 9076870070726705397868) (lf 105014031999119)) (node (lf 516151) (lf 9298023791147809767454) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 9298239982621621616704) (lf 1990885) (lf 1990885)) (node (lf 1139548160517701820) (lf 1108015258624950299) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 9076734907762302648328) (lf 2483134469)) (node (lf 25841409253391) (lf 112163272884296) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 13690847308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1071941932593037320) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 3342691) (lf 9076861011850404134926) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 11543085084) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 9298113870836938735660) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1130512368053829652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691175955) (lf 136350381572124) (lf 7674674293757002055728) (lf 3691175955)) (node (lf 136352328261814) (lf 963886874261880860) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056395) (lf 9150593965840568942644) (lf 2056395) (lf 2056395)) (node (lf 113038991888536552793096246) (lf 882806692436803640) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10773348927599370608674) (lf 918828887084392492) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559225) (lf 9150548917749667250206) (lf 12953559225) (lf 12953559225)) (node (lf 7047258181) (lf 1135039055815114824) (lf 7047258181) (lf 7047258181)) (node (lf 794689) (lf 5534662808028219293704) (lf 794689) (lf 794689)))) (node (node (node (lf 1105927) (lf 3473729) (lf 6789068428839538032652) (lf 1105927)) (node (lf 131403384938639) (lf 954875284275494988) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 138552693194836) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 828747552983023628) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81605370723245044522893318) (lf 3178869) (lf 7305793440084505690132) (lf 81605370723245044522893318)) (node (lf 9002857885867424759956) (lf 94562832187420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 95662746697774) (lf 14295802005) (lf 14295802005)) (node (lf 8892402629997261095088) (lf 1071941933532561430) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963870386419851398) (lf 918821190502998046) (lf 8781587028970692018232) (lf 963870386419851398)) (node (lf 1564827) (lf 112160789856286) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1135007169977581622) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393833) (lf 1071964473856475204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100617059360903) (lf 1135014320024813612) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926090784102505085681668) (lf 138550008840236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1080980466318344270) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 7305577260705321746440) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3440973) (lf 8707908114877520871436) (lf 11208351879)) (node (lf 11216124835161333678124) (lf 963886874261880899) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100949364644900102929465358) (lf 810742495758942252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368015970476) (lf 1098963530625744908) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5435924489) (lf 3473791) (lf 7305739397988488773654) (lf 5435924489)) (node (lf 101717107957927) (lf 1116991671687872540) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 7084369478396991160372) (lf 16577650887) (lf 16577650887)) (node (lf 68727597867061) (lf 882796796832153638) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478020865789331144716) (lf 12215148598) (lf 9076861041537218084932) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 7895990176750040891422) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 9298077853035035983936) (lf 1843297) (lf 1843297)) (node (lf 136905641238713) (lf 1130531063778312272) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 26941055082509) (lf 954862087988478004) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 117659824472116) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 9150666042126304673878) (lf 16577847527) (lf 16577847527)) (node (lf 3408153) (lf 7674593206973476683784) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 9002893888271801679880) (lf 1204363)) (node (lf 130303739076749) (lf 107215269249088) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 123158187999296) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621465828) (lf 828747552714588168) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476787339) (lf 3490139) (lf 7305739393590442262542) (lf 11476787339)) (node (lf 1482805) (lf 1135039060579942512) (lf 1482805) (lf 1482805)) (node (lf 16107839692) (lf 918828887218683948) (lf 16107839692) (lf 16107839692)) (node (lf 62129856946281) (lf 1130533258372415502) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704491029) (lf 112163272884252) (lf 8781587017975575740452) (lf 5704491029)) (node (lf 4362543159) (lf 112155421147164) (lf 4362543159) (lf 4362543159)) (node (lf 12765570287955020955674) (lf 8855355988668131672116) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9298276040563618382004) (lf 936845489918836784) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1835166) (lf 16912769148) (lf 1835166) (lf 1835166)) (node (lf 12953575607) (lf 963857187447832606) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 963882476215304264) (lf 1990887) (lf 1990887)) (node (lf 7986864223) (lf 1130538762373087342) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 9076842994153359736840) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 116553870278723) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 131955086458956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930637) (lf 1107970729612066824) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891447050372) (lf 3260777) (lf 8707538824106122330132) (lf 918828891447050372)) (node (lf 99517816152213) (lf 12885426204) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 9298276000423524368428) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 1130533258775068692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 138546787147804) (lf 9002893910262034235440) (lf 5838921751)) (node (lf 499755) (lf 1135023662652096540) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 9298276004821570879540) (lf 6510321741) (lf 6510321741)) (node (lf 136905775440055) (lf 1130531062167699512) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125906229502117) (lf 954857689941966892) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 95669054717996) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1080976068271784012) (lf 7315693605) (lf 7315693605)) (node (lf 8389533793) (lf 6789041405042750504968) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 7674584201973245181964) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 1080976073842098252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 138552827412566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091621) (lf 1130511268005314572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86871016292486) (lf 3162487) (lf 9076680871163843870740) (lf 86871016292486)) (node (lf 1499191) (lf 1080958476085461020) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 7822338317239982850094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 1130538756467507222) (lf 1990771) (lf 1990771))) (node (node (lf 3825393673) (lf 954849988058832926) (lf 8560181070686570725444) (lf 3825393673)) (node (lf 2056371) (lf 123155906297886) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 1135007169977630774) (lf 6510338127) (lf 6510338127)) (node (lf 66528440295481) (lf 1130538759554515012) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1035923583015338118) (lf 918841538044854318) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 112161863598126) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986815079) (lf 1117010363385823310) (lf 7986815079) (lf 7986815079)) (node (lf 3514795) (lf 9002677715489687502856) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 6493920524759159963662) (lf 13356032135)) (node (lf 132504104607917) (lf 1080980471888609364) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434573) (lf 8855247897879028072492) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211051) (lf 698139315632504846) (lf 7584211051) (lf 7584211051))) (node (node (lf 1225023080049508360) (lf 89620801110044) (lf 7674728322658879438870) (lf 1225023080049508360)) (node (lf 105015777091735) (lf 100060793061404) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 9150404814656219037748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582258228) (lf 936839992360697894) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 85837127663780156267462668) (lf 1335368) (lf 9002947965552190685254) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 810734799177547806) (lf 12953559221) (lf 12953559221)) (node (lf 15101305041) (lf 1135012667535769664) (lf 15101305041) (lf 15101305041)) (node (lf 2072827) (lf 1130534362313244752) (lf 2072827) (lf 2072827))) (node (node (lf 90671650296583557193433100) (lf 1080962874132160564) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 138550545711156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 9298276029010826690656) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 7305703361494888349704) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548871) (lf 3359007) (lf 7231952413996934955016) (lf 548871)) (node (lf 97318390292621) (lf 1135014320561684532) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 116560447045686) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227529) (lf 698136016694919176) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 598025) (lf 3473749) (lf 7674521152677973508110) (lf 598025)) (node (lf 131954281685164) (lf 1135023662652096579) (lf 131954281685164) (lf 131954281685164)) (node (lf 7583965263) (lf 864785691287486508) (lf 7583965263) (lf 7583965263)) (node (lf 7449731119) (lf 792718756098211854) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 94568939094044) (lf 8560226081394077073430) (lf 1543675923)) (node (lf 100617327796375) (lf 918839882200645660) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034138836) (lf 8855301945472603127860) (lf 15034138836) (lf 15034138836)) (node (lf 139104664576213) (lf 1130533259983028262) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777399822) (lf 14227767331) (lf 9076861042636729712710) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 7084369466302363254814) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 8855401031261475225664) (lf 827459) (lf 827459)) (node (lf 8389566525) (lf 1130533264412213352) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 8781541966586139164680) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 1080969471201927232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 639048) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355549880548) (lf 1130512367248523272) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1946263563) (lf 3473761) (lf 9076626824669780443150) (lf 1946263563)) (node (lf 31339638464533) (lf 783713199668314140) (lf 31339638464533) (lf 31339638464533)) (node (lf 7718215763) (lf 9298077842039919706156) (lf 7718215763) (lf 7718215763)) (node (lf 62129856913489) (lf 747682760227078164) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 98966046916740) (lf 116561319460892) (lf 7674728331454972461094) (lf 98966046916740)) (node (lf 106115288719541) (lf 1117004865827602460) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 7896161325630509187124) (lf 1810587) (lf 1810587)) (node (lf 8121147479) (lf 1130533260654116912) (lf 8121147479) (lf 8121147479))) (node (node (lf 352291) (lf 810742501865848876) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 963857187447881758) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1080980466318344264) (lf 1925283) (lf 1925283)) (node (lf 1024097) (lf 6789032397843495747592) (lf 1024097) (lf 1024097)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 5534662810227242549260) (lf 10000375941)) (node (lf 105015240155303) (lf 131954482479176) (lf 105015240155303) (lf 105015240155303)) (node (lf 112713566560397) (lf 15033172046) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 698140415009931276) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2080497675) (lf 3244397) (lf 9002803822876323872788) (lf 2080497675)) (node (lf 101716973625493) (lf 14362001436) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916741) (lf 819750794525327406) (lf 14295916741) (lf 14295916741)) (node (lf 132507191877809) (lf 1130511268676403222) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 7674728341350577111096) (lf 100615985488007)) (node (lf 1564861) (lf 1135043453861691420) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 9150449851752004452406) (lf 6241820701) (lf 6241820701)) (node (lf 1117028513516142774) (lf 891820488761327684) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1026919682161262724) (lf 1080958476085649452) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 112161729380396) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 9150539935839179931724) (lf 16443580645) (lf 16443580645)) (node (lf 8120967233) (lf 8781289765007005958152) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 7674674273965792755724) (lf 4764917767)) (node (lf 3288719405) (lf 116553870327875) (lf 3288719405) (lf 3288719405)) (node (lf 61028331806791) (lf 138554572243056) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057627309) (lf 1130517865075179532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1006739465) (lf 3449251) (lf 9002947938064399990804) (lf 1006739465)) (node (lf 65424633258023) (lf 819754091852234780) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672278) (lf 1116988373153202222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 936838892849070116) (lf 16577880275) (lf 16577880275))) (node (node (lf 153935386148872) (lf 1116979577060089886) (lf 8707800059272789360708) (lf 153935386148872)) (node (lf 1548349) (lf 774706002158518302) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 954868679756546112) (lf 6376054815) (lf 6376054815)) (node (lf 136905775554793) (lf 1062958374113345606) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11611234443) (lf 1135002771931029550) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 136351119769646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 8855401042256591503444) (lf 7986798663) (lf 7986798663)) (node (lf 3408145) (lf 7305586267904576503816) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 8707691939896383438856) (lf 1204357)) (node (lf 97318390243469) (lf 1116992774085738550) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 136351656640566) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860044900) (lf 698140414741495816) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1122438) (lf 3424599) (lf 7674584203072756809742) (lf 1122438)) (node (lf 12282405043) (lf 1135024764781297750) (lf 12282405043) (lf 12282405043)) (node (lf 7583965261) (lf 9150449846254446313516) (lf 7583965261) (lf 7583965261)) (node (lf 131957436268774) (lf 891797947900542990) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161191059) (lf 107214463729692) (lf 7674593222366639472676) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1116998268757737500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644833492) (lf 954862082686779444) (lf 16644833492) (lf 16644833492)) (node (lf 139104933028021) (lf 1130538757541249062) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14966579351) (lf 15033172035) (lf 9003074071839315427408) (lf 14966579351)) (node (lf 532543) (lf 9297978755151535980574) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 9150593972437638709312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703836) (lf 1071986464089030764) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 8707800026287440527368) (lf 2483101701)) (node (lf 26941189316623) (lf 1135012667535679552) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 16107044936) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1130531058946473992) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620109) (lf 3162467) (lf 8707908115977032499214) (lf 5167620109)) (node (lf 93091568025198314593337380) (lf 1008893184392282140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 8265096202707324796972) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695729) (lf 882790749048438804) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087049461892) (lf 131952334995484) (lf 9076861025044543668262) (lf 954862087049461892)) (node (lf 105565532897460) (lf 131948912164892) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728715) (lf 9298113875234985246772) (lf 1728715) (lf 1728715)) (node (lf 7986896951) (lf 1130537658700693552) (lf 7986896951) (lf 7986896951))) (node (node (lf 1400995) (lf 94562832375852) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 9150539910550412492830) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 1080987063388209224) (lf 1876069) (lf 1876069)) (node (lf 991297) (lf 8707493781512778776584) (lf 991297) (lf 991297)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 5534689831825006821388) (lf 13221666949)) (node (lf 96218744414351) (lf 138551552344136) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 123159530176596) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623227781164) (lf 1130494775330652172) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5301854223) (lf 3309935) (lf 8560117993903508357140) (lf 5301854223)) (node (lf 134702322458773) (lf 16912449564) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 9150449847353957941294) (lf 16443482325) (lf 16443482325)) (node (lf 132506789224625) (lf 1044920335768289302) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 963857191810515078) (lf 86866250981406) (lf 8560181064089500958776) (lf 963857191810515078)) (node (lf 2056381) (lf 100066161770526) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1008906378532159542) (lf 15101305045) (lf 15101305045)) (node (lf 1112522164304265398) (lf 1130531062973005892) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10847144907794593103878) (lf 1116999921515298860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 123156845821996) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 8855446073854818779212) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 6493920521460625080328) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 8781587004781436207116) (lf 11208302727)) (node (lf 4362477613) (lf 136352529055822) (lf 4362477613) (lf 4362477613)) (node (lf 61029271330887) (lf 7822203208151649861676) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298240007368016167116) (lf 1130533258238197772) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5435940873) (lf 3539325) (lf 9076545764274534137878) (lf 5435940873)) (node (lf 93696104730989123407855638) (lf 963869282075574300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038151) (lf 9150666020136072118318) (lf 14967038151) (lf 14967038151)) (node (lf 68727329415253) (lf 792724804284579878) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302683) (lf 13087637548) (lf 8707908145663846449220) (lf 1302683)) (node (lf 8389140541) (lf 783713201413275678) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 7822338327135587500096) (lf 15101321431) (lf 15101321431)) (node (lf 136905775456441) (lf 1130537660177088582) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8633859947400709554314) (lf 864790088998453300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 12080185396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 9298239993616737894484) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 7305649318299359805448) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 8560172030501967134728) (lf 1204359)) (node (lf 130304007577741) (lf 918839882200670272) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 12885540928) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 1130494775062216712) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9597722763) (lf 3391835) (lf 6789194530728616263694) (lf 9597722763)) (node (lf 16308953267) (lf 1117024657037197379) (lf 16308953267) (lf 16308953267)) (node (lf 7584096337) (lf 963864884029227052) (lf 7584096337) (lf 7584096337)) (node (lf 131957436235950) (lf 1044920335231418382) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1220629) (lf 107215269134364) (lf 7674737337554715590692) (lf 1220629)) (node (lf 1515577) (lf 116553870278684) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 7822338320538517733428) (lf 778323) (lf 778323)) (node (lf 139104664330421) (lf 1130511270421233712) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140077751713934) (lf 16107724912) (lf 9076897092324469669996) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 918821190503039006) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 9298276011418640646208) (lf 1876163) (lf 1876163)) (node (lf 9335178535360133824700) (lf 1108015261108060268) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3522863) (lf 8707908112678497615880) (lf 4630618117)) (node (lf 61026049777679) (lf 5235081283) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 116561923440716) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930667) (lf 1130534357481406472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552835717) (lf 3178857) (lf 7231799298206673846292) (lf 112711552835717)) (node (lf 101716973740197) (lf 11677319196) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 8855401020266358947884) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584161873) (lf 936833944576983060) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838659603) (lf 136347495456796) (lf 7305793455477668479024) (lf 5838659603)) (node (lf 136352328261812) (lf 1008922871206674460) (lf 136352328261812) (lf 136352328261812)) (node (lf 1663131) (lf 9298167918430513791028) (lf 1663131) (lf 1663131)) (node (lf 136905775538391) (lf 1130511270958104632) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10773348923200854310916) (lf 918841537910636588) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559217) (lf 9150666011339979096094) (lf 12953559217) (lf 12953559217)) (node (lf 7047258149) (lf 954875276826361932) (lf 7047258149) (lf 7047258149)) (node (lf 8389599345) (lf 6051171642093026263048) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 7674512144379207122956) (lf 1006706695)) (node (lf 131404458745999) (lf 963882476215304259) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 123159664394326) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 1130504670935449612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911371) (lf 3195253) (lf 7674728321559367811092) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 918828887084204060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 1080959575597318190) (lf 16443416725) (lf 16443416725)) (node (lf 1085498367919390896) (lf 1130534358420930582) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7896026205551422750854) (lf 86866653634590) (lf 9076734934150581715000) (lf 7896026205551422750854)) (node (lf 2056383) (lf 10603839518) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 963870381587415094) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393785) (lf 1130534361507938372) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 127005875364007) (lf 810743601377476654) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 100067235512366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1117009263874179150) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 7674512142180183867400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 8781695091172493295628) (lf 13355835527)) (node (lf 106114751783085) (lf 1008922875703066708) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 7527082324569524437036) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 1130537656284774412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5436219405) (lf 3506559) (lf 7674674279463350894614) (lf 5436219405)) (node (lf 101717107957911) (lf 1135006070465789980) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430036119) (lf 819754093060210740) (lf 14430036119) (lf 14430036119)) (node (lf 66528305913909) (lf 1130511269750145062) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164980977407000588) (lf 13087719478) (lf 8560226107782356140102) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 9150368773764572102686) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 954868679756595264) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712114361) (lf 1062963871671484496) (lf 16712114361) (lf 16712114361))) (node (node (lf 59926672416805) (lf 954862082686738484) (lf 59926672416805) (lf 59926672416805)) (node (lf 126458200121538) (lf 123157382692916) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911047) (lf 9298239994716249522262) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 8707610875103090622472) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 9076680864566774104072) (lf 1335435)) (node (lf 6936768500368374268044) (lf 954868679756505152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053954476615417994) (lf 131954281152576) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1117024664621465828) (lf 1130504670667014152) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3539291) (lf 7674674275065304383502) (lf 13624270987)) (node (lf 31339638579237) (lf 1135043456478969976) (lf 31339638579237) (lf 31339638579237)) (node (lf 131956429430988) (lf 7896125292435443646508) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211053) (lf 1071941932995690510) (lf 7584211053) (lf 7584211053))) (node (node (lf 5704687637) (lf 5235040284) (lf 9002947946860493013028) (lf 5704687637)) (node (lf 8120639543) (lf 954875276826345500) (lf 8120639543) (lf 8120639543)) (node (lf 1827037) (lf 9150503893848021368884) (lf 1827037) (lf 1827037)) (node (lf 9150688575524852891828) (lf 1130517867491098672) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15033958558) (lf 16912449603) (lf 15033958558) (lf 15033958558)) (node (lf 12953575599) (lf 1080950779504295966) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 1080976068271767624) (lf 1892547) (lf 1892547)) (node (lf 7986864191) (lf 1130538762775740532) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 8781713103371979554824) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 116561319460936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 136353133035596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 1130538755527983112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112161729912970) (lf 3309929) (lf 7674584206371291693076) (lf 112161729912970)) (node (lf 134702322573477) (lf 589852) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879364) (lf 7084360467899201519662) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107217) (lf 792718756635082774) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447049751) (lf 138551552344092) (lf 7674737344151785357360) (lf 47832447049751)) (node (lf 516147) (lf 1008923970718318620) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 864791188845625398) (lf 8389402717) (lf 8389402717)) (node (lf 136905775308983) (lf 1130533261190987832) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229436549) (lf 954857684640227372) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 98967589650476) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1117004865827618892) (lf 7852564549) (lf 7852564549)) (node (lf 8389533761) (lf 7305550239107557474312) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 6789194529629104635916) (lf 1543626759)) (node (lf 8781505959783715651726) (lf 1117004865827602499) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 131956428636256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 891797947766325260) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95667109314694) (lf 3252619) (lf 7674737328758622568468) (lf 95667109314694)) (node (lf 31339772796967) (lf 1116987273641295900) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 7896125293534955274286) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 792723704772952100) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825377289) (lf 963857187447791646) (lf 8707755023276515573828) (lf 3825377289)) (node (lf 1400987) (lf 131951999451166) (lf 1400987) (lf 1400987)) (node (lf 794719) (lf 9298113876334496874550) (lf 794719) (lf 794719)) (node (lf 8121131113) (lf 936857584546742342) (lf 8121131113) (lf 8121131113))) (node (node (lf 1035927981061849222) (lf 954858789453594670) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276964839618) (lf 11677581358) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7047274567) (lf 1080987063388209230) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 9076464691784659927048) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 9002677718788222386190) (lf 7305658333200028598407)) (node (lf 105564995961004) (lf 1117009266760155220) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436465229) (lf 9150395803058917769260) (lf 5436465229) (lf 5436465229)) (node (lf 7584211023) (lf 698140415144149006) (lf 7584211023) (lf 7584211023))) (node (node (lf 1225023082331226124) (lf 86865915133980) (lf 8560172038198548529174) (lf 1225023082331226124)) (node (lf 135802505339063) (lf 954863182198259740) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101255893) (lf 864790089333997620) (lf 15101255893) (lf 15101255893)) (node (lf 112434528969722038816768052) (lf 1130517866820010022) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302559) (lf 1597512) (lf 9076734941847163109446) (lf 1302559)) (node (lf 12953559213) (lf 7822230222052832739358) (lf 12953559213) (lf 12953559213)) (node (lf 1843409) (lf 8265096213702441074752) (lf 1843409) (lf 1843409)) (node (lf 2056435) (lf 1130537660848177232) (lf 2056435) (lf 2056435))) (node (node (lf 90673421184014633310388236) (lf 1116991674574110772) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575395639430) (lf 105565330604086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 9298276037806919712880) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 7674638242969750470664) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 7305739390291907379208) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 918834390481076278) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 117659958689846) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 1130481580922486792) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9195012228) (lf 3539285) (lf 8781325797102559870990) (lf 9195012228)) (node (lf 1466419) (lf 1080981565829988419) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 7527136367765052981292) (lf 62127843418185) (lf 62127843418185)) (node (lf 110620845065368920025317422) (lf 1130500273023090702) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 94562496643100) (lf 8707800033984021921814) (lf 5570224147)) (node (lf 135801968320663) (lf 105558351282204) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354475983060) (lf 9150449850652492824628) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104664576181) (lf 1071947981182058534) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572064459407374) (lf 14228414548) (lf 8707908152260916215888) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 819741998432305182) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 9150548936441364922432) (lf 827427) (lf 827427)) (node (lf 8389500989) (lf 1130534363923857512) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1089541) (lf 3326247) (lf 9002902895471056437256) (lf 1089541)) (node (lf 8707709976289488437388) (lf 1116998271643877440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 14227767368) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 936833943771676680) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020005387) (lf 3490145) (lf 8707745986390446866446) (lf 3020005387)) (node (lf 64325255864357) (lf 819741997224149020) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1116987273641574444) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 1130494775867523092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 116558232961156) (lf 117653516083228) (lf 9076680881059448520742) (lf 116558232961156)) (node (lf 136901614297269) (lf 1135019264605519900) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827019) (lf 8265096207105371308084) (lf 1827019) (lf 1827019)) (node (lf 8121147447) (lf 1071953478740197424) (lf 8121147447) (lf 8121147447))) (node (node (lf 417827) (lf 878300894926897196) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 1080950779504345118) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1135023662652096584) (lf 1990851) (lf 1990851)) (node (lf 1024065) (lf 7305541231908302716936) (lf 1024065) (lf 1024065)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 6493893502061884063756) (lf 11074117765)) (node (lf 97318524477583) (lf 136347495497795) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871693) (lf 16107044942) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630956) (lf 738675560435449868) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3154239499) (lf 3309933) (lf 7231952420594004721684) (lf 3154239499)) (node (lf 134702591025317) (lf 15033171996) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416787) (lf 819750794927980590) (lf 16443416787) (lf 16443416787)) (node (lf 132507057856721) (lf 1130512368188047382) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532423) (lf 810737553727979550) (lf 8560172056890246201400) (lf 118208171532423)) (node (lf 1548467) (lf 94568603549726) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 9298023804341949300790) (lf 8389369933) (lf 8389369933)) (node (lf 1117028513516011702) (lf 1130512371275055172) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8412526040113556504708) (lf 1080971124496269356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 11543363628) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 8265105227498765598796) (lf 15638241477) (lf 15638241477)) (node (lf 7584096321) (lf 9002650693891923230728) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 7674728317161321299980) (lf 4765048839)) (node (lf 62125695688749) (lf 117653516173379) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523106831) (lf 138555109113976) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127590605) (lf 1044920335097200652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288457229) (lf 3187075) (lf 8707908119275567382548) (lf 3288457229)) (node (lf 65424633159703) (lf 864790088797028380) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134471) (lf 1135002771931119662) (lf 14430134471) (lf 14430134471)) (node (lf 16309182643) (lf 1130517866685792292) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 1134996726899245086) (lf 8781587035567761784900) (lf 1269787)) (node (lf 4362575925) (lf 7895981169550786134046) (lf 4362575925) (lf 4362575925)) (node (lf 778319) (lf 963875879145504832) (lf 778319) (lf 778319)) (node (lf 16712130805) (lf 1130533262130511942) (lf 16712130805) (lf 16712130805))) (node (node (lf 15772000427) (lf 1135014320159031342) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 138550143057966) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 9150593983432754987092) (lf 7986798631) (lf 7986798631)) (node (lf 3440913) (lf 7674521149379438624776) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 9076626821371245559816) (lf 1335429)) (node (lf 130304007577765) (lf 1135007172595253302) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 138550679928886) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 1130485978969063432) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1122436) (lf 3473751) (lf 6494001589552452780046) (lf 1122436)) (node (lf 12148170899) (lf 1135024762163740739) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 918828887084433452) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 1130512367651176462) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 100066497314844) (lf 7674638258362913259556) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1135012667535654940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 963869282075738164) (lf 778333) (lf 778333)) (node (lf 136905641205941) (lf 828759098861748272) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12819095695) (lf 15033983072) (lf 9076861048134287851600) (lf 12819095695)) (node (lf 4228309039) (lf 7527136360068471586846) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 9298167925027583557696) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703804) (lf 1130534364192292972) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 8781587002582412951560) (lf 4630585349)) (node (lf 61026184060967) (lf 1135014321366990912) (lf 61026184060967) (lf 61026184060967)) (node (lf 59929625468997) (lf 16643981384) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 1062934733338279944) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167751181) (lf 3195235) (lf 8781695092272004923406) (lf 5167751181)) (node (lf 93091568025198314593337364) (lf 1116979577059786780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 8855392013067104190508) (lf 16309182611) (lf 16309182611)) (node (lf 7584194641) (lf 1130511268542185492) (lf 7584194641) (lf 7584194641))) (node (node (lf 116560313360516) (lf 131948912074780) (lf 7231952435987167510576) (lf 116560313360516)) (node (lf 1116998273120780468) (lf 136347495546908) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056403) (lf 8855401024664405458996) (lf 2056403) (lf 2056403)) (node (lf 7986798647) (lf 1107982275759226928) (lf 7986798647) (lf 7986798647))) (node (node (lf 1466531) (lf 107213927022636) (lf 1466531) (lf 1466531)) (node (lf 12953575601) (lf 9298113863140357341214) (lf 12953575601) (lf 12953575601)) (node (lf 7315726437) (lf 1117015860944044104) (lf 7315726437) (lf 7315726437)) (node (lf 925793) (lf 9002641686692668473352) (lf 925793) (lf 925793)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 6051198665889813790732) (lf 13221798021)) (node (lf 131403384971407) (lf 954875282128011340) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301325) (lf 131955623329876) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091627) (lf 792718755963994124) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301985295) (lf 3342703) (lf 8707691946493453205524) (lf 5301985295)) (node (lf 6936804533563976614036) (lf 783720896249823260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 9298023799943902789678) (lf 14832803989) (lf 14832803989)) (node (lf 1085498367919587536) (lf 1130531059885998102) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963870386419851410) (lf 107212987498526) (lf 8781541992974418231352) (lf 963870386419851410)) (node (lf 1564851) (lf 105563719991326) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1080963973643829302) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 1062957274601717828) (lf 2039929) (lf 2039929))) (node (node (lf 10847144912192639614982) (lf 1135001675037114412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412128261) (lf 131952938975276) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 9150666036628746534988) (lf 15906676901) (lf 15906676901)) (node (lf 3195139) (lf 6789068426640514777096) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 9002947933666353479692) (lf 13355786375)) (node (lf 7583703085) (lf 138546787237955) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 9297942734051098345516) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167084) (lf 1071941932861472780) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5436219407) (lf 3359103) (lf 6789194535126662774806) (lf 5436219407)) (node (lf 93696104703966975552176150) (lf 1008905279020367900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577716439) (lf 9298239972726016966702) (lf 16577716439) (lf 16577716439)) (node (lf 68727329415221) (lf 1130500274633703462) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269907) (lf 11678277678) (lf 9003056050843736145988) (lf 1269907)) (node (lf 4094074925) (lf 7527055295275178770462) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 7896125303430559924288) (lf 15101321375) (lf 15101321375)) (node (lf 16712130745) (lf 1130538759688732742) (lf 16712130745) (lf 16712130745))) (node (node (lf 1417261) (lf 918833290969448500) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 112162266251316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 9298276022413756923988) (lf 15638257863) (lf 15638257863)) (node (lf 3162391) (lf 7674584199774221926408) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 8707745983091911983112) (lf 1335431)) (node (lf 103915460010125) (lf 918841539252813888) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 116561118134336) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 792718755695558664) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476770955) (lf 3440987) (lf 7674638246268285353998) (lf 11476770955)) (node (lf 16308920467) (lf 1135039058432458864) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 1080958476085690412) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407344877742) (lf 1130531059349127182) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1946329107) (lf 4832387100) (lf 8560226089090658467876) (lf 1946329107)) (node (lf 3825655861) (lf 117653516124188) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 7896125296833490157620) (lf 778315) (lf 778315)) (node (lf 9298276040563618513108) (lf 891809493645049904) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15101075615) (lf 16644333688) (lf 15101075615) (lf 15101075615)) (node (lf 516143) (lf 86866653675550) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 112155421147208) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 1130538762238869612) (lf 974959) (lf 974959)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 8781695088973470040072) (lf 2483200005)) (node (lf 91276186993368266130636814) (lf 13086867528) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827885064449117683724) (lf 117661435084876) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 1098963530357309448) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 94567463469188) (lf 3211625) (lf 7305586274501646270484) (lf 94567463469188)) (node (lf 101716973740181) (lf 12080021532) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 9150548925446248644652) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584161841) (lf 1130517865612050452) (lf 7584161841) (lf 7584161841))) (node (node (lf 3691241495) (lf 136352529055772) (lf 7674728336952530599984) (lf 3691241495)) (node (lf 516157) (lf 1080980466318344220) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 9150666023434607001652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775538359) (lf 1130512370469748792) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10773348927598900822020) (lf 94568939372588) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953526449) (lf 9298239963929923944478) (lf 12953526449) (lf 12953526449)) (node (lf 7852630117) (lf 963882476215320652) (lf 7852630117) (lf 7852630117)) (node (lf 8389599329) (lf 6124958618387998687240) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 8781316788803793485836) (lf 1543577607)) (node (lf 7010555477762724118670) (lf 1008918477656555596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 131955757547606) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 882782497342185484) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911367) (lf 3277173) (lf 8560172037099036901396) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 963864884028997660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1135002771931070510) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367650955440) (lf 1098963531296833558) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675913) (lf 107212987547678) (lf 9076861034940148318264) (lf 1543675913)) (node (lf 1466539) (lf 116558836432926) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1080963973643878454) (lf 16980353229) (lf 16980353229)) (node (lf 8121147497) (lf 1130537660042870852) (lf 8121147497) (lf 8121147497))) (node (node (lf 819750800901554310) (lf 819750800632234030) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 105564793733166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1135023662652096590) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 8559955857719852957704) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 3539277) (lf 8781713105571002810380) (lf 11208417415)) (node (lf 132503030849709) (lf 1008922877850550356) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535523156041) (lf 7822230229749414133804) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007367613317292) (lf 1107970729880502284) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5436219401) (lf 3211649) (lf 8707691947592964833302) (lf 5436219401)) (node (lf 135802102669491) (lf 864791188308672540) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577650839) (lf 7527091336166825705524) (lf 16577650839) (lf 16577650839)) (node (lf 68727329169461) (lf 891803996086911014) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606868) (lf 12886237248) (lf 8707800060372300988486) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 9297942726354516951070) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 963875879145553984) (lf 1843423) (lf 1843423)) (node (lf 16712016057) (lf 1130533262801600592) (lf 16712016057) (lf 16712016057))) (node (node (lf 59926672416781) (lf 1008905283517022260) (lf 59926672416781) (lf 59926672416781)) (node (lf 117661100425350) (lf 131953475846196) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911015) (lf 9150666047623862812768) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 6789194527430081380360) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 7674737322161552801800) (lf 1597579)) (node (lf 8707709976289488486564) (lf 954870336271843392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 136352327729216) (lf 1679437) (lf 1679437)) (node (lf 131957033582820) (lf 882790748243132424) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624500363) (lf 3318163) (lf 8707691943194918322190) (lf 13624500363)) (node (lf 31339638579221) (lf 1135043453861691459) (lf 31339638579221) (lf 31339638579221)) (node (lf 16107962577) (lf 8265060173910305767468) (lf 16107962577) (lf 16107962577)) (node (lf 62129856946257) (lf 1130534357884059662) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46732801187861) (lf 13086867484) (lf 9076734923155465437220) (lf 46732801187861)) (node (lf 4362543157) (lf 963882476215304220) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1080962874132250676) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 1044931880975925296) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1835200) (lf 16913031292) (lf 1835200) (lf 1835200)) (node (lf 12953575583) (lf 1134993975838048286) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 116553870327880) (lf 1892515) (lf 1892515)) (node (lf 1720439936224313406) (lf 5239505895649074839560) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 9003074032256896827400) (lf 10000343173)) (node (lf 97318524510375) (lf 117653516124227) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 138552156323916) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 698136016963354636) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891447050372) (lf 3342697) (lf 6789194534027151147028) (lf 918828891447050372)) (node (lf 134702322573461) (lf 13690830876) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544200348022960848916) (lf 7527082325669036064814) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107185) (lf 1130500273559961622) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84023517546408279781031942) (lf 10940039198) (lf 9002947953457562779696) (lf 84023517546408279781031942)) (node (lf 516139) (lf 1080981565829988380) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 7527136373262611120182) (lf 6510321693) (lf 6510321693)) (node (lf 135805995245751) (lf 1071957876786708536) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 810742502000967812) (lf 954870334929666092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 100067101294636) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1135019264605536332) (lf 7852564517) (lf 7852564517)) (node (lf 8389402689) (lf 7674485120582419595272) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 7674638245168773726220) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 1117004870861127756) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 136354475212896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 1130512367516958732) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95668115988618) (lf 3277175) (lf 8560181044298291658772) (lf 95668115988618)) (node (lf 31339772698647) (lf 1135001672419213340) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 9298077843139431333934) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1130500274499485732) (lf 16577896691) (lf 16577896691))) (node (node (lf 153933104447496) (lf 1008895937332641822) (lf 9002902928456405270596) (lf 153933104447496)) (node (lf 2056363) (lf 136350046027806) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 8855401025763917086774) (lf 6510338079) (lf 6510338079)) (node (lf 8121131065) (lf 1130517868967493702) (lf 8121131065) (lf 8121131065))) (node (node (lf 1400875) (lf 1008901984982138926) (lf 1400875) (lf 1400875)) (node (lf 954875284410613892) (lf 116559910174766) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274535) (lf 1117024657037197390) (lf 7047274535) (lf 7047274535)) (node (lf 3383707) (lf 6124994647185017716744) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3375445) (lf 6124994650483552600078) (lf 1122313)) (node (lf 1080969475564880044) (lf 1117009263874179139) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412361) (lf 9297969755648862617644) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584210991) (lf 738675560569667598) (lf 7584210991) (lf 7584210991))) (node (node (lf 1225023082331226120) (lf 107212987154460) (lf 8707745990788493377558) (lf 1225023082331226120)) (node (lf 101717107859607) (lf 1008906378532012060) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711868629) (lf 864790089736650804) (lf 16711868629) (lf 16711868629)) (node (lf 112434676557187076642734132) (lf 1044926383417786406) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10551816850382935736334) (lf 13690830883) (lf 8707908146763358076998) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 7896017198347805163550) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 8855392024062220468288) (lf 843877) (lf 843877)) (node (lf 2056427) (lf 1107999867945271376) (lf 2056427) (lf 2056427))) (node (node (lf 90673421238059478307651596) (lf 1116991671687995444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120453701) (lf 12214403126) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 138002668584987) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473693) (lf 8560081958509419560968) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p33471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91c88d846f21194cb602683e2a657068c2f481cea51b4a3484653298be2491a992c4b309a60f5c8895321a64243ac992830102b64442993c8eb114615d2992c5f1264706ac0ee53218be206ac18381dca63f009c017802b217a444c269931d8786171c1f1531b845a073298cc22901c54c5e43192f903994c5602280c0a627092492053118492076a95bc1a3256d4b6696c8826a61f002400c85d109a20f8a986c05300ee01c4886908d0346033c0e652ed80120054976530ba5fa4c263ae911c842308441028362a60f04ec1f75305a3ce2182981d11d097642f2980c15b21d54bfe4268864a5fb002400a84d5059204aa97dc3b706654be644f8824a5ef1d5c88f52f5a5e6184488c85b3042a444c22b80baa5e716bc30852f18be61d34278c5a10d2d13ae27884eb0a6d4bbe93788b4a5db134c09352eb84224ac2974c22f03994b9e84692e58312053a971d10f01d64a6c84652e180f647fa41ac3c310694b7e01783d5083e03ac078908d2542416a96ec04525414b6e17392c6a5b3213445f860ca5af00b4014905aa5ab179426f83ee831b063495543118bf201bc1fd430f861e0d3c18852d38b8a1dc431052d18b8a1dcc31052cf80ba024c003526583424992963c1a3258d4b360d182e1039e49f430952cb801a00240a552c980120532963c5df00c6073a3b4c6df0ed21d22962c3c507e90b6603a83f885ab0b641a382d4a3cb01ec8f252c389e60fd2960c7b3257f1e9c6304153807a021c00980ba829f054c00a814ea57b06a402381be8e4303340678b488e37042409246778e42164c38d46738cee1644339482b91a220aa95dc6f30dea360a95cc5dd0c214ade40e885f039a033c94852b583c208ea265c4cb0a6d4ace314868ea563025405b52af815e41aa956c3a106114aae084814ca553121424a848d1b714a9e0578b20857f0afc09241b5834200cc0fc81b4a54b025406c474b812a02ea3a3c7470b361d2a21ec39d0879210e4728842a547087c11381e501714a8604a80b8a53f05c405c529d916e235647488d4a537025406d5299856e049294bc1ad03ca009294ac2e1039d4a4e1148690a52317a4947c3bd07d94a3604880dca5170ef403383ee91af232c46b5289851a0d8a943c04d024d4a160d585f70b554a0e08884eb096120de46e8836a503183c93fc1cd24fb1a4c45a5239802a48e293dc411080a389293cc1e304ad220e4728882a4ef0f0c02183e2a4eb16ac3be86e50a6d49ce2f5861ca4e30eec1ea526f91ce217a936c5250a6a116a935c1a1036949a60358088a4cf0eec2d9840b07a9499615285b5006e06da931c7150f2103060848126817b02f400580c0a4c3122c07e525f82d60e4409b8182a4bb05ac1ca80d1030910f60f1827504b910de21b85130879496e3bd85550e161e5292cc4e524af1f5c40447938aae1e4a92ac77b0f221e4c36f85cb0b5504a6094800d025d023e04780090119494e035808ca4a301341ef47d1800e1f443e747f591ca1fd2927c5c707b9493635385d90c25492e2da81b4a48f06ac9235249878a480a923c2ff03b949163668622a48713cc1fd5241835617c40ed523f8136093406c523d8e66160c308523b829a48e600d80daa46f0a541b15235851a0c2a919c18901b2006c0a6523191ce22d2917d19b164a02bc56e522d821205421fbc3c507ed48ae1e181a9009e00922bdc57b08921262914c5cd08a60f72913ce9f1d3a14da912c813116d488e2ea804f07c1488644f885aa43f062490ec14b00360362409c8e91025486e0c480de87ef13d41fb52198bde483a901c4f507f5206e0c492028fab1f5440d40a182e2028290bc245047e0d8a90ac0ad015e2b6a909c41d0a6d48461e283f6a41f0f141fc520d8bea482e2fe8258a3ff0f148ff5209a3b23a128fbc39d077120168fb8804a40f11c4902c7d91015480e06d801b02954806314868ca3ff17f41fc51fd8bf607728fdc10f029547e6084814aa3ef23c445051f5862a0ee21fec3c507f947ce1e285fd07f947c61be83b8a3df129c26d487991e221e2462c8dd118947b62a7845a91f3237447c51eb8aa20e0c8f4c77b0f25479e4748858a3cb17f40ee488991e2222243dc7eb11451f663ec887a8faf1f5c44651e390b6227c40c51e186fa471a8efc83b11ca1ff28d1c58d2346215a8eec005000216cc1ea861123b7216447488b6a3b305b40b880daa3af18a433751d583c60962312c58f0e89188e311858f0c49474e2cd85a10d1947462c785910d19473e1cc8b86a39b0c4c8e5c35704c147260d681af06c5471e0f18222a38b20744738856a38709c41368c96a3831dec1c2866b0f2946fe00580daa37b01c406d51bb8fb21fa407e47fb909e1fae47587fa8fb71f6c3f551b98b1a0fbc45788e910c120e64758838a36f0f1c1e485368883110429b51b5894613928d9c2b5235946c603c83f8a35f0a348d6c1e307020d8a8d5c1690a9605da3efc7df11121392456c28905d920d62e883e28d2b2044349c8e71039038634985990d29037e06f801301c11f763ee88348f9b1f34456858c91e708ec479883191a220c2417c8f1105d46a64788804a34f23d4406c8a9101923be47888eea34b163445a91a391ce22b28d0c7db1001467e0b480ab02f203f48cec7fb11d61f928cdc0ab015a328a8ccc41908b1465e318835d0a6d) (ReplayFast.packedGroup 6 0xbf4995836326d2207c13e828311d207bc10386990d86230c9c247698bca443402990eb222a3fbc9b6911f0bda4c7c0ab90bd00fa17a49c183bd00120054078905b26c24bb4093911327024b7c42b876911ce4cac42f9306a70b446c88c86270b6e1e0c323536981ae06629b1c6df0e8548ee2e385c526c6444a2f2cfef00e6423403b90eb27064454029877702ae42f497e93850bca0ccc1db93688bcb44741de82db0602447c2f292d50dba48ea9c2c4dd09be447c1808746a707023c88a8fef2222014c9ae807700e2443484685e9263e0ef40ae90bd01ca4adc82d88e7262a215c9c0d35726494dd62f0846f251d4da6075910ea6cf0b7c995534d835647929a4c733269a209a989c73d061d020e04192ff811e3fba972c3c307c548ee431889f11c21d44399522da6564a5416d922d223d233e01f80868fdf17143104587807a02222c2c8e70fdd020e88b921901050f9616f81ce8107020c99b92ff2229093622b83e484830f0c02492e4825f16142c1857f09be4b54171886326921cca041d11525fe4444126910f0106016c09785870b0a15fc2c083b706660cd416d88cf20b603949ba908d221a4cac413884d10ca0fbc12090eb031248ea120c2db00b64cac40f88e90f9e0a347738ee526da055c09a911f217a001c17e82c301220d8c12080dc919f0edc19a8333051a0b6c02d8ee71dca4cec85e815721d64d9c17f82fb223e44341089313265609f4142908d104e08a434c86c3109a446c467846f0d0d4bfe097815b02ba43ac85e810926ae4c5482d80e526ea4234886818925fe053427b911ea6af134c26a935722250936078905b01d642340978ee71dca4da48889361223e4d0488681ab0be2491c0ed81dd21d6094412682f302ae0d8c85e83b305860cd29b0c5ad1dce3b949b091130b7a447436f9373217a055c875818926ff13dc181814ea6e70b2426a871ca6d3056c0ae90eb217a062402281090182053427e819aa6cf0c0c199533b876e025c0cc833506660e8c16182b706c5081697c9294825f081499b812f26e54a560d19294825f08141de805b0ed6447c097910d05c24cac98f92ff26d24234997c0e520b504be097805b077a4dd4920905b265e2184474885901064d9a97fc05905c24db499590eb104e4bfc971412f840a1ddc0979372a64303c482d80eb24864232097c2050ed6447c888910f01e2416c075908d00b604bc990910d2676218a9bec6270c91468e31391a2a6df179c0d181cd26de073a9bdc5ef24914de62bc84cf0a194dde0c480daa6eb03c4072910f26e24232102c20526e7486488a5371848e49029b2c59d0b3e0092971c1890bca016c91d42058106081488f805b25c644349b690eb034617949b2905b01ca42340c4923b10c6227c412932b039a4dbe16d8229243d48ee1de83ef09ba48ea9b6c3bd05ce4b5499592f9a5f2218a9b2c205223e4d0488785e500b64c4c84692b711ce215c02d83bd26ce44441db833305b64cac413884d10ca4a44237911b0bd61b0c8e8861ca627068c2f29312a683068c2f2805b01d603c4846905b26274c84431889f104a4cac0e682db05ce08a490f90eaa5c7081488f812f262611563cb911a825f06ac02d8ee71dca443c07580f1211a416c04a932110c223a442c812f004e00bc0159113217a0f0c9ad802508aa1114086853703224b8a097c3bd0be206ac7738ee526ce444492390eb03b607740ab83a1049a0bcc85e8363008a4c94161812ea6430ef496a90eb2487062494d42058bda08142e193532486443a972c45707c1490e92192e526ca4432972c5ed03564d04075908d02b643ac18384f725c94bee22a84450a6d08161029243a4864452916c4f702a10816990910d22324d9488785ed245a444410292faa45b4c84916910ca6cb4c7c2f483bd00b2068c07580f126ca423482d911126d24cac0e682df045243ac0c492a4a45b056c0ae90eb217a13dc91692ab26d7416c0c480e5211948b698f83bd00b24da499582db05be48b29b4c81f11d221649b3c15b02ba43ac85e8109008a4c94093536581e2416c075908d012a17a402c81a30bda3b9c772931f26c2444c96f8769039a4c0e11480dc8ed303c482d83bd103e209c474884d10b221941ea83d707de107c26e935b0ed24c0a9b1c4bb22394b7e1de805905b60c0c99590eb103e23a442c92df02ae011485e53618786171c02483e107c6115422284c50a6e13bc9afc5770a15490e1e285ed24854d769809110a65f4c4c997911b0bc24a3a9adc04501d64a848465359808a02e29abc5bd22394d563718362a6a71b2430e5351a11a057485e818925554d3e35d92b2a69b213447148af91d222bc2c6534b82ae43aa9a4c89f11c14d1e47388daa68b13d498052cf8bde4a362e38620919b218c343889f1199216e26c82c90e390bde04a80dc840b0b6c98f85e90346016c1de8ee71dca0c0c17b82fd21d6055c85e83b7066a0b0c1b1809720b618842e3911308620f5442d8857113e239c41287cb10be07441f78229026a001c967928c812f011404b8205016d4d0e0d18059252b179c94a5341a2224cfe18081dca67b0eec01783d6a6770b8444f882526554ce626e82db02a14cde3bb9110a66b1aec900532d87864cb2916c15d21d642f427b922ca6671fac40341eb83d60d8a998c1a30bce0b9c0e7532fa626)) (q (ReplayFast.packedGroup 6 0x4ae49ab9314825f44447f7805b010617741de808d221e06ac0c684dd07de218c44f88bd11c2084488f875b261a4ae488e85830b6604bc399911321d60b6c268807703ae091c0ae908d217a4c5499742119fde063488884f7260106368888fef011a443c7738ee504fe43ac03b815d217a0424955818d02a20e8c0c48305211a4cbc0228211262a02dc26784c925ad09361e180830bba4ae497985ad049a446235bc5df0346073c413884d117e238c91e42fd83564d02046cfef010602341e2905b0e9e0bf43b7877526ba447c88e86b70bb616c436e860d116a239c40e88db26f24d141fd84dd09ea1ccc875937b85b60b9c9a6910ca68b17f42fa910d22364ba60d192e885fb02347f79111268a44440468fef02b6057487590bd00f20bf4955505b9fde021482d5379810601ec03a910d264e42329b4d2e1061d4c862698508a0b73fbc046905b217a055c99090eaa6bb01649ae81ab22194c8603c9320a6bf138428d888d911a239444b505b811a416c279911f185e47ee3ab8082a0b747ec888808d1fde020c82d90eb00f204240a88303223e142461784d50ea6447282dc08309d2443482d859b0b1e17e42fa9373223e446c88e875325b649f4926505b81d6416c846535d80b2015c88690eb26830bfc8f253278bbe0ada8fdc08d1fde4d148fd808d00f24aac17e8feea5af026429b523f8ec6020a8fdd3011fdd416e03a83fc84a316cc2ec86a70c1d02367f78083222a0ef4204805b011a416c3b78775223e447498688b511ce217c96a90eb25ae0944886505b9fde44440ae8fef222a0234888815b21d61d3c85e923f0106102426993572226416c95c4205a64e2202046cfef222a016c04184090bba0ef4046910d040a44448fd84dd07de218c44f8825117a4cac15b82db211a0cc49ae90eb09ee01c49a0911ea6bb020c2048157217a0b2488e935b8b621d7495c51fb840a4444046910d222a020c7f784090bba4d6c87591fb223e4b5c35b87570c254c362d8875325714b5e02d8083081217741de88b511ce207442f83ed261a4d028fdc2fd26fd216e36f85d110b50816046910d1fde445402d8083081217741de815b21d647ec27b84dd223e08141f751fb9fde47ec88a523fa62a4d7a8fdc15d25ad02367f7923f222247ec88a8fef00b604c40ab808d21794cfe2fd933ea6b7445499bcfef02ae4b5e99b90bca47f44540418fef0812020c3b18c2ea3f743ac128c2ff00ee3b9c77280eb211a062490f91fb247e09441b183b303310bf60c482fca0b700bc04185b3077622dc474885907aa107c078935b20b513a603d91f287f31e0c6fe408d8106445420485dd077a4de499b84dd07de218c44f88bd07f213a4013802f25ae444c1e184d324a20f8c22b85ad011a4462274c083222a17741de840909ba0fbc43088e910b206ac7738ee52702143407580f10ada423482d91b709f601cc04a8045095a00921fcd33726f23b9c77284ef09d214dc04185dd077a102499b84dd07de218c44f88bd01e2416c9ad844707f14cde0418409077a142425984d326ae1354889911d0eba00bc1eb9117a3b64ae21fcd119058716bc046c6ad0c1d020e88b80830bde0f1404683f91fdd023688b80830bde0f148d882c3011a0b9c99b911ea63701e49bd51b1a36243aa161c08d0346016499b911f0bce073c413884d11c6445c04185ef26360f14161807921d6055c85e92fd223a1b743a8935d0e654d9e1e2807909f20fea9aec4dd07e94cde88b80830bde0f14961408da22e020c2f783c5011a443298dc083222e17bc1e2931b07f301bc1fc531ba2223fbc04182c300f24c02161c0832432445a046c07b07f1020e88b82c3266e02340418fef00da443403590eb05be44542f482c30e9e014c88b876b0ee2447c88e84df0dba1ccc46f88cb10464d9a041c2c3222a020c88b840322261ddc98f931aa5ff0e9c0cc48c391d2230a046d11705861ddc04648dd8b7a12ec37e42c3a22a020c9ae82c32226100c97f42c3a22e188c361911b0b8e18842f682c291932374464535d811e4d729b0c1f70b7210c49be535d9fde445c041840322264c7c85e910f02ae43ac2e3935d00924d7a9aec3c31dce3b941f083e30aa613149ae844526bf03c482d535d89d64d7c29b521d83464cac0e682db045248729a5d34b217902369ae808d1fdd4d7688a91110106445c2019113263e4b7a996c4d10a114c7e2e3923aa6374b7c88852ed83120532916c06724594b7e0ae90bca477134c996484591e221141a145e5a1d609fe888820782b63fba041d1170106081c13f877700ea42340378fef003217923b4c3b7050917962f780eb221e188c361911b25860b0e3cb911e84ff01bc7f7807926b9081e047911701064e0c3bb91171fde4c7c04193830bca443488a85e9040e1da48878071211a068c0298ee71dca0edc19a8333051a0b6c17d827f05860d8c91d81d1104e2134432937522361b0c1218282a477443c88b8229046a446c2f586c30c5e1a4213fc5e903460ef485e827f03a2207c41388e9109a21644329375223617ac361861d0b5a171c889923b07ad09fe1148235223617ac361861d04fe17141c082d68ed301c417ec0eb21190ade0d1931a840f17948868fef270644540298ee71dca43ac03e8157217a4bf488e936d223e1da488783b7066a0ccc15b82c305b6) (ReplayFast.packedGroup 6 0x2394435483b91ca20ea424c8eb10911f2e47587ca90e323ac438489391e2224a41fc8f1107d226e46588de800f239c003458d9166163244cc8b10b19146e44e851a912f225c28d48959132146a449c8930a35212e44d851a9093225428d434390960d0a423c84906851f2e4238342800f1f2c00347d38fa6001a82dc5e900ce119c9474fef8bea4b12773c06126e93b96033932a86230f1418842d9878a0b620dac5bb036923a61e4928291c7019c94847938ef61e4a470c56924b9236e1e1925087ef01e41fb48bf878648a2446c3c3249d220603b924690bf01e4924411382de044a374c77d0dd107b60d681ec83b706ac0ed41d98356076220ec3c70839071e0d481c6838b06a40e241c1835207020e1c1a90385075e0d581d687bf0f0c1ef46318efe18c23c8c77b0f211e3e3bd878e8f1b1dec3c64299835e0a62258c3c9096106fe0d481be832b05b40ca47958ef61e521f0c3c307c10f761e183dc860f01dc183485b80ee4ca242cc07326e121361e19222904f155c8e043b1889a0f82113c35706a20c2a0e7c5df03460ec40e7422184420d2411348238d36182a277c51b068613bc44d481d824a200600d80b68ff717d490747cf878a13cc18844cb8bba132c91892b8848317341204749850646b414246e5834617741de92b9116a239c40e885f260e073a35bc3a1235d1796400834309df22a442544e583120362041c08f0105135e4268826899f0e940ce44cb83460ef440e885f039e4ce41f744c98836117a25cc2f306c512de0d1924d045e49fa1fdc06901110fd60d1822f0d4e4a021f6d27d0c1d0f96021926887ab00e41de881f104e23a4426885910ca0f521ebc039077a22dc45a88e911ce216442f83d587aa0f5c1f783ed097212dc2b084170a36223427243e38eb64a541d8d27d0c210c1e0d5830723f90b268df808684ff4bbc30741dd835607740ed82f3242d02360d5933e81073fbc0418091081e1024889911507860234029805900ae443487585fd240502367f780830122103c88983c308124454046910f04fe134c02683e30b5a165c2c785cd0ba2446488e83f509ba13cc27a911f21d6176c9bd87530dba1ccc46f88cb104622ec963860d221a1a6c03d9311223509fe13f8fef0106024420791130786102488a83b109ea01e417e83fb221a175c2fc85f5223e446c1f28827109a22fc164911d0b621d4c22ac6a30c190f961e1807907f617d488d81a30bae073c0e682db046a4b9a1d8d34b1fdd0c162fc92c284ff3fbc0418091081e444c1e18409222a0c14269804d07c6163c13f91b0860b444496f8fee860723ac44042438ff60eaa097c4d709950246046910f1fde020c7738ee5025e024426e84ed09e613d488f90eb00ae056c888824326f61adc88681ab00f617f48f281db05e60be41239217032a0ec40cc42438106024409784f325ed02460978fef04864d74097809121d60c0c182432f834608d40e6430580f2447c1e283fb0bea1152181c12f012243ac126c5f926cd04ce1dd83d68123090c041824d221a177c048911f25b6209c42688bf026618442d885b3223a444c164c775265904ce2648091849a44347f78243025e1dbc0ab90bd0592024499091128123055c85e85f90106177c0d183c51dce3b941dd85b3005e184445b88b511d2239c42c87cf103a0f5499292c7083e141c16d81330af215dc3a480070b421b940489212859317e41e2808326160fea126c4e9025d0916351860e84873fbc888824300a6015c02a935121d5090e04191110486447c3ad85db025e179412285fd0bea443488d86a325990916097807907f9090e09785f91fde056c9b390ea8423068c0e7418d8346177c1f2412f811a443c7f78083222a0ef42ee805b025e063426e83ef10c6227c41288bd11c2084495c85830b6216cc88e91130eea1344126932f211a0edc12190bd02ae43ac27b80710606447c9b7910c84870b2442d832f223e0b6c39942118106063410884f725ed084604192f721d61d3c7f7911500b604bc04185dd077a063426e83ef10c6227c412808d221e13bc108910d0346073c16d8157217a0edc19782c9261108468759115011a443c77281ab060217ec0ee81d900e60914124908d032a446c2378c03026e2d520c6d115025e3fbc02d808d221e020c0c6911f042243ac26788db221a0c1416d824326561dd4413911d109a22fc98643059fde053c1828863113e22f4471936a860b3fbc02d80830bba0c14846932f11c622d447392b691c7020c98692b9223a16cc88984d1049b01241264243810617741de8ee71dca0b6c17d82f52656209c4268865117e0fb498692b90c2644742d685b30d32444c33e84d1223603848e982430e2e1c741c1836291b74454097821121d6023488781ab05fe01dc92381d70bee091c88d908d08de3092267c18d099347ec88f430580e24b8a181c2ff066508460c6911f222a04bc7f7805b077a020c96a84df10c6227c45e930d223a1dd43ab8c58831b4454097876f031a0c0c3a3420783464dd411a9316831b445409790eb0ede4cda097cfef00b6020c888812f221a081c875818d09ee137488f875b05c21ada0c6d111025e443410390eb1fde016c04185dd011a443c0ae923f217a0634009800900e2423495b932f24624bd20c6c109010648b495588270312213484688bf265e))) (q (q (ReplayFast.packedGroup 6 0x42cc0479041271a485a9c4c5b327114e360479041005a00bc8919173270717541d8485b812a023c820885b005a00bc891917301724ac4226820d231e4dde07b914090b7216c8b9938326ee463a9c1c08f2082016c8c982f5232209fc2d685b501ee448c96b9140a6ef15f4226849884ff1764352846504fd216e8c982f5232217642d9885b23ce491645b824490b7025417a91910b6649c420f80b887a701c49bb42f5811e410417a914101ee463c0789079271645cc0179383259e461492283d3008e448c2e0885b24e24bbe20f938c90b7011c8918009012a215c42e92990faa216c89643d3811e410417a914101ee463c0789079271645cc0179383259e461492291930bc2016c977912d045e073440f882523ce218c1f784dd271a107c1e984b30afa14129c6c57d09314c9e2e0927124d6107c0f7874aa5df023c820938b22e600bc9679185248a3e5c7ca807325de448c2e0885b10324884938841f2541216e2e0808f208200bc0db926b053607bc40e90e902ae4c9c42d910aa717171c1d844d9809a13621d8c04907614e2609992710a82128c9c3c439270b21d444a52e98bc64ba29c1c2f522824e06047904101d642ca9bdc5c926f30b140e252f5854e4bd29bac5c124e14dce0ae9156a5eb16fc0db42f585ea4bd48c79079011e03cc82053718ed2455a318c4190c614dbe2f7861ea6db0a34186533b81e6463a17ac2f525eb1b344325245811e410497a8403009245ca432c57d093d139603884e485eb463c047904105ea2194896885924892196047904110ca491607690b290cb219492252eb8312442a922d245031201c494d50eb845243aa967c075243149160e4915722160c3c16f8bfe90cb023c820840d080e45cc8c280490b8e4b94922807509fe23c217ac3b7011e41048c792cf10ca3e5c7ca80ed2166025499d910b0eee06240388333066a036417d82f523592196975886526c24612975d2cf25d6171414286190f1e4dae6088c2f0f7230c29abc5c722e54bae9ab808f208203b497590b2a6af0114874886526ae4612432d193011e410402d85e108ca4a3c076886504fa42cc26b822910b207348965367842e442a9b1c7770c454d862f7935d8eee18829abc08f2082055c98d910aa6a70394859535182ae442a967c08f20821ddc31192450d9a4614203918ea48b023c82092cf248a45cc206918ea697023c820815b02ae455c16290e88417082c16081bea68b17f40ed533b811e41047cb8f9502ae43a43bb933aa5eb023c820840708064bd29a0c573033d485e076918e842f055c87441dd842e08340e192bd0b1e164415a81dd242e004c0ec81ed05f20d8a10bc2c1042d4cfe0378586a6731ae4202860ea66f0ffc82d532f8856308a996c041038509fe13f928ea65749c48ed860ea65300cc0f9926aa64f00e415281b6a64b010493448979106225a990c5d303894c5e0368462a623163c907530d8b1e070a985c381238d4c262e481c2a60f204c981c8b70c1d4c0642e87d5036d4bde94c809520f1216e42d9156842f085c0df52f5a31e45cc2e383b0a5e700f41fd52ef8be2172499181db038a1adc0e152e78baa0712971c35104454b7e2ea81c2a5af08340e152d583de083444f9122a59b01a423152c7a532215a961c6a3232546be22684a08a43177c8d744638082021a22ec45d0a42118a95bc5e900ce08bc23290eaa53317a403386932606073288bc5b3222e4442846c253211946c68d89110a52b0e8c18652918bba22dc45a91e724de499c23e928ea50712cc14d8128a5030e6c1dc48479056211a93fc28d059d22ee2fd81da91371ccc44d88baa4c71664336525d8bd6170c35d861ca4a310a4933524f8ae6066a925c5510f19491e2d786ab0c150636031818ca0b7017c82d51afa23e1ae48d7523f8a9e1162089c121022548f62d887610c21444601a9110a46716f40995231827604e45c3522d84224be41f7522989a64b92911c3450625487e2e383e0a427218c09c83f0a407026405c46158bda1d949b146138a5a116a2bfc6150afe184a8fec1050062024c3e851fb916a182a8f2c5b1039d136626c8834a39b01bc90840a1883602828e0c3a1239946fe3b884daa363476c88d51afa4fa446a8cfd11b0b6600e445b91e70265465e2ee928ea23f017c993511d8bbe073288dc5b30c1d44662fa83fca22b1d4c30651138b86186a888c42b24cd43ae87588e2a21f16c43b08614a21b17341f0505ba0b617a411690eb90ca135c0e650bd849242362fb81da91e317bc1fe48eb86ea467a40ec04510390fd62ef83f4896f177c25b43e38bbe0f8a103c5e1040d239e038921e91cb01c4919481b80e2206a46fc77f232d0ec61e183b091a31a849b048cb8b864d4a459c77526e522c6033936c91530ef496a48a782164a6215fc10b057d227e0d0924a90ab1dec931417782d205da0bfc16b02fd06160b58184836706840d941b7834206da0bcc16902f105ee0b4817a82e705a40b9417582d205d21e8c3bb07a10f4e1dd83d287b30eec1ec418782d6061a0c1c16b030506060b5818083a3068c0e843ef877a0fba0e6c1a30399072e0d181ca87e30ef41f8480f90aa203a401c85510051fb642a87ec909722a4425489d9152229a3fbc8a90fed1f4e44f87d290c7227c431487591a221d2436c8d110d91fa646887e890d7) (ReplayFast.packedGroup 6 0x44410b910b21660ad416382c1232a455c0e1844f0dca45cc1e1929706c6064c17d814a889f023c82085e900b2025c42b869324de3b941f782db09ba113c0aa5157811e410401580970016013c8ab9172a1673e4c0479041099643a401583d5232217248468057012e1b8c89681c50016013c0239173216646548abd2c70dc942ce83c80570bd6023c82087730c3a1b0499d4217811e4104265821682233e4c0479041099643a41ea91910b92015c2f58097211a06a47cb8f95001a071415a82c705824d44011801b02221ba42d5862f06c609540c980e29f27023c82084cb26e643a2372c4bb2465132e1ea919100ae423404b86e3225a012c9bd818f021217a4047904100b2025c0c492ed23f2137416d922c87ab4234047904100ae025c371912d00b20f548ab818f02ba43a4276818923f2465416d876123c90f5602b80970dc644b42f4908d011e410402c84cb26960b14163910b21d2465422785b121664874047904100ae025c371912d0bd2423402c8f9307aa45cc02781c301be4a6c125930a8997015c04b86e3225a17a4047904100b23e4c372910b099643a42279193232a174c3ba81c50662013c16d9173042216cc1ea5193a216015c04b86e3225a17a4047904100b23e4c2d890b3038a013c965917305b60f5410850b38b62023c82085e900b2015c7c9858f0b2217548b984bb07aa467c0e686992525132e846808f2082015c04b86e3225a016402584ed021207148ca85ad0eba132a372c08f2082015c04b86e3225a01640ab90e900961b92846c08f2082015c04b86e3225a0164004807500e24614885908d232210240ab934b21d21b960e284ed0b5a46543ae86e4a11b025c038910b001217249a581c48dc701cc846418f831e455a15fc133250606da04bd0b3011e410407290790dc603ac8a08097008a03b48c791af232645cc0178f971f2a15f40cd819f073e0ed41b1810b057e049c092919509660a6c15d85bd02664c0489151af811e41048c99173081e4644206918f10cb015c3608864a32742cc8c9907900ae023c82080eb01da45048c7857d0d8a46ba8c9c08f26a6410242dc6c10c3d1b8e874808f20824dcc9c09141011e410485980ed25d6463a224d271260a238a17ec5d505f910fe360918e85eb012c9bd4245896604ca105c3630dc60a62101c04907bd077631781ec831f442c047815b208104d6047904108064d5c30f40578416015c88581dd20f2023c82080e5216601c4101808f2082077483c843f01ca42cc45a919305ea46440c79123048a04d48a042458b6a176435393072651082e8c9843f05ea46440c791230b6a1764122418f80ae442c0479041031e014c101c05900b644b48c284f523e5063e047904103ba41e417a91912326039407890b322821a8c09a88b5089104d602b910b23260bd48c885d90d26206c90d82db048e08448964057887e023c82081dd20f20bd48c88f971f2a015c09a912302ae056c9a580f301ca03c48749157231e42cc8a0804b0afa0edc0ce81c5037e082c1968335031e16b410182db0e9e0d8c0e782f3225913b602582cd2641112621f919305ea46442ec860f223616b42d89173232a134417ec04f25c904d60479041087e077483c919305ea46442ec85b501e6463c17e9185048a029e1de81a100ae00a445b88b5102649bc44f83ef026a029c3e842fd85ea46442da843f011e41040ee90790052464c2ec82fd22e615f424f84990d32107c995443f889210fc885444985ea4644047904108120fdc8c2443f85ea464404790410822463c2049185081e45cc7cb8f9502ae43a4269857d11b6141421f8449088313b4273853685fb023c8208f971f2a039485980750afa48442bd849909da139c21f853683bb0bd48c8808f208207742088409081e463c8c29173009211341d883df0b1e134c42f936683bb0774047904100a6015c02a910b248642ca0eec2f52322110489185b503ba46148c9808f20820bf48a080eb07ea42cc896807523fd0bf617a91910882448c2da92c303ba46148c985d9011e410490b918f0d4a03b430790b3116e22d403a88130d26227c0db81ef05362074874815702ba113c8859157254a0bf442d521785ea464422091230b6a4b0c0ee918523261764986910b242e0ec48b9938d21d215f427a850509661a8c8cf538d808a4c5438d84b305364c04099530d811e41040ad915725d715f41db819ea42f163c42f444183ba46140479041008e110487492172166055c075910b2282217c106930ca42f110487481dd230a01d494d844f811e41040ab92ea888307748c2938d2166011c1e281a900ea0254012810d1f2e3e5490b918f2536025405c8191089e11029c6d38f271a45029c7c08f01d641029c6cf971f2a083404b881d05960aec9a5836322160ebc0c58198a6e308d488e52c3811e4104013802d005e448c8b985d50762463c90bc08f208203b407b90b32282083495843d7858a04920eec08f2082016c8c982f5232217647c981dd009201148b990e90b66485c307815707ad485e17a92c32321216e114911d22590776047904100b6464c17a91910bb2216c85982071dce44b44308863102622f490b80eb2282077489185b5113e06dc307861103de0c8434c937083bb464c17a91910bb23e5c7ca820d038607742d685d322ae18443b09194a42f)) (q (ReplayFast.packedGroup 6 0x276c735539983e607dc7745397a72e08c41168f06a72f14d429585250a623a041179226a72705c40b680e2a71b0adc1a5835d044614d40b783530a4a05c40b68f231c9e3c9c76e938d03f211841e180250356096477689a3046a279e0718e84856f0d2c1ae82230a6a05bc2928171056e3c8c72789e71dba07e49c6939308c14e3676e81f902de05c44d8843127263c4a4f3ce4f1e460d2c1ae82230a6a05bc2928171035248ac01284611e2610c44da80ab1235276e7258e3f1c8e08b40fa89a2936f05bc0b89396856f0adc1a5835d04464e340b78171136e07d40fb8e47035200940fb817102de07d4723922b0a4a14d42308e4b06ba0d4c8ec82571c7e279c116864313b5279e725835d06960d4c29282571c7e08b48f489e6a72f070c0d48595004926de1a5835d04464e3415b93970a4a14d423091d9136d26c60b78171136226d401249b9937210b42148e589373398c2188f48936f0d740b7835302e205b412b89a3128600944db8941273226c24a1c16d137226d44a1939981a23a242188e3ea72f0d2c1ae822302de05c49c9c3c312d600929c8d1d904ad0ade1a5835d044605bc0b88e6b056e00940d48ee903e625aa15bc34b06ba088c9c68f031cd605c40b683c3078a3d3c7b280350bd2019c9c88ee903e6170493582b710214e462ca81c2856f1a4c15b81cd26323a629c6c53502de14940b881ab004a0f0c2ca8461271a39ac9c881c31dd14e460f9938ea71b149429a83c308c20f149c681f50b7626d49c98e591cba00ec9c88e670d5a17742009395a60e227a9c8c5250a6a0f0c23081f5136a4e4c72c84292722398a9c9c1f527014e4636086b1138d4e362ca938d03ee4e3e4da9381815a24229bbce6b1cde4ddc9c0538d8386391a9c0ce6f1cd616bc1a5835d0446393c0b7835302e2392c12c822f134607d472381a92456009472c83c51cba019c20083f4934705bc0b889a3134200929bbc5d90b5e1a640b78171035600941e183c51cb23974200860f116a49bc9bb537b83ea391a729c17102de48ac72c804100963804720840f233e12ec73985d302ba4dcc7295377878a39742008ee723b238fa0c0c139030121562aa838310a94dce16381c0a6cf02c40bc46518ca219742d5535788f214ec058817909964ca2316c77f0c5a14da9a9c53f1f2d4d460a1814700494d2e2ae81690a7e2122210c4fb094e1432166c2cd08414cee0f4825ca6570f0c1e38458a65314ec90d530d8cb6193c2d553058b36163c38e48ab8cc211823f6c53f25ed08063f688aa83fb080419d81fca5ef0dd40558178a2c7458c815840322e94b561ff840d200d4b1e25184c08843174c0e3425f8a32108425f425b84be0d4412d52c38c6647a211dc68504754a962a891e891e71a14479879ea5330e7412c52938bf60762941c6f7055d49861bf91e8a48701cc0eb426784ce078431f80b103fd47ce12691f30615469e2e781c289df08ec2778472830f1e7c8d38186a46720cc11d522d8b9e0702419c80d1065487627983fca34320b48d0817a855b0d040f882aca437105c21c52178e1a1e42902c1d3255947fe32f86530b5545ce1c29172a3cb0a3416951af8e164642293c52708bd46562e692e4a32714b422f5191870a463e2a88790a30b0bb44218808a2e7154484651578bee07628a0c803110d44b610e91238b9e0712885c34f05a543a620b8472a16701cc012508d8cc647a283cd20508e541062fc92c49f2f04640bb4f9586ae087a7c9c0b11f25131e263853685470a8c4224f93879a2194265843690fb132c21a486586de1504058811f02f5216e8e887dd8bd6187a277c7dd10f9132e43a87fe889f174c0e04449883a14da21fc7eb0fe50f5602581be85f71f64238422580f2484210bc0af019609940c29261031f1fa440541358b8e187a088c0450259029e2f481cc812f128c277405780ae025c0c9918500ae023c82080a7232221948c781110d864dda088c0a7232221948c780570bd6025c371912d026a023c8208111224600b430f8c2d0b5a171c8b98485091a1122053c13500ae025c371912d0bd2044489185b5042e01c4885818f231e0894616849b014e1ea495c40a7883e044489185b500ae025c371912d0bd204d40479041005a22dc05391e720f249c42269172844b044489185b5026a023c820802d00ae025c371912d00b21a64362860f228222dc45a88130d2649ac132911c831f04d404b821700e2063c08891230b6a015c371912d0bd2023c820802d044a1a6430780f301ee22dc83c914110260edc96a824b04f9085e08891230b6a015c04b86e3225a17a409a808f2082085c8c782250d32183c07992f71169089609a86b51859085e08891230b6a04d40479041005a025c02b8217185a0894408926b03de09bc8a0824b05010896047904100ae025c371912d00b21a4c94c911d013608a40888057012e1b8c896826b2532450404a828105060df411242178222448c2da8057012e1b8c89685e9026a023c82086990d8a183c8a088b501e24bda09ac09700ae023c8208193230a102409a9190832701d43fd413580ae17ac0479041080e10fc09a411180ae023c820908d02221fec8c28409080e46448c785eb0b92216a088d08d00ae04443fd91848223423402b80970dc644b404790411f2e3e541ea91910b92132c874802b1f26) (q (ReplayFast.packedGroup 6 0x2f12021d3a7008647649d280ef1c7d4e969d293a6a7270d741a99392a74f398c02180e723b23a429d2c0f500854e8e31485eb0d761a329d0d1d9244d1db60d585c306b214c4314925d0b561dcc3b686e89de73bec2068ef2a73f3de42068f52a73b1c043c843d782de012c1eb539384b24e4a72cc029005e39629cdc25d03b51a5634a81cca7330d2c29289c6859b012c166538d9c46100470f5381a702103c2088f48a703389c2058e1ea6f71d5c71d4cbf823232fa905c35d06a605c40b680e324160b629bbc5f50d194d963fd8f44a63313441ee526d9d5a055c0528ec29eeb476473f4f2f80ce0fd2795c6292509072e98c81ca9ce73c4c30d8f1a822f394c78d40a582de05b427a814c8087045c78f80a513ce009c72785350a4a39cc0218041007e394c7898edd1d523c6c22d9111085621743ea81b702322afa739c7cf1c9d279e2d985b51e26013c76e47cf9c2e05b40798e451e35029672980a48c37173422583e0814b045c78f8e4f014a0d740b7834b02e23c6c4f38025035206ac2cb85a5043a3b7477680330b6a177c7398f750f9e183c45b8813036e3cac93b861a9e57134c2688ea905523caa3e7c1a91dba165c46f834b06b2104420292e51c2e3c5c26984d10f9e0ff475482d71e563cbc27f82a90ea627f27bac1171e3e1ad478d4e739e36393c29a85251e26116c20591b10d3219c24f3cf1b022e3c7c72785350a4a0f0c789845b081610ac51941179c9e14d40b7852502e2045c4f3802507860f147898f171ce63c6c22d842b07fe28ca739c11711be0294733c6c71c97170c30f49c7938e1e42569c70b0f21279e72781a906960d7410e894392d602ac48048df82de05c49b246db86520662343c5990ce90ade2f8861e822f045c7898e4f056e17bc78b8e531e3649b421583ff18450ade0529335056d186e0798e168b77170c363861a837b06f479342b79e4e02942e18621037b1dac0dac7971e5d045e05285c30086013470b8ea9022e18843bb8e4a822f3aa470b835d06a605c40b685d70bd617c42f78f271dda096478b805902ae3af408b84dd25960b6c772882510c60fc423789e6822f05bc0b6814c814b0d2c1ae8223056e1a1c7918e4f037a3c4c027804d1d52010c01386db1e3e3b740da881903f2068470b85bb11be3c5c1de805b08122b4c08b80a50fa5237e42f89428b773c7c76e81b5102622dc40886930b76385c2eb88df08123c5c3fd85fd0bf23c9c7768f2f0d36016472ec2110e4e183246fcedd03f22f0a36dc04f1dba3c8c72781b510221a4c0268ea90086385c007801106960d74111816d11be397436d8f170be23bb4772815705b64b2c75e48df9c9e3c8c76e81f91d520d2c1ae82230a6a14941ac845f1e36223421684d11e560b5c1548c748db7171c76e8f23036a20440fc85bb03423aa41a5852506b2397478b86db0d82271c3ca8f2b05ae0aa43c18c7e8db70ef479185350a56149429888df1e4e16ac31385e10db5397698d894382ae3af20dec6871c9e3c8c15b834b06ba088c29a8525079610c4230894303f23b740258ea90796149429881bd0382174c79584db0976345408c8b1c837b010470b804b06960d640de8c23081e100c78f8f170bde4d8496982d29c97057478749438a4a14d41e584610d0e393c791834b06ba088c4a146878d0e39ac07391d91d31391e7298f7493b7476470249b187fe388a343c34b06ba088c15b868713b6391c4d891d901ce3812723c9b11c8e392c729c16d1c89392e02180f51e91391e2928535008611840fb89429c8b15f40cd49b1804e38040218041007e39649bd8e471c8a399c2f592d31c82391c72c834b0a4a0d642988e7305ae136c4d849c78b8a271a722c5b90d5a227c40988b70ff6397420085dd0c1d31de07880f71cc5276e07891d901d638fa4dbce8d136e3bda4e3c7710c3526de12980e2918f231c91092708db71b6c3e649b189760aa463b4815902a013c0218e10902b387c0208ee08d0f0d741a9868723b20972350c2ff25951a1e34386a102e205b4073881513470364702481581e21a1e1a5835d04460adc34389a326f60d2c1ae822302e205b49cc8bba8d430d2c1ae8223056e1a1c4d1937b1362391c2dd86a1004e05b49358815106e4e4c71f823125fe09ca4d8c5250a6a0adc021846106960d74111868713464dec0b8816d136206d440a88c511a2039c06c8e889363010c0b8816d1dc210c4635823101b239fa4d1d37b0a6a149473789a31c66010c23089431ea5268e0788e6e928710c45e24687856e01043438e6f01e238ca343c5250a6a05c40b7922b08c20adc025804106960d7411186270d42250c7008e410d0e392c0ed85d70be2394c733494383ee250c2188c6b0d0a326a4a1c0f11c3d2326279830c8d0f05c40b6822f0bc601640e6882111921a1c0718e3f08de39740ab83f71c890ade1a5835d044626dc15b834b06ba088c0b783530a4a05c49c689db26f626c44a18259035600944d193811cde1a844e393771cce47a44e987970f421e0c73b89cd0eca39ca4d1d37b121202b47354943a6f605c40b689a312863e3411880d91d31250e4d1817102da038c0b78171272e06ac01283c312854e6611880e31c7d4dee9cc937b1cd5276e9c682b706960d74111853502de0d4c292817108c20f0c01281ab04b24e4c9cb89a32732) (ReplayFast.packedGroup 6 0x3a12046c08d0369399e004805506ba0d4c73385f11e664e6c004846b00853dd62be84a09e67015473385f11d3b4cd409a4e679cce04d402a93a300124e4c0758e809ccf399c09a80551e6639ec9d181c900124e4c0758e8d1d224adc74e4e7b801239ec0214f338012010c0248e7b1dd33ba4201840d1eb93ba67a284071e9139ee36384510935399e02a89e780124862350c5ef1ccd015603f8135022e015412086a10812103c9c08f451dc60024022926c8fab06a4023802480ab0154350c1171e3e05b4350800901d64a6c74a46a1826a03dc7c18f7082cf115c94f405582ce015408b87d513ce1a8477489e7078a0f9c34a804926c91a8608b80550faa0f1473d8695009201140238f131ea61a9c3504e7b822e059c3ea89e7026a05bc0b88f33245639ec0418f791e363bec2da8eac9e67476478980eb1d1139ee2e683b093cf04d49ed8009253d1f560b38055022e04d43ea800900ea3e0c4f347d59cf6059c02a87d51dd33ccc77491d910b93ba609a835d06a63ba2799c13506ba0d4c78d8ee9a7224f323eace7b0b6601541ae835304b21f547768f2724164f3c5ec4ee39f0604d23ead1d901d63a043ea8ead80b20fd273dc0551cf601ec1ae835323b209749a24e7b80f61fea4f3cf1b10bb03ac74847d58a6a14ac292853127411a860b68ee11d5a16d47a985d90c1e22dc409926502ae3ccc3508ec288db04740db446b82da4a6a0b3c167001203dc076920882cf059c08b846b026a05c407b80b70faa478c4f3446ba53e045a0b3c117026a00bc016824121d63b8202ac11708d6059c02a8027005e03dc9ee813480ab01fc09a817100aa03dc05c8f83016e39ec0f7821b10ba11b40484e7b883e4f449ed49b7843602da02ac135001201144db80bd083e01548f393d101ee4f6a4dbc047008a00240f780551026227c0758f7480ab01540b7816d10c203ac4db85dd07de13748ec814d1cf6055c73e49b7a3b23a3202ac17102da016c02c8055136d059e0b38f1693cf107c22884571e36499c78947d5826a07bc10d889f1db915860b893d882cf016c09a817127b204d40b8816701723e0c05b841f08ae3c6c0f7821b1e26499c76e885d08db1f5444f41678bba028c0b38049008e279c7898edd08da02f40f7889f102220649379221251e0fbc93884170ac211f49c4446d80923c4c4f385dd026a107c22892711e36215c948926f22361214947446b822e04d42368f171e4e016c771802708d53b8e793817101723e0c05b93b51e3619949ae446b8bba028c09a81670092011c4f38f131dba09fc78d8451017a07bc44f8811103249bc910846a88db04d429a852b0a4a14c407580f71dc611b49138f7927ae3e0a236c5dd026a1a9c23693db253e02f40138049008e07bc77085b5272911b62ee805b0146059c0178251116e22d48f3926f08d74a3c1f7846d08d64e22771c1351ed23d742288f831dd202f401380471e8a07bc7718251244a227a9eed29f27b7114422b8f48a7b3009c017802d1e263b7422b821b017d4f5e00491d8a7ab2af45e180b118454f4e20f93d18b6649c22f1c5e325d207349e7c2351d094f3631485f50d7a1a429e4c44b109943ae02390ea836b4f240da8f26a7931ddc92e476d8be242f4124801900ee1db40ec53c580963c8a9dec04f1e454dbe9df8e04a6c71eac6ef535d8d4a3682875c5cf0436070a7c6c0cd275d3e0e228929e9ecb1b242e186709e9f1b242e1936e8b4b05bc0b885a30b4a0092791c20f234d3c0e03891d8857f479c40982be9c8f00ec9ba885d0faa49aa09ac1351c8d3ba6024844d253d3a661ae834b02e202e405e8047043d39ae3669362826b023c09a93c89c5f171c9ae469582de05c40d5807b004904d674c8ee9277a39ac23a85350a4a05c40b693cd1e464f140f78f6500ea04d406c8f4f08b208a412582470076170494f8f8d1e0600f42f18e2f00b21a549354f65a3b201cc78193cd1e4605b47b2824b01bd3d967b285e900ce47640348e2f080e05b47c6846521d6037a09ad3bd1cd601241e18475279a3c8c9e2816f02e205b403a80d9004a237c12582771f1a04d47c186a513254f3674c93bd1cd611d41ae834b04c64f2e10f93c58a6a14940b880bd016e012422c4e99a77a39ac23a853502de14940b88047278a4ef473593cb1d324f340778f22a79b011c0b893cca7974ef4735804702e24f2c79193cd841a02da9e5c06901ee38ba9e4ce9901da38ba9e3c3a918294f169158459253d4ef69de80f31c5d4efe12393bea77b03a49de8e98a78715ac0c253c18b5e183a9dfc17102da01cc07153bd80d247629ddd2c118354ee63d68c5ea76f3c6c7bc92e91df54ed678d84651e2d3b6609e87311db14ece74a84051d194ec69d7846908ce3da29a2c07b268938fe71f93b101ca03a471353b19c0203b47314e3f9c0a38fc0798e90a75f14d429585250a623a4491384651d194eb60b68198a7571dd43c853a982da066a9d3ce23080a4e3430d8e269c8b0b7c5ea4c77884e224a3e7d38d1c551db631485f706a60d642e1876d24ba4a1439b830c822f1f3c08b8e451c02394c63b4e458f9e045c0b680f501e2391471346c18d821f723e7c117008601a472987cf1c7e03d474847cf81ce03bc73141178086393c3e78e8501d2045a3e7c0690f9d010e7298042a60f16d498353a5815a))))) (q (q (q (ReplayFast.packedGroup 6 0x380202ac0911c56073c71985d9005604d402a820f040e384440985b5248901560e78e33012238ac09a834b0a4a17848f3821b0ce6071c02a8863117a1e4429580911c56176498c82bf1c3d015609a81cf1c6614ac0488e2b0bc2479c10d86710b4217640b6874f0ec61d5c70d8e3b26fe1d0c3a28e0d09ba13cc180805507de388a0e3c135012238ac71985e123ce086c339834b0a4a071c3c8446d804e012c23641c7826a38cc29580911c5617848f3821b0ce2168433988130bb24c6470f86a30ece38441668e090072467c9e8811d038e1c3463141c7838e31ec5788047016238023b3c0911c5616cc01d8133036e12cc14d871d0ece1ae63cb8e3a8d43009c02681b70bc70aa4704421b8896086a2f0c8b7012238ac2ec81350d46183c88d85b51c3e205430d452b812238ac2ec81350b5a17342e785cb1c3e384471b81b5116e0afe351911a836b00ec0da82bf1c1111b63728e0887db0fb40e6421b9c3e107c22893d1006a3802103c0911c5600ac09a81ef042a083c7008e110066227a0e7d2010269059e16f81ce812302442f58e9c812302443b585ed026a232c0154091840e38cc0b38e130122388c09a802b0d9214ac1a983590a6205c40b68e3b0436036c0388e0d062613ec17384df0cfa357a10dc16701223c0c71d8e131c4614ac1a983590a62383418984fb05ce137c6aa42079c66024471181671c260d741a98e0504c208d42378bdc82cf0244711813500561b241a58525277e1db42f888cb1c0a38cc2378c470f2e1e8c71d8c4b0eca1e42048c02b1e9e04d202ac06300ca3bda015c02b02ce01bc10d402b80aa00ac08b81350482059c0488e2b1ca64e02048c1170b8617bc4f380910c3d0156015811702ce04d41038e2b00aa279c7028e531c4e385c1e2835d06a61a547098257045a4e8c719846919a5081e0158135022e394c71382411c3e385c0b386b9040e16cc004846d116e09443078e330bb644640dec4f31c75059e72981bd0056059c09a811704824e3470f85b31c46177470b8e270d724ce445b820708db204c8f385b3004e011402381331c1211b47084207822e04d40488c2c837b086c729816700d2081c0de8f5d01de3a320dec1671ca6081c1a9806d06ba01a412b852b0a6a01ac09a85250a6206f47488e811cfa101495b88b1244e3a8c31485f30d2d06f60b38e53040e01b40358053037a04d40b885e1022e03bc12080b7017215847a481ef083e020c2d98e468bc30ef409a8401080a3d2477d8ec90b9a49dc12081a3223e134c731881f23fa3ad2103c35300da0d74034825702da3c5c78d8e85080a119c66980cb172d059e72981671ec200ac7158f1f1ee2086c034820701de4eca10dc5870085081e03680691dfe416c74a41bd801200f402141b58dca0aa49804167826a170c0da82b7036a04d42e187dd022e081c004817102ce07bc05b4167826a081c004802b0b8606d40de805302ce3e0c12080690bc604d40b880b7043617822f1c5350a5614942988f071ea63de47b49337244d17862f085e308d6204434992e9276e03bc74045e39e9203bc74445e1810603bc73f4167805604d40b881171c66384c12092e91c3e059c40f8451102602fc0f7821b1c2211ae01d85c124d5081e01581350b8606d40de80430482081c01e8e7b02cd081e09a8043048206d42e1802b0b4a237c9cc866d08a2081a0dec35d06a6096470b8f171dda06f42358043007a237c30f446b9e2e019c793816d00d201ac74285e31d7a11bc11a882524262dc20dac1350d761b1c01581b500860904048803d08d5081e9c985e11e2e3c6c7938eed1e263a1403383ff040d1786021858702cd11ae7118e271c66387c23283ff184906d609a80090122045a0b3ce231c4e38cc70f8e1307fe4ada048c171016e00b633280b8805704d4015802d1ca63ba41208116811b11bc7ae402d822e00b402ac07508d500b609a83c5011a1a5402a835d06a6095c016805526360f140468695036a4e5c1a9835d04ae00ac09a824106b20244779939f060a0c4c0b3840d1d123b0c7ac846905ce331a0b3c7971efd024609a808d1f0500ae046802b1dc6045a015c02b036a024407b8f5c8123045c048846b0bc206d2048c1b500ea1782016c5ef269d00ae02a8091005200ac0168e59263e3902016c135011a0244016802f0d42059c77046a1826a02342b0c171136d02460468135022e3e0c0488117036a15842f0816d0b7701cc94d456186ba0d4c0b6825901be1782048c117036a04d402a85c30c521aec2b0866d0cde114410d8091026a11442f586bb0c521a4411485bb04a6178607b885c8b7704d4228841f00b603dc77d93db014e47149ba409180fe03dc0484561826a045c0468171017219ac05b41bd8bc217a478341b580aa04d40da93a31e4d06d609a85610b763c6c04681b51e2e06f402d81710bc24ed4079928f1c9e03b44308241016e3a148f388131e26086c9938edc8ac300a42b08e4e8b7704d42dd8451022d16ee09a80550d8e3dd20dec403080e39ca0dac1b500ea3a14046813501ca393c0768f831e35023602a81350012010c0248e671e260234201840d1e2e3c6c3fd85ef037a16ea046ce67011a3c5c00481b58086015409a86a11e3603b42358e84811b002402180451cce3aa409a805500b60574787808d27463bb47939393040e) (ReplayFast.packedGroup 6 0x2963149376812310242078f4480ab176c3a9861080630aa40db4007805604d40b78171012238ac00386cb00aa4e040da80911c5600ac09a800700aa1b2c9c08e27080a388c05282411c02173435f8e330bb21a6430688b7102600c471b81050d4200cc0db92290bc500c60038699012238ac09a802b0d7e38cc2ec80550d964e0471384051c46029430688b71026090470085cd02de05c426c930f09a2382491583dd006238443309265036e386c14d87750ced02963ae87571c6e38ec98785f9243901560488e2b026a00ac00386bf1c66176434c852b00aa1d3c3b1875d0eae386c71b8e3b0b964dcc36f8e11116616d4704860f006e22dc8f38813036e0a6c38e84b309a204cc70f4055812238ac09a802b022204d401580070d7e38cc35c8055012238ac00386990afe22d4937802b026a1afc71980a51c26038c7118ee726dd038e03d921c814b024471580070d3215fc45a8693026a00ac35f8e330d96389c02e8e23078a11b42b080911c5604d401580070d7e38cc2ec816f02e205b4031805f1c1a381427c815505b6072a02ec06704fd01560488e2b000e1a642bf88b524de00ac09a86cb1c4e1afc71980551c7617ec2fc8e131c4611944714055805604d400386bf038d001e0488e2b026a001c2eb859d00aa388c02e800900a64e9c07181a1257222dc45a80a50d2649bc713928f08da119c7198e050bee17cc0388e131c764b6c70641a1812238ac09a802b022316cc2da8e1f020b4ef470840e380aa0244715813500ba00249d380070b1e175c07185b50b62180c7088e370a564dcc3b18e1a81c701540488e2b026a017400493a71c46001c2ce80e3014a389c2368e330be64dea071c0530bae207c43088b7251e0fbc30781051c6611bc3408e05039a01cc709405d80aa388c00385990b1e0244715813502de0d2c1ac817111be017408880e3271a10049158049009a112c40a8e011c1219c433683dd2632081c3c084b31c6e0b5c40b82a911ae06f430486fe81c70244715800711be044402e802b00aa388c07185d7014a207c43088b7251e0fbc308810523b238cc2378e04822316cc2da8814820b17dc2f98e131c761ca477240a5800e16642c780911c5604d48f388130436081c338405d9c4e015471180911c56101401580e3000e237c02e80a481c7019c030936f1c2501760b8816d08ca119c719805d1c09029601380551c46001c2cc858f0bae02447158135251e21848f38813040e19c420f93d11c3e205402683db0b6a06dc7048b13023e367a02ec24b01c50156003805d0bea38cc1a985f91c7617f4709835d06b201d403c8e0504c23834189823505ce015202ec0a5000e17d41a985f91c7617f41ac8e0d0626276c70982e71c660d741a980c3046a098402accc90cfa331a003c0911c56073c71980550222387c9c087cf07760b64702885f1c1a001c70881a100760704122805d07fa13cc35c405d80ba024471585d9026a05c4004807b25fa384c7048235020a073440f88130fa2081c0498e0108a202fa122c055012204443e7885f1c1a0b6470281cf1c660d741a983591c36091403d8e1304c20c2411a8e44848b024402a81110f9e0ff42798e3b039e071e3cb8e32838338dc0888e1f000e384401d8055012238ac3e782d91c0a217c706805d0b660eec0e78e330bb205bc0e081c7048a049400483fd09e613fc71d87530d46318a122c3c50536048c0db86951022384c349832e838f06842ec816f024e04a4004829b07fa06dc2798811102638ec45b87530dba183433d87cc838338dc7088e1f069614941ac85311c12136c16b84bb05522fc2003c055012238ac08887cf05b2381470f885f1c1a01742d983bb005604d42928531041e071c71b81c107ae3c8c8758e0909b6009c70084bb020a024c5e48ac3130a001c058885707b107060e381350056083c2e7834b06b24f1416981c0838f04d4015820f0b9e015404881110f9e217c70682cd1c124dcc0ac8e1a82230244715816f02e204440dac5b50b62384471b930f2455044602a80911c56044471b81b51c4e1014711930f241d06d609a81111c6e112c2e693188223015409a82411c020f2c0e78e33012238ac1a583590dd604440048815009a013c3508e0905ae204c15488b7036a389c22586a3037b2bc40568d1a836b176420286a51c4618341fe87530379044602a8135048238041e180911c56073c71985d900564e9c8ca861b1c4e1a942698e0900624ef470486951c261bac0b7834b06b205c470882d7055227e40db80251022014c03a869308ad01560488e2b039e38cc2ec813502de05c402a8e270d4a14ac0888e370b62183c45b8813036a387c1e185cd048a384423686a1004a169449689c3038e19c22b0c0911c5617640b8816d039a08a411a89a288db1a942ec860f116a1a4c004805304fe388c34a80751c26115e1978e04848b00ac9de8134836b024471586a50bb216c430788b723ce04d40da91b11c2238042368560822302447158e330bb2389c352852b08ae387c2d991b12236380445b91e710261784708803b048a04422f0c171059a011c70480bf0072107c9334111812238ac2d9816f007604cc0db829b022204747044457812238ac7198e270d4a115a295c0911c5600ac09a820f040e4c1c708445789a2136458c8da5023638220e3c4570156)) (q (ReplayFast.packedGroup 6 0x8e606182388c4b1b7c3128716a46712b429b522983920c22913c809244b1fd40b0473d87461cf290ec2cf0ba60b4a277c397019e1a142b3847d082e13ba909c7a7183522ce14688b2a41747f44fc5209815e03f423e8c4480bb16bc02e51fd901a0d0a8fdc2d10b9e3842479c56711e523d647a879ea3c733241b151cf9c8e07fa8e2c1c9061507061cb882f107e07028ddc31b075546ce038814aa3630e5c42251ad80924ac28d5c571032908ee1cb80cf0475130e2a2811b0985455e2a98458a23b124c080509f8ffa1fd40af4ec9958e2f8484f8ec918c20784132889f0ff220bc622839704753b267648be0a22f15c40a481948d031a0470050b390521fe41ba80ab13ce07fc319879293cf0dd422889e6a13f08ac5e641cb900e202c3e5883103953c5e4018f169df702ac77d50978b961714367509182d2179283fc0f31f75416e3fc8397235227e2823cbe104ca2f327dcc303098108ae115819e9f2f128c1f7c56507dd3e56267843f887e05927bac5451ee93e0e46288b89eff15141b58f75823605da15ec357057a087a4dbc9b718353d4e62f87a918b908ae1158855189a0e041038c390a823d4c18a8ac7023602b40ba87fd0fea3ad40b24f7182364b1a7a9c3811ea63da61ce827507713d862ce85a30d193d760088023024d3d4e5f0822b0702081c61c8f5304f63174246826310aa31342a08ac7015a046c0ba8f598ffe1fa476480fc9ea70e047a7c3b91e930e7c0cd4f45919e00fc00a81269e3f15c40a381949e0717c430e4eed8cc61b42267c0ad02e908ae776822b073a133a6fcc379039d2d6e78f88088f0f0de48d54721a1220b8c83f422ba57e306c77683ad1dda0e6c11591572526490c0eb807707360e7c604872116b604dc8448797210d08ae776839b04563022172c4ab0e6a1c0c709422b9dda0e7c7a28f0307360e1c1a78c6117c21c845ad89f902d615ac403880d11ea04dc06f822b20fe37e475a8fb684573d24117822b0f3e0b84172908321421f2c6fc87871f76427c07b86bd21393d2684a908105c2053c27b90989e8b0ebc7764f338802407a793c13721013c7e3fa81629ddb4afc60d8c611dda3c6e1958e729e2f23b43c5402d805a0872776d2bf18363bb41c083b89e273ee482380f3212d3c3e7dc8fa301d23ff2783c26b18b93c0e76e8c609dff12c429b4efb848a467407c4ef7a2824b1a15dc2bb06c503fe24980fe9de73f1c3c18fc29ddb4eec771cc611dc309ec76ec7a318b93b260678c449bf30e040358087037237e213fc1bb04fd209612e82570bee01b499142eb907e1fc2174c3a5235908f632f8824847304c40ca41c1847a0d0411b823901861e5c0e08194847b0ba417581310f2e0654061823c8e7b1cf40a4830c9d8704dc1764ebd8ad6497a397c72d0e5e1f348fd4eb5810a30aa6fcc03f059d24b64968df89d470c6c6044e9d851e04241674e95851e0b42748c3831cf9193633182dc8c97090c0b945818c9a16043254df78f5a1ec46fb4e8d8cca0882742c4851d09377623e8ddc9d1312346e34e85930a03344164e81a666073a6fccdfb0f8637e273fc48501f939f633087929cf70dac0e74e738f42317a733c38b1309214e3f48853075538360d78e0c8a4f14742934e598efe079c1b1470f870206ec38782d093f315ac4fc482da376202a3edc7db1059394e20491509c9f0e540c24e1782de0a3c8d64d8d81ae385a6c5cd8b0f6a363245ec0cb072a22f2723c82b0ffd391603b81da9b87370c40341c18262070246fc5470c86237a720c629043d38ee09d81609c47028c1224e1781aa0092709c2910dd1384616882d30096070a706c28f004938161c091ad23920a442d54e0191c20e549194dc38fd6227a6cfc26d1799346e12c8b9704b9332620c841b03d9331e0239308972f01cc9914b7185220d8a4fcc0cb030905fe09e817e93cf2cd40e78dc293b730e40e78ac68e431c8462249c3803605424dbc26917c1268e0f18381005646cc10e4985819a15a40c242b5856a0d8a496c7b90f7a37da46fc0af11af11f490d48cb83ce18c245ec565030922ce1d183629157011c96b48a98a5a116244fc54b25ed218e37688ae8e771cdc39d85aa90c3045414382d290bb0a3494a4825870209dc0dd81e3043d208e344868b0b55085e1ca8216902f0ffc948405d880a017240ac5df2781097e289825e8fbb0dd49ab42ad86de0ab23eac405222d1db62ee93388b7f102c8d84521881614820dac5d9036901562d88054806316fc018476788ea4ec2372c479265106062b281808d73155c455409181224e32350c3711f2d1a5603892ec8cf701649b8460386ea14aa16ec38305b909161bc8244814f019c05345e380721b922f0c5c903890c161e2830480cb019445445a5809e4b7a2b0c37f254914ae2a4936689f31524121936688db150c08d837902ed115e39b873b0ca1114e1b4826d075511462a292f6839f15240e743efa4b2060a1ebc185031e03fa197c5650272060a178c393239d0bbe20b85410a350b76386878e859b096412e8095216509fe1c08f9505a109162a581788437123407e412f809a04bc8ca42078cd61e4a0e7c0ad02f1072e16e8236838f110c229853683830bc419e82ee837b016488e41b58b5e208a0d0c5ed0ed61882088cbe504d2307a082c16f02e21f52071c4f30e8d) (ReplayFast.packedGroup 6 0x3d4c33192610f1e15543758c4d055e0acc26192c7051605840b2846b010220442c2813ea22f00f41be839f1dc20ee27acc32907713b865f08edd18c200f413d8c5d04c607745fa8ac706e20df41038c3913b602b42468f5895a715545694edd97c200f41be8edd18123b840ee8bf505122b1c2a5839706e205a401e81190d420c5c3fc87ff0ffa211443a883b03be0abc155878303621e8c10f821d18ba199405192bf18713b86770803c9dbb3b748f8803c88e7105c23e84729b9b047c6e6403d807a2f32859c6610f193c6e3d88c5c8d730f0c1e386830d713b8e3f58172853b155c78d403d833e2b1c0cd803d053a07748598ee317ea0dfc7838375015639f490487fd10761ffc43a83151872152408c9117257d46c62a488d6a22f18cc0fa878f0dd60aca771c03d06fe42cc73e80bd053a07745fa837f04f202ac1ba81dd24123b8c19f91b09dc70dfc783831504f202ac1ba81dd0ffa20ec77183410232445a8fbc63324c1445e15790510dd604a482fc5550f213b8e3ff882b0ff20dd40b4905f1dc62112859c03d053a42cc055837518ba30e44ed85490c7e1ffc43a92bea16742cc0ee8bf501560dd4904837f0aae1e443c9863301560dd43ff87fd0fd220ac41d888303fe0d047a986eb073a1c2c62e8c45189a121408c8545258e03f41578c5501860c5c88b8c08a08f0dfc3c84f1b8cce1c243c6429d853a066a6eec5ef0b553466385878c908f002406e429d853a067a14fc3a3222d07ee152829f108e07ea295c36f1bb90a765e68ac7007a0dfc78d8e7d017a0a745f0837524860dfc0ee826503c2417c8fb8d19023614ac69390470ffd47de0ee837f248609940f091b18232417a85fc2890bca14aa82fc37502e641443ff8129208f20ac2aa92c303fd0a761db837502d200f41bf8f1b1cfa490c1cf81dd0772098c5fa8be113b607841cb829c9e372b1c01e837f03ba0dd40558bf517c2411c62e81e1023205cc3ff882b03fe18cc31f879318710a761bf87f90ffe2114415829d03fe07ec31982a10f26498405e85550252414a771c2a103f53ad633c86d0849f48943fe409b849e026a0f8c1f1108937763fc87ff108a20ac14ec341053a07ea01fc37702d2179444f403d83364eec6ee831518c22b1c2a58bcd25ee1ff441d87f903ba2fd41b8839f07660edc76e8c091dc60a248fb8f1b189a2fd4604828906622b1c08c816d179a02ac1b88169072621140ef81f1217e0d8c01e9051114e00fc75a8fa2807b417c27f8009007942fe728881d1d553b761948e729bbb066c6308ac70a962f3497b87f9105e377413192131dba09e45f081e1248937760cf8ddd07463184563854b179a4bdc3ff882b0ff202ac0ee8bf506e205a41dc8119068e42fc7398bcd158e4a9405581dd0e7a00f48d852df8dd61de28d8cc55188a023c6158eb524220fa47d3403d97ea2b1c08c881d007a31546228c2b1d6a48441f48fd2a17f2f345fa8be1208e07840fd90bf053a46c28f8cee123e14b5e0f191c72553087c941c0470bc108fe11f8226a41304640b951f1873647c26eec19f158e31846ee836506fa0ed45e6889f0ff202ac0b48c0903ba2fd41448393108a0c5c08c8f1b03e242fe82e881d217d47de08f9282a373152c35050698be22e5a831c3710a8a047c0bb4f958b1e1c626eecc611bba4eec7838edc9e370dcc78d889e9e93013c9734f1b82323c5e3fe883b05553c1e13c91f69bbb3774771c1dd17ea2f345f08c6118122b1c14481e106ee227c1c790909bbb37740cf4ec98b8a1c626eecf491dc60ee26e6d1df055d32b62a583791e2e091256cc223043e279e023932093133c1c5f046ff803a003c05c46fb808e011416745838dfe160c37d42efa0ca4024072909c83bb067c17781dd06563d4a3cfc009024d127602682ce84570b4c02582d083bb0bbc764839d1e360e0c11583b90f3e1e443c7855703ba02f424e89e718ba26243388f6523a241a4351906c93cf4aa46ee8dcc931318a424e8c5d255241b433e8c448f3f3c6c177870d1ea51a0e00f8011016d19062b58399030518e61c187150aaa1e52252c39927850bbe764839d1e360e0c13c83b906560c9418a8e7d10aa08ac0cd80bd03ba0bbc5e68ac713ce1ffc3fe87e90fea317c604872720c61d1c2b88c4d1872046c904823902c10bbe11581dd18be2b646048bcd01ee03ac563816913ce26244c68c4d18721fe43ff87fd10060204042811b0a8a23bc43c88750fea0584622813b11ae190431c841707261c9c2b382ef0f3e11c4252868323712b6656c8c4d158e046c21f845095b332b464f8ad9023615147ca52bf91ae3112953d21d00820b3a751cea3183549b63548e309e374eec6308ec91e3609e476e4f1b98c2484c6308f1b24d94a960a29204a53f06b40d582588b7709742dd8258a43b0b3c90e81c2a52b173c337526da4da067a949c7310f3d07ae3bf81eaa52305140a08024a51f3c4c03b8256a4db3b24935c37b23ed499e1c8898496e31df45b85259808a011c16a50b3979a09bc62e4f139e26097282fd2b1016e004c0f4933b1e27095c6c7c5f72645362e1c19216925b24b46c58d8e83bb490c56c80ad193d026e04d81dc807b161c01e8013016d3c3e7878f1301ca03b482f4ec984563b2442a8be1208e0e0c5e681e1158e42cc417924584763112921c0ab254d))) (q (q (ReplayFast.packedGroup 6 0x4f9476793e31db63e743b081669d9f056c76753e58efa4f949f18f8aa7cb1df42078f5b27c713cc3a653e18b5e1a6c30653df9c7a3dbc2018f5aa49b1dfc2fa8696a47b1dfc3be81a9078617542d542c38efe0b0c7788f350bbe094488d8f410d324dda161c3c50efe14cc3be83610a52148c0d482c3230a16ac2eb85f5247a3d547ad875b249948f62d982510c221d6c7cd510f9f1e09447a842c38b9e174c16185df1e0a3c2c356910e85870b0c91e8f90a7bb17742ef8ef89dcf3b9c7478e831e5e3a7a773d26f0d26447c7848ee71df14f6e7b18f4d080638b29ecc5b30b623d5a9ebc06707d9017e02f822d07d94f3e1958f06a57316cc20092b8a79b177c30846138aa6184c26d52bd858a4af21f6c5df07d94f1608d824f1ee94f0e33286d4a42f0e0c2a89216a78304dc92f8317244d4efe01785b90265279e16389e6a777204c97a53b9841a1692945c20d198d23462f4928a918f10c401a88c711a14ede3d88bfca76b0aa486553b3849a13a41844d9d8922122c6ce535d86f64d741dc479f802a1e7a9d8c08518594e9e0ba93a190f615d29cfc37f0f1d4e7629c8559040a4b1a999c7872666060a9cdc6a126660cba9ccc6611a314e5e1bf8e7ca72b17bc962535381a241e2340c0d10d013bb603992409bef09ec77644cf8a92133a556c7b31bed05fe1c28aac806f0e440bf4031806e00c26e3c37126a50a5e14b8dc6a7270d7401586330696088a166d29f059913e61ba84f8a3e701e48f9427f8b8a09fa9c8c2d109b20b3a9c6c01b024d4e261ba8178a7030d14186515789a6455a9bfc4d105a54dee1c5832ea6eb01dc9554e4f8196393a9b9cf0f01d6039c0778fa8a6e303dc07a8f9ea6df004c00480b6a6cf17f42d5536580920f82991d32309b54d761a7834505a104360868126a5cf06a49735259a4b24a8237dc6fb2561044e2548112916705b445953578a7e23aa9a7c04925c94b9e0d6821e969f4b9c5a7533b8b9e19d295fc491257d236e42683dd11b6174416a53399c22166c38b53378b8a172416853358e4e1cc46c34b1d8a7e14ec29c8b1ca65b3e947fb80f520110af61c082bca6533ea4816843120254c9e3d58c3c9dff049c90e428f851e0d6c1488efea647213416a4113851e044a990c5cf26591a1e2c78686a63314f429f853b164d1336005800901b1131e26684c6a6131fac30149b9937204d2983c5cd07b94c061a7834505ad118e0378462858320140c142b585820ad297ec35706920b5a976c3fd0b3612c2973c26d168d4a969528bd704ca2f02961c59b0b1e1c5a95fc48b18454a9613682691775270e00989c2a527169c2ca871c9a33155468c52758b4a48b495e845ca4b704e4913832ea4271bd460442f386c60bcc12b51d78b86475a69ac5d30e3112d690984b51a69484e3799212a15b1a8c34e90aca48b1bdc08f8fda859301a416448478016211a921c00b0012036a914c01b002a0362556c6690e121e3a239c567019e11ca295c55523d107ee0b4816b155905ee0b4852b03f605ea2c2c3930b0927e61cb89f8a44b0a1c3758c0888d7046423552138de2349a227c44f245a1e3a8f8c37f1eb30e6c7ac51df86fe2b4a8e2c18904c112ae2558536a30b17e493a511789120402761c11d258d210e75e87271012210c7614f5383c20dbc3e54ec385120c5c76144738d0a11ca278c59b09e13c6e393813723091f6e3ed81fe9e2f20e41574ee1862e0aba11bc80710161f2c4188287238a08da740ce81130939ce1c2939c9bd30e141b14dcd8ba21c72626c5cf0cd930261b88dcd20c5276e99988bc904f007400b80d88dcf0d041439229046d037600d801501b90bb618b82ec896b1bd46f44417a3be1a82158c37102323c5c3504207808a0492040c6e7095a0a6201ec0811812066c1038c1b188a4ee41038c1b0ef60e9401e838503c605b41b1828703ba2fd4563837102d2159c413866b1872276c2a480ad082e11f43fc87ff0ffa224c43a883b11ae10d4319925b043e31340d8811f096a0ac2413c2771e35081e0ee8bf5158e0dc401e81e304ea081c62f866b13b609d419081191ce519ae1c2866b15b2209a739c77b074a0e140f1816d06c60a1c1b887ff0ffa21d441d82af05561bac0d88827043e087461c86330146152495f4c5d8cc62b643c74207807a09d43bd83a5070a078c0b68363050e07745fa8ac706e205a41dc820715a6046418a8c3913b631346228549015a105c23e87f90ffe1ff42b3889310ea20ec21a84b5055d30260cd93bb18c20204739803d158e152c0ee8bf506e2046435087ff0ffa21d441d837d04ea0e940f187a30772317418a83291812311414482ab055e06c43c1821f043a199405188d718713b7614a830a9b8f12bc3744be19b8e02b459e4b358036003405c4989803602e210dc26b043516162b19292810302040cd446b823a2cd2159c385040d0a2e15881b1043d08ce7c18648810302040cf413f8446079c34b40819dba3184040813f181107061cf8331077104fe0ee8bf505122f841cb8ac706e205a41cf803d06fa081c61c89db02320c5c05687f90ffe1ff442287e910760abc37587910f1e14743318c5d131212340e0823301f9020676e8c61073e00f41be817d05b63b847ac911703ba2fd45638119062a0dc401e837d03de081c61c89db0a921ff43fa883b1106) (ReplayFast.packedGroup 6 0x1df42fd83010e893cd66188c270dee2fb2796c75d0c153b161dc88d29cbb00143bd8c310f4a15f46154dad9836338e3d28c2091a70ea460848c5800a1dec6d987a50afa36b2460c0051859226671892951c311b1e02593788d4b1d5c3a88f8888c325f461885ab0f42185c6174005800a023c35285c908c221340d093df1132226c36086c70f2e38d2363c08f08c2213444c86a5000a226c2e486c103421b1c9ef489b9136101c2018f4a913738a41ff8e209133023c230884d000a1a942e481a127be38947a3840d1ebe1b043e8c7971ed51b1e20187971ea9118635285330a461b1c17e87fb0fa24a5494584608fa31a9436382fd0ff615f41a683550fa21ddc28647fb8a66148c44c46c78a66148c3fd86c71133116c87584588d8f1b1c352804b05ea17240e1834d0afa22641068f4f033d22663fd857d0d8e1a9402582f50a660d341aa852308c23c8c3e847fb8d8e4c7c35246c78d4a17243fd86230c4217ac36390eb198e083444c938b0da9226635287fb0c461b1c663820d069a4a0c875853306aa148c29784db08b20b1c2be87d18772067a363c5330a461f442d2845b0d8e11823fdc6a50a4614bc3fd8f49237d1fee1a6835b0e221ddc16947d186be14cc1a685230cca117c36682228d4b1f440478005069a0d6c9ed8e2d1ec63d2417e84071ee61a9426884d325d60b4a3e8c005011e1f442be8005011e1f441a6835b1132389420087fb1c412266002808f0fa20d341ad840f08123d1c3fdcf4905fa1a9426884d3033e0edc16947d1a4f638a42048f5e8eb7163442642318462338a352c6110b4919263d08c0e800b021423180048c0f08bc5f14605a8124fd22c6c5330a464ef49dc845e8b1701bc119c23305fa1d5c29483c50352148c3bf853306c217548c284d10eba3e72119c74f0efa07247968f5a83931d3c3ad87531e6a447c7ab406f878a1dfc29983610a52148c0d4806f0b4a17547a4923d109a0bf40f78863230a0a6c2eb85f5083e12cc0e482331f3613447cc86dd0dfa234c3498455a5b60fdc76a4233a47a175c22a8059109a107c2d281ef116e22d4461869304660ec6313869b0c9108ce1f382331eee4ef43e842338a520f140d485230efe14cc1b085d5230a4f2402b92db07ee3b420e4d3eb1e12189c34d823327c101be7a5806f1eae072477a934d00f613a416d87fb09ba13cc7aa8f5b0bb20ec436e889a839307242ef805927ee3d541d888b50d26084416d83f727c63b141738f5a876318349f086a71ea24a5478a406f878a0f9c3bf877d0352174c07188630b564fc479a8ef527ee175c9a186a31ea9001603794091c5a38842d28f49109a0bf400285af0b6218143038e311c7219943888c62800b01bc710923d0bea38d429483c50352148c3bf853306c217548c28e3d10c6385417e84b30bae3d2414d94091c5a22642c583b11c521a942688e390ea61bf446988d500090ec644c806f1c4248f42fa8e350a520f140d485230efe14cc1b085d5230a38f44318e150bae1694a048e2d06be0d349e483b10b1a088c46088c327ca001634988b7000a397244cc1a900de38842ea88631c2a068c91e85f51c6a14a41e285230efe14cc1b091851c7a175c17e94091c5a4df471493c90b1a38c4462862711321b742688e38a6fb0bf4259923d0bae3d2414d86a509a238e43a986dd0dfa235445b860c8b1b48f42fa8e35109a107c2d281ef0baa5024716835f069a4f241d882231c624f949be406fa80a103c0d4806f08c61df43bf83c50b5617d471a85290a4614cc1b0918509af1e5c71e406fa80a102c207805308c638a2029c5d30b9e163c2d983bb06aa0d6c16c931100a601e403d806f1c1e38547188e391c0e177c9fb8e350c4e08d40e88e3d27f20c249f141d183461b74173858d09ae0742a02d409280a502e2318e2ca81306a42e48ddca80b10347b9940527f23e2c1fb9409269a4fdc3cb8f86a7ef1dfc2fa93f70d8a1a32a04d3f906aa0d6ca03d2e1062550161fb8ecea7c71df42fc93e291934d3446484e8a8074c547594ecf9d9e3cea9b3c02f24a1218e3bf877d078a4d9a322c8c310c619129bfc2fd09a64dfaa00d2b91a6b476c69a53ff8efa17ec3a15383881e038c78593f91e1a015445b91e71a6a12cc9c153f98efa1dbc79653838bc63a9c974c2c50251447e3be877b27f13cb62fc84f30e8534d62d9840f26791f4678e911f25d23dec7af81931d251846027835f069a4e0a081c5af0b623e449e48f7c81c71df43bd82c70eea34d2063c80302e902a62ef805904220b6c0de81a31e2a00bc2d993fd1e5a02a430880550e9e3cc4071935b1e3102a62d9802f077622dc8f393d1267a178c20f84b31d56012c162812b02061f4406380a91d0e4b7472853fd8b661df43bd82c70ba61c7c69a84b30e9e04cc9fdd1db27994fe61638d34a7ef1dfc1af83550bea064c12b8696a7074e0c30d8222a7eb175479093f51cd20ec407b8f72a7eb03c47905239a4721a526eec77f0efa0f146ee53f3883e1d2e023820d0e954a563659294a7e31dfc29983610a52148c7ad8f47078a46129a1c75b25b24d0a9f7c15d1d654fb62189270a7d73bf477a93c91e094fa60ad8ed0a7cf01641f152958efe1dec94a53778efe4dda9f2c77f0ef61a6434d8e31252b083c94a416780b20f143bf877d035248f42d585ad0ba6)) (q (ReplayFast.packedGroup 6 0x1df41b085290a4606a48c286c70b563e0475b85f50dba178c8d18f7a8c6b016c7af83c5000a1dfc29983610a52148c0d485d310c646140718f811dfa0d541ad8f3906160b845ff44319e96016c7af94091ee616cc3fd80050ef606a431a8e650c763ddc2188f0523ce22dc35a8f7d0ba6218c61f8bc51dfa18f440a46b5a6b63d2a31dc77f0ef64cea31ac0470386174c7be90eb1eee00149ed45dd9e3a1df41a684f327c61d0c7ac88d28b731d4c3b08f8127f23ce2230c77f0ef61aec33643cf8efe0d7c1aa868d01c217dc12b42f58e9e3c043ae87631e16447c77840658efe1dec62640618efe1dec2e7820f0ce9016e72e87fb000a016c7a582f51d5e13b40328f4d0bba4f641e78e5b21d63d44355860f116a49bc03092dd1d1501860308467232d0f3e02d82f51d5e13b47ab804b1cba3d2c3fd877b079e3c547918f51085a4d621e7c05b1cba03d47a542f59cba016c7a587fb0efe1dec17a8f5121d6173c33a8e5b041e03d478a42f5822a397402d8f4b0ff600143bf877d0ef606a431980651e9a17742d786ab0c1e22d44be8c31184630b4321842d1786396c10686d3079e49ec9428f5b05ea3bd21e7c0050a461dec29785d30376136c79a8f5685eb49bc3498ee50e622342032c05b1cba00140d485c91e961dfc3be897d0b5617ac7aa84651849016e72e87fb000a0bd41ea83cf0b920bd42dc805b0072397400284610c6a12cc09980e310ae3ce4937815d1c52010493481a11d9601947c046358efa1dec3b8871688c34f6c7be43cf85ea016c01c81151cba1fec00285230ef614bc23085d309b618d42ee83cf1efa12ec6298c350c76467a1e7d25123b60f3a31acf731f1210a425d8c3488c30bd42dc805b007239743fd83bd000a1dfc3be877b03521ad42308f73085230fc4c0897f24e230ec31a85ab10ae1a7c2eb86931f0e1f3494285f31e023e2c3968ee488c31ad417a8e5d0ff6118421486ab187511862ee82f50b72016c01c8e5d0ff60ef4002877f0efa1dec0d486ed11561184732869b08623c147bd8c3f130225fc42b91e70c6a16ac45b87cd0be64ae43918f808ddb1ad417a8e5d000a3c743568c2c8d6b1a6417a863300b600e472e87fb000a1b64455846107aa3dca230c5b90bba183c45b91e724a23c1473242f580b639743fd80050efe0d341aa877b03520bd47bb85cf0cea19b410786991e3a11847b985dd233e12ec7be80e3102d0bd602d8e5d0ff6001417a86b50dda3b4425d8c268ddb10ac61a811b157d1ad6002877d069a0d543bd85d30e2e038c3a787710d6a1f543768f3d1cda22ac7628f248ddb00143bf834d06aa1dec87586751caa083c7628e508d6b00143bf834d06aa1dec7c28f3b0cea083c96d42f580b6045472e87fb000a148c29784db05ea308c002876d0d6a1bb4617850318551db627e8c2318561bb623c8c248d6b1d3c00286b50e4a30a235ac5d3000a1dfc3bd86b521d619d410786ed1cf203d479846ed8efa18549ff87431e423c042f992b71f0d1ad67c2861500ad0bd625985dd0d6a467a02dce5d0ff6001469a932f1a6a4b0402d8e5d0ff6001417a83d58852308a1e7c5dd0d56446a17ac4ed05ea0f3c25980050dda1b1c16285cf07aa39b47c2820d1e4a1db445b88b523ce49bc09983d1000211f48cb46ed89da3b4417a84b3011e1bb479e8e311f0a1d84a0046ed800a43ac70186ed1cd13b467c890eb1ce90f3e2d985bd1f110bd6276804b07ce0bd476883cf05ea1724002852906aa0d6c2979325119e068427d8069061a30a40ca8bff24621cc476d4ed18ef610a461f878326f934d696084ed009639743fd8f7d1a6a3dcc2e482f50bc24f7c7bb8ed1086239944558f1d011e38a407592591d253b463bd93589a6b4b042768e5d1efa016c3fd8ed11eee34d478e935b279239929adc77b08624d663c18c3e9a6b12cc7688f770bba13b47be85bd00960014356860f116e479c99e8f0526b238a2376cd3526b5016e960804b1cba1fec002805b011e38a43768e65184610c47bb8f2301e23c729efc5c9000a1dfc3bd81a908c219b2376c4ed1cba3df42de87fb000a1dfc1af877d06aa1dec0d490eb1eee4f2478e86ed0b921e0c4cf85ab0be217ac77e82591ef608bc5f353db8ef646963c18c308ddb0ef43bd8f730bba1ab461389791862308c30786ed0c6e46929e4ce5d0ff600143bd820d1862308c3218bc282a708340a953599cca021c00993589e0b00d49f64ed1809600141a683550b9e3c8c3638f1d102f3b1479c44618efe1df43bd846080b74b040258e5d0ff61dfc1a683550ef64de4214842b00b6172417a881721d63c8c3368e551ca21aec73883b908ca4f1a40bc5c9000a1dfc3be81a91cda22ac792897d0b5617c42f58f05256e3e3a1e7c5c9079e43ac4558e3101ee3c921e7ce031cda3c8c07b8e5080b710ac21484ed000a4f2461383cf011e3b4472a8e751cd2380c3b0805b102e4ae2768d0eb1e7a38c40ad93151da14f2627680050ef61b1c16285cf1e6a3e429bcce5d26f14e2e2518897258d4df67a189810efe1df41aa835b035217242d585f10bda0c2c7858f9d05c23002960ce5d1d6e4b049bcc7fb000a308a960c42908563aec8758e429b5b4b046d65343987a1e8461f52db9d8a3c8293dd26f0d261dfc3be897d0b5617ec2f98ef51eaa238c34280a6a37f) (q (ReplayFast.packedGroup 6 0x502404b8035000a1dec02980e3234a3e22029d409000a0d541ad8ecf09ea093461491f31f161cc45ff402f812e00d402d80050efe16bc029802f1e8e3d549bb84630bea1a647108697045202a4124402f80a6025c017806908c6015471a406980b6023c712402f80a6025c01a805b000a00bc034813301c64f6c7b6413380b63cdc7b58005069a0d5446086c51d8a3c62034c6a9006900be0298097006a16bc002806901c604cc7cc86a9005e0eec2d7877b02ce3c240d185df00b2205445b88b523ce1a4c9fc93bf27a208446188f9b0de218dc3974167a69a0b6c1808f9b0bb61d4c36e860b116a4d1c39984dd09d104ce3bf85f50d2e1a34114869925c200149c180a980b20fb2034c053012e00d42d780550c0200141aa835b1e8201a442f88c906123b547848bff05c6059a034c5fd0bf23c249f38f9a80a7025c01a85af000a189c2ec8069026606fc05480531e2a386478883bb037a056c75f84f512f2093461488af0e563cc2029c09700d206fc09985d9006a1a6c2d780050ef6014c0de91e7186230b42c5802f27a2190c5e1827b0f4e30420dec5d90d3616bc002930280a700d42d780052606388401a85af000a479c7828e0300a622aa054c1bf0266176401a869b0b5e001418388b7116a479c34980a901c64b840de8e211c723c142f18e03041a382a0dec0e323ce00d42d78005037a19ec77a8f0b1e0a178c7268ea7041b083495e41bd806a19e48f383fb01c616bc00283e305ee0d840de42f79dea3a0c782807505ee39321fdc5af000a0d7c1aa822904c206f477a8f05005e39349f993d087c716bc78583e3045206f21f1cf571d423c1403a82f71ce90d863bd87830d0a312a054c0051c324b840548eee860f00d42d780050c161d3c88f8035000a0afc3ae8f9d102a46fc78542bf8e9e447c30086a4837f04cc01a805b1e8e3c64712802f0bb21a6c2d78005223622dc8f38f0527a2397c20f820d017904ce02d846300d7010433c800506be14a41aa931707f6022c77c8e8f04c201ac11a8cd3032a03345b64069812e01a4231809700d2176401a869b0b5e00140998e210c1e22d434981bf04934b8477a41bf845e06f2099c09700d200d42d78005118e04cc0df8e0313ce38e412491e7116e0942124c0050bc6382c02986c6837f001412888b723ce001401792ef27a104ce3bd8097006a1a6c13186010c660d341aa813318ca1e9c1dc8c1c8267098c75a4069806a19e42d7805b000a3d1c4638e5f04a222dc45a91e700d238949df84b3026612cc00289e71eda178c9748eb28267001479b815b1d8e04cc7b685e3280504ce27693ee80d300d42d780050b0e01a40368ee6806b016c01a8f6721d6397c94a8f190266389402080e7036b0fec7474133a1d6397c94a80f11e3100d6a0480351f0a43ac94a8e691e4203c4a054035806a015697093f6806b0d541ad8035252a3e3c3cb805727f213cc9d993e2806b06d402a80351e4a0afc8ed8248806b00d47c790eb264239c40788e34806b001412888b723ce0924099802f006a38c499f8e6c826709242d9800502660c1c0e181bf0b1e174c7c885e31d760b1442f8f3d27d2014a183c00500963aec08d8abc849300148d3863b004e4f4a0dac00506be0d540d48f511eaa3c542e788631dea09640da4055878a00143bf853306c214a429181a904920afc887825121d6173c7388863230a00d478482c31f364ff402a8f98857f001479485d9057d09261e2877f0a660d842948523035209247948f250b9e46143cb8f30849322d434983c50efe14cc1b085290a4606a41248f8f0b9e218c8c28f0908aa3e6a124c0050d4e30b445b91e70b660f14002877f06be14cc3be8361069a14a4291877b035209242fc918523fe174c0dd82231f224cfc718933d09663cd2124c6a7117220dc0f7835f06aa1dec97082590f2e3c341178be70f4e09ca04bc05b000a1dfc1af877d06aa1dec0d487fb1ebe0f1421880971eee173c336806123fe218c78e85f51dfa09647bd81b5845e2f6204bc43103de3d2c02d8f5f28123dcc2d983bb078a00143bf853306c214a429181a90c6618d47be85b9012e3dec313869b0bb206d445b88b51186479c3238f051cca083436989910f9a1b743778f8117ee06ec8c2409780b63d7ca048f730c6a3df42dc84311e9616cc002877f0bea025c34c86ad0d1e3c7410682491cca3bf49fd8f04812f10c402d8f5f0bea50247b980971e7218d47be85b91e9616cc002857f116e22d48f38f050bc6399475b820d07c6177c2ed8efd1f0201ec1838ecb02b6233c71443e39e72177479c8f731efa16e47a585b307761dec7c086dd084a4d3477e81a307c60b843e691dd0c6e303a212c35506b60c2c186807b2491025e02d8f5f28123dcc31a8f7d0b7210c40f78f4b0b6637fc002863d1dfa4d3403d82db06023e0436e85db012e3dec85e8f1d0d5a182c45a93470e66137488c40978bb61b742d983bb0c4e1a6c0da88b7116a1e743cd88c323ce22bc9a383b10c8e069400181a70e6610942178789012e04ca31ec05b1ebe50247b986351efa16e42188f4b0ff618f4a048f730b6600149e688b723ce3c14732820d1e3a1ab402f92dd1d2518f631e94091ee6177c2dc85b3000a3adc2f191e7116e182c0da869923a23dea31ed4091ee6177c0d185b307760f14002877f0a66) (ReplayFast.packedGroup 6 0x160a02ac003109a107c027861b008248f401a85fb1e920b1c2eb85a503de00143cb80571f3a1aa42d783b10eba3e0c3054041800648f401a85f1005e169402086111ee500d60178003247a169402a8611006a3dcc2f58777109a4f0c3114035806a00bc00185a500aa18447c08f49058e3df436e8efd053600142d88753279a22dc46a86fd09660bf202ac0031e920b1c13193bd00aa010402c884d083e016c0478003247a175c2d281ef000a226471c926d0f0616bc796805d9f06160202dc0031e920b1c01a8055008200bc91e83cb00b617fc119810300dd016e02c80050ef61b1461687a3186101560018e6b0eb5010601792eb1ee500d60018f49058e00bc91e85a50bda17cc01a93b9277a01547b98f851f0e213434e88c5092e010202ac0031e920b1c01a93bd0ede48f42f9805900063d24163805b00aa3e3c3c18f9880ab000c426800500aa016e002877b1861015635187a10f4a36c424b8dae80a71e946324035800648f42f985ed0bf200bc2d280050c223c747af8f7d1dfa3dcc7bd85b11e5d00be047802f000600d49dc93bd1c6203cc7364035806a00bc07b8f2521d603cc7284035805e38c470c90eb01ea380a017c475000648f42ea81a90c6600bc02d8055006a38b4355805d00a6389202ece1906be0d5443185f51c2a1b4c71a82590c0d014e00185a50c660d7c1a6805b044600141e185d5247a00bc02a80351c5a1aac2d78053012a175c1f3805f1c2a01749eb85f3045238f445884e51c1d017e0178035000648f42ea83c30efe1df494285fb09ae38d2029ce191c5a11d43bf835f0efa0d54703805f1c2a17f49428e250da638d412e8061046100d601a863300b6015423a92cd00d100d6319805b00aa11d401a86d300a64b340308c4680a7118c02940558006016c017923d0bae001430094090bd617c402a808f00b9018623384651d3d01767128e191c6a38543138465045e2334471405b88ea01663ad800280ab1acc34f8f210bd63ca2020c35f069a088c13d819e806b1aac34f8f86805f18cc23a8003247a00143ad802f281218142fa86d30d5630b2017c00305fa14cc3198475109a455c3ad802f01ee3aac0ab8ebe805f000c31984750eb600bc91e8005006a01042f886d301ee3c6479484650d3e3682020c35f06aa096447280f701da3a1a01ac0030a6618cc23a884d0b4a148c22f80b30eb648f42f586d907a60f3a017c63308ea000c91e85a5009e0f0c29985290a4606a4426845f01660bf427f84fd008200d42f9802e806b000c42685a50a66148c319847508be02cc17e8041069a13447a4835b22ae0b4c27e84ff0b1a48f402a85ed237e00d202ac003009e0f0c29481a9005f00bc2104041800648f47a483f309ea044c915403581ee3c8478c8eef00ba3ca2017d3510335000e01a92e1008200d4a048003005e001402a805b0d5616bc0308f151dea016405483f5045249347aa4061805e01040028003006a502402a805b0d564d9c8f388b7102a3bbc9c182c280b703dc790405580aa00d4a048003005e11d43fd80ed01e63a5c3a58e6880ab0104001802f08ea1fec002877f0d5616bc02a8ef5102a02a445a82290d264de42168e5b11561d2c2c78e8b0cf61a5c7aa4055800a000c020802f0d564d9c8f388b7102a00d4a0482f50afd0106001802f08ea1fec9bc80411ea210ac73680f71e4a1d2c0768e9a80834de401a9409078a000c01784750ff600143be81a921d6173c03080650c7647fc43185f5008210ac7348e711ca239342d98eac808306a401a85cf10c600bc23a87fb00c25024001805b000a3d3402a93f11e2a3bd40e48059096d00d601784750ff6016c0028f47006a3d9c875932f1cbd00d602d8f47005e11d43fd800507a9000e01784750ff6016c00281a900061724a048f471c4a00d47b3842900823dac6cb92cd00f501063bf877d0bd628cc2d5403580b650247a385c9005e11d43fd80050efe1df40d490eb08c2397c7b5842b146616ac2f687971edd000e02d80031c4a3d8c020806b1cbe021c02d80351ece01b49ee80e280d701ac04b40e3805e1aac02d85bf1e8d025e017805b1e8e3d8c0208f19262e3be429081b480f711a474740698db20f3a01ac05b1e8e00bc23a87fb000a43ac03080651cbe3c6434c911123ce22dc0738e8f006a1b8c1288f6a806b4f742df4003805e11d43fd8003006a118c7188e2121d601940348e030d3217642df406b805e11d43fd815280d30f1401784750ff61dfc3be81a921d6173c03285ab0d32175c2fa85bf1ce101561e2877f0efa06a47a88f550b9e17d42d54035800600bc23a87fb1f0a43ac0308e6901ea3c82001c463006a18cc1e2802f08ea1fec002877f0efa06a47168e351c4216bc35585f5077610a42d585d31c7201540349247116e22d48f3934724a20f4400180010c8a16240358e1507da08a4926406b8bea4d3403d82db07fa137427987331c7901a671685df1c2a01ec85e86d9187501563a987611c7a4fe470e4035805e1a7c2318e2d1c42176401a8e1900aa16fc7014055805e388421484750ff600143a58e0708d2365a01ac02f08c63884214869f0cf218cc23a87fb04c61b4c61d402f80b6025c017803500aa502c7b140558b92502471286c100a701ac7b54035805e025c02d80351ec6172402d81a10d821f447b74035805e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19bc1bf81c2817702ec26b41c38b3a271a099c01f011604cc00c858682670f1c1e1845b0a7a117205dc023131e11fc2478a6a8117008c4c7801f272e174a00fc023131e12441e2801900220f0c09980bb22ee4594045902d0806007a05dc023131e16e42d185951eca19d41f1801106fe16740e1862125a647c48ef877726ba0ee41cf842d0bc5007e51989af0022007c05d92ae826704cc31982330d9e16fc0f642338c6616742ca8621046608363b8939e83db26bc519863f148906f6057824881cf008c0de408d86be1602011c5790aee008a03dc40508224042011c57d00461dec030c019236e47640468982804715f409981970032007c2bb80db03da46dc011807b00c23dec2378e9280f704cc1e28f6b00f63d7a011c3c5004600641e18a7112ae1e84536850101ce28dc0a684b70b05023609983c50ece4ebc0468f7883db007c00c80db02660f1407381ed129e3e3451b41ed878a0f0c7748e271362387a0dac89b1ebe38942068f46826706d44c78f61078e0f0c0f684970a9e04cc22d86650d0507b621789810a42097c10681b5131e3d842d1859500220f0c00f85790aee02e41e78675137246dc05683c303da39b42148e5a8a43097c10681b5131e3d84008801f085e15e42bb80b90a420f3e13d83ce8a4324f42d18595078619d448489b90c8602bc73691b6885f06d42be898e841b0834217891b0a96097c531442f841a151c2a4825f12790836008801f041a285c48a80b9015a06d44c78a1b08fa07b21e7c019008646dc1a6835f057f000c10e425f836a263c2bb85791ec20064008801f0ef645cc8db80bf0696010c35f91e8846726044cf864312d9083611981b5079e097c10687ad14bd083600f8011017206d44c780190a0602245198f5d057e02143d3820d1f41097e1b58169131e12240e787f90ffa220c3d68a490a02140c5208a3d0236158c251825f11250f3e48d847d123d08ce00f8011017206d44c787a703da08360da898f1ec2083448d8a63015645cc4da420d836a263c7b080ad015e08ca0f6c57d1cc639942bc8577236d06d69a0857303361e943d585dd0aba08341e78f610022007c0b6839f017206d43bd81ed0a4217fc21791b70aaa3d742d389372336162454045a782da1dec290837f079e0f8c1cf85dd0aba3d8401185a723e24f3c14c857506c6228c44e81df12ea1fac1c9843112060dc41448169068510be1bf85731e9e147493087910c661dd452f8937139a1f7453641ed879e007c00880b91ec209ec33191e124c214740f641b587c615cc0da893d084a10bc502827b06fa0cac7a741ed8bba08347b0877b236e15540f686bb0b7107b61bf877b041a0f3c2b98f6100224e7c0f6827b25463d3c36c82c70ee6118a0f6c20d0ae63d842d1801f03da0d8c2908f4f0db20ae43b992928a4317741068f610032004436185208bc715d445088a323521fac3008dc70bc62492300c94924be27aa2f1cdc7023a23fc9e089108bbb0f3c248c48b092228ca215d04d085642d217cc37b05f108367b086bd079e177410685e31a3211d42ae87b307c6245450b852b143d17fe2d1859d0d2d178e3d987ab145517762d1859d0d2e174c7b086bd24c215541bf939f079e3c1c3ba83e308ea15743d5893714be14ac540442f885e298c49e89d30bb315742ead3a10c050f3e7b087a5079e267a2e9c7a5133d16fe07384d68b7300640088521810e1482106c7b3041916363d581b48a7b168c2ca853d0ce1162e2ad85748b13046c82a458391363b1a2c0c003043d054e4c781530f5e296c498811b099d15fe001835f069a09d410f41c984ea072229ec5570cdd14ae05682488a5314fc212452386f60fca290c4d712f9094624a825089db0a3490e44e5892a367226bc3c50786135c8b1840109b7102480944d7878a0f0c8ac810322e912e67ba811b087d12de09c8a6889674c244514463870a0f4c331852b252511861c291e888ab15d443d8f74886327c44d38603121910be29e853b14c510b62ad855f12ad10962ba887b1b8d0fee402857487f3154c26d43f5872a4e6a1f9c32b07710fb609d93c487cf04640b043e38a7e14ec48d43d9a352393a1eac9990f8226521e9c3850cc61e3a1e8c38521190f3e15986b88793418c8a084c087634dec09c922681a307840688e0086c311ec90d43078cc64982180d05320a2413c15381f50f150be6192928085eb0dec17a42f78aae362a17ac28d064a0b4a161c28d064a0e6c18442bf8236294a128c48314d5092608d93a6846724f48b98908837f15443bd83c7079206fa118c27523c108463d38a4c837f05b40df420d8f4a28ba0e4c39d24f106fe2b78536837b267c3d2898e836b1e9455041a38f5e1e9454d41678aae1e420a9ca7b0f5e29da099c54f2655040e2078f3281cf0064008808881c709dc9854097833e01be1bd93ce80db0334252406b815a21f2034c7fd110612fa032c99b00bf1e9c4bb405b89760f6202cc2f9097101562c785990ce1013e08e8119158501065f8811b156d00d62a89046805f1e9463340058eba1aa41fc400380063d241a6835b26fe00bc0018005247a00d42fd8f810efe0f0c3be85d5250a1e5c7bd40058082000c91e80350bf61dfc1e1877d0baa4a147a482c70bae0a6c02780050c360bf425980551f1e3e6c7cc85af0f060afc354860b253a) (ReplayFast.packedGroup 6 0x5c00e839f01b20e6c0078021035226a450789e903c209948ef836f0196022c845812b054241ea08fc02100860e6c00b839f02960e7400e80d9070e167c2d48745023e26a450689e904ca032c19083ad2129047e0d580cb02aa099408f89a482ab423c84c82e7210104b61cd839d13ae27540b5839f002e00840a58137025a201c320412d87360e744eb831705120dbc1c388390f960ab41d690ee823f210c4e440bf80860e741cd839f070e02fc08f89cf1402259c50783f313c5047e3d281550112010c1ce839b073e0e1c4e0895f1416277c1f989f6817f055404486eb00860e741cd839f070e0d148ef87910aae02fc4e08a0b13be27dc49481fb14ea295c14481e106de179443240bf8dd60554007801d00860d143c88557017e477c1ce839b073e0e1c0df8021001e04b42ae811f128e275410b89ee823f0dbc08f895112b2252c4a288fb10ca0a240f09090823f0dbc0b5811f124227745048a4f03c242fa08fc16b06de06a40f889d7140e243c0f088650162047c3fc82a3209d07c60b5836f03520a241f9890b13b2418c08f80b10ff2413c0f89050837f010c1ce839f134a25044d089bb120a416c83141558dd6055401a81bf13921eac4e041bf82aa010c1cd839d073e0e1c0df89fd12c628344f083f382d60a247a9880713f106fe3758035068a1eac37589f70dea417c53a415580860e741cd839f070e174c30d8155153a28044b38a0f13c60a240b58f5310821eac2ce860f09fa2a320aac39b073a0e7c3d081bf02d60fcc30d85a90b3e1d141c381ab002e00844fe89e105123d4c40387a50c1e13f40aa8a89027a1cc401b90ed045a43c21f9ca0d0de627a20f9c6970da907b626292fa837f258c3798946808707b41f980430c6a003c00e8607016e06fc319863703e61e844fe41f3835218ec0558cad03e6392231dc7a1126518de3bd8a01127202ac08c8e4283db010c3bd81ed0c6b010c1f980890ef6266c308c7a513150fce021877b13360ecc021834d07e50ece3d0899683db273c3d089c88087003c0d68017035e00740f6837f06c600ac02186330f2602fa0f6c611076625ac1bd8365001e0074480899b0a9602dc97b8943100623b4480854b12e2003c01081a9024a07b2308c1ad035e18441b1461b8c362a7450086f51505186e30d89f30de227f230dc6f30dee29f2308c00f002e007405b80428c1f2a444fb86f31525182e1cf837f239100b61be800f035a06a400e827b005a4b9a303c00f004204922cbc0cd1cfd02264b885030b2e16a4044871f0042003c09289011336003c00b8087130e25ec042924485db1cc417646018dd60aba044c00f0c02140c010812b12e214042818597001e4b9400b859f07fa02242be811d12f61816302860721ba103486946078806101c86a46059fa63f441ff8fd48c03140c010800f0256005c4f98a390112021449085ff02323e8405580ad13760acc52745ff801e007405b82b30dfd178e09b8ec08bbb003c01081af03520b441678711024d174e4e489a50de6273a176c28905d916fe23d90e88b733c3c9b993711f7e03c482545ab8b563f9c87a815d217116ae2d58fd502b6432a2d5c15902ae4022216c25d085a095a2d3c25d253e115a2d1c013001202e22cec13d06321ca41c888ac8b2b0a34902458d8a92046c0a983cd0ffe1ff443a8883086a146425f45898abe393a2c3c0ab239e1fb22c1d227030516061c187908a8f4d4c47043c98a8a047c1e4421982723e5a104c20904320d8a29ec7a30f623082290cc1d09af1e9c6324285a5ea1b7440893470e65084e109837f050912de2d2932108b9127e1c28e7302fe47a432b825e892301d4908448f8c5217d412f447f81f246740bc42c18abe0b042ba401180223832231c0112521115e0088d8c8863004470242cd80220b32217c01108ad10b60088f2a885300448ff43e38022208a1eac0110e750f3e0089350878f004498643c5802219421e1c011252d0c060089284858f004492a425f802216aa012c0110049094619392348423176c2d8911483f3011495841f791760c340eb41bf800606fc76f8e5103f23c920f9c2a91c8506fe00181f3037e3baa0f9c1f503e639b20dfc1f71c9106d60da86850cfa33a20dacce10cfe37620d1c58f0e85054e08d8174820b401c80584052011039e0738321063e307a073cbeb06462fe2020c04f0081018600881050085008e00692c8803f1eac3d98d708033220c43940118022007c0cf4011802206fc00f81988023006400880610112039c2be802281cf007c1088a1280c315e42be857700c1008e1e283c30369007e12880e7003e008c4c781a307aa477c15983e302a61fac451855d0ae90946073802304a2263a0e1c39b038508ce192923484030e7413a91d481cf039c011898f003e09ec1be85950022080419581c50ba6198c9cb92a28403007c13d837d00463d3a073c023131e163400f827b004600443319397273e118c1be92a3058e3d3a00fc01f120502ee1008574803f008c4c7801f08ea039c05d939707c608cc2ba88a30fd64bdc9c78425049210c442a89be846715744c741ed82320c020e1c32526d904ce1cc832e8177007c011849e811705ac1cc920a803f022c00f8a4500461ebc4c7401f803e022c011898f0176155c0d140bb803e022c09980bb0b4616541e383c308b2)) (q (ReplayFast.packedGroup 6 0x6421d8a3108f6290a21dc4890926296200cc4fd05f6191434c8683003212245309173123226cc32c914108a1006617d86a507760f041df8a3114961b1c2a08561006a02bc31986eb003210ea341c4fd05f61914341867b8cf6245a341c4fd05f61914244867b123119163698a5085f713f43228a3b05f6120453242fb89fa19142808a7f05f61ea453c42fb89fa19143529397032e256c491816b0d060bec53246458c8a19ec3228659133a221c401888510da19143529397056611444d686ab0dcd19662a286588c8b107c3528501126a245c35986e710d20c0c31d893b0f52191231dc3bb078218ea359c91709022472355c9c5092626b2352c06b14221a942408a188d4b01ac27e8a1d00d628441dd83c11226151408d86e70d9612fa17dc3c1077a0efc066856905f51946244856b0a920eec1e083bf02d202b4328406b8f5a01aa11cd25709c5022e38083c680d701ac0458a5d0a062944352891881171acc97f808b0a02140c11c87a70d5508e635c856f1cfa0d1437f86a5124e08e448e46ff94e6299411cc563090208e2045c6b3148e1e9c54f91731cfa272c1b28383126a02ac4ff831f0232021404581648dfb012441a4185830a120453746b38f622a5428186b288e321b4373423987820ef41df86e710ce21e444484710472138a377d2c52422163c00483e0830b25a40c28a6e8ddb0f7c1ee80092621061606681848dcf0eec1de808508251b4e2448a3a8d970c0c43446b38d6624ba362c3dd260e17443c646b5912e12fa359c6a514f101ae3d687a70d6a140c362806b0d661aac3d8892f22e6241a363ca43149645cc4d646c589121ae651d86a5122d1ace057826d00d6245c04286b28d6b291c244806b12691ace1dd83bd0202104c43587e6890f10cc00cc0190979090e1b5831f04861a8223dc48708f628d2355c93b0d4a2a12353c6f507911a961dd83c10d3f151408d80691efd1a6e3f58e228d1f0a3439e46838a961514542467b8a960eec1e0811b0ce301a4236466f8fd637e232cc3bb0782191a32ac19711f901ae1dd83bf1cf615240354185877a0efc2b49207030918d631a832e8ca34e1421a463590121f5c31a417982d60f041df851b101e200c0c280e902f10bee17d88948c8f046c25f464592324e5c49746438aca18d431ec891101e04ca31dc6f10a8612f231bc5690aca299a31ac3c1077a04e4271462b86f64a22314c3e303290e1e0f183470526087c1c380470049186e0568e4f019609ac416461183c609dc56c460f8caa0342305c3170636341a303c07511e112d625a8d331bce1bdc6fd45ff808a2624093444b88964c1a2eec665046113be0f0826509dd174e2e186208b53198c36a459f8656477c094459d869e472a29ec67d184914862908119023a2c52290cae90236343224fc53d0a41123e2e5862b01a1118e2da860c801f003c2474457801e127a217c00f1bb910a6007846287c7003c22b43d5801e10ba1e7c00f08510f1e00783e2878b003c1ea42c7801e0f3a142c00f078d097e00783c48397003c16340d1801e097a012c00f004901963aa828480bf018c998402da6aa1e4200ec68501a1003e007899b00be019400e802d03950a0e1c1871c81131314284406581120a0c13c80648507003c0e5c99b0f46264a044c1cb05060edc1da859d007a02244c987a9132d16760e5800f0b390a0e14181cb839609ec032459d8f4a1ebc54b41cb801e266c308827d076e0ed40cb80890f4227240e58dc3126502262ee808880cb003c032458b874a005a1f9c5570f2906e636b86290db100460dc801087671cdc14a830c870f09dc8e343778aaa0bce2e285c30f190546006800902a108861108f4908b90ba63da8c1c856b0e841ab82950859052e241814a8413000c10441538a8a054a02dc16d05d100e601c805a8207102c08142ad81864dca151c6bb23ad0a861be8f6884670e6c119408d869a0232147c659119505ee1ba817a84ff0e84179422f867a1b9a116c359051d085e18e8e3a83f70e5c47941f18b8609fa0d7c003056906b63d78c4e83571ebc6314187852a1ba200bc77b1bd1003e0078016829709940679356801f003c0a5819a82ab157c10b408786e2073a00bc00f13161ecc4bb400f8356061c0078a2703e21ea4511400f8afa06b43bd837f035e17fc0aa83af06c6003c00b808723b238fa0f8c5ff0ef6003c0d68017035e07c40fd819706fe15840aa8f07104e1b2c1d780871c7e0d8a0f8c5ff03e207ee0d5897683e30edc0aa41cb93c227e44b141bf815648220d5c1870f5a265a0d4c4b10891061e90b808882ab06b40d4837f043a00720a5c16d0ef6182a096c9db113d047e16b8775059d036625183c8817f155c859408b9dc61fca021c0ab02e50086241858a803b0074021839d12de09944b5401d80860e7c1cd801d00420d140d781a906560b4416780bf0e1a022c1ce838712d624fc4b7899b03c205ac2b58377026e497c87780cb039502fe00b91f8804316a4021839b0b3e1d14045839d073e0e1c0d580170042052c05f893f0ad625bc4cb8727026e43b4116822f030d02fe49f89970e4e04dc878408b80860e6c4b9401d803a0ecc0448611003b010c1cf893f017e010c1ce801d025a268200ec02100860e6c00b839f02960e7400e80d9011625ac06582651e4d022e08f8043073a) (ReplayFast.packedGroup 6 0x27e41e041d98f4232da089c497032e0df413d86650daa1b642f586430d2e146c31784a504461a6c403407d832e01f4089851b094a201c3f5889f08da140c655407d892e065c2a7807c82272dcc5d28b9b16ce0efc06780851df501f606f837d04f619940bb86d50db2053c2f58697258a0764047862f233201f42dc821f016a02cc94182fd022600920dac3bd158a06d429c8197073a152c25887a31bb236a41cc856b00da0334042848107ae201c13187eb0a461a8469741b5958a0ef40da853881ff021407f41b5832e037c07081b50962146c31e83292142129440387eb0f0e05640ae90871f8a194601192688c7b053c84381370f46357a158c2b10c7a0ef456282b11bf21fe40cb86430c8f46a403687a11bb5191613c86330056170c1be82a103c610f410086530be22e5c068877d00b1190e3d08bb28c7b1e846e543c18f4233aa158c3bd0c7a2b142a583c100de0ac40cb8d1717421a843fc91a900da36da158c63d077a2b141e08df90ff2065c8d482b100da310a243cebd00da3552158cdf90ffe21d41588b6711be2e92158c06f16fe37e43ff8875015a09e42a5837d0542078c0bb831517120a2415881b1043e2e9431988d68783152c1e08cdd032e2e8406584a5100e1fac350846d0f0e121c68b8dc1022a0df41f7832b0e22442a1e0cdf90ff246a40cb83c10c8505de1be81768c8737e43fc887916e611cc5d2463d8f46315a31dc1190236349231bc06f04f20df433281e30bba4aa436c458d83c209940ff423d815a12242c640e3874a05b4332838103c609dc11e80e316e2023405a83c71c2e169a31ac085222d15ee1c8813702364cca2adc085223914e63d187a11be5146e06580cd19c112f60c780fa89631e8c5d8417984ea05e2243c89f1bf2327221ac7ab18b1104e24a848b1b910fbe13d8522858304dc16043c193f201b467043bd877a31521dfcb6704ca2dca1dec7a518b50eee0e1937504650d0e1e7838685f74b7c3c54205801a12c20dfc335061d05e6195926a82ef09ec7ac406b8ba20f7200cc06b077a14fc1df83c1003208142ae8169112621fc209880302ee05e40df939714ba0eec30189cb060e0f4c2aa86eb097a29fa102c7ab077906fe00c8435077905e600c83bd02f21eac54f41798f4a0ef20bbc3bd0f6600640bc83bc803308141de83ef037e0bec3d287af1532104c401806b02d20efc1e083bd0a7e15744258dc714060dec195871100de27941cb801913a20dd40f0817710c20d0a00cc41310060ef40358dc714060dec00c827b1e9d0fbe03583bd0a7e05a41e083bf0aba224c43f83ee840b0814401841380d60ef429f816907820efc2ae851a840b0bec8ef806b077a08143d78a79272e294430189bd0c9a021c4fa43ef8236104a102c06b20c60ef429f816907760f041df855d0f5e224c43783ef13f60b746c586330aae081452c43ef85f64e5c03583bd0a7e0efc1e0855d02d2224c43f934b11460eec2ba84bd0dd60f4c1f792f713650fbe24583bc85f7121c03583bd0a7e05a41e083bf0aba1e941f78893145a1fe429c82fb143914e6035855527320f4450a860313550bee03583bd02d2046c17d44e18ef218640c380d0890f1ecc1de447b8e721cd4068447185120c64909443b8ae20b1c0ca43ef8f660fba21ac7ab0f5e2a52219c48b0ae9104e1dd83c10a7212fa1f7c7af14490ef600c898c840b122c219406b803224ac0358019125624742ad83bb07820efc3d587a50f5e24d449d892f23be0dfc9cb8923163a246423c8205097a1bac3c883d30f1e241c05e8633015e4e1c730857b1cad081600c820512550bee1dd83c1077e14e435a41bf8f4a2a120bcc7ab145101ae3d989128033006403581790caa190c493417982f215140b481bf07760f041df889310fe191a0dfc0190c6e01ac0cb80190ac62572035c179003201ac51083bb0782244c0b48545023612fc43f83c1077e158c449418584ea0be20bcc17900d6244c0bc8655073206fc0bc81850c6906fe0bc8019124d061600c8563124d05e60df817900320bec0c28a730c86065c4ad42fb80322a2c321819712c906168ef819705f6152c52589690732061217dc16900320eec1e083bd077e0bec4ae894d0ac60214424895510d2120420942fb80320f041df856b1092201c1cc8985065e299a0dfc17900d628a42818a1c82f305a403583c1077a0bec0bc85630e4a0fbc50e843b142a152c2708a2d11161fac0df87a9144906fe0358e7d22e621541b289ab037e27b21f7c17905f6065c1f787a10e4a158c1e083bd09c2223c448886d101e11c44b49397086a253424986e688e3158c1e083bd0e4a18f427043ef8e4a0f044a9839902720fba21ac13312c105e617d801900d629545108179032e25720bcc01900d6288451f856b073202140bc8a8f272e1ea4543417982d20eec1e083bd077e152c1bc884902f221a420942fb82d2152421a82fb02d215240cb843b803201ac510843587820ef41df85630e4a4d7a17dc019147e19444ae401989fa0bec00c847b086a294437388690606196448c443588f6006427e843b0dce21a4438892307760efc0568549086910ee00c8501087611c44428659127618ec49a447188f60064238447b80320bec27e8a31147610ec33d8a4a8877150435283bb07820efc2b080350c661bac243401985f6))) (q (q (ReplayFast.packedGroup 6 0x319a180c2a72769074e0e9830100c20d8a040c1d50101011e13a81e306fa011a1a1c6331d310c0614a81d506850ade37a8bae8493033c5aa42238aba14aa10ac53f04910196959806483d7427489980eb201102063a0830e80cb1ae4348405da6820df42b9805d03c605e413a839d05423d640cd816d0ae202043b78065087a07240f5817f832a1a2c440406590361962023c231008e087a02ed34106fa15cc02e817f0ec23d3c13d8065056e11ea032c05d05664d042b9837d0ec23d3c13d84e50942023c27f817f09ba11ec3b8876b0c3e1e443c785d70bde147c28e8215041e13ec041830104660b5474e881b024e0bbc35a802704463fcc81882e100c911ee3b0805d02fe1db416e870d0cae11ec3bc476d80ba0acc9a0857306fa1d847a7827b09ca128427f830182520c023b0d34109fe0174159832b0eea167c1e984e50ae61284180c08f044601047ea42238f5e4ec202ed34106fa15cc02e87770ec23d3a02ec4ff26820df42b9875b04f63d3c19587750ede088c047869903de15cc3b68499083e19940948301008202147eb8fdd1fb63f64108878300b91db604786d70db217d43329307257e1b4626d830081bb006c00680dd0875088e0dc84990cca1b4434b859103ce088c10f80b503891d9e95482228ec309ec3adc7af00a51d5613a81e306fa44b4118474b8b1e498a3a2c5930b36187a31bc189033516263d28cc283731b5c0dc86968abf1e945f343fb8abe0fec2c443018f4a30c20f5c39d06fa10f40e4863723a647440f583008c6f0e740f18f13087a005431b45cf8f5e2d72297c2230b9e0872040c52f01020d8a3a1c4cd0b711cf606780cb17511cee14481191dc11cd63d28d728e671e94684472f8f66338a22ac53f08a91cb639687c50f8e1efc6fe472b8f661caa396c72d0f821eec6ca472d9b221edc6c9472b8f4a1ebc6c947298f561ebc6c847239a8234fc1e68d3c8e3f147c454470b84e209a45f146ff8f5637aa373c3db016a11722c5c1e30b151b4e6b880ad1619011e02392a0844302d4110417582ea2c62365c16f2465028605080b300491ae60f382228d6b41c481980e521550a6627882990d2d182e35c860b0d6a351221ac43517591ae630586b88d8f339c0668b768d730c8c18f8cfa8d6b0c8467946b38d66341c6ca86f71b011ace95d8d090de2340234dc31d17f91a3e193868e8c170c74305445b851a0c4a050c0a1004904be22d812f08bd1a0e04780508577000c15d44dba2c6040c26d91588c530e94314462d848e4c4a14cc2991cb10f0e2c7871e851f18b414740a18786028232cc4fb0cab4b840c991d48893006c25684488c8f33642add1a900d914e60f1827704391416241848b1ad513e61e7857e886b1bdc3788b80884b10d412ec07d04ba08142b9819b07a6193413d86630566191c1bf839f07721dcc36c8475158a15742128bf2853b0dc4740425d856201f410291df0566121c2b9829d0c8e09743d78de50aba092212ecbe104ba02b43d78dc880b301640f283c704b104ae00a80090255104e8ef850486d31ebc62b42fb8f5e3792158c7ab0f5e37ca14ec2b1082637c2102c07d033e0da4102829d18321eb462c429d892e15448b986610f1a0a7438087710db21b3c1e3827c840b01f40cf8369040a45cc29c4205833e0da460c807d22e608141c6869b0ab5081617d86550a12196442a82050d060e3427c4655a42e195473d85490ffe1fa41c686350486343a32ac65515da2c5c18f838d10a618d2341cad718f20e34341467b89123e4a32cc7ad1681156e3d68dca8a3741b43cb907086d319ec2ad8659033e01f41c682b30a3632d41b48b3f01561ad490b8d2f0c970c7c08c864a8d5702ac742467b8f62156e6c2867b1b0a196403e82b30a362c2c03e819f0566322c05592171a060dbc08c81730ffe1fa42ad8d668cb3196435986ab0d6b1eb46f946b38cb201f40cf8551242e1aac6e48dd91a5e2cfc0568e7b0a921ffc43a88d70c6647a41c2851b071a090a355c7b10cb11a961c28ad28d37485c68b8b1f06d6090c08c831f0a8a0eac6e0884f0e161fac8c882fb02e51a0e2a482428cb336146b7819f00fa2c2c6bb86590cf71ea46c346598a9202b42a892171a06021c3ff887511ae18cc31f91e9070a322a308c3850cc618441e9465586d60d9c5764653823a0582323c53f0a762c7a321c6690cae034231ed3351a8514e65e5826d1831146e29c851a8c6f474c14c462f980e1c9c62c453984da09bc6c2451b991609c465a44b18b464a6a243c7af167d0f0665b87271905097612e8b3e877b416c6fc42fb85f602bc0568ad685f732740558b1e85631254744425d8f5e2cf203ec07d18b50816191831f1a6107963be923683a30814972407d8f4e01f200cc01903a1076600c87d2836b0794214407d983206d41de807d0562125c0cb8ac50226097432181d9113e191c3fc425d877a0ac40da807d04f2125c089839d032e2b141bc854b00de0f043fc8803235223b45ac848706523d641a3834905f61864047825d0daa1a241e383c507663b74011825300ee16e4151c8010299097615183d504ba48e418642fb8db218cc1ea82fa8783152c350889f18f10efe30386d6822709e41be866503c618dc36a86d9043e1a2c2e4862080fb0ef456282b1036a065c03e81130c86076444f87f92352) (ReplayFast.packedGroup 6 0x1bac32686a5070a14ec2b9827b02ee02cc12e8f4f08ea15643b985751bee2284451867911de1fac181858506a22b940f38cf886a3371c7618afc85771bdc7614299808e493c06382990e5d06d61c0816d07460c9c14691e504560b4472c870f05760f140da4299873e01f41f787a509162b342ac852917f5031e212802f07a215541e986eb0532156429d87ab161a36040b4811b27164e749638423018e221a14cc02f0f560f442aa853b18a2027c56540b382ee09ec2de864d07a214941c286630b521b6462e80b30bd60d44006829889430e04459444f84de3232213c32524fd0dbe19b81ce857f18ec576811d166507d60b484a302a6046c0fa42239d862c2202dc38103c60afc02d420b86ae0d2416941b5836a21720facc77097d079e18187eb0a76128c08d81532696109c25f41bd9a52477c69b4063a66a1c946a240478f66018c0238c1280c7018c02380bb8f5e30ea031c063008e120c619409d90aa3712031c063013a01bc023855d0f4a30fc8ef84a101762bac0f38d1481772afc1b78455186902763d580471879019635084511a29013e32c8ad4808f122c9a08063249e019404e804f008e477c1d2853b0aba1ebc105832b0a46098c05d419b853e05248f883290c590276027875a80cb013c02387a50f561ebc032855f1bbe088c1fd855523ee1f72027d3410336011c927806304f202f41d2853b0aba1eac2ec809d06fe0ee42ea806f0b3e113c0278575015e228c4388ac1008207d4372404f816206f46208bf1009e1f740fad05103ea413a2eacacb0a7617522ecc7a5159a14ec2ec419b808e493c031855d0f4a1eac2f2809d03362aca2f2c04715be32ec037852918fd174618b865288932b6c90a8215195d02763bd857102da155404e92610c9e11222dfc5cd0ba24e7a2c1c7af179d157e3d587af197114e646792a682ff000c0bf452f8f4a2c3a28bc573155a1ca2032c7ab00c913fe43c85be887304dc1c883c280b3078c29c93930a5e000c02c43fb8f561ebc5a140658f5e37f2031c06517b60fec21c848b0aba4d048ef80470a7601942ba806311461fac3088603156913963d287af19dd10e6032855e87f701943d58be485cb1eac3d78cec83731eac0dc406580ca4d0432b8065058314ec29f87ab1649027e24580ad023608540a985170a2a1ffc3fe8875110610e404f84c082ab04dc18e8582813f18cc34840658f5e0194023809f19422c8c0a58dba813f4d0403282c105ca027c1fd84a1072e2fbc0f0836f18020a240aa8abe8943011c5e2447982fa493a1fdd34105820b9404f91df00ca0ca41fd8b53029204a4047857309324afc2d543fba57e0fea172c04700ca1eac6518b25029636f2160c06502eb1e9461f415582d2179497b40bb817a15cc2508575114622943f587e9242a040405d906502ba05d2032d34100ca1d6c023855d0f5e0a040aa839f0356477c291848b04172b2462781bd0a5231ea0aac065008e4d043ad83970f5e0554272828123e2302c1608b5c82ab1eac3d78cb902aa2ed206ec1c3025102ee05d8634813f1c3417282dd06560374315406580ca011c55984ef158101962459341013e01948ef855d04164d0402391df0335082e2ae8603037a1fac45184791881066e05682151791037614286c90e721de204fc0dd0916011c3d2809f0aba15d445187eb0c0618da06ec4ff00c9027e59884ef15bd01963d580650d6a122c2ae87a5268215cc0cd839f01ba1ae404e809f042a2cbc2778adc813f37542778cb0813b0dfc3bd8571073e05b425388550aaa47a43c885370c9e107404e809f053e082a35ccde309de32ea35ac0af015a2b7223cc55d08f215d232bc65726311a46375939e8cb31a8463a4657a3be2c7231bcab30f4a02b40a98cb28c570dfc38682dd0c9a148c195834f23f50486090812300490f9e19083e68c232b3c2fbc15318d9018e05680af159d0066031801885970dc439d42bb85960aea12ec04704b917a62da81b687270e6c31542ed87260bb22eec72d125916f63268610884b011c21245a784ea49aa01cc5bd007100662f3801885db04ec1764587874a169a2bfc3750b0d13c629f857486db0db41b58b268787046499941bd8a7606f21c3c7a5199d0d0e3d58ccc83cf0dd422a41d38f5e34120e0c11b1a0105fe0f181d2827f00ac1a1939281671b6436a86170bc2079c34b405d87861de2023d3410ae60174032813f008e17a40cd86650afe1774059839d04ea078c1be816d01c6035c1b183870381011e927934100ca04fc150805d0ae205fc278804682ff0e7421e817f039117a6150839d087a07242fb88812356066a032c06500ba0acc017451d9bbe1a1467641b98f4a33c2032c13f0372019402e857309321b54278c663005f1eac01744218e7a33940668b7483734d0413d813f80ba06aa032c05d26820df427888470a3a4a8403285eb24ba04fa032d34100ba13c4423851d0ae60df431b92a101be15c424c8193084217cc0dc806487e317a41f845d797f2371c56544f189e217ac02e86970a57164431044f1811e147427880e10a561af432f8663001e16e495f82410da114ae2b9851d01c2126436c41e783ce39020ecc0ad20cd03261cd81e4818b032406281d884472c746e78b43044637aa0d5c7ab035514769a0827b01c111ee23d87c10f6e319223dcc630f76)) (q (ReplayFast.packedGroup 6 0x14141b483c91076228c0cd8515059613c424a8c0a835712f40d541ad835a12f69a084ff004112c606684bd24cd00862588dc70fd6228c29f87a50042312a28fc0cd0196339228cc27723a9017696290410b36017228bc7af159114461a3938083830704286c119023a2c22282c7af17c511263d78bf683a711240e944e58c321392224c4490a2d0af62a982bc85f70dec17d417586ae05d2127c555049d129e2b485468907123430d447b8a8a3dc215dc543057510ee35d8644886705b42c54425a72e16fc1ee441b8b961c62133c8651c8e099a02ac05522250fee29a84a687a709b45e341f784da2aca0cec4c5038d011e99b8620805f007c1e98047053607dc2b9802f00de0672017c02f07a71d6c1e981aa85ef0dd48e793888573008c90e4097a3321a32023c01f008e0a6c0fb8573012e011c17b875a8563147c8c942158ee20b520f3c26d179d048e99b8e10808f007c023802f9d2200ba090c1e71e25011e09080470ab20a6c0fb812304ea157c1fd853f0fda1fac45184f1004212549b141238ae61774219801e82434d0423d801f008e21543bd837b053607dc1d283b902da155c3c982b30f2218cc15c836303be106c2ac83fb0abe10ec055826f042a313a023d341024214149a08121008e4e5c0174121803e0ac423d8123053607dc0b6857101aa035c09085730a1903ee05580fa82431dec090842482470a6c0fb83a50ae6048a21dc3fb0afe157a20dc49509064d8a091d1ab0aae1dec2b8816d09d6143420d8425024610ea283c5930b1e1d32282c4ff00f9139630b86c30d92115631880d0873f1b5436b83438c2e097a172c6970bd61b620fbc14b249d06e60fb82c28297052c17281b90f5e3302172c1b90296007c17282f709c906e60a583430372007c9cb85888373007c9cb81b9272e0e7c3d28ae318de14fc3f687eb11460084673438786ea120c22a434382961ecc65e801f06860bdc1c344b38b363e52211c7ab1a0d052e21184b302961414159801e829712cc21187af1a3e2bc40a58c7a8a0b1ebc3d28d3889671ecc21184b309fe108c27c44ffa72e007a27cc7a517f512ce00f84b305661cca259cc7119fe052c573448b8d36307a031c0630c79112639585570891108e245842306f6007c25885571cfa362c1fd44b18f4a2b32211c01f09620e0c2ab8e7d0892108a258c7b3091614ba211c423003d129e29991e28917122c00f814b094e1e940a585730eb600bc6d6839f17a5129e1c182b305ee39f42af448b803e1eac3d7848b0706155c15987931cfa362c65c863308270994209448b8f4a312a243c71103690e7e1cf83ee8893362c39544258aae1092219c3830845109638a8639094e071c8f744239cfa145a209c1e10afd0f4e6c58557003d0abe19082ae87a34024805840b20090eae1a39222872f01e40a6410982124a1a1b3c58f23a2346a0bdc55502f50d8608d85451ded088e2b1822284330e64392821886a3078439281fa813f027c907425d85da04ec12e40658326486436b405382320584029806485f70c9414693370c3a3c0c2f6823285bb159c27f426786ea099a029c0530fe10b0600a80091dfd0af622e845f07b6106c012429990664ad20d3c4a30d4d06960d281a7108909fe28c8fb884b739bc3cb8e76849f0904268878c819318641e3405984f604fc0f1839d06fa016406484b10b7609fc34584f8841f186432f86d883eb1c1c14240bb81764b120f4d307111a1b620dec28523d102c62a4863f0162180c2658360805b0a3416b4017806a15842e5837f0aa21dec1ce827503c60a8409f8017005a065c15c842d0962490c3aa417b870a1e5431c8ad882eb0af456c40bb8922027e2fa92e104b5019612786a080a714443ef401f803e014c05d401f8f66007a027c64d0531007e029801f0a7e4c6458e8b0523be0b0200fc0650ab2493c029804f02ea1cd400f8b050c9a215414c8c871ada34fc228813b0e62027c3fc417580a6011c2b98175082606f41cf83ef00de1e9466f8ca5029636fa0bac053264d013e0328573033e014c9938175157e014c2b9817b009e1fe441f8bef05da3002027d1df06fe013c13d83d30eea3d3a0bdd1df02520dfc0298177065247c405e8f0704c62f6c1cb8bef02322f1405581e102f5079e0f4802480cb014c0238c36809f019402741bd8f4a2c9a059c31f06ce0eaa029c7b300a64d0204fc8892369014e02380b300a606f40f387af23be027c56485590a76122c2ba84b30891027e29d8487013e0bea0f3c53b0562157c1fd855903ce180a0dec0b300a6493c3d784250ab20e7c29d81f50e9e06f4195870d05ba148c10782d5022a122c2ba88a30fd6133c56441bd8ab22b24245853b013e14a40de41f5884a156429d848b0aea228445187eb06060fec35081f506a2215437f43518f5634da029c7af0166014a127c119049d0bae09d81391709088e09d8731236902ce059822326820bac2b98047082505ee0bd905285d7011c03e85590f4a2b343d2848b0a7615d445187eb0c062f4a14cc3830e1a0b74193828d23f5097617585d08447011c01785730446215428342238f56157429d848b0aea228c3f585d683cf1fac4518432818f0e6c8fa40b3818e14ec14c83d30d4a193437580b30aba09742828575114614ec1118ae703ce3402111c3030fd6371c11140b387a6) (q (ReplayFast.packedGroup 6 0x109a053c0a70a4a0772053c531014e1bdc5a283711eea1fe48d4806d1bc5029e59c8def0a6212d42a586a10ff246a43d386b3032e029c1cc89851ba914c629a85310d6514d63d38d3a8a63348469d87851a5612d457981971eea029c294c55b0ff114960cb84b48a1b0b9c84144138156087a1b4c41306d102be1dd80af0a8d105e20b82ca89671dc436743c18e4a0f020f2c1e50966319a27fd20d241d136e3d187a91771130e08c811d16721e8459d41a38b26068a260c53f064213fa0ddc54b037512ce3c081e518a21bdc5fc44b189664b42057c0af015614a224ec77b0335122e3d08d72838307042868ae683ff2fdc08c81fe88eb1aa4351903c88d712341dd9054889b45148a584032011110686a815921f50fe6916868287e7046c2a943bb815a02bc55943b18cce183a1aed0350d5e40aa1accac11882310c60a834189461a7a166c2cd091506fe22d81be805b0e04016433f85ae0a34199410989a60422157cbf902322b2a081c4071ca501ee15784db020601ea184cfd11faa102c7eb42f788824bb2167cc1306363002166c32306363032162c2cf023e0cca15cc7a7176d0ade33e8ce485330bf424e8298855f136c157840d07fe4082157d015080e456a14cd19507be20d41f942738b1e4ce212dc32124b5087e1b5864a83ff2fdc08e8b3683fb15442c041ef99aa09a46b441c58c1230a20ddc3992735060e2b5839916b6060a0bcc31f023a0ec20b8c39b06520dec14683bb05724db20b7c375234207fa09fc101233a05ca092c33f0fb503fe1ca80cb053222f2054c0a9217643dc0ae8fea815302a48678157201902a60ad81591fb1029e15b81dc812f480404b4091827204ec5c54071892e1b62030c0ff06960e741dc80ff005618cc1ae816f06960e7411483a702e207bc09f9393043e02d497989e700c20b34038807300ea02440c2817903760b140548ea51d523ac40538821106e09cc34c86ad24e63ae2054c2c513ce028c01586330152113409286d9005618cc292834b0f2a063c0ab8ed7000a3b320c7c6330a4a0d2c3ca8e2b000a38da092c5eb1c5d02a601586330a6a149422c86c1005618cc29a852508b211d429883f902da02a408d8abd010a1f3a054cc41180a2d5c6138085096102469c980b5005618cc1ae834b043e05bc298822925ae3d240e2812507f216b4020802b1d4a3aa475c8e090d5a0244054417182e205b406d80ff26de045a07fc27504f21da48ec824704ea03fc1ce824b031e07f41a5835900e20b042ca85070e8e1c4470841fda46a05b40b791b303fa0d2c1ac86fa83fb096c0fe80ab02da2a8c55c8ed9158907f60b68b47177e3b645e5418f81fe09d41a5835923b20b0427e93a881ff09e413a824706b205c40b6839d01fe1da48de830881ff09e413a8769049609e40b6816f2366098c04781fd02da05bc8d982af018614f433e8b55180603fc0c78ebc855f05b45fb8c0b16ba0c5c2f141fd9da638cc0ad8f3e834b0d741a5802b0c664f2a083c35b00060b3a063c5c70b9a1b62062c74b1c9500ee1cc816b06ea151408d84510ff21ffc3fe91a9034a20ac41d888300da129432084c30982041c01d826301d612e40638d56807702ac1ba82f703fa0d042e0803b018a206415781b683ab0a3417c839b064a1d0418581d50501007e00f846a896b007c25a4573803e3a8a2afc01f136d157600f8db88ab3007c3e44557803e35322aac01f1af9154e00f8d268a8f007c64f453f803e2fd229dc01f179914be00f8c608a53007c5904519803e2bba28bc01f158d145600f8c388a0b007c61544ff803e317a27cc01f188913c61ba804288a7114c58184f10f4e2bda229c4f108a62bda278cafb003e2bfc40484f888a7114c3d88c0a88a71a6457d8c0b1012114c27f8af688a7007c57f917315a2214400f838d15fe114c18f87ad09e22b9227fc01f15fe13e60cb806d154d13c690b8b00897b0354214447d8f6235920d6c1ad1622120458d41ad891211f4589419b833606b2017c6330cbe00ac01740538642014a24ac80d0ad623d223ccb930f462e4222bcd890f463612227c77d0efe0342224c449156602bc55f444981564e9221ac55108ad108e1a292e2856f0adc5be86f117050ade37982b682ff05fc2278d908827007c6cf43c99fee44cc079905c870f03b484a4369803e306a174cff7225e103489941fb83d603bc07b8fba83cb079462986f317e1079637886f517f5077621a8bb883a71cdc0c341ad835a1e9c3d18d90835b37f43d88d9483571e843d68c208337066c3dc82e8833731943e18c2082ff09c41368cb880bb4b142f7805c8297007c0ee40d982d60dcc14491fd006d00f600f803c819f19fc3428de080b707840fd401183c60e0402d8011043900be0f183a103ca0f1c13b81e30742079428c81d502fe0f3c10f40218d8e033c0658baa803f1ecc010802f0336074c00f402f805e1ecc00f8021033615740d680d90826052c2de81ab27320da41e483871a01104e23c819b00421ecc5bc41ab833600840d543c9833600843d98cfe86d3066c01087b315cd06b63d9842283571ecc638419b805e008422484ff01b300bc27c80218f5e12f401087b31839008601084bd01b2007c159858281b300841bf801f0aae1e4437587930c6606ac8ef8479097a145c0d685cf0fda104c06c87fd0fd6) (ReplayFast.packedGroup 6 0x15b40b08131280e13ea0bcc505043645cc9cb81971786308c0bc8b50843714143fc91a9032e2e7c28281330485043e3fc91a90a0a087c10d810f003e065c75e8b9e842f065c5cf410f8436087c1448abd06e20a6c3fe883b0a0a30bc18c8471042e14840878da6842f30bc10d821f0a0a1ff441d87f5157a046416582170dd600d4121c4fd1b55086e10f87fd10762af410d8c2f0de60b2a10dc781043e14143fc883f0a020bb403e420d832e2e62103c0ad236107be59a8206810330443d38081186105a63328070810300f404082b302d207bc01e83a7041905a655e87b1071a00f40b48497043505a655e803d0f620e340b48661043736948e185450f5a30bc90b82431a2105a655e83a7043608140b4801f0a1105a62b18169007a15443d88c971b4a11442a284a30ff2224c3d684150f1a30bc22f84590e124d3a10dc03d0a0207ba040c08103df1eb461741a982f215ac1cc8c2f007a06a410d88550f52099c0f78abd053a32420f7c41f002e45cc66a8e4f100e1fac0f7426798e645cc5fb421b835205e4617821b04ce1e8420f839902fa326466b837d1e0e368c55e831500b23a04036821f06723c6a133c56b1c9e202c3ec84730f42368a10dcc2f04361e846d9421b8f5230ba0f7c087157906a601e8179185e1eb43d4936b190a45cc6b441798a0a05e4403813309fa30a20bcc7eb0c062af2040c01f074e08340d487b1010207bc2808b9d02f236a20f7c01f08fa3692040cabd242e007c0cb8521025207bc6b48cfd1aca358c2a080870ffa220c10d8ccb010202f42be846a8103065c90b8cfd232210d421986eb050e105c7618c09043e359c18a81490101086e00f8197242e33f404387fd11061ffc3f480ad0a8235a4133821b190a030c8c886eb082e3b0c10f829f1acd07be00f87b11b4a007c55e8c3b0a82485c5fb831f032e0e3412191c303de09868c892250865097668590631b3106a690b801f0351083690b801f0352304455e91af003e0e343d88bcf2386104a0d4cbf70f6233f20a6c11b213e3dd2087c6010069022e962859b0b32022a027c3dd260e14f200fc03d009e007c3ba8034803f013c00f803d242e0cb2057c309015e435420890d6815f103c20690e08117484400980150351013e01e857d029a00f48b992170a06023c0278197021e0834319808b015e04a42928521047b02141e8408b807a013c8b9814d017a043c90b8503025208341fc86330aa2065c047808b0c2e1dc43b586c9050a1e4414b83490b0e4a9405783c8841b00f404584b324950536045866107e61b3a087c03d0a06022c087404f807a140c02784250331043e1ee9307212e492a027c199003e00f4281850122e6485c9cb814f017a04a40278bef186a30dc12e8c00809f01040278051169a04ec5ac4051827204dc603404f885642e200fc01f0a06013c094820d0cb6193c00f82ff0cc2198c0288503078a013c04582610db602f42809307011e08f48f883af0afa01e403d93d50a4213ba03cd345061e0c2c03c810f02990986028826104f20662130c05104c10bfe028820d0c9e198c3308f6504c347c40cc4051803e140c2a8820d0cb6193c1e286630cc2013c04583a3025202f402886171eca223414283f90ee21ddc14b8edd07661e4472283490b0d01461068661003e013c2818129032e198c0458051254a09f436b844b011e010405e90c320a2430428c8fcc80a3149c00f808b00a215f436b4051841a013c331922d003e198405e850302520e8c2b785510cb6193c1e2808b2756023c983805104c20bfc123819484c30d241d183ab097a0982293c01f041a1984331804f0a06065c11ec6330479149605e90531f9e43348638519881e4f5211ec08f017a04a4057804120a63f3c04293d4815f02bc5f78ab717e208f45f640af863e304455d8bc1182619ec60b401f841a196c32783c50cc61984027808b033e477c05780bd0252007c277d0590f2e415a106c20d08ab154401e420da4c2067c045820d0afa1b3a106c20d09de067a1f9c6170c32022c05f8e7d0e020d2422a408b811600f200fc01f07e61462045c08b0d7613be3b8924a8117140c241850122e6485c04580bf249604a435f8fef09de14849ea80bd011e3e8482880f720a913be281808b017e492c98384830a49022e04584ef0d7e15848b9827c89df120c2808fef0116140c8b986d90cc24c1c2928bd918462f0c2778c248a4b023c03d44838afa00f21ded39f2496067a045c70901150bc62808204851f0bf49c8421f843e34f42ab828f1aa62be40cb8b8705e20ef464083750906353c9cb85351a91120e57c83bd190202ac10f8d3d0aae065c1788b8704de3a146a543bd843e34f42ab828f1aa6065c5c3856b15f245cc1598d4f1a92005c2418cc4851f2be410f8d3d0aae14fc662828f1902227c3fc91a9032e27e45c3428f8a7e33142ab821f1a7a14945c389f9077a1e8c4038d491a9e1fac2a784970cca09ec12286d500e2028c2f581170562149c14786968a7f14fc3d18d4e8a7f1e846a8821f1a7a155c0378cf523721fe48d48197170e01b46a54525832e155a10fc5250aae1eb46a8921719ea2be410f8c8122e61ec46a7421f84da02ac1c6821e8a7b1c2492545359d02352a292c7a71aa512d627e83de884f14843c38d12831b4b640c641b9851a0e6c0dc41dd86f6))))) (q (q (q (ReplayFast.packedGroup 6 0x42b481a80e520e5097e81b90af01ca41d212ec4750d461aa485880e520ed092612e82491691097606580cd17b90216042803a80b71cc402d41fb86f6048c2e286210d92158413941eb83f607ac1c38ff683530f240d4932c84b701ec0c986d684971e9c3d68dbf003e36f20a1c2ef028641fc82442439f9a3f540778fb0847b1eb45e8421f8f2e40ba10dcbe504d6318a10bd305241d083608d8d80841319fc15b41d58bfa17c403d4121824200ea0e8cc1d0646318a057c03b015e23c430241cb8f22135428492170251070e1f4803a83634e5c297402f83c6197c01780d50859064601d80850202120427c4179874a483427f80bb05b23c7a087c6770082079486840658cba019412f4025804a00ea031c74702f2018c13683c117a104161d2881b251d019622784aa804b009403281970665027e80d916901ee44ea032c02502960cc2023c6a1023210fa012c025007a065c1664025811e043c08280470322019401281b080cb035c032402581ae027c07b81a91e7200940328120813f035c70e900901ea3e94012812124320f42012c0d501ae0e940b6804925f646b40128655095a12a4257809f0b8e07420d4c0f701e241920bcd15501ee403a087c497007904160828571008e043c16c858f01ae486413c8333059a023c125827702da00f424b84fd0d9e139c33092c3047a169491d81c705aa07947a1410f820a15c413c8333059a023c023803d092e048404f84fd03121b242e392e50342012415884fa820b09e4047804701ae484419982cd007a153c24b8121013e142436484d10f1a040e0d58c1f0f4e319a04fc1050206043c8a54047808e027c0cb850a813f0b3402381790176023c199809f092e142a0bcc047074a09dc04782cd066602147dd850b0ade125c0ca90091386054405b8142808f011c13c82cd008e023c13c8333007a125c0bc8085201105e6240814798921eb460a414381da03a47d24121889a4b5480284072285027e0fd81b0808f011c1998331032e052a023c3a523564a3c0f18349011e011c24b8085029613047fb8f0706d1011e1d291ab251e078c1a48357011e050c0a38121013e05e40cb80470c1606a2023ce7d038601ec02384fd04e5070e2d29390836344cc7fb8407226106a62dc81fb00920ba20bcc08f010a052c26081fb1fed05ce06392e480f701ec01d4161879a00ea087c411080e4532040c4c50e3d00ee0408505032e14140b08179021e06a48ef803b056613f40d8403b957a00ec087850502c215843198173039606a48ef8c2f02f2070c6399397010e323a0e5c37501564bdc2c6850f07b220a20e1c7a9192d06a60b0817900762af429084cf09e206a412e417382c205e401d8abd02e6148427881c303530acc649906318e505ce0b08179021e2af48ef8173038604640d48d0a838700ec2828abd099e13c46688017191d06c66178abd073206a46858d9b030b046412d417382c2477c6178179021e00ec55e9397056605cc1cc818502321ea46884185957a13c4639825b192905ce27e850482c300ec2828abd030a30bc0b083712372418c08c83211b4e05cc05184f119320df40e18cd7073a09d40f18231022e08740d88209050e0aac41e87f709fa085a0e1c03b157a05848dc90631b4e061461783210232043c282839524b6090a0b0c1791a2605840c2c1790076141455e81850a06109a0c2c03b157a0dc48dc811902e606140558c98830b00ec55e91b90d42368c289810f06fa061410f81771eb236cc13a867d19ae12142534185957a00ec08c86a10a1e4f04087417982f2043c0c283990ad614142a88d8b185e00d4383856100762af40e1811b08a2054c10c8155043e072c9cb82b30762075464a41cb8a0a15446c58c2f27aa45cc3d48c2c838714142a88d8b185e00ec55e81cb1b32180c64991730385072e28285511b1630bc9cb81c38f5236920c2c179021e00ec55e8185048a028c0e1846d1bf2227c6cc8c930f4636941f7827b0cca108a0e1cc2f0f4206166d3803b157a3dd419d84511932046c0c2821f066e14142b58ebd10121f5c1118dab02aa14046174185830a335c17c826304f636cc3408da282f3141442a8503185e1e84618410f8a0a00ec55e810f173e11b45cc8503185e043c3d08b9e821f00ec55e810f16f621545cc811b08a22d9415984cf1729043e01d8abd06e21a8408c854902e62e5415980ab16c900ee282820d0a0a05e42a8810f1b1630bc3fc91a90c821ea4098803b1d7a087a01dc5050aa2362c61780350e0e215437585610c660dfc55e82db0586070c2fd82850c86369401d8c96821f043c5f641799862058428287f92352072c0bc420d832e2d420bcc07d0a021412087c7f9235208340bc810f026601f2087c505032e05e4087821a82f305e410687fd11061fe48d48505157a00d40cb91df0dd6099c5cd847b1731099e0998c28842f141455e8dab07ce04e410b421b973a1e8c5cf420d8a0a14040bccc2f0a0a065c08781790f522e720bcc10f0a521ea46d0410f8a0a05e427e810f0f0201f428287f92352072e0cb813316a105e60bc810f0f0201f408787fd11061fe48d48505057604cc10641798a0a140408781618f4230ba087c10f0ffa1fd40bc8c31053614142908561006a007c32d93050e3a30bc14a86e106421424282837f0ac2154432781cb0736) (ReplayFast.packedGroup 6 0x3dc18c917a83f7409c17f903083eb07d40fe41f397d609c41368bf722e62ef20f3cfef00f506460c88d7483c3305c1348bde83af1c2c13541bb837609bc1388bc08377079c60e41b9983a19f460a41b18e4a1cc4606419182c235aa0b8c01f02d71e9c629413d982e09c4627412d83261b5207fc05f05ce4d2207cc00925c9032e81c9189066e460202dc7a3171900de2b484a3027a070c11c8036807f115c3d88296803b032c01f819101f2007424b808f076e13f4280805b032e4e5c13d827904c6021406f8fbf1f760e440968fc701fe1d7c597412d8c4a3f243ac81f281ff021406f8fbf07221d7c6ea8d591bc615ac2bd403f832203e400e850100b600fc9cb827b04f2098c07f8085025a2bcc3d08af4825b04b463f8cc301560f42096cefb0f4231f207fc191003a125c04783b7076a13f4280939704f609e414682c104e60a3c0fd81b910be01ea07cc01d272e01f402d82630302202c3f480ff0146021407c40ff803a06440cb805b272e01f409c80ff029e125c0d89085208a03cc0478fb281ff00749cb807d00b6060440387eb007e09ec13c816b025a4dbc0dc80fe825b05ac00e939700fa016c0c088090fea201c3f58139007e064424b819704f609e406f9085208a03cc0af8fb3022a12dc096416b803a4e5c03e805b0302201c3f5803f0322125c0cb827b04f2008c06c88e524d238fc0b5853319920e4c07f416b803a064424b803f272e09ec05391ed021204b60ee80ff956e2ef444f8bfa81b3008c9b782a280b7016c065c191032e09e4124405b803a06440cb939704f6098c02d807d0a0213f45ab80cb16d61e845b440cb81fe2ac45d58545072223aa02dc03f0322065c5a5827904f600749cb8191032e037c06584dd06f60cac02d936f01b206e40eb8b4d04ce4bc409d908716921a145aa40d9829e008c95584ec80b709e413d801d272e06440cb80df019604b426e826301b2053c02d80ab208a04ec5a6405b954a2aac02d8aa6825b09ec0c88197168d03661bd801d0322125c0cb854f04f609e41cd828d02e20fec1ea845e8197098c07f80d8814f169491f90eb23d900fe1db8191032e09e406f816b003a4e5c053807d019600fc13d827903762f945e8812d159506ee13c827b003a06440cb816b04924e5c053807d0196125c0dd822f17ba0c840f0422f825a0c8456081e1872242720ddc56507b22eea053c0cb007e0a6c00e8191032e4e5c13c84fd0cee04a406f808f014e1bcc12481ba814f064400e808f032e09e49cb803f01be0a6c27e81290cee05ac053851f03773f1c83e815d214506c60c88197036105ae0c88197007e032c07fc7a116bd03665bb8b6b17720d445d540cb803a06440cb939716c20a6c01f801d04f6064424b9275032e4e5c13c80df0042032c03e84fd0cee04a404780851f6a3f1c1548fb08197032c0c0403f803a4e5c0c88197007e140403e8b61079209ec00e9397032200fc280807d117a032e40387eb159a04642788bd2807f032c0dd816b03c206440cb80ff169a0e3c144803f0322065c55140cb837605ac0f0801d0322140407f939700fa032c09680d9157105ae0c8850101fe05ac00e939700fa159413c8bd508722ad20b5c191032e09e45a440ff8322065c13c80ff169203fc00e9397032214041e4807c81ff0644194839b03760dcc00e93970a0201f424b827904c6078411d816b072a032c19780ff100e202c11b86791ea620c41ea86cf045e1d94472808f010a3bca11dc1910376065c1318aa303c2152c05593890ff220bc11d8b54837700749cb81910a0201f40cb827b04f22acc0dd8b470a960fd20ddc1bb16c50f661ca813907862aca0d8c27901bd06460d8827b04c6145c29d80ab113e1ffc3f48190836306c400ec03d032e09ec00e83bb017a09e406f8249010a023c7cf43cd811e0ec47d4401d98660f3413d8263178a145400e819716a50f3613c8ae104f200f40cb8b6f079a191c3fc43cd84f609e463580ab079a091466f43d186ea032c07c847f0fc6143c1ec43cda72e09e41e684510c0613c466d8855197d0f369cb827b04f231ac0438c6910aa17da1e4c133100e1fac13d827917ce2ad444f8bba83e731245e8801d17c901be195827b0a460d3c387806f06fa052c28185790afa0a3c0f983c9079a1b5c1e88703001e0fa6047807a87a30cac1be814b0a060a3c280857d05a61de4047879f0be60f3e1fe807a879b1dc43b5861705a608ac1e7810d1c250f261a784230db217fc3b882d283e705a433291990c2e07ca16dc68905b50f16268807a838b31640e28c5687830ecc5af40198c4e00621b7c36f13090ece1748b5c84d730741358bd68077103c01d43b1891200ea1c8c48100750e3623b803a870f124c01d4369881a00ea19dc40b00750ce6204803a866f101c01d4325880a00ea18cc40300750c26200803a85ff0ffc01d42ef87d600ea176c41100750ba6304803a831b177c0c641b9864a06e214cc383053103fe13280fe81b30e4406c4175868e05d2083c34d020d07f60fe814a85bf485c0a542db889e10c2165c7a11af10ade3d687a71ba10aae3d687a71bc50a7618f831b17d10a5e3d38df48507008c38d426784ce0a0c84482df21490a0e170850c84cf1c84849425fa3d20a0c3c6425d840a498403e4227844e094418583470ecd039612e825f0d3a)) (q (ReplayFast.packedGroup 6 0x140460f403783c60e8c0b68363006e127a017c37903c60e8c1438347051a0a545f5809f0dee00bc14540a7957605b43bd855108660e1435b8beb20c61ffc43a80a702ea1e52053c1e302da1dec35b866b014d028604d803d00ea06ec5e08abb023611443ff87fd10ea1fd40508c210aa2007c05a80e7010a059205ac3831d2247a4053cc130c66081c60a40a181362f0455d803d004a000413187a1183e02845f5868f040a023c04280ba814301d422887fd110600f415d82f0813709b404d81bb0f5a2f4400f8248813709c4012816d0002098c04d828d0d6e10cc01b84d6813700f4012827100ea026c5648bf7063e027c1308c64813f1e0424f409ba2e608ec8b9809b0f4e2fea04dc36b063e021425c403787460d343be8036811b132c1034075804a00040b6826300ea00f40468c1718421dec55d809b03c645cc21986b702f619ac60e81f30cd2304c1b882b5039e030c3fc8c1503720b7204dc1bb1782215400f80e703e604640428095887e13c2046c07504da023404a8bd3003e08f204ac08d007a01d48b98c530a0601d401e808d22e61eb4633408d84e200f403a81bb027a31948d787ad036501d63c08dad00ea140c3d38c16811304a408740758f4e307c031c781035500de017808c804b00942af92a503ae45cc13487a717cd009601281110abe4a940eb9173035500962af8001254a2aec2b781d70746098c0128195006e304c33281690eee3bb43b58226806f157c95281d722e630845eb8df90ff221e42398c14804b157c0eb8085254a2aec8b98c2106f204c40128037182619bc3f940378abe00049528abb03ae45cc6108379029a057c0f08119090e2faa012d2a503ae19942af8497000204c40a28141029a078437382bd085202540504011854a4392000c263011e029c0088085004a0004031803703524024101900506760bfc80592cf200d00de03a83b1006d01d6199832d05be004404280a7182601d41b684b9157d00de047802500220ccc0318263006e0ccc19682df010a058480981e9093d01d6199806302e204f2032c3b1072230ca031c06300ca052c1964065804a004404280a7011e40241d883910ab9018e04780250002004404280a704c6140c19981a920120e1c1d88c3b09fa018c802825b0c0e0bfc8034063818e4d9201bc037027900962be8024806f007c0b58c16804b1264008c19f014e023c131854f004a06ec0eb81e30022188c24e83330afa04140d480b5033205b42b7817907c601ec22292fb0d960222008c57d004a06ec0eb81e3014e023c1318105033203541d280d702f2004405a81e306ce018c01b401183520044196406390b641a48ea403780f6140c9724025811e098c24b8001006e064c0128501077d00960478497000200dc03a826301c64a9405383330352025401280da806f038c04784970002153c0538263025a18cc32e8661005600dc1998063035215b4120844721d601942cd84fd0e2e07e404f82d503c900de2818501040a098c04780e3254a125c00080c9025a029c04d81a9048200dc12d409b811e0004131863300564a94053832d0eee1b5c04d825516e20d940978c1717fa0fb455d412f84da05c40fb83ed177d04b624b8263025a0ccc3bb86d8825b038c952812d004a0662096c263092e1b6401bc08f092e00040718263014e06a40968501029e2d3c10280c30a0600dc04282eb1fc100de13683d3179200dc5df412d998e1404952849701ae140c0fc91ad015e1dc416a81c104da07dc08c8bbc81c7098c053808f092e038c19681a90cca08840468001025a06642b780852012401c70d832505fe402c80281ed2639038e24b826302d24f0c2f580e30c420ccc0f840e384c6125c9e181690bd6023c0008501041e081409781cd275a038a0e6c501040a021404784970002029c47381cd02762ff20e6c7771fc104be0428679014e09a49d680e317aa04ec0b187f111de1612071c25505b5029e0f5826501c6023c2b981eb04ca125c00082cd03ce0c5413192a504ce03242c982911c220d2c2bb80a681930e7c06481cc814f125c053852d083204bc30b86190ed6034637480d0825f14cc296849704b6071c03840a78a9e029c09742678ee21c0c0e6412f85aa0b440fc834d025d09960eb82cd0ae6140410280850752023c13180bb982a02ec1c881c30afa407a0f5c2cf076202141d482cd03ce15cc18a808f0a06236c60b81610afa404a071c573059a0ea40428bfd03ce0b7c610808f04c6125c28081690cca4f0c00082050dc604ec0f588e701c6053a0f5cfdf1fd60b843b8876b0f06410a0f3c29d17fa0c5c5f541cd84b61b5c06383c68367318c1388c1e800306cc08282630b72099c00086d70db2140412081e68003098c0828267003e000407780850eee1dc43b581eb206240cc1d48c210f0640b435d821e8367098c135400184c600040f580851f7e0e449e3400184c600043bb8266800302147e08279269a09cc2ef81050d32098c2dc8267065a1d3c14d86d921d63ed423185b5116e22d440986930bd206cc0008265039909e60428fc11f7e0c947de42739f6e03bc7f9410583ae06ec0f1819904c60e940828195104a15bc135c14b0ae60cb40f5426786660b340f542498f4e2f4a11dc7a7159908e63d68c62846f407417f9028845f45ac8be83192065027e131809f03f6) (q (ReplayFast.packedGroup 6 0xda47fd40339ff20cdc89a4029810a03ac13280290906067c0199023205a4c7c1c3808104da09c43bb87710ed6097417e931d201a0b5481f805709be3fc402482a71fd60ac422f8bf702a2106430b84e0810300a42418033033e02041de829109a2043a040c48301d600a40cf80331c6204d40548049263a020413092fa8153120c81683910052067c019931f1f5a03a407a8fc3200203b498e825b0556065c1db9239015103b69218197055503ae0148483033e00cc816921f111a06e402484d104e23eb41de83b101ea400400e81f68067120c0148033204640b41929034806700cc176833722fd00ce8c3833922ed00a6241803300520444096403380524864009939504e617bc16c83cb026a120c133826d09ce096c01986230a6e03ac22e85b9083a007404285a10b2208f412f81f681d704d4133939504e600a4241803309ce14dc2f7826d0c46486400482d925c20f2c076919901d6007410781c9013103ae90c85ef09064e54136813504ce09cc014803309ce14dc07680eb05560e44042902c81db004c295841c81d7002400982b3016d00ce71883691eed00a60758033042e050407680ff25c244ac09a83f7060a442402b805f103e204c11a827309ce096c0ab92fb05fa439c8399121247600a42d6858f036e483c14d812a846b0fdc88480f909a6055c87340ff81fe03b6019814122da4c6c87f8287006645b490c939504b61e7a075c033028208d48b685ef05b2429c076849b0d9a03ac89c428782ae436211ac6ef050e0024907858f04b60f7210bcf851ea2171c21740ed81da45920a0c033202e40d407fc5c7272a4864004825b25c900ce07f90170282096c376814104b60bf47f885b509ea3fac279805709ce09b413984dd1c6204d497d8fad25c200cc7fa805f103e204c0db829b046a40fc9878216846b1d4c15a414189d23fd424180f9205a09c4268903f09223f0c1fb83051fde3fac02b903d05ce1d4c11a84691ab2050467240ff85da0b2c07f848301f2134c871815707ee441a07fc2ed09ba13cc27a80570906441c0ab92e121c644a43ab84d901fe1b748c640f9a4224b142c780f885970bb4241916485870b0c192833b21a50b0e86f82ff21ad05ee0bd8fd485570aac1658d7a857b023c0429028846f023c11b8483049b093481482ed22f908de8c1808f20760cdc241918a845f08bc11b8369066e458215dc33508b60cca15ccc890f4e32a215bc26b04ca080a15ac6dd01fd03463b8861901a10aa686b82ed1fa10a96073833502e90a2e14590e085470c9487e429d9fce3f8c19d8fe8827b40e409e901a8517437418490d480230c04008418d8b66063204cc0b7017a026414542979ac21ec46a24295840e21bc43b91a910060dba079c3870722311a078c0f3052a41bc0789030852b03dc07a8fae81e7418489f80f3200506f696187ee807b06f401e41bb837600f2148d1eb007906be0d7803c8397072c01e428fa3da00f2145d23f00790a268c7803c850f12d401e404f809e00f2038c0710079005e00b803c806b00d401e427b8ac200f213cd173007909ce2b6803c84e3140c01e426d8a0200f2135c54d007909a62b7803c832f065c01e42678af200f2132c54f007909862bb803c84b713f401e419d833a465212ac25504b640cc19d903a84b700ec1b4918a84ab45c480e82ed22d5093619283392065092e3bd86771c5a38e4705875d098614c2124c00306b61ddc3b882d0847b0ec4994423b82720bac3d38b8c844f43ec8808309220905360a68478844300f42be876b079d085639b8edc841f0b9436a420d85fe3f92104c0851f51024604283870201016e09d805b012107e626d8bb50f422eda043cd750aaa45cc6bf83850aa20acc8f48d6d0c662c2410388771006021c68082df03f107ee04283d683f31ea46c041f7856e122c6b841f3841214720f8cec908361b620dec383037907ae3b5808f061a0c2c03b80ae83c3092c6b541d78776326c0558b1a80b3016415041bd8aa206f20c1c139030507362a2811b0946158c09c8133100e202418187f50fae12fc0af831909c506be2a684d3098a134499140a789d2029a0cfc19f035d06ee2a784c883730e1c1d88c3a83670584833416982d240ba0d8c1b1226d033e8169031205e1e0c06740218f42008207fc5e701fd019e03383f0835f06bc8b2416982d2459a0d8cffd063244f20d7d177063240b20d1c3911bc1067e0cf82ff066e405a0cfd15d06d2408a0c2c33f066905ee7eb83251fa505d60bd817506d20cec805417ba28a402401d915082eb4014176914682e344141b490fc82d30c641b4917880a704e42b2818502320c841f38053067a1fcc3a88f1682c71ddc10a414d8f620ae20a5c319220105068208fef044a4702082c10522f640c418c9168827b0cec01d9030825f068c0d0412da30e0da481a4111867600ec816410fa60a4b4a082c10522be0cdc80d410586d207ea071c1b10c5d035655d831b1571032659d8119017734b408d8af4816b083458640a78586093411940a1810a058a04fd151228a0c248a5409b8dbe3732030c275073a078c1be843d0b76018492191c7043a06bc891407588ca119c85040638ace033483c806c806f0664017c03d00ea009400082630136028455d811b014e308423687fd1076220c017803707022fac15d8063040a) (ReplayFast.packedGroup 6 0x43547ea831921b905c63c185b70d62156437c88d511ed050e15182268283070c04283910906407a001c37d04ea078c10e8003046218cc1ce89a30b4d016e09c805a812f09942fa809681cb039407a4135890600b207fc0ff026a452c176914c826b0ce419b915081cb03942d5815702ba0cdc879412f89be045e7f483251fcd039607a80ff0b5605647f483251fc900b601683e501ca13d4002802b021203d40a482fd033207740204031a0421d3c30688b71026499401880ff0eea409a06dc0db24860f7a06dd2432536036c8ca81ba81cb001401683f700560f9417e850901ca20d408480e9008203d6042817a81d30c9c16a40e5805a0f9400283f70796003402480230d2a065c102808501ca070c1ac40e59f4e407c0748fbc81430014284402b805a0f940028267005605440a78509106a4654972819704ba0fdc08483bd0262141c3bc83150141038e126918b20760cdc8c140a1846e028404287f10fea05ec44480e30e6235043d38d5c81c7046c11184528057001401683e504da13dc27a802b022e4b2c8ca92e5103603d42dc801d23a208dc07280e2822f065c0c480f586660b340a140ed88864c1a015c005005a0bf415b86fd0406111498a8241077a00ac13680ed07ca00a407a84eb034a066400e8085031d03d61ad834d05ae021412540ed832e040a015c005262a098402492e50b2623a410186fd05fa053c284816d032e4bec283835b069a00ac3bc40eb8ef6040a071cc630e4e302a063c2c3051500b692983f700f500ae162832c800f001c716833b1c41001e17683691e99001612d808f000a120c0638197005a01ec00383b7075e00ac0298079872e053c14991f2805700140168483011e031c00383b702ea007412d819704e2056c0ac80eb1fae135407a400784b6001c0478483000a00b403d80c7032e09c4076802a80a70a740b8803b05da43ea015c07b044a021403e829d010a04e4075902b070e2d72003c08f018e09ec319802b010a001a015c271011e031c016825b0906001403d84e900560edc1d780350e0a1c4c13d800f04c21dec0cb84c70922123c2fc825501c60c2c2ce80788057023c2418005005a01ec06380350e0a1c4c13d800f0c6609841bf825b04d6072c42a877b04e21b5c01584c70922123c2fc8255010a16e41218447055e06e43ab902a805b031c2418005011e09c412d8623003a00b4029803506fe4b4c1dc812f0bde0e6c071822e80a700b406382710c4600740cb825b09060014047807d00a618840d085ef045e04843ac80e318ce2d7c56582f90ac61e6409c83c317f1014e04785c30b8a00a49ca8121020a1d7c08b402d84b6120c002808f062a014c1bb85c30b8a00a49ca81050f06120c12d807d018e065c138802d010a1d440c18bb880a7031c1388483000a023c12d862126c206840ea822f00a608cc071412d841a3f8a029c483018e09c4311801d0c4217ac0479361000a0684117859b04b609ac02980f103e204143a881352786168c0f7812c826b023c9b7881d025b0abc05740f1a72e0c1c05e405384b609c406383ad0c42120c00281a1010a188c00e85eb0daa065c13580f109624e5c1838111186e2fbc55f8c3d16a60dc402940f18662023c2f581d50c460074078828306260d5c45392990e8503c601a81d50c261a1c10080df0b71031e1388135018e120c002808f04e2096c07884e903aa04849698621020a0ddc2e1875f0052045e3c18c6681e309c40638483000a023c12d80f10242039c1668199074604bc91a40f1818e096c9ca40c7890609c40478005025a0a92016c005011e09c412d807b025e08ba002c4d1011e09c4016848304c2065c0428141018e03c41db800501eb40ac81c900b07220e1c3af8dde800b096c04784d3005a120c0cb82610282031c07883b701ea02142688035098a09c408b80f31c5240c471381c70009045e0dc910d20620016002802881eb0f6c01181b90b5503c6047802d090609840cb8141018e096c042827101e20f6c0248023037203d40758fe681e3023c016848304c2065c0a080c7010a134401a827101e20904014818f0302045c7164181898a09ac29b81ed2405045e0028e3881e3023c016848304c2065c0a080c704b60214268803500fa09c415680f1022e03d40758005078200a40c08809221a1fd40ce80a1069a0c541aa83b881eb40ac7ff80f51f55031e00e86d9018e1b5c3198241005616e492183e1033a1df41e380de828300b40cb82610906134401a808f04e2188c2e3928d003a16642f585f10daa09042dc814107b6133421d8674828318cc015921f033a0d7c94c80de8257007436b40bf866e0ce4882402d89061344047827104d600b40958855049e0ef405f8791066a039c10981a880e309f4038402d84e200b409ac335025b2154081411187760f32016c271035e00b412d84d102220ef4095c2710205044604780e7048202140a1849101ff40248038325201500b612d84d309a2023c13886230b8e18840d085990bd617c407f884d243e012401681af01ce040c1de86c9035100b619a8333030a215498092fd005a0eac33a80230daa471413e40ff84e2188c268809f817e040a040c081013d03b67f786d6806700cc0d840eb838a04e41e040a989be407a040c08105fe0cec8a64081a28e0c948a1405788aa0bca019c03305fe)))) (q (q (ReplayFast.packedGroup 6 0x1dc40039241009601a41d480330d9208fc38f81d309c901a60a08c148097009c02185f10ee2004472583bd093d010e072826d004e4e5400d876b0ee2001c00882710086085418588e9068e059c24f82650c2e0d0c8cc84e080870394013808f0ed61dc4003801104e20d3c1a283a102ce010c474849f004e1dac003826501ca185c1a1919901a1010e0c387450e3e199436492a50065006e04780e504da009c9ca876b0ee20044138820500d2010c02281990252049c42e801b021602dc1c0800105a24a2c019404384da009c9ca80e501b21dac00882050242056c11784df000e11749d187972049009e072826d04e2009c03d817507ee014c0ac815b014e1e7c9084027804e039413691cd005a012a013c26d239a0394138808102b2031c3cf80e50102056446780c6800f099c2418083015e001c0418093008609b401384e901ca1d3c039817502b606e404590131fe60634815408b804e024c136801101ca13a4021817504aa0b8c18793b6800f001c136802704e202b40b68269011502be0498043004e03941368271062217e411081750f3e056c0ac80a6815b007c049804304da009c008904109d20c3c102813b04760812041c26d010501be037803e800f120c013809304da010c0729395239a05d4003815b1c51024e1fb802681074e540134073804e09b48e6404384da009c07280db239a120c029402781ca009c2418043011e0362021c083002209b40218093015a08143b580e504e204e40398b5700720d043d38ab0815b024c041876b004e039413880ad00e602bc42e8128812700441368205012602be041801101ca120c3b5808f024208bc0ad84df021a407a049c1390086020c3b587710906009c07282710a220a24049885d0252023c034409384e22d5c0b0809280e701cc26f914302b2434a039d14902b2436a034c0c9045d010e008826d040a0394013848301061dc403480af0ed600441368271027601cc0218455003e1e4401c81b90a221c8c22040af81ca0564047812080e704ec13480b910ba0e8c1878129032a01cc04780ae81731c8c6a08d3f1a8e2bdc25185410ce1010e0908f45008501a6041876b0ee2009c0088271015a04e41758b571552144408d828900d22e4a056c01104da0812034c13916ae2aa45c784a30a8611b40b0806881271e9c5d1404b8096089a041c0e50906020403d802704e2024c0418226812701ec025808382b23d14063404b818a050c87c4043a196431c17f90c8807309c416f8128804f0394008826d04e2120c0138039024201ec3b8876b020a08bc025804302f6057480984bb0f2e05a49d183bd005205ac3c18d82808700441c880430371012e01180c080870ec40f0403984da1944013c08f002209b4102818b031205f4241813101ca09c4090807b0ee21dac0828039022a03043cf85ff0252009c025815105be06d4128828d03aa0b441b2808503b6057c11487f30fd6020c1c881ad00860ae2041c083203e3efc7d481c305de024c06993bb0fc100e6072807b0ed608bc3b881050dba0484008874f01e60a6c0b181070416045c0ae811d2026237446c9221007209b408881511386035405c80ad079904462508cc7022104761388391035a046c1d88db4822f0394090801104da02bc0a2817b021b0ec416740f381ca0484008826d04e20104057814503cd03960478051002209b41028271079605041ac40dd822e3f9205fc0bf22060bb4880406f82720532028c26d04e203e2008c26d04e201bc07c80dd011e0044241805100a5037603780db84da4e52028c08f0022120c1388051006a0b7c3b8817502b2056c09480a78b5601767e8833b1fad0146028801d032e09b403e805b04da01bc13880a700b901be028801d011e00440cb848304da09c4037807b0ee21dac01a822f00fa032406c80dd00b5036606c90fb02963f9a06cc12d066e0da487c40c9824216ac06480d902ba04b2064c15b019101be028801d011e00440cb848304da09c417e806f0ee24c7c0b180350b5601f41c8807901b204e41c38ba681b342dc19b8fca80df09c417e808f0022120c07284d902524a1c1bd8e9480a3023c008848304e201bc02880e500f604a426c82fd26b90146037826d00a241043bc930f24210146047806f04da13a40088197090641040ba8053061e095402882e3169901be13693950ee200d43b5808f0022065c241826d04e201bc06c931d009216e400480da81b304a403e822f0242021406480411f95032626f81591fa501be3b880350ed6099c130808f032e120c1d382710e9e0a6c1bd852326ba09241a78353073a172417e82d3024608ac019822f020a043403781270dba14dc30f922902e21664014866d088e16e2062c33b05fe440a03cc38703fd00461368011032e1942008c48304da09c40cb8023029e03041cd80c900f201ec3b882f504da120c0cb80c9029e0e6c03c807b0ee200d403e8105024209c401180c101b203cc0dc85e1018a020c01480110f060602079c197019209b40a7839b04e2008c0608483003a3d641a391f300f601040f540d9832e0324136814f0736120c079801d1eb205dc1a380d923e60a3c22e807b0a5a10641ea861701a103ce0cb826d04e2008c0608483008202140798fd4819309b40118271263a04d205dc0bb0536047406441819a5a2bd40e68b8282f7) (ReplayFast.packedGroup 6 0x120c012802d00f605d49a284f3007b0ccc1d182ba804b007c3a7804f004a17bc310805702050096025808f003e003c3a7804f0042120c0908333066a0e8c0a4829f1dda116c39f85ed007a040a00fc04f00420094029827904fa001400f8279011e2b2c5e88c51010a02ac08d8fa3008a3f32029c0010206013e0cb80218332013c00080df000e120c0478391004202147df404f8906007406f845501e2023c2dc403f800e311a01dc007007e452c01d9152807f01d401f914e80371ea400d4045808a4e3405b4011870e0e446ef400f8096014c3ac87a1009e016c18e8321181e120c12d8455272e00d4078806b001e33e4572802919ed003e13d865b006a120c0088707001e17b42f7808f045d003e241812b0be6003c11b405b862a00741cd82f907720dfc1908bfa80a7014c3d4831d1815014e3d48052809f013c02540538096013c0cb8b5d15920c845fb82f904c60a341bd83150f421d8c3a78c6505f61dec13d88550c66313c08d854500a62f8c1508bcf058202ac228853902de1fe40ef91a9072619040ad8e2a80a708a44fc8281100e0acc3f584cf1875013e3a782cd0f521d3c0e8874f01ce1d3c02780518e820044081404f851a120c12d84dd063a0c8c3ac83150356305c74880110532304c02881610be217bc15e916b224e0e340274051862a08dc27a9368809f3b9497c8066809b0b3419980fe80970004050404789ea053a021c001268500e61de82910135006e3d88c1e800f012c241804304b600e4133804704f2013400386c503ae02f400d9066809b010c04280470072096c0258e911cfa0d9402687ad160e12e46ba404d86460c8467f4047809a00e60cb8038808700e40cb804b040a013c58380471aea010c0d3827919fe32240fe84510dd60d82027c7ad0095011e025874f0f5a0214155827910aa322467f83210232025201ccb550072012c3a780a08073120c042803908aa09e40cc939701e2001c0eb808f1f5100e60cc808504b60e642b58039009600743d08dd7023615140aa805105f2013c190804680a31e846ad404f8f42348a01cc04b155600e4027848304b62ca422a827903324e5c0788425000e2c6c0eb81b28073012c2418b2b0e4a086401c8b290f421eb433c826b16622c1c095939704f203c401a8615000e075c28d404f8f422cc2026c04b0e9e0aaa025c0011891010e3d08d7a80430084210403f88d2426a01dc46508de427201cc399092a04ca018c389237500a61d8816103b1009e065802706720c948184027a04e0bb48bd40238002043c74881bc80371eb40c8401183ea0a42003c3b11865000624180070eea1dbc3bb826d0e9e000434c8011003613a40478255004600c401c802700a600fc176803b0052449201fc21f06761e5c80c403984da3fbc00d40318b6616c409e82ed22d100a62ed860d24fa017a011c0070eee0044011808f010a4052011c26d0022120c00387770036023c3b7825500460da47f78797206d008e00387770906023c042902a8037001c3bb801109060fa2008c483000e1dbc13887770002023c02880e300220bf434c8775062a1d3c042801b064a176c8138fed0dba16c41088031116e22e407a816511aa23e402687f502e64654428826300521e0c37c85590f3202ca00dc00100a2120c00380850eee023c3b780e3003e09b4810802d025e01f200cc2690329004613880070eee120c000808f003e09b4008804d232a1b3c0848fef0906001c3bb804b0906001c3bb876f046e09b403e84df010a407a008c483000e1ddc1368271002203e407a40118002007c24180070ede1ddc136827100fa00b407c82370096055c05440018906001c3ba877704e200043bd8455275600d416f83bd00720d2c008804f00324654004800d0b9a49dc07680f504c20bdc0e34011800e000401c82df09061ddc13682710022006c8e68079018d006e00d807900b9006e03f836900f20aa2008c007000200e42418777003601fc008807b07ee014a00dc001000e1dd401c82df006a120c138808f1faa00660e087b103fd000624180070ede1ddc1368271003200040119195239a095400d8085014a087a00dc08504e2001c1c88315070e006a013c483000e1ddc016402384da002490840018032023c24180070eee01ec1389195009a03d445f80ed05fa1dbc11b877504da0984011816d032e010c01f80e9260208b40138085000200b41a6812f0e923fea011c483000e1ddc03d804d01ea09c41368023009601bc195832900b60afa025c0bf01b9010e0ff80bb0f7a070200cc08f000e1ddc241802900321aa4042835c803309b400c8483000e1ddc03e80290eea02140a08de10f06032c8188325204d009e1368271045a047a00dcb2d1ba637841bc84b8803309b48e6826d04e2006407c80290d5e120c00387750eee006c176813d0f06068a00dc0290d5e120c00387750eee068c3c1916f06d204f200cc0290906001c3ba877704e2014400c8085205604f480986a90f0630ec0b08dec8033001c3b784830eee0954014826d09d21dd4138809707ee4844029879f002240ac09e8ff3019e40bc2d780188023055c870803b21a9001e241826d004e4e540728011040a023c090800700360c6c0a08c028037009c1369395011e00440348204800f006c021807701ca09b40139395011e048400882050ed6)) (q (ReplayFast.packedGroup 5 0x7e201ec00903e500ee004817e807300246fe4037801237aa019c009176900be0048d90805b00245fb402b801232e2014c0091685009e00480e0804b002461d40238012086a010c0090765007e0048b5c800f001c6ef401d88aa118200bc2b3002d00660048622802b09bc355401383362d0c15992f71971003e0008009003608e460e400d8c6600040068c3b168632e430187ff10ea081c6ef400d800248bc33981b9010a00346518b2504de0dd409f81190236027468e400d817a0034559800500024c1c65884830051003600080850776107c05e848d0d3218fc137800f00aa003417480910fca1fac4388603086e05840028b38801f120c835400d811e3eaa005c0010a110026241800f0012002c0898009003a00340cb8005000e120c0478391010a004c7f392cb1036011c01581730b72007c35d8098802700240058197001a00049cb8013002a04dc32440158012002c9cb81970f422d82009cc0d026e2d7a006c0010012007417c800d000a0102006c009003a0be4002800b272e19dc09481e50012065c00e8483218a439407780f720fa0b247ed400b8016003c004839d003a02f42d181e30542065c02c80611b1e4a6c12b400b8012065c00780090002002c150805900060cc2005c00b001a0eec021400d84f21122005c0070906023c1c8820880130664005804b0002023c0078483001a00240c4814906660b3401081210d164a32004c00d001e0e940008019002600243648103000a00041de8291021d002604784830016000400780090d164a3401b80328013023c241800b00120014000800f0daa09642e183570692068401182bb0242169444693911cfa0222009c00f090621642f882530ba61b52006c00f074a120c0168019001a091c12986d6801b002c241808f00f60004026802d009600140df87410e7e040c14280388017012c0028001011e003c24192e1060a13d40cc83a5003200f40df80d703260b6416692190b1e05d436783dd0cc2040a004c00f04ee078c0128199002a00340058009001e09dc0028483002648ac0f480491d19004e0078277011e120c0094015801e09dc002808f090605cc009c02f006500260258273001e004c00a800903320b1c314402582f20662011c00f062a4ab4166402189060ccc166803a803f3efc80f846f205d003e00f874f000a013c012800f111a008c04f400f89060094025808f003e003c3a7804f008a013407f833500a20084047801f0e9e120c027804d053e001411b8751004e211c41a4045804209a400280250096007c3a7804f02da139c08180eb08aa09e436281c700e10096025808f003e003c3a7804f0042) (q (ReplayFast.packedGroup 4 0x3341cc84a5100e1fac44f91b9048a0044015802d014607ec001802280271e8c633400d82060026006820504b6051c00d80170012009c00e8633002a00bc012836b0025005600e8633028e011c00a8013040e0dac43b80871006054a013c065007648bc01381530ffe1fac3f4884f01fa030c019829f0062010a019cd79005e35c40588c8c80630dac01840279baa00dc6e280b11961006e0228b0c8013006c3d8800880370044159803b161a32340428375015604fc12d80b480130044159803b005602140048101015600a2004c7e50fd6096c01b80090a8a00a200bc01b000e00bc0198569019a0e2c00b82b3007600440fd4017805e001c73388070fd6009473d8028802b1ec46b8400d8022065c13d8633001a001c0148033052a0334036802510160acc3f4802b010a03ea006c197001a0acc00b82b3032e00d4375827b0c66096c00a8b2f155e2acc1cc856b019a09bc0fd4015802a329c5b48cb100da19f40318545023609fc403401581560dd4137803d002a009c5ab403d9baa009e042811b027d00561378375015600540928596802f376c5a08bb3196e0e6400a400d8906065c13d800d002e108406f803d004e42a2023c7b10da501163d88028802702340e740098012004a006c0090019010e00482968023002400840418012) (ReplayFast.packedGroup 2 0x8003000a003c0478085032e006400f8021070e001a002c001000a05f41c880850012490c16484830032000c81587570eba40cc8188305078a20d403d4009810a00141c880cd011e120c7df4007890640aa002c03f0f52000e002800309ba002a001c0010012003400980070ace00e401481970082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33471 : (runProg 6 (evenMask 217) (s33471,get4 s33471 0) p33471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h63 h64 h72 h76 h78 h80 h84 h100 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z6824,(R u1 Z3 1)⟩,⟨Z1121,Z4462,Z1121,Z1121⟩,⟨Z1821,(R (R Z5354 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2628,Z5954,Z2628,Z2628⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),Z3708,Z7056,(R u12 (R u8 Z146 8) 12)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4664,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u8 Z2037 8),(R Z5444 u100 100),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2797,Z6118,Z2797,Z2797⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R (R Z4126 u20 20) u78 78) u84 84),Z7362,(R (R u8 Z379 8) u16 16)⟩,⟨Z1395,(R Z5135 u78 78),Z1395,Z1395⟩,⟨(R u108 Z2274 108),Z5601,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2973,Z6428,Z2973,Z2973⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4280 u20 20) u84 84),Z7784,(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z5244,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z5735,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3158,Z6624,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,Z6850,(R u65 Z31 65)⟩,⟨Z1144,Z4531,Z1144,Z1144⟩,⟨Z1925,(R (R Z5371 u20 20) u84 84),Z1925,Z1925⟩,⟨(R (R Z2678 u84 84) u100 100),Z5992,(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩⟩,⟨⟨Z244,Z3758,Z7124,Z244⟩,⟨Z1315,Z4724,Z1315,Z1315⟩,⟨(R (R Z2082 u72 72) u100 100),Z5477,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2844,Z6160,Z2844,Z2844⟩⟩,⟨⟨Z495,(R Z4162 u78 78),Z7552,Z495⟩,⟨(R u12 Z1429 12),(R Z5160 u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2315 109),(R Z5629 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2998,Z6472,Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5279,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R (R Z5764 u100 100) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6714,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,Z6876,(R u65 Z64 65)⟩,⟨Z1177,(R Z4568 u100 100),Z1177,Z1177⟩,⟨Z1954,(R (R (R Z5390 u20 20) u84 84) u103 103),Z1954,Z1954⟩,⟨Z2753,Z6034,Z2753,Z2753⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3810,Z7228,(R (R Z299 u72 72) u78 78)⟩,⟨Z1344,(R (R (R (R Z5080 u20 20) u78 78) u84 84) u103 103),Z1344,Z1344⟩,⟨(R Z2159 u44 44),Z5517,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2872,Z6250,Z2872,Z2872⟩⟩,⟨⟨Z550,Z4194,Z7680,Z550⟩,⟨(R u29 Z1477 29),(R Z5180 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z5656,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3045,Z6520,Z3045,Z3045⟩⟩,⟨⟨(R Z931 u84 84),Z4350,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5316 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z5796,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u64 Z3281 64),Z6742,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,Z6979,(R u1 Z101 1)⟩,⟨Z1200,Z4615,Z1200,Z1200⟩,⟨Z1975,(R (R Z5410 u20 20) u84 84),Z1975,Z1975⟩,⟨Z2774,Z6069,Z2774,Z2774⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3856,Z7266,(R (R Z351 u72 72) u103 103)⟩,⟨Z1369,(R Z5106 u78 78),Z1369,Z1369⟩,⟨(R Z2210 u44 44),(R Z5560 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2927 113),Z6362,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4239,Z7739,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1498 93),(R (R Z5206 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),Z5702,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3067,Z6578,Z3067,Z3067⟩⟩,⟨⟨(R u29 Z1044 29),Z4410,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1761 u100 100),(R (R Z5335 u20 20) u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2587 49),(R Z5833 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3384,Z6768,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z6831,(R u65 Z19 65)⟩,⟨Z1128,Z4486,Z1128,Z1128⟩,⟨Z1828,(R (R Z5358 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2645,Z5962,Z2645,Z2645⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3716,Z7066,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u29 Z1255 29),Z4682,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2043 8),(R Z5456 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2817,Z6130,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),(R Z4132 u78 78),Z7383,(R u65 Z434 65)⟩,⟨Z1407,(R Z5141 u78 78),Z1407,Z1407⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5606,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z2983,Z6436,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4293 u20 20) u84 84),Z7805,(R u80 Z755 80)⟩,⟨(R u29 Z1554 29),Z5252,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2499 49),Z5741,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3176,Z6664,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,Z6854,(R u1 Z36 1)⟩,⟨Z1148,Z4543,Z1148,Z1148⟩,⟨Z1936,(R (R (R Z5376 u20 20) u84 84) u100 100),Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6000,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3763,Z7148,(R u8 Z251 8)⟩,⟨Z1327,(R Z5062 u78 78),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R Z5486 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2851 64),Z6186,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4170 u78 78),Z7607,(R (R Z508 u76 76) u78 78)⟩,⟨Z1446,(R (R Z5165 u78 78) u103 103),Z1446,Z1446⟩,⟨(R u109 Z2320 109),Z5634,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,Z6480,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4322,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1624 64),(R Z5289 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2519 113),(R Z5775 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6723,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,Z6890,(R u65 Z68 65)⟩,⟨Z1181,(R Z4580 u100 100),Z1181,Z1181⟩,⟨Z1961,(R (R (R Z5394 u20 20) u84 84) u103 103),Z1961,Z1961⟩,⟨Z2757,Z6048,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z305 8),Z3821,Z7239,(R u8 Z305 8)⟩,⟨Z1349,(R (R (R Z5084 u20 20) u78 78) u84 84),Z1349,Z1349⟩,⟨(R u108 Z2166 108),Z5528,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2879,Z6262,Z2879,Z2879⟩⟩,⟨⟨Z557,Z4204,Z7695,Z557⟩,⟨(R u93 Z1486 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R Z5663 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3049,Z6538,Z3049,Z3049⟩⟩,⟨⟨Z936,Z4358,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5320 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z5803,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u64 Z3290 64),Z6746,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,Z7010,(R u65 Z115 65)⟩,⟨(R u8 Z1209 8),(R Z4628 u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1987,Z5418,Z1987,Z1987⟩,⟨Z2778,Z6080,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z357 8),Z3868,Z7285,(R u8 Z357 8)⟩,⟨Z1381,(R (R Z5117 u78 78) u100 100),Z1381,Z1381⟩,⟨(R u108 Z2218 108),Z5573,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2942,Z6382,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4247,Z7745,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5219,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2397 45),(R Z5713 u100 100),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3082,Z6586,Z3082,Z3082⟩⟩,⟨⟨(R u93 Z1082 93),Z4422,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,(R (R Z5340 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2591 49),Z5845,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3395,Z6773,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z6839,(R u65 Z23 65)⟩,⟨Z1135,(R Z4515 u100 100),Z1135,Z1135⟩,⟨Z1837,(R (R (R Z5363 u20 20) u84 84) u100 100),Z1837,Z1837⟩,⟨(R Z2652 u20 20),Z5974,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z194,Z3724,Z7096,Z194⟩,⟨(R u93 Z1287 93),Z4698,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2048 8),(R (R Z5465 u100 100) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2836 u103 103),Z6138,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4144 u78 78),Z7514,(R u65 Z447 65)⟩,⟨Z1411,(R (R Z5148 u78 78) u100 100),Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R Z5613 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2988,Z6452,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4297 u20 20) u84 84),Z7835,(R u80 Z759 80)⟩,⟨(R u29 Z1565 29),Z5264,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z5747,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3207 u128 128),Z6680,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,Z6860,(R u1 Z40 1)⟩,⟨Z1158,(R Z4555 u100 100),Z1158,Z1158⟩,⟨Z1943,(R (R (R Z5380 u20 20) u84 84) u100 100),Z1943,Z1943⟩,⟨Z2731,Z6012,Z2731,Z2731⟩⟩,⟨⟨Z267,Z3769,Z7163,Z267⟩,⟨Z1332,(R Z5071 u78 78),Z1332,Z1332⟩,⟨Z2133,Z5491,Z2133,Z2133⟩,⟨(R u64 Z2855 64),Z6198,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z512,(R Z4176 u78 78),Z7634,Z512⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5170 u78 78) u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2324 109),Z5640,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u63 Z3018 63),Z6488,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z883,Z4334,Z883,Z883⟩,⟨Z1643,Z5299,Z1643,Z1643⟩,⟨(R u49 Z2524 49),(R Z5783 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6731,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3616,Z6905,Z87⟩,⟨Z1191,Z4595,Z1191,Z1191⟩,⟨Z1966,(R (R Z5400 u20 20) u84 84),Z1966,Z1966⟩,⟨Z2763,Z6056,Z2763,Z2763⟩⟩,⟨⟨Z320,Z3830,Z7245,Z320⟩,⟨Z1355,(R Z5090 u78 78),Z1355,Z1355⟩,⟨(R u108 Z2176 108),(R Z5542 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2888 u128 128),Z6276,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4218,Z7706,(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z5198 u20 20) u84 84) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R Z5669 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3053 64),Z6552,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z962,Z4363,Z962,Z962⟩,⟨Z1733,(R (R Z5324 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u113 Z2556 113),Z5814,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3320,Z6754,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,Z7014,(R u65 Z125 65)⟩,⟨(R u8 Z1221 8),(R Z4644 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1999,Z5432,Z1999,Z1999⟩,⟨Z2783,Z6088,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z365 8),Z3881,Z7341,(R u8 Z365 8)⟩,⟨Z1385,(R Z5123 u78 78),Z1385,Z1385⟩,⟨(R u108 Z2222 108),Z5584,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2958,Z6408,Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4262 u20 20) u84 84),Z7757,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5227 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z5722,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u108 Z3092 108),Z6606,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z1096,Z4436,Z1096,Z1096⟩,⟨Z1791,(R (R Z5345 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2605 113),Z5853,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3432,Z6801,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z6844,(R u65 Z27 65)⟩,⟨Z1139,(R Z4523 u103 103),Z1139,Z1139⟩,⟨(R u109 Z1905 109),(R (R Z5367 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2665,Z5984,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z227 65),Z3738,Z7116,(R u65 Z227 65)⟩,⟨Z1304,Z4715,Z1304,Z1304⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5471 u100 100),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2840,Z6150,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z471 12),(R Z4155 u78 78),Z7541,(R u12 Z471 12)⟩,⟨Z1417,(R (R Z5153 u78 78) u100 100),Z1417,Z1417⟩,⟨(R u45 Z2306 45),Z5620,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2994,Z6460,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R Z4304 u20 20) u84 84),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5270 u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2511 113),(R Z5754 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R u63 Z3218 63) 64),Z6692,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z6871,(R u1 Z44 1)⟩,⟨Z1170,(R Z4562 u100 100),Z1170,Z1170⟩,⟨Z1948,(R (R Z5385 u20 20) u84 84),Z1948,Z1948⟩,⟨Z2744,Z6020,Z2744,Z2744⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3795,Z7180,(R (R Z295 u72 72) u78 78)⟩,⟨Z1337,(R (R (R Z5076 u20 20) u78 78) u84 84),Z1337,Z1337⟩,⟨Z2154,Z5503,Z2154,Z2154⟩,⟨Z2859,Z6210,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z519 12),(R Z4182 u78 78),Z7647,(R u12 Z519 12)⟩,⟨(R u29 Z1469 29),(R Z5175 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z5648,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3033,Z6504,Z3033,Z3033⟩⟩,⟨⟨Z926,(R Z4340 u103 103),Z926,Z926⟩,⟨(R Z1654 u128 128),Z5310,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2528 49),(R Z5791 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 Z3277 64),Z6736,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z6915,(R u1 Z91 1)⟩,⟨Z1196,Z4607,Z1196,Z1196⟩,⟨Z1971,(R (R Z5405 u20 20) u84 84),Z1971,Z1971⟩,⟨Z2770,Z6062,Z2770,Z2770⟩⟩,⟨⟨(R Z347 u72 72),Z3848,Z7252,(R Z347 u72 72)⟩,⟨Z1359,(R Z5097 u78 78),Z1359,Z1359⟩,⟨Z2182,(R Z5551 u103 103),Z2182,Z2182⟩,⟨(R Z2892 u128 128),Z6286,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),Z4226,Z7733,(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R (R Z5202 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z5684 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3059 64),Z6562,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4386,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1737,(R (R (R Z5330 u20 20) u84 84) u100 100),Z1737,Z1737⟩,⟨(R u49 Z2576 49),(R Z5824 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3335,Z6759,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,Z7029,(R u65 Z129 65)⟩,⟨Z1236,Z4659,Z1236,Z1236⟩,⟨Z2032,Z5437,Z2032,Z2032⟩,⟨Z2787,Z6096,Z2787,Z2787⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3889,Z7353,(R (R u8 Z374 8) u16 16)⟩,⟨Z1391,(R (R Z5128 u78 78) u100 100),Z1391,Z1391⟩,⟨Z2235,Z5591,Z2235,Z2235⟩,⟨Z2968,Z6416,Z2968,Z2968⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4273 u20 20) u84 84) u100 100),Z7772,(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),Z5236,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z5729 u103 103),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R Z3100 u128 128),Z6614,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1114,Z4454,Z1114,Z1114⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5349 u20 20) u84 84),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2615 113),Z5864,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3451,Z6819,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,Z6826,(R u1 Z6 1)⟩,⟨Z1122,Z4463,Z1122,Z1122⟩,⟨Z1822,(R (R (R Z5355 u20 20) u84 84) u103 103),Z1822,Z1822⟩,⟨Z2639,Z5956,Z2639,Z2639⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),Z3710,Z7057,(R u12 (R u8 Z152 8) 12)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4666,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u8 Z2039 8),Z5448,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u63 Z2804 63),Z6120,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z406,(R (R (R Z4128 u20 20) u78 78) u84 84),Z7364,Z406⟩,⟨Z1396,(R Z5136 u78 78),Z1396,Z1396⟩,⟨(R u108 Z2280 108),Z5602,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2976,Z6430,Z2976,Z2976⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4284 u20 20) u84 84) u103 103),Z7785,(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),Z5245,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),Z5736,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3169 64),Z6654,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,Z6851,(R u65 Z32 65)⟩,⟨Z1145,Z4538,Z1145,Z1145⟩,⟨Z1928,(R (R (R Z5373 u20 20) u84 84) u100 100),Z1928,Z1928⟩,⟨(R (R Z2679 u84 84) u100 100),Z5994,(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩⟩,⟨⟨Z247,Z3759,Z7125,Z247⟩,⟨Z1316,(R (R (R Z5057 u20 20) u78 78) u84 84),Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z5478,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2845 64),Z6162,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z505,(R Z4163 u78 78),Z7559,Z505⟩,⟨(R u12 Z1432 12),(R Z5161 u78 78),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2316 109),(R Z5630 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 Z3000 63),Z6474,(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4316,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5283,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),(R (R Z5766 u100 100) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6719,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z6881,(R u65 Z65 65)⟩,⟨Z1178,(R Z4575 u100 100),Z1178,Z1178⟩,⟨Z1956,(R (R (R Z5391 u20 20) u84 84) u103 103),Z1956,Z1956⟩,⟨Z2754,Z6036,Z2754,Z2754⟩⟩,⟨⟨Z300,Z3811,Z7232,Z300⟩,⟨Z1345,(R (R (R Z5081 u20 20) u78 78) u84 84),Z1345,Z1345⟩,⟨(R Z2162 u44 44),Z5519,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2873,Z6254,Z2873,Z2873⟩⟩,⟨⟨Z551,Z4196,Z7688,Z551⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5187 u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2335 45),Z5657,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3046 u127 127),Z6524,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R Z932 u84 84),Z4354,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5317 u20 20) u84 84) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z5797,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u64 Z3282 64),Z6743,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,Z6980,(R u1 Z102 1)⟩,⟨Z1201,Z4616,Z1201,Z1201⟩,⟨Z1976,(R (R Z5412 u20 20) u84 84),Z1976,Z1976⟩,⟨Z2775,Z6070,Z2775,Z2775⟩⟩,⟨⟨(R Z352 u103 103),Z3857,Z7267,(R Z352 u103 103)⟩,⟨Z1370,(R Z5113 u78 78),Z1370,Z1370⟩,⟨(R Z2211 u44 44),(R Z5562 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2928 113),Z6366,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4242,Z7742,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1499 93),Z5208,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5708 u100 100),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u64 Z3070 64),Z6580,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4414,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1762 u100 100),(R (R Z5336 u20 20) u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2588 49),(R Z5835 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3392,Z6769,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,Z6833,(R u65 Z20 65)⟩,⟨Z1132,Z4494,Z1132,Z1132⟩,⟨Z1830,(R (R Z5359 u20 20) u84 84),Z1830,Z1830⟩,⟨Z2649,Z5964,Z2649,Z2649⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3718,Z7083,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u29 Z1260 29),Z4683,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u8 Z2045 8),Z5458,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2820,Z6132,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),(R Z4134 u78 78),Z7390,(R u65 Z440 65)⟩,⟨Z1408,(R Z5142 u78 78),Z1408,Z1408⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5608 u100 100),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z2984,Z6440,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4294 u20 20) u84 84),Z7806,(R u80 Z756 80)⟩,⟨(R u29 Z1556 29),Z5254,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2502 49),Z5743,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3183 u61 61),Z6668,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z6857,(R u1 Z37 1)⟩,⟨Z1149,Z4544,Z1149,Z1149⟩,⟨Z1937,(R (R (R Z5377 u20 20) u84 84) u100 100),Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6006,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3764,Z7150,(R u8 Z261 8)⟩,⟨Z1328,(R (R Z5065 u78 78) u103 103),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z5488,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,Z6188,Z2852,Z2852⟩⟩,⟨⟨(R Z509 u76 76),(R Z4171 u78 78),Z7618,(R Z509 u76 76)⟩,⟨Z1452,(R (R Z5166 u78 78) u103 103),Z1452,Z1452⟩,⟨(R u109 Z2321 109),Z5635,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 Z3011 63),Z6482,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4327,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),(R Z5290 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2521 113),(R Z5777 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6725,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z6893,(R u65 Z69 65)⟩,⟨Z1184,(R Z4583 u100 100),Z1184,Z1184⟩,⟨Z1962,(R (R (R Z5395 u20 20) u84 84) u103 103),Z1962,Z1962⟩,⟨Z2758,Z6050,Z2758,Z2758⟩⟩,⟨⟨(R u8 Z308 8),Z3823,Z7240,(R u8 Z308 8)⟩,⟨Z1350,(R (R (R Z5085 u20 20) u78 78) u84 84),Z1350,Z1350⟩,⟨Z2171,(R Z5532 u100 100),Z2171,Z2171⟩,⟨Z2882,Z6264,Z2882,Z2882⟩⟩,⟨⟨(R Z559 u76 76),Z4206,Z7697,(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R (R Z5664 u100 100) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3050 u127 127),Z6540,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z958 u20 20),Z4359,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1712,(R (R Z5321 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z5804,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3317,Z6748,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,Z7011,(R u65 Z116 65)⟩,⟨(R u8 Z1211 8),(R Z4636 u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1989,Z5422,Z1989,Z1989⟩,⟨Z2780,Z6082,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z359 8),Z3875,Z7312,(R u8 Z359 8)⟩,⟨Z1382,(R Z5118 u78 78),Z1382,Z1382⟩,⟨(R u108 Z2219 108),Z5574,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2946,Z6384,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4254 u20 20) u84 84),Z7746,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z5220,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5717 u103 103),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u108 Z3086 108),Z6588,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u93 Z1083 93),Z4424,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1774,(R (R Z5341 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u113 Z2602 113),Z5847,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3397,Z6774,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z6840,(R u65 Z24 65)⟩,⟨Z1136,(R Z4516 u100 100),Z1136,Z1136⟩,⟨(R Z1840 u44 44),(R (R Z5364 u20 20) u84 84),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2653 u20 20),Z5978,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,Z7105,(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),Z4702,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2049 8),(R Z5466 u100 100),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6140,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z455,(R Z4147 u78 78),Z7523,Z455⟩,⟨Z1412,(R (R (R Z5149 u78 78) u100 100) u103 103),Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R Z5615 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,Z6454,Z2989,Z2989⟩⟩,⟨⟨Z767,(R (R Z4298 u20 20) u84 84),Z7844,Z767⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5266,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2508 113),Z5748,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3208 u128 128),Z6681,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,Z6861,(R u1 Z41 1)⟩,⟨Z1160,(R Z4556 u100 100),Z1160,Z1160⟩,⟨Z1945,(R (R (R Z5382 u20 20) u84 84) u103 103),Z1945,Z1945⟩,⟨Z2734,Z6014,Z2734,Z2734⟩⟩,⟨⟨Z283,Z3774,Z7165,Z283⟩,⟨Z1333,(R (R (R Z5073 u20 20) u78 78) u84 84),Z1333,Z1333⟩,⟨Z2136,Z5492,Z2136,Z2136⟩,⟨Z2856,Z6200,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z515 12),(R Z4178 u78 78),Z7635,(R u12 Z515 12)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5172 u78 78),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2325 109),Z5644,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3023,Z6494,Z3023,Z3023⟩⟩,⟨⟨(R Z905 u20 20),Z4335,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u80 Z1644 80),Z5300,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2525 49),(R Z5784 u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6732,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3617,Z6906,Z88⟩,⟨Z1193,Z4596,Z1193,Z1193⟩,⟨Z1967,(R (R Z5401 u20 20) u84 84),Z1967,Z1967⟩,⟨Z2764,Z6058,Z2764,Z2764⟩⟩,⟨⟨Z326,Z3842,Z7248,Z326⟩,⟨Z1356,(R (R Z5092 u78 78) u100 100),Z1356,Z1356⟩,⟨(R u108 Z2177 108),(R (R Z5543 u100 100) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2889,Z6278,Z2889,Z2889⟩⟩,⟨⟨(R Z563 u76 76),Z4219,Z7708,(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5199 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R Z5670 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3054,Z6554,Z3054,Z3054⟩⟩,⟨⟨Z979,Z4364,Z979,Z979⟩,⟨Z1734,(R (R Z5325 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u113 Z2557 113),(R Z5819 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3325,Z6755,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3674,Z7022,(R u65 Z126 65)⟩,⟨(R Z1223 u20 20),Z4651,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2001,(R Z5433 u100 100),Z2001,Z2001⟩,⟨Z2784,Z6090,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z366 8),Z3884,Z7344,(R u8 Z366 8)⟩,⟨Z1388,(R Z5124 u78 78),Z1388,Z1388⟩,⟨(R u108 Z2223 108),Z5587,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2959,Z6410,Z2959,Z2959⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4266 u20 20) u84 84),Z7761,(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),Z5229,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z5723,Z2435,Z2435⟩,⟨Z3093,Z6608,Z3093,Z3093⟩⟩,⟨⟨Z1107,Z4442,Z1107,Z1107⟩,⟨Z1811,(R (R Z5346 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z5857,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3433,Z6810,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,Z6845,(R u65 Z28 65)⟩,⟨Z1140,(R Z4524 u103 103),Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R (R Z5368 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2675 u100 100),Z5986,(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,Z7119,(R u65 Z232 65)⟩,⟨Z1307,Z4716,Z1307,Z1307⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5473 u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2841,Z6152,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z472 12),(R Z4156 u78 78),Z7542,(R u12 Z472 12)⟩,⟨(R u12 Z1419 12),(R (R Z5157 u78 78) u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5621,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z2995,Z6462,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z4306 u20 20) u84 84),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1580 93),(R Z5271 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R Z5755 u100 100),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u63 Z3228 63),Z6696,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,Z6872,(R u1 Z45 1)⟩,⟨Z1172,(R Z4563 u100 100),Z1172,Z1172⟩,⟨Z1949,(R (R Z5386 u20 20) u84 84),Z1949,Z1949⟩,⟨Z2748,Z6022,Z2748,Z2748⟩⟩,⟨⟨(R Z296 u72 72),Z3797,Z7183,(R Z296 u72 72)⟩,⟨Z1341,(R (R (R Z5077 u20 20) u78 78) u84 84),Z1341,Z1341⟩,⟨Z2156,Z5506,Z2156,Z2156⟩,⟨Z2867,Z6216,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z522 12),(R Z4183 u78 78),Z7649,(R u12 Z522 12)⟩,⟨(R u29 Z1470 29),(R Z5176 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z5650,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3034,Z6512,Z3034,Z3034⟩⟩,⟨⟨Z927,Z4342,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5313 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z5792 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 Z3278 64),Z6737,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z6951,(R u1 Z92 1)⟩,⟨Z1197,Z4608,Z1197,Z1197⟩,⟨Z1972,(R (R Z5406 u20 20) u84 84),Z1972,Z1972⟩,⟨Z2771,Z6064,Z2771,Z2771⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3850,Z7255,(R (R Z348 u72 72) u103 103)⟩,⟨Z1360,(R Z5098 u78 78),Z1360,Z1360⟩,⟨Z2187,Z5552,Z2187,Z2187⟩,⟨Z2893,Z6288,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z573 12),Z4227,Z7735,(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),(R (R Z5203 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),(R Z5685 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3061,Z6564,Z3061,Z3061⟩⟩,⟨⟨(R Z985 u84 84),Z4388,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1756,(R (R Z5331 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u49 Z2577 49),(R Z5825 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3337,Z6761,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7041,(R u65 Z130 65)⟩,⟨Z1242,Z4660,Z1242,Z1242⟩,⟨Z2033,Z5439,Z2033,Z2033⟩,⟨(R u63 Z2789 63),Z6102,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4122 u78 78),Z7354,(R (R u8 Z375 8) u16 16)⟩,⟨Z1392,(R (R Z5130 u78 78) u103 103),Z1392,Z1392⟩,⟨Z2241,Z5595,Z2241,Z2241⟩,⟨Z2969,Z6418,Z2969,Z2969⟩⟩,⟨⟨Z696,(R (R (R Z4274 u20 20) u84 84) u100 100),Z7773,Z696⟩,⟨(R u93 Z1527 93),(R Z5237 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2476 80),(R Z5730 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6616,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1116,Z4455,Z1116,Z1116⟩,⟨(R Z1815 u100 100),(R (R Z5350 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2616 113),Z5866,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3452,Z6820,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3460,Z6829,(R u1 Z11 1)⟩,⟨Z1124,Z4464,Z1124,Z1124⟩,⟨Z1824,(R (R Z5356 u20 20) u84 84),Z1824,Z1824⟩,⟨Z2640,Z5958,Z2640,Z2640⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3712,Z7060,(R u12 (R u8 Z159 8) 12)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4667,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2040 8),(R Z5454 u100 100),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u63 Z2807 63),Z6122,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4130 u78 78),Z7371,(R u1 Z408 1)⟩,⟨Z1400,(R Z5139 u78 78),Z1400,Z1400⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5604,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z2978,Z6432,Z2978,Z2978⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4285 u20 20) u84 84),Z7789,(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),Z5247,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),Z5739,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3171 64),Z6656,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z6852,(R u65 Z34 65)⟩,⟨Z1146,Z4539,Z1146,Z1146⟩,⟨Z1930,(R (R (R (R Z5374 u20 20) u84 84) u100 100) u103 103),Z1930,Z1930⟩,⟨(R (R Z2680 u84 84) u100 100),Z5996,(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩⟩,⟨⟨(R u8 Z249 8),Z3761,Z7126,(R u8 Z249 8)⟩,⟨Z1321,(R Z5059 u78 78),Z1321,Z1321⟩,⟨(R u45 Z2089 45),Z5479,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2846,Z6182,Z2846,Z2846⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4164 u78 78),Z7589,(R (R Z506 u76 76) u78 78)⟩,⟨Z1440,(R Z5162 u78 78),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z5632,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 Z3005 63),Z6476,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4318,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5286 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z5770 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6720,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z6885,(R u65 Z66 65)⟩,⟨Z1179,(R Z4576 u100 100),Z1179,Z1179⟩,⟨Z1957,(R (R (R Z5392 u20 20) u84 84) u103 103),Z1957,Z1957⟩,⟨Z2755,Z6038,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z302 8),Z3813,Z7235,(R u8 Z302 8)⟩,⟨Z1347,(R (R (R Z5082 u20 20) u78 78) u84 84),Z1347,Z1347⟩,⟨(R u108 Z2164 108),(R Z5522 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2876,Z6256,Z2876,Z2876⟩⟩,⟨⟨Z555,Z4198,Z7689,Z555⟩,⟨(R u93 Z1484 93),(R Z5190 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z5660,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3047 u127 127),Z6534,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z933 u84 84),Z4355,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5318 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z5799,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u64 Z3283 64),Z6744,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,Z6984,(R u1 Z103 1)⟩,⟨(R u8 Z1204 8),(R Z4623 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1983,(R (R Z5413 u20 20) u84 84),Z1983,Z1983⟩,⟨Z2776,Z6072,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z354 8),Z3861,Z7269,(R u8 Z354 8)⟩,⟨Z1375,(R Z5115 u78 78),Z1375,Z1375⟩,⟨(R Z2212 u44 44),(R Z5563 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2933 113),Z6370,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4243,Z7743,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1500,(R Z5212 u100 100),Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z5710 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3080,Z6582,Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1076 93),Z4415,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R (R Z5337 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u49 Z2589 49),Z5839,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3393,Z6770,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z6834,(R u65 Z21 65)⟩,⟨Z1133,Z4502,Z1133,Z1133⟩,⟨Z1831,(R (R Z5360 u20 20) u84 84),Z1831,Z1831⟩,⟨(R Z2650 u20 20),Z5966,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3719,Z7087,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1281 93),Z4686,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2046 8),Z5461,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6134,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4140 u78 78),Z7493,(R u65 Z441 65)⟩,⟨Z1409,(R Z5145 u78 78),Z1409,Z1409⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5610 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z2985,Z6444,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4295 u20 20) u84 84),Z7809,(R u80 Z757 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5256,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2505 49),Z5744,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3205 u128 128),Z6674,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,Z6858,(R u1 Z38 1)⟩,⟨Z1154,Z4547,Z1154,Z1154⟩,⟨Z1940,(R (R (R Z5378 u20 20) u84 84) u100 100),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6008,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3765,Z7158,(R u8 Z262 8)⟩,⟨Z1329,(R Z5068 u78 78),Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z5489,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2853,Z6194,Z2853,Z2853⟩⟩,⟨⟨(R Z510 u78 78),(R Z4174 u78 78),Z7625,(R Z510 u78 78)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5168 u78 78) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),Z5636,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u63 Z3012 63),Z6484,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4331 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1638 80),Z5295,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2522,(R Z5779 u100 100),Z2522,Z2522⟩,⟨(R u64 (R u63 Z3271 63) 64),Z6726,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z6901,(R u65 Z70 65)⟩,⟨Z1186,(R Z4584 u100 100),Z1186,Z1186⟩,⟨Z1963,(R (R Z5398 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2760,Z6052,Z2760,Z2760⟩⟩,⟨⟨(R u8 Z309 8),Z3824,Z7242,(R u8 Z309 8)⟩,⟨Z1353,(R (R (R Z5086 u20 20) u78 78) u84 84),Z1353,Z1353⟩,⟨(R u108 Z2174 108),Z5539,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2885,Z6270,Z2885,Z2885⟩⟩,⟨⟨(R Z560 u76 76),(R Z4215 u100 100),Z7699,(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5196 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R Z5667 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3051 u127 127),Z6548,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z959 u20 20),Z4360,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1723,(R (R Z5322 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z5807,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3318,Z6752,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,Z7012,(R u65 Z117 65)⟩,⟨(R u8 Z1215 8),(R Z4640 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1994,Z5424,Z1994,Z1994⟩,⟨Z2781,Z6084,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z360 8),Z3879,Z7330,(R u8 Z360 8)⟩,⟨Z1383,(R Z5121 u78 78),Z1383,Z1383⟩,⟨(R u108 Z2220 108),Z5581,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2952,Z6402,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4256 u20 20) u84 84),Z7754,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5225 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z5718,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3087,Z6592,Z3087,Z3087⟩⟩,⟨⟨Z1091,Z4427,Z1091,Z1091⟩,⟨Z1788,(R (R (R Z5342 u20 20) u84 84) u100 100),Z1788,Z1788⟩,⟨(R u113 Z2603 113),Z5848,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3399,Z6797,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z6842,(R u65 Z25 65)⟩,⟨Z1137,Z4519,Z1137,Z1137⟩,⟨Z1871,(R (R (R Z5365 u20 20) u84 84) u103 103),Z1871,Z1871⟩,⟨(R Z2654 u20 20),Z5980,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z7107,(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),Z4711,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2050 8),(R Z5467 u100 100),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6146,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z459,(R Z4148 u78 78),Z7531,Z459⟩,⟨Z1413,(R (R Z5150 u78 78) u100 100),Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z5618,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2991,Z6456,Z2991,Z2991⟩⟩,⟨⟨Z776,(R (R Z4300 u20 20) u84 84),Z7846,Z776⟩,⟨(R u29 Z1567 29),(R Z5268 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),Z5750,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3209,Z6682,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3543,Z6869,(R u1 Z42 1)⟩,⟨Z1167,(R (R Z4559 u100 100) u103 103),Z1167,Z1167⟩,⟨Z1946,(R (R Z5383 u20 20) u84 84),Z1946,Z1946⟩,⟨Z2736,Z6016,Z2736,Z2736⟩⟩,⟨⟨Z292,Z3793,Z7178,Z292⟩,⟨Z1335,(R (R (R Z5074 u20 20) u78 78) u84 84),Z1335,Z1335⟩,⟨Z2144,Z5495,Z2144,Z2144⟩,⟨(R u64 Z2857 64),Z6202,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4179 u78 78),Z7643,(R u12 Z516 12)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5173 u78 78),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2326 109),Z5645,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3028,Z6496,Z3028,Z3028⟩⟩,⟨⟨(R Z906 u20 20),Z4336,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1646 80),Z5307,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2526 49),(R Z5789 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3275 64),Z6734,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z6909,(R u1 Z89 1)⟩,⟨Z1194,Z4599,Z1194,Z1194⟩,⟨Z1968,(R (R Z5403 u20 20) u84 84),Z1968,Z1968⟩,⟨Z2768,Z6060,Z2768,Z2768⟩⟩,⟨⟨Z340,Z3843,Z7249,Z340⟩,⟨Z1357,(R Z5093 u78 78),Z1357,Z1357⟩,⟨(R u108 Z2178 108),(R Z5547 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2890 u128 128),Z6280,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z564,(R Z4223 u103 103),Z7710,Z564⟩,⟨(R u93 Z1492 93),(R (R (R Z5200 u20 20) u84 84) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),(R Z5681 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3056,Z6556,Z3056,Z3056⟩⟩,⟨⟨Z980,Z4370,Z980,Z980⟩,⟨Z1735,(R (R Z5328 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R Z5820 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3328,Z6756,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,Z7023,(R u65 Z127 65)⟩,⟨Z1229,Z4654,Z1229,Z1229⟩,⟨Z2030,Z5434,Z2030,Z2030⟩,⟨Z2785,Z6092,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z369 8),Z3885,Z7345,(R u8 Z369 8)⟩,⟨Z1389,(R Z5125 u78 78),Z1389,Z1389⟩,⟨(R u108 Z2224 108),(R Z5588 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2962,Z6412,Z2962,Z2962⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4268 u20 20) u84 84),Z7770,(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),Z5232,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5725 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u108 Z3094 108),Z6610,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z1108,Z4443,Z1108,Z1108⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5347 u20 20) u84 84),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z5858,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3434,Z6813,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,Z6846,(R u65 Z29 65)⟩,⟨Z1142,Z4527,Z1142,Z1142⟩,⟨(R Z1920 u103 103),(R (R Z5369 u20 20) u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2676 u84 84),Z5988,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,Z7120,(R u65 Z233 65)⟩,⟨Z1309,Z4722,Z1309,Z1309⟩,⟨(R (R Z2080 u72 72) u103 103),Z5475,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2842 64),Z6154,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4159 u78 78) u103 103),Z7543,(R u12 Z475 12)⟩,⟨(R u12 Z1423 12),(R Z5158 u78 78),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2313 109),Z5622,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2996,Z6464,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4307 u20 20) u84 84),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1581 93),(R Z5273 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R Z5757 u100 100),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u63 Z3229 63),Z6704,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,Z6874,(R u65 Z62 65)⟩,⟨Z1173,(R Z4564 u100 100),Z1173,Z1173⟩,⟨Z1950,(R (R Z5387 u20 20) u84 84),Z1950,Z1950⟩,⟨Z2749,Z6024,Z2749,Z2749⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3799,Z7207,(R (R Z297 u72 72) u78 78)⟩,⟨Z1342,(R (R (R (R Z5078 u20 20) u78 78) u84 84) u100 100),Z1342,Z1342⟩,⟨(R Z2157 u44 44),Z5510,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2869,Z6246,Z2869,Z2869⟩⟩,⟨⟨Z531,(R Z4184 u78 78),Z7652,Z531⟩,⟨(R u29 Z1473 29),(R Z5178 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R Z5653 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3035,Z6516,Z3035,Z3035⟩⟩,⟨⟨Z929,Z4343,Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5314 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5793 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 Z3279 64),Z6739,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,Z6971,(R u1 Z99 1)⟩,⟨Z1198,Z4611,Z1198,Z1198⟩,⟨Z1973,(R (R Z5408 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2772,Z6066,Z2772,Z2772⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3854,Z7257,(R (R Z349 u72 72) u103 103)⟩,⟨Z1362,(R Z5099 u78 78),Z1362,Z1362⟩,⟨Z2189,Z5553,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z6354,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z579 12),Z4231,Z7736,(R u12 Z579 12)⟩,⟨(R u93 Z1496 93),(R (R Z5204 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5691,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 Z3063 64),Z6570,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4394,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1759 u100 100),(R (R (R Z5332 u20 20) u84 84) u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2578 49),(R Z5828 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3339,Z6762,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z7050,Z139⟩,⟨(R (R Z1248 u72 72) u84 84),Z4662,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u8 Z2034 8),Z5440,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u63 Z2795 63),Z6106,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4123 u78 78),Z7356,(R (R u8 Z377 8) u16 16)⟩,⟨Z1393,(R Z5131 u78 78),Z1393,Z1393⟩,⟨(R u108 Z2269 108),(R Z5598 u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2970,Z6420,Z2970,Z2970⟩⟩,⟨⟨Z724,(R (R (R Z4276 u20 20) u84 84) u100 100),Z7774,Z724⟩,⟨(R u93 Z1528 93),Z5240,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5733,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6620,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1118,Z4458,Z1118,Z1118⟩,⟨(R Z1817 u103 103),(R (R Z5352 u20 20) u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z5869,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3454,Z6821,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z6830,(R u1 Z18 1)⟩,⟨Z1125,Z4478,Z1125,Z1125⟩,⟨Z1825,(R (R Z5357 u20 20) u84 84),Z1825,Z1825⟩,⟨Z2642,Z5960,Z2642,Z2642⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3715,Z7064,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1254,Z4679,Z1254,Z1254⟩,⟨Z2042,Z5455,Z2042,Z2042⟩,⟨Z2810,Z6124,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z421 1),(R Z4131 u78 78),Z7372,(R u1 Z421 1)⟩,⟨Z1406,(R (R Z5140 u78 78) u103 103),Z1406,Z1406⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5605,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2979,Z6434,Z2979,Z2979⟩⟩,⟨⟨Z750,(R (R Z4286 u20 20) u84 84),Z7803,Z750⟩,⟨Z1553,(R Z5248 u100 100),Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z5740,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3173 64),Z6660,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z6853,Z35⟩,⟨Z1147,Z4542,Z1147,Z1147⟩,⟨Z1931,(R (R (R Z5375 u20 20) u84 84) u100 100),Z1931,Z1931⟩,⟨(R u49 Z2682 49),Z5998,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3762,Z7132,(R u8 Z250 8)⟩,⟨Z1322,(R Z5061 u78 78),Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R Z5485 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2847,Z6184,Z2847,Z2847⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4167 u78 78),Z7595,(R (R Z507 u76 76) u78 78)⟩,⟨Z1443,(R Z5163 u78 78),Z1443,Z1443⟩,⟨(R u109 Z2319 109),Z5633,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 Z3006 63),Z6478,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4320,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R Z5288 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R Z5772 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z6722,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z6889,(R u65 Z67 65)⟩,⟨Z1180,(R Z4579 u100 100),Z1180,Z1180⟩,⟨Z1960,(R (R (R Z5393 u20 20) u84 84) u103 103),Z1960,Z1960⟩,⟨Z2756,Z6046,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z303 8),Z3816,Z7238,(R u8 Z303 8)⟩,⟨Z1348,(R (R (R Z5083 u20 20) u78 78) u84 84),Z1348,Z1348⟩,⟨(R u108 Z2165 108),(R Z5524 u103 103),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2878,Z6260,Z2878,Z2878⟩⟩,⟨⟨Z556,Z4202,Z7691,Z556⟩,⟨(R u93 Z1485 93),(R (R Z5193 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z5661,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3048 u127 127),Z6536,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z934,Z4356,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5319 u20 20) u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z5802,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u64 Z3284 64),Z6745,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,Z6993,(R u1 Z104 1)⟩,⟨Z1205,(R Z4627 u103 103),Z1205,Z1205⟩,⟨Z1984,(R (R Z5415 u20 20) u84 84),Z1984,Z1984⟩,⟨Z2777,Z6078,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z356 8),Z3866,Z7278,(R u8 Z356 8)⟩,⟨Z1380,(R Z5116 u78 78),Z1380,Z1380⟩,⟨(R u108 Z2217 108),(R Z5564 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2939 113),Z6372,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z618,Z4246,Z7744,Z618⟩,⟨(R u29 Z1501 29),Z5216,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z5711 u100 100),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u108 Z3081 108),Z6584,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u93 Z1077 93),Z4416,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,(R (R Z5338 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z5844,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3394,Z6771,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z6837,(R u65 Z22 65)⟩,⟨Z1134,Z4506,Z1134,Z1134⟩,⟨Z1834,(R (R Z5361 u20 20) u84 84),Z1834,Z1834⟩,⟨(R Z2651 u20 20),Z5968,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z3721,Z7095,(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1286 93),Z4687,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,(R Z5464 u100 100),Z2047,Z2047⟩,⟨(R Z2835 u127 127),Z6136,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4142 u78 78),Z7504,(R u65 Z446 65)⟩,⟨Z1410,(R Z5146 u78 78),Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R Z5611 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2987,Z6450,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4296 u20 20) u84 84),Z7810,(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),Z5259,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z5745,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3206 u128 128),Z6676,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,Z6859,(R u1 Z39 1)⟩,⟨Z1155,Z4548,Z1155,Z1155⟩,⟨Z1941,(R (R (R Z5379 u20 20) u84 84) u100 100),Z1941,Z1941⟩,⟨(R u113 Z2720 113),Z6010,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3767,Z7159,(R u8 Z263 8)⟩,⟨Z1330,(R Z5070 u78 78),Z1330,Z1330⟩,⟨(R u109 Z2128 109),Z5490,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2854 64),Z6196,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4175 u78 78),Z7633,(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1462 u76 76),(R (R Z5169 u78 78) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2323 109),Z5639,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 Z3017 63),Z6486,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4332 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1640 80),Z5296,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2523 49),(R Z5780 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6728,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z6903,(R u65 Z71 65)⟩,⟨Z1190,Z4594,Z1190,Z1190⟩,⟨Z1965,(R (R Z5399 u20 20) u84 84),Z1965,Z1965⟩,⟨Z2762,Z6054,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z310 8),Z3825,Z7243,(R u8 Z310 8)⟩,⟨Z1354,(R Z5088 u78 78),Z1354,Z1354⟩,⟨(R u108 Z2175 108),Z5540,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2887 u128 128),Z6272,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4216 u100 100),Z7701,(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R Z5668 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3052,Z6550,Z3052,Z3052⟩⟩,⟨⟨(R Z960 u20 20),Z4362,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1730,(R (R Z5323 u20 20) u84 84),Z1730,Z1730⟩,⟨(R u113 Z2555 113),Z5811,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3319,Z6753,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,Z7013,(R u65 Z118 65)⟩,⟨(R u8 Z1217 8),(R Z4643 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1996,Z5429,Z1996,Z1996⟩,⟨Z2782,Z6086,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z363 8),Z3880,Z7332,(R u8 Z363 8)⟩,⟨Z1384,(R Z5122 u78 78),Z1384,Z1384⟩,⟨(R u108 Z2221 108),Z5582,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2953,Z6404,Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4258 u20 20) u84 84),Z7756,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5226,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z5719,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u108 Z3088 108),Z6596,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨Z1095,Z4434,Z1095,Z1095⟩,⟨Z1789,(R (R Z5343 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z5850,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3422,Z6798,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z6843,(R u65 Z26 65)⟩,⟨Z1138,Z4520,Z1138,Z1138⟩,⟨(R u45 Z1873 45),(R (R Z5366 u20 20) u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2659,Z5982,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z226 65),Z3737,Z7110,(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),Z4714,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,(R Z5469 u100 100),Z2070,Z2070⟩,⟨(R (R Z2839 u103 103) u127 127),Z6148,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4151 u78 78) u100 100),Z7540,(R u12 Z460 12)⟩,⟨(R u12 Z1416 12),(R (R Z5151 u78 78) u100 100),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2303 45),Z5619,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2993,Z6458,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4302 u20 20) u84 84),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5269 u100 100) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2510 113),(R (R Z5753 u100 100) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6684,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z6870,(R u1 Z43 1)⟩,⟨Z1169,(R (R Z4560 u100 100) u103 103),Z1169,Z1169⟩,⟨Z1947,(R (R Z5384 u20 20) u84 84),Z1947,Z1947⟩,⟨Z2742,Z6018,Z2742,Z2742⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3794,Z7179,(R (R Z294 u72 72) u78 78)⟩,⟨Z1336,(R (R (R Z5075 u20 20) u78 78) u84 84),Z1336,Z1336⟩,⟨Z2145,Z5496,Z2145,Z2145⟩,⟨(R u64 Z2858 64),Z6204,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4180 u78 78),Z7644,(R u12 Z518 12)⟩,⟨(R u29 Z1468 29),(R Z5174 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z5647,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3029,Z6500,Z3029,Z3029⟩⟩,⟨⟨(R Z907 u20 20),(R Z4338 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1649 80),Z5308,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2527 49),(R Z5790 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u64 Z3276 64),Z6735,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,Z6913,(R u1 Z90 1)⟩,⟨Z1195,Z4602,Z1195,Z1195⟩,⟨Z1969,(R (R Z5404 u20 20) u84 84),Z1969,Z1969⟩,⟨Z2769,Z6061,Z2769,Z2769⟩⟩,⟨⟨Z343,Z3847,Z7251,Z343⟩,⟨Z1358,(R Z5096 u78 78),Z1358,Z1358⟩,⟨Z2180,(R Z5549 u100 100),Z2180,Z2180⟩,⟨(R Z2891 u128 128),Z6282,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4224 u103 103),Z7725,(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R (R Z5201 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z5683 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3057 64),Z6560,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4374,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1736,(R (R Z5329 u20 20) u84 84),Z1736,Z1736⟩,⟨Z2575,(R Z5821 u103 103),Z2575,Z2575⟩,⟨Z3333,Z6758,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,Z7027,(R u65 Z128 65)⟩,⟨Z1231,Z4656,Z1231,Z1231⟩,⟨Z2031,Z5436,Z2031,Z2031⟩,⟨Z2786,Z6094,Z2786,Z2786⟩⟩,⟨⟨(R u8 Z372 8),Z3888,Z7348,(R u8 Z372 8)⟩,⟨Z1390,(R Z5127 u78 78),Z1390,Z1390⟩,⟨(R u108 Z2225 108),Z5589,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2965,Z6414,Z2965,Z2965⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4270 u20 20) u84 84),Z7771,(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),Z5233,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5726 u103 103),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u108 Z3098 108),Z6612,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z1111,Z4450,Z1111,Z1111⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5348 u20 20) u84 84),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2614 113),Z5863,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3437,Z6818,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,Z6848,(R u65 Z30 65)⟩,⟨Z1143,Z4528,Z1143,Z1143⟩,⟨Z1924,(R (R Z5370 u20 20) u84 84),Z1924,Z1924⟩,⟨(R (R Z2677 u84 84) u100 100),Z5990,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,Z7123,(R u65 Z239 65)⟩,⟨Z1310,Z4723,Z1310,Z1310⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5476,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2843,Z6156,Z2843,Z2843⟩⟩,⟨⟨Z478,(R (R Z4160 u78 78) u103 103),Z7544,Z478⟩,⟨(R u12 Z1425 12),(R Z5159 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2314 109),(R Z5628 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z6470,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z4308 u20 20) u84 84),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1582 93),(R Z5275 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R (R Z5761 u100 100) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6713,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z6875,(R u65 Z63 65)⟩,⟨Z1175,(R Z4567 u100 100),Z1175,Z1175⟩,⟨Z1951,(R (R Z5388 u20 20) u84 84),Z1951,Z1951⟩,⟨Z2750,Z6030,Z2750,Z2750⟩⟩,⟨⟨(R Z298 u78 78),Z3800,Z7227,(R Z298 u78 78)⟩,⟨Z1343,(R (R (R Z5079 u20 20) u78 78) u84 84),Z1343,Z1343⟩,⟨(R Z2158 u44 44),Z5512,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2870,Z6248,Z2870,Z2870⟩⟩,⟨⟨Z538,(R (R Z4190 u20 20) u84 84),Z7664,Z538⟩,⟨(R u29 Z1474 29),(R Z5179 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z5654,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3041,Z6518,Z3041,Z3041⟩⟩,⟨⟨(R Z930 u84 84),Z4344,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5315 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z5794 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u64 Z3280 64),Z6740,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,Z6974,(R u1 Z100 1)⟩,⟨Z1199,Z4612,Z1199,Z1199⟩,⟨Z1974,(R (R Z5409 u20 20) u84 84),Z1974,Z1974⟩,⟨Z2773,Z6068,Z2773,Z2773⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3855,Z7259,(R (R Z350 u72 72) u103 103)⟩,⟨Z1368,(R Z5100 u78 78),Z1368,Z1368⟩,⟨Z2209,Z5557,Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6356,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4234,Z7738,(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1497 93),(R (R Z5205 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z5694,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3065 64),Z6572,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z1042,Z4402,Z1042,Z1042⟩,⟨(R Z1760 u100 100),(R (R Z5333 u20 20) u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2579 49),(R Z5832 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3341,Z6766,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z7055,Z141⟩,⟨(R Z1249 u84 84),Z4663,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2035,Z5441,Z2035,Z2035⟩,⟨(R u63 Z2796 63),Z6114,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4124 u78 78),Z7357,(R (R u8 Z378 8) u16 16)⟩,⟨Z1394,(R Z5133 u78 78),Z1394,Z1394⟩,⟨(R u108 Z2271 108),(R Z5600 u103 103),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2972,Z6426,Z2972,Z2972⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4277 u20 20) u84 84),Z7782,(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),Z5241,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z5734,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6622,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1119,Z4459,Z1119,Z1119⟩,⟨Z1819,(R (R (R Z5353 u20 20) u84 84) u100 100),Z1819,Z1819⟩,⟨Z2626,Z5922,Z2626,Z2626⟩,⟨Z3455,Z6823,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33471 ok33471)
