import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s28859 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214464090164) (lf 57349) (lf 57349)) (node (lf 1062944631225090188) (lf 819747496393097256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653250196) (lf 85221278416904) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056435) (lf 6051198665889813790732) (lf 2056435) (lf 2056435))) (node (node (lf 9740205152082650513412) (lf 16644333688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 100617260679318) (lf 9150485875051465343020) (lf 100617260679318) (lf 100617260679318)) (node (lf 8523620447) (lf 1044920335231418382) (lf 8523620447) (lf 8523620447)) (node (lf 3309863) (lf 747687701855387684) (lf 3309863) (lf 3309863))) (node (node (lf 14295408773) (lf 109956397858844) (lf 14295408773) (lf 14295408773)) (node (lf 1613893) (lf 136351119769646) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1130537657895387172) (lf 6912794663) (lf 6912794663)) (node (lf 3244399) (lf 1153049061244076102) (lf 3244399) (lf 3244399))) (node (node (lf 88859811084653856798556166) (lf 963869282075574302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053954476615417994) (lf 9372062992111659581512) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144045712696983726) (lf 108862053990470) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1597470))) (node (node (node (lf 1335435) (lf 1116999922186387510) (lf 1335435) (lf 1335435)) (node (lf 8781505959233624260750) (lf 7896125290236420390952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167561) (lf 85221278924808) (lf 5839167561) (lf 5839167561)) (node (lf 14093884496544902398014) (lf 9002947933666353479692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3020136461) (lf 117653515780124) (lf 3020136461) (lf 3020136461)) (node (lf 1548443) (lf 954857685445673004) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 882790749048438804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522875) (lf 8707755005684329529380) (lf 3522875) (lf 3522875))) (node (node (lf 118209782145159) (lf 138546787237916) (lf 118209782145159) (lf 118209782145159)) (node (lf 1630279) (lf 117659824472116) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1071947981182058534) (lf 136904835915945) (lf 136904835915945)) (lf 3416479)) (node (node (lf 2751782949) (lf 116553870327838) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 9372081008709192351820) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641320629) (lf 1071984265065775208) (lf 136905641320629) (lf 136905641320629)) (lf 11275624488))) (node (node (node (lf 10000343173) (lf 13690830883) (lf 10000343173) (lf 10000343173)) (node (lf 31339638464533) (lf 9371909852132142661672) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 1130511268005314572) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 8781388847497343172622) (lf 3482023) (lf 3482023))) (node (node (lf 5301854223) (lf 1144006672784883740) (lf 5301854223) (lf 5301854223)) (node (lf 4094009373) (lf 9372080991117006307372) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 1130493676490096662) (lf 1876069) (lf 1876069)) (node (lf 3408207) (lf 1153030367398641702) (lf 3408207) (lf 3408207))) (node (node (lf 10551816850382935736334) (lf 1135043453861691420) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5436416071) (lf 9371864823832450269238) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023324234301610) (lf 138004547862584) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 95668450738204)) (node (node (lf 7046897705) (lf 136347495694366) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412365) (lf 136353669906516) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150688575524852891828) (lf 138004682162286) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 94568939520044))) (node (node (node (lf 4764852231) (lf 14228676692) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675319459988) (lf 7896017206044386557996) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321741) (lf 140754333827084) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 8560027921910960783380) (lf 3522845) (lf 3522845))) (node (node (lf 5435924489) (lf 95663954444316) (lf 5435924489) (lf 5435924489)) (node (lf 1564847) (lf 112161863598126) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 85222218448918) (lf 15906676933) (lf 15906676933)) (node (lf 3162467) (lf 9002902928456405270596) (lf 3162467) (lf 3162467))) (node (node (lf 99517413531813) (lf 94563234840606) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 9372080996614564446262) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930401964) (lf 1071964473856475204) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 107214061027358)) (node (node (lf 11611234443) (lf 9297933724652820332584) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 139654620758136) (lf 1744981) (lf 1744981)) (node (lf 8121147449) (lf 8560036922513145774088) (lf 8121147449) (lf 8121147449)) (lf 954858789453594670)))) (node (node (node (node (lf 548871) (lf 1135006073083625524) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 100066832859176) (lf 1433647) (lf 1433647)) (node (lf 5839052823) (lf 891797947497889800) (lf 5839052823) (lf 5839052823)) (node (lf 14020088513050675347516) (lf 7674521151578461880332) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 13490004101) (lf 16912449603) (lf 13490004101) (lf 13490004101)) (node (lf 66524279136309) (lf 7822338316140471222316) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376054815) (lf 1130534357884059662) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 8707610890496253411364) (lf 3391797) (lf 3391797))) (node (node (lf 30238650327059) (lf 1117002666804314140) (lf 30238650327059) (lf 30238650327059)) (node (lf 97926681115943860034904130) (lf 7379517383576880857140) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 91269867438118) (lf 16040911047) (lf 16040911047)) (node (lf 3195253) (lf 1153049061915164752) (lf 3195253) (lf 3195253))) (node (node (lf 127005338443943) (lf 1144013269854748702) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 116561923440716) (lf 44535388872717) (lf 44535388872717)) (node (lf 16309182643) (lf 1130531063778312272) (lf 16309182643) (lf 16309182643)) (lf 139648916504606))) (node (node (node (lf 1089541) (lf 1144021519950659638) (lf 1089541) (lf 1089541)) (node (lf 167128854790184) (lf 9371864816135868874792) (lf 167128854790184) (lf 167128854790184)) (node (lf 8120885321) (lf 698136016963354636) (lf 8120885321) (lf 8120885321)) (node (lf 1148555359906676926) (lf 6051198666989325418510) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 112711552835723) (lf 138546786844700) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564827) (lf 9371900847131911159852) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 936833944576983060) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 8781587017975575740452) (lf 3195205) (lf 3195205))) (node (node (lf 1237129) (lf 1135023662652096540) (lf 1237129) (lf 1237129)) (node (lf 127008023060679) (lf 136351522422836) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474212521) (lf 137999850324006) (lf 128108474212521) (lf 128108474212521)) (lf 3359103)) (node (node (lf 2751782921) (lf 136347495546910) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898132620) (lf 786510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028069) (lf 138004279509096) (lf 139104933028069) (lf 139104933028069)) (lf 878297596391964716))) (node (node (node (lf 11074117765) (lf 116553870327875) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337380) (lf 138549740404776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827027) (lf 1130517865075179532) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 1153012773601722382) (lf 3211529) (lf 3211529))) (node (node (lf 9597698182) (lf 94563234840604) (lf 9597698182) (lf 9597698182)) (node (lf 1548461) (lf 7379517380278345973806) (lf 1548461) (lf 1548461)) (node (lf 7047258149) (lf 137998776074262) (lf 7047258149) (lf 7047258149)) (node (lf 3293529) (lf 891820483057057848) (lf 3293529) (lf 3293529))) (node (node (lf 303139) (lf 900812289282998302) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 116560447045686) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 7919304731) (lf 68726792233005) (lf 68726792233005)) (lf 116559171977244)) (node (node (lf 128104447402149) (lf 17046683678) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223433) (lf 14362083414) (lf 6510223433) (lf 6510223433)) (node (lf 66528440148023) (lf 17181925494) (lf 66528440148023) (lf 66528440148023)) (lf 1135001675037114412))) (node (node (node (lf 9597689991) (lf 1117010363385823299) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 9371756731943835041836) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369941) (lf 738668406630473742) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 9002947938064399990804) (lf 3473695) (lf 3473695))) (node (node (lf 10134659219) (lf 1144009971319816220) (lf 10134659219) (lf 10134659219)) (node (lf 17114325167) (lf 11677581358) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 90170355810340) (lf 15369543845) (lf 15369543845)) (node (lf 3342691) (lf 8707800059272789360708) (lf 3342691) (lf 3342691))) (node (node (lf 125906229469349) (lf 1116987273641295902) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455598217) (lf 13422411848) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324303) (lf 138001863589956) (lf 69826438324303) (lf 69826438324303)) (lf 109955995164702)) (node (node (lf 1417261) (lf 7527055300772736909352) (lf 1417261) (lf 1417261)) (node (lf 7852433477) (lf 698134917183275016) (lf 7852433477) (lf 7852433477)) (node (lf 8121032761) (lf 7305793433487435923464) (lf 8121032761) (lf 8121032761)) (lf 11678277678)))) (node (node (node (node (lf 1204357) (lf 900827140072210486) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 900812289685913640) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976533143) (lf 1044920334828765192) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224719085) (lf 8707601870102859120652) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1006739467) (lf 1144050657881211000) (lf 1006739467) (lf 1006739467)) (node (lf 1405189058262908968) (lf 9298077842039919706156) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 17114587351) (lf 698140415546802196) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 1062939679261130788) (lf 3424567) (lf 3424567))) (node (node (lf 10256777031044682629126) (lf 963882476215304220) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747322053) (lf 109963242962996) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 891803996086911014) (lf 1908841) (lf 1908841)) (node (lf 3277175) (lf 1071971068443213904) (lf 3277175) (lf 3277175))) (node (node (lf 100617059360903) (lf 109956397858846) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306155323595) (lf 117661435084876) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727329415221) (lf 1130534362313244752) (lf 68727329415221) (lf 68727329415221)) (lf 819747502097350696))) (node (node (node (lf 4630585349) (lf 963880284506996808) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 1116985074618318888) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449786155080) (lf 698140415009931276) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 17249050873) (lf 7674521152677973508110) (lf 17249050873) (lf 17249050873))) (node (node (lf 918828891447050372) (lf 819747494782369820) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056371) (lf 11543511084) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 1062934734143586324) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 1062939679932645412) (lf 3162439) (lf 3162439))) (node (node (lf 237595) (lf 1144031961552699420) (lf 237595) (lf 237595)) (node (lf 1035937878814244998) (lf 9372080995515052818484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1049465172316979368) (lf 138001863180344) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473791)) (node (node (lf 57727112241161) (lf 14227767326) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523106831) (lf 16912449614) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905641205941) (lf 1099008061853302892) (lf 136905641205941) (lf 136905641205941)) (lf 900827139401121836))) (node (node (node (lf 13221798021) (lf 136347495546947) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573461) (lf 9372080988917983051816) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728715) (lf 1130533258238197772) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 9002947934765865107470) (lf 3195157) (lf 3195157))) (node (node (lf 95667109314694) (lf 11543085084) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091053) (lf 819750796135940142) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 1130512368188047382) (lf 7852564549) (lf 7852564549)) (node (lf 3473755) (lf 140750776483896) (lf 3473755) (lf 3473755))) (node (node (lf 1351843) (lf 11274616862) (lf 1351843) (lf 1351843)) (node (lf 4899512329) (lf 12214599734) (lf 4899512329) (lf 4899512329)) (node (lf 130307900154029) (lf 891820488761327684) (lf 130307900154029) (lf 130307900154029)) (lf 1335324)) (node (node (lf 127554691580068) (lf 6641602578033813061672) (lf 127554691580068) (lf 127554691580068)) (node (lf 1712328) (lf 138552827412566) (lf 1712328) (lf 1712328)) (node (lf 69826975162423) (lf 7674485120582419595272) (lf 69826975162423) (lf 69826975162423)) (lf 810743594935025710))) (node (node (node (lf 10134610055) (lf 1335392) (lf 10134610055) (lf 10134610055)) (node (lf 65424633258007) (lf 7896026213243641315372) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369885) (lf 1130494775464869902) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 7231862349700968775702) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 1135006070465789980) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 116559910174766) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 891802896575283236) (lf 7986815079) (lf 7986815079)) (node (lf 3260777) (lf 1153035866970128452) (lf 3260777) (lf 3260777))) (node (node (lf 8412526040113757855906) (lf 819750793317302302) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 936859236700815496) (lf 116561655005256) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503516619794991923246) (lf 1044943975603830854) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10939383838)) (node (node (lf 7315234853) (lf 9297942731852075089960) (lf 7315234853) (lf 7315234853)) (node (lf 134704470319301) (lf 698139315229851656) (lf 134704470319301) (lf 134704470319301)) (node (lf 17181909236) (lf 1153030365385375752) (lf 17181909236) (lf 17181909236)) (lf 1144009973803499566)))) (node (node (node (node (lf 1204359) (lf 963877534855512118) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260774) (lf 9150485872852442087464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211594469526) (lf 1071941932593037320) (lf 118211594469526) (lf 118211594469526)) (node (lf 9445872513899808129212) (lf 8707610877302113878028) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11476787339) (lf 98959536406556) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558540946620442) (lf 11543363628) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843877) (lf 747682760227078164) (lf 843877) (lf 843877)) (node (lf 3309881) (lf 8560172045895129923620) (lf 3309881) (lf 3309881))) (node (node (lf 12282159239) (lf 116553870327836) (lf 12282159239) (lf 12282159239)) (node (lf 7822338331541218279556) (lf 98962489589812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751456828358694338600) (lf 1044926383417786406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3187075) (lf 1099008059370274924) (lf 3187075) (lf 3187075))) (node (node (lf 8486285992611741450374) (lf 963882476215304222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 1117004865827766348) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329169461) (lf 138002668896336) (lf 68727329169461) (lf 68727329169461)) (lf 963862685005709347))) (node (node (node (lf 2483200005) (lf 1135017065582231619) (lf 2483200005) (lf 2483200005)) (node (lf 16308920467) (lf 9150539916047970631720) (lf 16308920467) (lf 16308920467)) (node (lf 778333) (lf 1130494775330652172) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 7231862345302922264590) (lf 3219847) (lf 3219847))) (node (node (lf 1171471) (lf 92365419511836) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 138550008840236) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 1130537656821645332) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 140748628885542) (lf 3293511) (lf 3293511))) (node (node (lf 10478164980977407000588) (lf 139646433230876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120453701) (lf 9150485880549023481910) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 138002668585016) (lf 7449976939) (lf 7449976939)) (lf 13086474268)) (node (node (lf 31338833158153) (lf 14362001438) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197523471) (lf 117661971955796) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664330421) (lf 129750627434604) (lf 139104664330421) (lf 139104664330421)) (lf 94568939372588))) (node (node (node (lf 2617319431) (lf 963886879429279828) (lf 2617319431) (lf 2617319431)) (node (lf 1098981675319574692) (lf 9297942734051098345516) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 1130537656284774412) (lf 1663131) (lf 1663131)) (node (lf 3326231) (lf 1062927585304739854) (lf 3326231) (lf 3326231))) (node (node (lf 122889) (lf 810743593928343580) (lf 122889) (lf 122889)) (node (lf 4228243487) (lf 900815588220796974) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 1071941933532561430) (lf 16443580645) (lf 16443580645)) (node (lf 3375457) (lf 140751447654456) (lf 3375457) (lf 3375457))) (node (node (lf 1351717) (lf 810742494416699422) (lf 1351717) (lf 1351717)) (node (lf 7047028745) (lf 136351656640566) (lf 7047028745) (lf 7047028745)) (node (lf 139104127393965) (lf 1044942876092203076) (lf 139104127393965) (lf 139104127393965)) (lf 92369915805726)) (node (node (lf 127554691563656) (lf 7822194198753371848744) (lf 127554691563656) (lf 127554691563656)) (node (lf 16309199059) (lf 16912449632) (lf 16309199059) (lf 16309199059)) (node (lf 8121147509) (lf 8560027915313891016712) (lf 8121147509) (lf 8121147509)) (lf 918829992434565166))) (node (node (node (lf 13355901063) (lf 138549404860512) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730988573316399126) (lf 9371765739143089799212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553297895628) (lf 1130511268139532302) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326245) (lf 8707601875600417259542) (lf 3326245) (lf 3326245))) (node (node (lf 12147925139) (lf 12214255644) (lf 12147925139) (lf 12147925139)) (node (lf 1614019) (lf 9150548926545760272430) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1062939682415673380) (lf 7449927751) (lf 7449927751)) (node (lf 3244397) (lf 8707800060372300988486) (lf 3244397) (lf 3244397))) (node (node (lf 1368103) (lf 95663954444318) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9371909869724328706120) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983726) (lf 1071965573368102982) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 117653516083230)) (node (node (lf 103915460010125) (lf 7822230227550390878248) (lf 103915460010125) (lf 103915460010125)) (node (lf 990909030104334484) (lf 738675560167014408) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1024123) (lf 1062924286769856520) (lf 1024123) (lf 1024123)) (lf 918833285130903604))))) (node (node (node (node (node (lf 155653) (lf 12080930868) (lf 155653) (lf 155653)) (node (lf 1062952877763674252) (lf 7822239234749645635624) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 137997836550152) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 7674512144379207122956) (lf 2056427) (lf 2056427))) (node (node (lf 11342520455) (lf 16643981379) (lf 11342520455) (lf 11342520455)) (node (lf 104465886920854) (lf 9298059827641410191404) (lf 104465886920854) (lf 104465886920854)) (node (lf 6510338079) (lf 1130531059349127182) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 7305658340891777351716) (lf 3326247) (lf 3326247))) (node (node (lf 14295670933) (lf 954873077803057180) (lf 14295670933) (lf 14295670933)) (node (lf 46734412161093) (lf 138550143057966) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 137999716106276) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 1062958371630317638) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120682653817520134) (lf 98962489376798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 13690847308) (lf 1679437) (lf 1679437)) (node (lf 1990771) (lf 138001997807686) (lf 1990771) (lf 1990771)) (lf 136347495456798))) (node (node (node (lf 1597579) (lf 1135007172595253302) (lf 1597579) (lf 1597579)) (node (lf 385069) (lf 112161460944936) (lf 385069) (lf 385069)) (node (lf 8120885333) (lf 137997837058056) (lf 8120885333) (lf 8120885333)) (node (lf 14093884496544365527102) (lf 936825696226508812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5167620109) (lf 6442696732) (lf 5167620109) (lf 5167620109)) (node (lf 2056381) (lf 116559775957036) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 1130511268542185492) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 1153030367264423972) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 116554675683356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821735768226848834) (lf 9371909858729212428340) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 128108608430249) (lf 1130534359494672422) (lf 128108608430249) (lf 128108608430249)) (lf 3441021)) (node (node (lf 31338833174565) (lf 117653516173342) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132676) (lf 14227767374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664576213) (lf 1130534363923857512) (lf 139104664576213) (lf 139104664576213)) (lf 13087604776))) (node (node (node (lf 11074084997) (lf 13691805772) (lf 11074084997) (lf 11074084997)) (node (lf 64325255864357) (lf 11275075624) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 891797947766325260) (lf 1810635) (lf 1810635)) (node (lf 3514795) (lf 9002749776382260445198) (lf 3514795) (lf 3514795))) (node (node (lf 5301985295) (lf 819749693805658140) (lf 5301985295) (lf 5301985295)) (node (lf 8389107757) (lf 7822230230848925761582) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 747682760361295894) (lf 7315726437) (lf 7315726437)) (node (lf 3457359) (lf 936839989877669926) (lf 3457359) (lf 3457359))) (node (node (lf 10551960965571011592206) (lf 1144052852273938460) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120453641) (lf 963870381587415094) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 138004682096696) (lf 1941613) (lf 1941613)) (lf 107214061027356)) (node (node (lf 7046766601) (lf 139646433230878) (lf 7046766601) (lf 7046766601)) (node (lf 5436465229) (lf 138552693194836) (lf 5436465229) (lf 5436465229)) (node (lf 9298262528114529304756) (lf 134150821429364) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 11544059948))) (node (node (node (lf 2617434119) (lf 1144030864524427348) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 810742497369554988) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 698139315632504846) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 7674728321559367811092) (lf 3359007) (lf 3359007))) (node (node (lf 663565) (lf 11677319196) (lf 663565) (lf 663565)) (node (lf 2089151) (lf 9150503890549486485550) (lf 2089151) (lf 2089151)) (node (lf 15906676901) (lf 137998776582166) (lf 15906676901) (lf 15906676901)) (node (lf 3195235) (lf 891820486278299716) (lf 3195235) (lf 3195235))) (node (node (lf 95119098552453) (lf 954857684640038942) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614601) (lf 7896125307828606435400) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298226494919463764140) (lf 1130534361507938372) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 98966985670686)) (node (node (lf 15772000427) (lf 9371720700947792756776) (lf 15772000427) (lf 15772000427)) (node (lf 7852433491) (lf 139654889193596) (lf 7852433491) (lf 7852433491)) (node (lf 8121131113) (lf 882780298319167496) (lf 8121131113) (lf 8121131113)) (lf 963865983540641827)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135006070465912884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154436111) (lf 9150404808059149271080) (lf 3154436111) (lf 3154436111)) (node (lf 7986667543) (lf 1130512367248523272) (lf 7986667543) (lf 7986667543)) (node (lf 14020088513050675216444) (lf 8707538819708075819020) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 13490266249) (lf 16913031292) (lf 13490266249) (lf 13490266249)) (node (lf 66524279136297) (lf 7896125292435443646508) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523604047) (lf 1130537656418992142) (lf 8523604047) (lf 8523604047)) (node (lf 3424565) (lf 891802890870915108) (lf 3424565) (lf 3424565))) (node (node (lf 30238650327047) (lf 1135017065582231580) (lf 30238650327047) (lf 30238650327047)) (node (lf 97926681079912863791333380) (lf 7896026217641687826484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 137999849816102) (lf 16040911015) (lf 16040911015)) (node (lf 3277173) (lf 9003074071839315427408) (lf 3277173) (lf 3277173))) (node (node (lf 100616656707719) (lf 900819985864507422) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 9150539935839179931724) (lf 59928820162573) (lf 59928820162573)) (node (lf 1126034063570387122) (lf 1062963871671484496) (lf 1126034063570387122) (lf 1126034063570387122)) (lf 139651063988254))) (node (node (node (lf 872488965) (lf 954873085252239432) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 963862685006020648) (lf 1466419) (lf 1466419)) (node (lf 6510256201) (lf 698139315498287116) (lf 6510256201) (lf 6510256201)) (node (lf 141304359002361) (lf 7674512145478718750734) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 112711552835717) (lf 139646432690204) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056383) (lf 117659287601196) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 1130517865612050452) (lf 1876131) (lf 1876131)) (node (lf 3260741) (lf 9002947946860493013028) (lf 3260741) (lf 3260741))) (node (node (lf 1220745) (lf 117654187327516) (lf 1220745) (lf 1220745)) (node (lf 118210990497927) (lf 138550545711156) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835670185) (lf 140748628738075) (lf 136904835670185) (lf 136904835670185)) (lf 3383707)) (node (node (lf 7046766631) (lf 138546787237918) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 136347495694414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104933028053) (lf 140754334580840) (lf 139104933028053) (lf 139104933028053)) (lf 810742501865848876))) (node (node (node (lf 13221601413) (lf 117653516173379) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593337364) (lf 139649252048936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827019) (lf 1044920335097200652) (lf 1827019) (lf 1827019)) (node (lf 3260681) (lf 936826793187803150) (lf 3260681) (lf 3260681))) (node (node (lf 95667109314694) (lf 954857684640038940) (lf 95667109314694) (lf 95667109314694)) (node (lf 2072765) (lf 819750794927980590) (lf 2072765) (lf 2072765)) (node (lf 7852630117) (lf 882790749182656534) (lf 7852630117) (lf 7852630117)) (node (lf 3342681) (lf 936856480001851448) (lf 3342681) (lf 3342681))) (node (node (lf 319523) (lf 954855485616750622) (lf 319523) (lf 319523)) (node (lf 5436416069) (lf 963870382258569270) (lf 5436416069) (lf 5436416069)) (node (lf 13429720636300764741676) (lf 10402840632) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 10939531292)) (node (node (lf 128104447402121) (lf 1144050653250650142) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027423944) (lf 1117010363385905238) (lf 14027423944) (lf 14027423944)) (node (lf 69826975260759) (lf 5239505895649074839560) (lf 69826975260759) (lf 69826975260759)) (lf 1135001672419401772))) (node (node (node (lf 10134560903) (lf 1117010368419266646) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508519) (lf 7379517379178834346028) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 738675560569667598) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 1062930883839623188) (lf 3490079) (lf 3490079))) (node (node (lf 12013707411) (lf 963869282075574300) (lf 12013707411) (lf 12013707411)) (node (lf 2105535) (lf 1116988373153202222) (lf 2105535) (lf 2105535)) (node (lf 9003074085041038983332) (lf 137999715598372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178857) (lf 8781587035567761784900) (lf 3178857) (lf 3178857))) (node (node (lf 125905424130181) (lf 1135001672419213342) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595131529) (lf 1135017065582280776) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324271) (lf 140754334285892) (lf 69826438324271) (lf 69826438324271)) (lf 109964249595934)) (node (node (lf 3020251173) (lf 783718699374067752) (lf 3020251173) (lf 3020251173)) (node (lf 5704818709) (lf 1130480481410842632) (lf 5704818709) (lf 5704818709)) (node (lf 141303956283625) (lf 7674728314962298044424) (lf 141303956283625) (lf 141303956283625)) (lf 13087653934)))) (node (node (node (node (lf 1335429) (lf 918834390481076278) (lf 1335429) (lf 1335429)) (node (lf 131403384938639) (lf 7822320299542938452008) (lf 131403384938639) (lf 131403384938639)) (node (lf 122060220809414) (lf 1130531058946473992) (lf 122060220809414) (lf 122060220809414)) (node (lf 139104664527069) (lf 1153011673955860492) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5033271307) (lf 1144052854756982908) (lf 5033271307) (lf 5033271307)) (node (lf 1405189058262892584) (lf 9371864818334892130348) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 6510338129) (lf 1130485979774369812) (lf 6510338129) (lf 6510338129)) (node (lf 3178809) (lf 90167872782372) (lf 3178809) (lf 3178809))) (node (node (lf 10256777044238822162438) (lf 13690830876) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125907840344261) (lf 9150485879449511854132) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757368004680) (lf 1130512369261789222) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309943) (lf 1153052360450097232) (lf 3309943) (lf 3309943))) (node (node (lf 127005875364007) (lf 963880277192015902) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 9150548943038434689100) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727597867093) (lf 1098992668690514000) (lf 68727597867093) (lf 68727597867093)) (lf 900827139132686376))) (node (node (node (lf 1409392645) (lf 13422362659) (lf 1409392645) (lf 1409392645)) (node (lf 16308936883) (lf 1144006672785195048) (lf 16308936883) (lf 16308936883)) (node (lf 1549291054145634376) (lf 738675560435449868) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 141304291885304) (lf 675618017350172686) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 112161729912970) (lf 900812289282998300) (lf 112161729912970) (lf 112161729912970)) (node (lf 1400987) (lf 1116987273641721900) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 1130533258775068692) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 882796790993584166) (lf 3211591) (lf 3211591))) (node (node (lf 253979) (lf 786460) (lf 253979) (lf 253979)) (node (lf 8486466154191170060422) (lf 900819986267308086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 108862053597240) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3506559)) (node (node (lf 3825541157) (lf 1117009263874179102) (lf 3825541157) (lf 3825541157)) (node (lf 61028331806735) (lf 17046683726) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641074869) (lf 1130537662727225452) (lf 136905641074869) (lf 136905641074869)) (lf 918828892922937388))) (node (node (node (lf 1105927) (lf 138546787237955) (lf 1105927) (lf 1105927)) (node (lf 134702859460773) (lf 7527055302971760164908) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056403) (lf 1071941932861472780) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 936826795738136590) (lf 3277077) (lf 3277077))) (node (node (lf 1006739465) (lf 1116987273641295900) (lf 1006739465) (lf 1006739465)) (node (lf 1564735) (lf 100067235512366) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 936833944711200790) (lf 7852564517) (lf 7852564517)) (node (lf 3490139) (lf 1044949469739221048) (lf 3490139) (lf 3490139))) (node (node (lf 1368227) (lf 1116985074618007582) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 1116992771199860790) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 1130512371275055172) (lf 139104127590605) (lf 139104127590605)) (lf 548892)) (node (node (lf 1044928033423917192) (lf 6715389554328785485864) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027423944) (lf 139652339056726) (lf 14027423944) (lf 14027423944)) (node (lf 69826975031351) (lf 1152999579059339272) (lf 69826975031351) (lf 69826975031351)) (lf 819750800632234030))) (node (node (node (lf 11208351879) (lf 786499) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 100067101294636) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804045) (lf 85221681070094) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 7305649325995941199894) (lf 3227941) (lf 3227941))) (node (node (lf 29139004465157) (lf 954863182198259740) (lf 29139004465157) (lf 29139004465157)) (node (lf 581699) (lf 9150539919346505515054) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1130512369127571492) (lf 7047274567) (lf 7047274567)) (node (lf 3309929) (lf 1153049061109858372) (lf 3309929) (lf 3309929))) (node (node (lf 8412490009117514285188) (lf 900815587817930782) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044945627757707400) (lf 117661166649416) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773485231) (lf 1130531063107223622) (lf 140203773485231) (lf 140203773485231)) (lf 13086867486)) (node (node (lf 7315234829) (lf 9371729708147047514152) (lf 7315234829) (lf 7315234829)) (node (lf 134705007206597) (lf 1130484879457419272) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712106216) (lf 8560226073697495678984) (lf 16712106216) (lf 16712106216)) (lf 1144021519413788718)))) (node (node (node (node (lf 1335431) (lf 100066497658934) (lf 1335431) (lf 1335431)) (node (lf 1071952929991475342) (lf 9298059825442386935848) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122060220711062) (lf 1130534357481406472) (lf 122060220711062) (lf 122060220711062)) (node (lf 9335178535360133824700) (lf 936825693676175372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 13624270987) (lf 112155286552604) (lf 13624270987) (lf 13624270987)) (node (lf 1564861) (lf 1116987273641574444) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 1130494775867523092) (lf 876645) (lf 876645)) (node (lf 3359035) (lf 1153029267752779812) (lf 3359035) (lf 3359035))) (node (node (lf 14429642887) (lf 6443089948) (lf 14429642887) (lf 14429642887)) (node (lf 8412634141899923931268) (lf 12080234548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757367775272) (lf 1130531060959739942) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3219847) (lf 140753327013996) (lf 3219847) (lf 3219847))) (node (node (lf 8486322021408760414342) (lf 112156629106718) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301325) (lf 136353133035596) (lf 121510062301325) (lf 121510062301325)) (node (lf 112434528969722038816768052) (lf 140754334384208) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 963877533915988008))) (node (node (node (lf 4630683653) (lf 1144024269602144328) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 9298113868637915480104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761931) (lf 85221546852364) (lf 761931) (lf 761931)) (node (lf 3260675) (lf 7305649321597894688782) (lf 3260675) (lf 3260675))) (node (node (lf 2080497675) (lf 11274616860) (lf 2080497675) (lf 2080497675)) (node (lf 4094074925) (lf 139649520484396) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 137998642364436) (lf 1990851) (lf 1990851)) (node (lf 3342663) (lf 7305793449980110340134) (lf 3342663) (lf 3342663))) (node (node (lf 10478164998020038606868) (lf 16643981340) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4899528773) (lf 7896125297933001785398) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 127553751547960) (lf 16040960235) (lf 16040960235)) (lf 92369915805724)) (node (node (lf 57728185999397) (lf 1117010363385823262) (lf 57728185999397) (lf 57728185999397)) (node (lf 100948774286038799349235726) (lf 9150548947436481200212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134705544077493) (lf 138004547944556) (lf 134705544077493) (lf 134705544077493)) (lf 107213927071788))) (node (node (node (lf 4764803079) (lf 963886881576763476) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675319574676) (lf 7379508371979579588652) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956932425629850) (lf 85221547360268) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375389) (lf 6051207677487115059220) (lf 3375389) (lf 3375389))) (node (node (lf 5435940873) (lf 819750793317302300) (lf 5435940873) (lf 5435940873)) (node (lf 8523341871) (lf 7896107279136445759534) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 1130534358420930582) (lf 15638241477) (lf 15638241477)) (node (lf 3408225) (lf 129750291808312) (lf 3408225) (lf 3408225))) (node (node (lf 88253503491431971867082756) (lf 819749693805658142) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455614661) (lf 138550679928886) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413930598604) (lf 1130531062973005892) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 94568939094046)) (node (node (lf 1400875) (lf 7895981175048344272936) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 17046683744) (lf 16309215443) (lf 16309215443)) (node (lf 66528440393785) (lf 747672308692598792) (lf 66528440393785) (lf 66528440393785)) (lf 918829986596020270))) (node (node (node (lf 13356032135) (lf 138551552344160) (lf 13356032135) (lf 13356032135)) (node (lf 855784546461073558) (lf 7527172396562072010796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 891797947900542990) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 1153029266813255702) (lf 3162407) (lf 3162407))) (node (node (lf 14295408787) (lf 1116992771199516700) (lf 14295408787) (lf 14295408787)) (node (lf 1630403) (lf 9371909855430677545006) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1130533259848810532) (lf 7449927719) (lf 7449927719)) (node (lf 3309933) (lf 9002947965552190685254) (lf 3309933) (lf 3309933))) (node (node (lf 30239724216359) (lf 11677319198) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 136352864600136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407344877742) (lf 1130534361642156102) (lf 131407344877742) (lf 131407344877742)) (lf 10939531294)) (node (node (lf 130303739076749) (lf 98967321215016) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 1130493675550572552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040507) (lf 6051171644292049518604) (lf 1040507) (lf 1040507)) (lf 98961281540148))))) (node (node (node (node (node (lf 286725) (lf 13087703092) (lf 286725) (lf 286725)) (node (lf 8707709974640019669132) (lf 7896026211044618059816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7986667603) (lf 882790748243132424) (lf 7986667603) (lf 7986667603)) (node (lf 2072701) (lf 8707529812508821061644) (lf 2072701) (lf 2072701))) (node (node (lf 13490004103) (lf 16644595832) (lf 13490004103) (lf 13490004103)) (node (lf 855784546461073558) (lf 9371846803936382615596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376054863) (lf 1062934733740933134) (lf 6376054863) (lf 6376054863)) (node (lf 3244337) (lf 7674593222366639472676) (lf 3244337) (lf 3244337))) (node (node (lf 954862087049461892) (lf 963880277192015900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 55531042086981) (lf 139649654702126) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 140748494503963) (lf 15638257863) (lf 15638257863)) (node (lf 3309935) (lf 9003056057440805912656) (lf 3309935) (lf 3309935))) (node (node (lf 100617059377319) (lf 12080021534) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 1117004865827618892) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986913395) (lf 140754334302278) (lf 7986913395) (lf 7986913395)) (lf 138549404860446))) (node (node (node (lf 1335443) (lf 1135007169977540662) (lf 1335443) (lf 1335443)) (node (lf 385065) (lf 9150503887250951602216) (lf 385065) (lf 385065)) (node (lf 6510272585) (lf 140747891343368) (lf 6510272585) (lf 6510272585)) (node (lf 1153061709118554302) (lf 1153035863212032012) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 5167751181) (lf 245788) (lf 5167751181) (lf 5167751181)) (node (lf 1564851) (lf 9150539918246993887276) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 891797948303196180) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 8560226089090658467876) (lf 3547567) (lf 3547567))) (node (node (lf 1237141) (lf 14227767324) (lf 1237141) (lf 1237141)) (node (lf 98531217785703672605851654) (lf 12080382004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 1130537658029604902) (lf 136904835899593) (lf 136904835899593)) (lf 3506557)) (node (node (lf 57727112241189) (lf 6443089950) (lf 57727112241189) (lf 57727112241189)) (node (lf 8117504253868195217548) (lf 14362001486) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664576181) (lf 1130537662458789992) (lf 139104664576181) (lf 139104664576181)) (lf 1134999476013858856))) (node (node (node (lf 13221568645) (lf 1135019264605519939) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864341) (lf 1116985074618466344) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056413) (lf 1130512367516958732) (lf 2056413) (lf 2056413)) (node (lf 3383707) (lf 738668412133474318) (lf 3383707) (lf 3383707))) (node (node (lf 43433863667727) (lf 900814488306286620) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107741) (lf 7896017207143898185774) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 1130494776001740822) (lf 7852597349) (lf 7852597349)) (node (lf 3211609) (lf 1153035864956862502) (lf 3211609) (lf 3211609))) (node (node (lf 10551960982613777399830) (lf 783718697226534942) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7047028807) (lf 12214452278) (lf 7047028807) (lf 7047028807)) (node (lf 68726792478797) (lf 134150821412920) (lf 68726792478797) (lf 68726792478797)) (lf 100066497314844)) (node (node (lf 57728185999369) (lf 16643981342) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223439) (lf 139652204838996) (lf 6510223439) (lf 6510223439)) (node (lf 69827109511255) (lf 138005084815476) (lf 69827109511255) (lf 69827109511255)) (lf 13087637548))) (node (node (node (lf 4764917767) (lf 117660831187030) (lf 4764917767) (lf 4764917767)) (node (lf 65424767508531) (lf 98967589650476) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321693) (lf 698140415144149006) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 1153029266679037972) (lf 3408159) (lf 3408159))) (node (node (lf 663561) (lf 1116988373152940060) (lf 663561) (lf 663561)) (node (lf 12819292335) (lf 963865983540903982) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 140754333909014) (lf 16443547845) (lf 16443547845)) (node (lf 3228003) (lf 1153030369411907652) (lf 3228003) (lf 3228003))) (node (node (lf 125905692598437) (lf 963864884028997662) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147913) (lf 112163608428616) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413527748780) (lf 1130537660042870852) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 98960543219742)) (node (node (lf 11745452171) (lf 6715398561528040243240) (lf 11745452171) (lf 11745452171)) (node (lf 5704933397) (lf 85221681618958) (lf 5704933397) (lf 5704933397)) (node (lf 66528306077753) (lf 936823494652919816) (lf 66528306077753) (lf 66528306077753)) (lf 963865988708352046)))) (node (node (node (node (lf 1106053) (lf 1144013272338382900) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 9371765736944066543656) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 936833943771676680) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050138345532) (lf 7305649320498383061004) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 900812293645844612) (lf 17046986878) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 66524279119913) (lf 112161729380396) (lf 66524279119913) (lf 66524279119913)) (node (lf 6375989279) (lf 137998239711246) (lf 6375989279) (lf 6375989279)) (node (lf 3506485) (lf 936838887815708708) (lf 3506485) (lf 3506485))) (node (node (lf 47832447049751) (lf 112155421147164) (lf 47832447049751) (lf 47832447049751)) (node (lf 97926681115941660810297348) (lf 819754094670823476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 882796796832153638) (lf 15503777959) (lf 15503777959)) (node (lf 3162487) (lf 1062963869188456528) (lf 3162487) (lf 3162487))) (node (node (lf 127005875314855) (lf 100062001020958) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551661581) (lf 9298113888429124780108) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1130533262801600592) (lf 2007157) (lf 2007157)) (lf 774711505823563816))) (node (node (node (lf 1409359877) (lf 963880277192015907) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 92365419823144) (lf 3691421747) (lf 3691421747)) (node (lf 8120967253) (lf 666609718919331852) (lf 8120967253) (lf 8120967253)) (node (lf 17249067261) (lf 6051207674188580175886) (lf 17249067261) (lf 17249067261))) (node (node (lf 94567463469188) (lf 774711497837576220) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466539) (lf 9150548925446248644652) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 1044920335634071572) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 936838890366042148) (lf 3293509) (lf 3293509))) (node (node (lf 10067542152) (lf 14362001436) (lf 10067542152) (lf 10067542152)) (node (lf 127008023044231) (lf 139650057355316) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129425608) (lf 140754334040102) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408255)) (node (node (lf 31338833174537) (lf 139646433083422) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898083468) (lf 139646433230926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028021) (lf 1071986464089030764) (lf 139104933028021) (lf 139104933028021)) (lf 810742495423397932))) (node (node (node (lf 11074183301) (lf 639011) (lf 11074183301) (lf 11074183301)) (node (lf 99517816152213) (lf 9298275998224501112872) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056415) (lf 1130531059214909452) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 140747018272782) (lf 3293449) (lf 3293449))) (node (node (lf 11678113930) (lf 963864884028997660) (lf 11678113930) (lf 11678113930)) (node (lf 12685058221) (lf 7822239238048180518958) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 1130511268676403222) (lf 7315693637) (lf 7315693637)) (node (lf 3359067) (lf 140750642249784) (lf 3359067) (lf 3359067))) (node (node (lf 352291) (lf 963862685005709342) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 117659958689846) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 16845291576) (lf 139104127639757) (lf 139104127639757)) (lf 13087014940)) (node (node (lf 128104447385737) (lf 1144052852273938462) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027423944) (lf 1144031961552781398) (lf 14027423944) (lf 14027423944)) (node (lf 69826975260727) (lf 7674476113383164837896) (lf 69826975260727) (lf 69826975260727)) (lf 1144008874291871788))) (node (node (node (lf 11208302727) (lf 1135024762163740739) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508503) (lf 7527091331768779194412) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369933) (lf 738668412469018638) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 6125057705276382412822) (lf 3522847) (lf 3522847))) (node (node (lf 12013723795) (lf 98962489376796) (lf 12013723795) (lf 12013723795)) (node (lf 2105533) (lf 1135002771931119662) (lf 2105533) (lf 2105533)) (node (lf 1892455) (lf 882795697320525860) (lf 1892455) (lf 1892455)) (node (lf 3211625) (lf 9002947964452679057476) (lf 3211625) (lf 3211625))) (node (node (lf 99517413499013) (lf 1144008871808172062) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035209) (lf 1144024264971239496) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438291503) (lf 936857584546742342) (lf 69826438291503) (lf 69826438291503)) (lf 112161125400606)) (node (node (lf 7315234859) (lf 95668786282536) (lf 7315234859) (lf 7315234859)) (node (lf 7852433429) (lf 698136016694919176) (lf 7852433429) (lf 7852433429)) (node (lf 140754200461544) (lf 8560172030501967134728) (lf 140754200461544) (lf 140754200461544)) (lf 1116988376039227438)))) (node (node (node (node (lf 1597573) (lf 954863187500105782) (lf 1597573) (lf 1597573)) (node (lf 131404458745999) (lf 7896107275837910876200) (lf 131404458745999) (lf 131404458745999)) (node (lf 999917328870719638) (lf 1062934733338279944) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345131196) (lf 747674507715854348) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 9597722763) (lf 92361661333532) (lf 9597722763) (lf 9597722763)) (node (lf 516157) (lf 954857684640317484) (lf 516157) (lf 516157)) (node (lf 6510321745) (lf 738675560972320788) (lf 6510321745) (lf 6510321745)) (node (lf 3211577) (lf 7305793448880598712356) (lf 3211577) (lf 3211577))) (node (node (lf 12282159251) (lf 1117004865827602460) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 9371846808334429126708) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757368004648) (lf 936839992360697894) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342711) (lf 1062977063327989864) (lf 3342711) (lf 3342711))) (node (node (lf 6715398561535624495238) (lf 13422362654) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130305886871749) (lf 9371909871923351961676) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727597867061) (lf 1130537660848177232) (lf 68727597867061) (lf 68727597867061)) (lf 918841537642201128))) (node (node (node (lf 2483134469) (lf 13423108168) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 7896161319033439420456) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248285167688) (lf 1130493675819008012) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3187075) (lf 6125057700878335901710) (lf 3187075) (lf 3187075))) (node (node (lf 918828891447050372) (lf 954855485616750620) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056363) (lf 1135001672419639340) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 1071941933398343700) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 936839987327336486) (lf 3227975) (lf 3227975))) (node (node (lf 1269907) (lf 136347495694364) (lf 1269907) (lf 1269907)) (node (lf 1035945575395639430) (lf 7896107283534492270646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129196200) (lf 138001997414456) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539327)) (node (node (lf 2751766537) (lf 1144030862041055262) (lf 2751766537) (lf 2751766537)) (node (lf 61028197556295) (lf 1144050653250650190) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664461525) (lf 129750291808283) (lf 139104664461525) (lf 139104664461525)) (lf 918828887084392492))) (node (node (node (lf 1006706695) (lf 139646433083459) (lf 1006706695) (lf 1006706695)) (node (lf 134702322458773) (lf 95669054717996) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 1130534357749841932) (lf 1728667) (lf 1728667)) (node (lf 3162391) (lf 1153035863346249742) (lf 3162391) (lf 3162391))) (node (node (lf 122893) (lf 1135001672419213340) (lf 122893) (lf 122893)) (node (lf 4228309023) (lf 9150404811357684154414) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 1130531059885998102) (lf 6778560549) (lf 6778560549)) (node (lf 3539291) (lf 1098992666072973368) (lf 3539291) (lf 3539291))) (node (node (lf 1400995) (lf 1134999473395925022) (lf 1400995) (lf 1400995)) (node (lf 7047094345) (lf 1135007169977778230) (lf 7047094345) (lf 7047094345)) (node (lf 139104127590573) (lf 936856485035114564) (lf 139104127590573) (lf 139104127590573)) (lf 1597468)) (node (node (lf 1044928033423917192) (lf 7379472340983537303592) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5839167571) (lf 9372062999808240975958) (lf 5839167571) (lf 5839167571)) (node (lf 113038991888536552793096246) (lf 738665109437841416) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 878301994572759086))) (node (node (node (lf 13355835527) (lf 1597536) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855654) (lf 9150404810258172526636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353237) (lf 137998239203342) (lf 16980353237) (lf 16980353237)) (node (lf 3260709) (lf 7674584207470803320854) (lf 3260709) (lf 3260709))) (node (node (lf 46732801187861) (lf 963870381587218460) (lf 46732801187861) (lf 46732801187861)) (node (lf 614467) (lf 9371900848231422787630) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1044925283906158628) (lf 7047274535) (lf 7047274535)) (node (lf 3342697) (lf 1062957272118689860) (lf 3342697) (lf 3342697))) (node (node (lf 8412526037914533249156) (lf 95662746484766) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249747592) (lf 9150548940839411433544) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140203773452463) (lf 1062958374113345606) (lf 140203773452463) (lf 140203773452463)) (lf 116559171977246)) (node (node (lf 59926403915789) (lf 6715425583125804515368) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 698140414741495816) (lf 134704470204565) (lf 134704470204565)) (node (lf 17181909224) (lf 9002947931467330224136) (lf 17181909224) (lf 17181909224)) (lf 819754099167117364)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260750) (lf 9371846801737359360040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 1098963530357309448) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089087) (lf 1062926485121597452) (lf 2089087) (lf 2089087))) (node (node (lf 7453250302387237781643) (lf 5234737180) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548467) (lf 1135001672419491884) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 85222083723284) (lf 942181) (lf 942181)) (node (lf 3391803) (lf 7674737337554715590692) (lf 3391803) (lf 3391803))) (node (node (lf 14429905047) (lf 639004) (lf 14429905047) (lf 14429905047)) (node (lf 8412670170696942895236) (lf 116560312827956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757233557544) (lf 1062940781927301158) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3375485)) (node (node (lf 8486322024707295297670) (lf 13690830878) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323533) (lf 138552156323916) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104933028083) (lf 1062977065811017832) (lf 139104933028083) (lf 139104933028083)) (lf 92369916264488))) (node (node (node (lf 4630814725) (lf 954875282128011340) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 117659019165736) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 137998104985612) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3285391) (lf 7674584203072756809742) (lf 3285391) (lf 3285391))) (node (node (lf 2080497671) (lf 1116985074618007580) (lf 2080497671) (lf 2080497671)) (node (lf 4094074909) (lf 9298276000423524368428) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 140754333892628) (lf 1990819) (lf 1990819)) (node (lf 3293515) (lf 7674728331454972461094) (lf 3293515) (lf 3293515))) (node (node (lf 10478164998020038606860) (lf 16912449564) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259987013) (lf 918834385984782390) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 138004279394360) (lf 15906726059) (lf 15906726059)) (lf 94568939094044)) (node (node (lf 57727112224777) (lf 1144031961552699422) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 9371909876321398472788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298276040563618513108) (lf 140754334613612) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 954857689941966892))) (node (node (node (lf 1543626759) (lf 116561319559252) (lf 1543626759) (lf 1543626759)) (node (lf 1098977826827436180) (lf 7527082324569524437036) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 137998105493516) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 7305649324896429572116) (lf 3391773) (lf 3391773))) (node (node (lf 663567) (lf 954858784151683100) (lf 663567) (lf 663567)) (node (lf 8523341855) (lf 109962840309806) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 1098963531296833558) (lf 15638241445) (lf 15638241445)) (node (lf 3490145) (lf 7674737355146901635140) (lf 3490145) (lf 3490145))) (node (node (lf 88255274378863047984037892) (lf 900814488306286622) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 139650191573046) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598572) (lf 1062957274601717828) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 107213926793246)) (node (node (lf 3154485291) (lf 94569274638376) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 1135043453861691488) (lf 14430134419) (lf 14430134419)) (node (lf 8121147497) (lf 7231871349203642138632) (lf 8121147497) (lf 8121147497)) (lf 918841538044854318))) (node (node (node (lf 7305658333200028598407) (lf 139648916504672) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 104465887019174) (lf 900814488709169196) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510338135) (lf 1130512367651176462) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 1153030366324899862) (lf 3211559) (lf 3211559))) (node (node (lf 117110136283283) (lf 1135007169977434140) (lf 117110136283283) (lf 117110136283283)) (node (lf 1663171) (lf 11677728814) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1071946881670430756) (lf 7986798663) (lf 7986798663)) (node (lf 3162479) (lf 936857582063714374) (lf 3162479) (lf 3162479))) (node (node (lf 88858040197222780681601030) (lf 1116988373152940062) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 138551887888456) (lf 15772262603) (lf 15772262603)) (node (lf 139654017663150) (lf 1098987171132375110) (lf 139654017663150) (lf 139654017663150)) (lf 13087014942)) (node (node (lf 846771849111306380) (lf 7379517376979811090472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098995421161226388) (lf 747682759421771784) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072827) (lf 7674485122781442850828) (lf 2072827) (lf 2072827)) (lf 963869282075697204))))) (node (node (node (node (node (lf 155655) (lf 1116991674574110772) (lf 155655) (lf 155655)) (node (lf 1062952877763625100) (lf 819747497601056808) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7986667591) (lf 1130511267736879112) (lf 7986667591) (lf 7986667591)) (node (lf 14020088513050675347548) (lf 6051207673089068548108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11342520453) (lf 16912769148) (lf 11342520453) (lf 11342520453)) (node (lf 31339772813353) (lf 918828887218683948) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523604055) (lf 1071941932995690510) (lf 8523604055) (lf 8523604055)) (node (lf 3375413) (lf 8560036937906308562980) (lf 3375413) (lf 3375413))) (node (node (lf 1237015) (lf 13422362652) (lf 1237015) (lf 1237015)) (node (lf 46734412128261) (lf 9372080992216517935150) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 140754334023716) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 1044949470678941776) (lf 3482023) (lf 3482023))) (node (node (lf 96218610196615) (lf 1135006070465789982) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162629) (lf 1135019264605536332) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 1044949473161969744) (lf 16443662515) (lf 16443662515)) (lf 138546787147806))) (node (node (node (lf 7158066364012550996100) (lf 1144014371850010678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 368681) (lf 9298077839840896450600) (lf 368681) (lf 368681)) (node (lf 8120967255) (lf 140754333794312) (lf 8120967255) (lf 8120967255)) (node (lf 1153061709118423230) (lf 1062926485793112076) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 42334217805837) (lf 136347495153692) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564843) (lf 9298113870836938735660) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 1130512368053829652) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 8707800041680603316260) (lf 3178821) (lf 3178821))) (node (node (lf 10134659209) (lf 1117009263874179100) (lf 10134659209) (lf 10134659209)) (node (lf 98531217821732469624815622) (lf 1135006070466150452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899561) (lf 91269867946022) (lf 136904835899561) (lf 136904835899561)) (lf 3539325)) (node (node (lf 3825541159) (lf 639006) (lf 3825541159) (lf 3825541159)) (node (lf 8707800064226900869260) (lf 1117010363385823310) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 134706483601589) (lf 127553751662696) (lf 134706483601589) (lf 134706483601589)) (lf 783720904101576748))) (node (node (node (lf 10000375941) (lf 1144026466477916236) (lf 10000375941) (lf 10000375941)) (node (lf 64324987297813) (lf 136350717116456) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 936833944040112140) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 7674593210272011567118) (lf 3178761) (lf 3178761))) (node (node (lf 95667109314694) (lf 918828887084204060) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548469) (lf 98967723868206) (lf 1548469) (lf 1548469)) (node (lf 7047258181) (lf 85222217941014) (lf 7047258181) (lf 7047258181)) (node (lf 3277145) (lf 1062940779444273190) (lf 3277145) (lf 3277145))) (node (node (lf 10551960982613777399822) (lf 819747494782369822) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4899528713) (lf 1116992771199713334) (lf 4899528713) (lf 4899528713)) (node (lf 68726792478765) (lf 138005084799032) (lf 68726792478765) (lf 68726792478765)) (lf 109964249595932)) (node (node (lf 92919941079177) (lf 16912449566) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223437) (lf 9372062998708729348180) (lf 6510223437) (lf 6510223437)) (node (lf 69827109511223) (lf 140754334679156) (lf 69827109511223) (lf 69827109511223)) (lf 1116987276527599660))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (node (lf 34638441930775) (lf 9297969755648862617644) (lf 34638441930775) (lf 34638441930775)) (node (lf 6241820749) (lf 1130485979371716622) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 1153030366190682132) (lf 3440927) (lf 3440927))) (node (node (lf 1543675923) (lf 1135002771930857500) (lf 1543675923) (lf 1543675923)) (node (lf 17114325175) (lf 95663954706478) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 747687708499165220) (lf 16443547813) (lf 16443547813)) (node (lf 3309923) (lf 8560226106682844512324) (lf 3309923) (lf 3309923))) (node (node (lf 99517145063557) (lf 11543085086) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035269) (lf 963880277192065096) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 107762542362692) (lf 1957999) (lf 1957999)) (lf 100066497314846)) (node (node (lf 15772016811) (lf 7379481348182792060968) (lf 15772016811) (lf 15772016811)) (node (lf 6241820693) (lf 129752774959212) (lf 6241820693) (lf 6241820693)) (node (lf 8121131065) (lf 1044909887320424456) (lf 8121131065) (lf 8121131065)) (lf 95668451147822)))) (node (node (node (node (lf 1138821) (lf 900819991971561526) (lf 1138821) (lf 1138821)) (node (lf 7449468943) (lf 7527172394363048755240) (lf 7449468943) (lf 7449468943)) (node (lf 118211661586583) (lf 1130517864806744072) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 7674584201973245181964) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1138699) (lf 17047249022) (lf 1138699) (lf 1138699)) (node (lf 11511308765289750364200) (lf 9150503889449974857772) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8523603999) (lf 140754333843470) (lf 8523603999) (lf 8523603999)) (node (lf 3359031) (lf 1044925280483213348) (lf 3359031) (lf 3359031))) (node (node (lf 47832446984199) (lf 954875276826345500) (lf 47832446984199) (lf 47832446984199)) (node (lf 97926681115943859833552900) (lf 7896107282434980642868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1071984270166769830) (lf 1130511269750145062) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3252619) (lf 1153051260938453072) (lf 3252619) (lf 3252619))) (node (node (lf 127004935774343) (lf 1116992771199516702) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827939109294114947084) (lf 963882476886474828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727329415253) (lf 1071971070926241872) (lf 68727329415253) (lf 68727329415253)) (lf 783718705078321192))) (node (node (node (lf 2483101701) (lf 963880282359513160) (lf 2483101701) (lf 2483101701)) (node (lf 12282405043) (lf 11274928168) (lf 12282405043) (lf 12282405043)) (node (lf 8120967241) (lf 1130484879725854732) (lf 8120967241) (lf 8120967241)) (node (lf 17249067257) (lf 7305586271203111387150) (lf 17249067257) (lf 17249067257))) (node (node (lf 112159649513604) (lf 783718697226534940) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466523) (lf 9371909854331165917228) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 1130531059751780372) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 1153035864822644772) (lf 3342661) (lf 3342661))) (node (node (lf 1269787) (lf 1117010363385823260) (lf 1269787) (lf 1269787)) (node (lf 963880284776317062) (lf 9298276004821570879540) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129425576) (lf 107762541953080) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3441023)) (node (node (lf 57728185999399) (lf 963886874261880862) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806791) (lf 16643981390) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905641205973) (lf 1130534364192292972) (lf 136905641205973) (lf 136905641205973)) (lf 819749701120606252))) (node (node (node (lf 13221666949) (lf 1597518) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573477) (lf 9372062974519473537064) (lf 134702322573477) (lf 134702322573477)) (node (lf 1826971) (lf 1062934733606715404) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 8560226076996030562318) (lf 3326217) (lf 3326217))) (node (node (lf 11678113926) (lf 94564442800156) (lf 11678113926) (lf 11678113926)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 891797948437413910) (lf 7315693605) (lf 7315693605)) (node (lf 3391835) (lf 936857579513495608) (lf 3391835) (lf 3391835))) (node (node (lf 417827) (lf 92365419511838) (lf 417827) (lf 417827)) (node (lf 7047028805) (lf 9150548930943806783542) (lf 7047028805) (lf 7047028805)) (node (lf 139104127639725) (lf 17181925432) (lf 139104127639725) (lf 139104127639725)) (lf 286748)) (node (node (lf 92919873962120) (lf 6420241649148895789096) (lf 92919873962120) (lf 92919873962120)) (node (lf 1712332) (lf 136353804124246) (lf 1712332) (lf 1712332)) (node (lf 69826975162455) (lf 1152998479547695112) (lf 69826975162455) (lf 69826975162455)) (lf 810743601377476654))) (node (node (node (lf 13355786375) (lf 786467) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258023) (lf 7822239236948668891180) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241755165) (lf 747682759824424974) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 738672806019235862) (lf 3178789) (lf 3178789))) (node (node (lf 7748434236364146507923) (lf 12080021532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17181425852) (lf 1144009971320078382) (lf 17181425852) (lf 17181425852)) (node (lf 7449944167) (lf 1130511269615927332) (lf 7449944167) (lf 7449944167)) (node (lf 3228009) (lf 936856482552086596) (lf 3228009) (lf 3228009))) (node (node (lf 125906229502117) (lf 810743593928343582) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747652) (lf 7896161336625625464904) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826438094895) (lf 1130517868967493702) (lf 69826438094895) (lf 69826438094895)) (lf 112155286855710)) (node (node (lf 3020201997) (lf 9150368779262130241576) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 1130481580922486792) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200461544) (lf 7674737322161552801800) (lf 140754200461544) (lf 140754200461544)) (lf 1135002774548742190)))) (node (node (node (node (lf 1138823) (lf 963870381587324982) (lf 1138823) (lf 1138823)) (node (lf 855780147877691534) (lf 109962437656616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122060220809366) (lf 1130533257969762312) (lf 122060220809366) (lf 122060220809366)) (node (lf 9445872513900345000124) (lf 7674593209172499939340) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13624254603) (lf 94560953024540) (lf 13624254603) (lf 13624254603)) (node (lf 1007679) (lf 963864884029276204) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348688) (lf 1130493676355878932) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277113) (lf 7674728330355460833316) (lf 3277113) (lf 3277113))) (node (node (lf 14429642899) (lf 1135019264605519900) (lf 14429642899) (lf 14429642899)) (node (lf 8412670172896167502018) (lf 112162266251316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282128667113555558440) (lf 1130517866820010022) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3449251) (lf 1071986461606002796) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707362447522) (lf 1117002666804314142) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130306155323589) (lf 13690994764) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329300533) (lf 114359612129360) (lf 68727329300533) (lf 68727329300533)) (lf 954870334661230632))) (node (node (node (lf 4630618117) (lf 13423370312) (lf 4630618117) (lf 4630618117)) (node (lf 16308953267) (lf 116559507521576) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248956272712) (lf 747682759690207244) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3195139) (lf 738668407972724750) (lf 3195139) (lf 3195139))) (node (node (lf 112161729912964) (lf 963862685005709340) (lf 112161729912964) (lf 112161729912964)) (node (lf 9224227824150015983770) (lf 136350985551916) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 1130534358286712852) (lf 1925315) (lf 1925315)) (node (lf 3260743) (lf 1044926379994841126) (lf 3260743) (lf 3260743))) (node (node (lf 1269899) (lf 138546787385372) (lf 1269899) (lf 1269899)) (node (lf 1646665) (lf 109963377180726) (lf 1646665) (lf 1646665)) (node (lf 1117020815994978472) (lf 114359611818040) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 10938990620)) (node (node (lf 7046766629) (lf 117654187327518) (lf 7046766629) (lf 7046766629)) (node (lf 61029271330887) (lf 1144052852273938510) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104664461493) (lf 129752774918252) (lf 139104664461493) (lf 139104664461493)) (lf 918841537910636588))) (node (node (node (lf 1543577607) (lf 139651063988302) (lf 1543577607) (lf 1543577607)) (node (lf 846776247694688404) (lf 9150368781461153497132) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056395) (lf 1098963530625744908) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 1153049057485979662) (lf 3277079) (lf 3277079))) (node (node (lf 5435940877) (lf 1144008871808172060) (lf 5435940877) (lf 5435940877)) (node (lf 8523341879) (lf 9297978763947629002798) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 1062934734277804054) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 114357128790072) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 1144006672784883742) (lf 1466531) (lf 1466531)) (node (lf 5436416009) (lf 1144014369366736950) (lf 5436416009) (lf 5436416009)) (node (lf 130307497500845) (lf 1130517868833275972) (lf 130307497500845) (lf 130307497500845)) (lf 139648916504604)) (node (node (lf 127554691580040) (lf 7527046293573482151976) (lf 127554691580040) (lf 127554691580040)) (node (lf 14430150867) (lf 16643981408) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 7674584199774221926408) (lf 2039929) (lf 2039929)) (lf 900827139535339566))) (node (node (node (lf 11208417415) (lf 136352529055840) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 9297978762848117375020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353229) (lf 882790748645785614) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 8560027923010472411158) (lf 3309861) (lf 3309861))) (node (node (lf 10182981059645083369476) (lf 100062001020956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 680003) (lf 117659421818926) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 1130531060825522212) (lf 7986864231) (lf 7986864231)) (node (lf 3195245) (lf 8560226107782356140102) (lf 3195245) (lf 3195245))) (node (node (lf 8412526040113556504708) (lf 963865983540641822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 9298122893429356281928) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139654017663206) (lf 1130533262130511942) (lf 139654017663206) (lf 139654017663206)) (lf 116553870237726)) (node (node (lf 95119232770189) (lf 7379508369780556333096) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 1130485978969063432) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140754200461544) (lf 1153035862943596552) (lf 140754200461544) (lf 140754200461544)) (lf 900827139937992756)))) (node (node (node (node (lf 1204363) (lf 13087719478) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 7822338313941447966760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510272597) (lf 1130537656016338952) (lf 6510272597) (lf 6510272597)) (node (lf 14093884496544902529086) (lf 7674728317161321299980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1155085) (lf 116553869934620) (lf 1155085) (lf 1155085)) (node (lf 1548459) (lf 1144008871808450604) (lf 1548459) (lf 1548459)) (node (lf 942183) (lf 137998641856532) (lf 942183) (lf 942183)) (node (lf 3506491) (lf 8560181053094384680996) (lf 3506491) (lf 3506491))) (node (node (lf 118209782145171) (lf 136347495546908) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670172895966150788) (lf 963869282746941492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 1130533259983028262) (lf 136904835915977) (lf 136904835915977)) (lf 3391869)) (node (node (lf 1384489) (lf 1117004865827602462) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 139651667968076) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905641320661) (lf 1130533264412213352) (lf 136905641320661) (lf 136905641320661)) (lf 11274616867))) (node (node (node (lf 9463472261) (lf 954875276826345539) (lf 9463472261) (lf 9463472261)) (node (lf 64324987412517) (lf 9150548923247225389096) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 882790748511567884) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 8560027918612425900046) (lf 3350935) (lf 3350935))) (node (node (lf 3154370575) (lf 1134999473395925020) (lf 3154370575) (lf 3154370575)) (node (lf 8389107765) (lf 9372062976718496792620) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 738675561106538518) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 1153029267886997542) (lf 3457357) (lf 3457357))) (node (node (lf 85837127663780156267462668) (lf 17046683676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 112162400469046) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 129752774836280) (lf 16040943819) (lf 16040943819)) (lf 107213926793244)) (node (node (lf 3825541129) (lf 786462) (lf 3825541129) (lf 3825541129)) (node (lf 1712209) (lf 14227865684) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618513076) (lf 1130537662861443182) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 963864884028997667))) (node (node (node (lf 2617368583) (lf 14227767363) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 7822230229749414133804) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 140747891376140) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 7674584206371291693076) (lf 3490077) (lf 3490077))) (node (node (lf 106505) (lf 963865983540641820) (lf 106505) (lf 106505)) (node (lf 1564855) (lf 9150485876150976970798) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 1130537656955863062) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 8560181070686570725444) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 918828887084204062) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 110514274869385) (lf 9298276005921082507318) (lf 110514274869385) (lf 110514274869385)) (node (lf 1067481769849749676) (lf 1130533261996294212) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 95668450738206)) (node (node (lf 11745468587) (lf 9150359772062875484200) (lf 11745468587) (lf 11745468587)) (node (lf 16309182611) (lf 138555109113976) (lf 16309182611) (lf 16309182611)) (node (lf 66528440295481) (lf 7674593206973476683784) (lf 66528440295481) (lf 66528440295481)) (lf 107214061289518))) (node (node (node (lf 1122313) (lf 139651063988320) (lf 1122313) (lf 1122313)) (node (lf 104465887019158) (lf 7896107278036934131756) (lf 104465887019158) (lf 104465887019158)) (node (lf 6510338127) (lf 936833944174329870) (lf 6510338127) (lf 6510338127)) (node (lf 3260711) (lf 1062931983351250966) (lf 3260711) (lf 3260711))) (node (node (lf 12147925125) (lf 1144014369366392860) (lf 12147925125) (lf 12147925125)) (node (lf 1728707) (lf 1144009971320225838) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 1130534359360454692) (lf 7986798631) (lf 7986798631)) (node (lf 3211631) (lf 1153035867104346182) (lf 3211631) (lf 3211631))) (node (node (lf 88859811120685952419553314) (lf 98961281417246) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13758980235) (lf 139651399532616) (lf 13758980235) (lf 13758980235)) (node (lf 139654017630382) (lf 1130537660177088582) (lf 139654017630382) (lf 139654017630382)) (lf 548894)) (node (node (lf 1062952877763674276) (lf 7527091329569755938856) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002017000365523092) (lf 1130494775062216712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 1152999579327774732) (lf 2089211) (lf 2089211)) (lf 98966986031156))))))
set_option maxRecDepth 524288 in
private def p28859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c32ac7190ca9423e17c804b211d41f635c907d0ba9428682b904d1ffb052c7fe509f84d63ab284ec5390a95426e0738112a13312c42598026a12f0bcc139902f20c2413682686b8a12b036406f8e3d2002383a849c6a90e3642463248080a11f0e8418d508d81be383c018802d1d2e397c845c3a1211541be26d906ea117011c06c90091c79422602380aea10f141c297508580b6415a841c35d0a6142063518714a0ff1c6c37184a0a0fb1b5c389507b82a6066a757ceab0bd63aba83cc4db0a6541de35c85710dae1c1283ac14b00b23ff627f8ffca0e714ec2af5071841a15c2837c35d0a5941b61788031061941ae29d857aa0d3140c2bd5043a086156a833c65d0cc941960f382b69fdb3fb4354506380624102830c14b0a02060a82fc20b0301417610480d0a0b71ae48268180a0b3084c754505785e613f42038326a04f13d413485e9204e3f9c82550558d62414e38c90518c8e0202827cf790d65413636b8680a097130c28c50498a32411e7ec86eaa08b08340c05043896a16f2820c2f109a20fa41864fdf81b238f220dc2fb06be3f7a20cc4190892106a81fc07b1f1d40f61eb8416a07704ac72f503987d60c3281bd02f2062044a798c2f91e61000e02b81130006020281ac047201140ce1399026a0633ddc35b502f89fa1034193502da036016c815c6f320530204141c6d70c990a0614082a505053f2e0a48fcaa04f052c8115025829609ac0d781831fce146a7f8c14b035a06047f88080a04713d40318182a043052c07382690306407e089901d8cfe3dde381865684c301d4198425d84c20a7412e456580f63dda2b0c565094a158280dc4f30a3140662748176a02f0254056501584863f1a809c2e504f53c1625e80269dab3b547828ed51da53c162f38f0482bb052401a81f502b93b562f485e31da9404604a80c6a01f0254058500d85c23e1a39ac7350d430a6435286a0a0171cbc348c7170d21402604a80aea00f04dc057500587b2162a801c6b30e131c6c3845001812a03227ffc15503c2009a7fec26b03053fee00d84be9ff31404192c2f306493fde1798067064d1c2e33a87030e153fd611782b69fe7054c28584be9fe315f43234fef80d23f0a338c6711fdb1c6c32446858dde1c3c3424feb8a2e3fa60c08fe78afa1baa7f2c6b10e32191a7f1c1df042d3f866a3824119713f7e022831c9fbb140c297430b85e20c2a7edc2f306453f6638c86b09faf09ac4fe4fd5829205727e9c2170af518262fc82bf0c113f46281852c9f9f0bc4263834d06153f362bd81df056d3f2e12084c90072057a7e4c4c7069e14627e3c14b00c609a40c08fc5851e19ec38c86929f87077c04c80c6816f16e430b40b38166003c05b4fc188e60c441d24fbf8bfe12443134fbd82660b6406281468b4716d42d184be9f770b0c2a4860c8c7304c41f6813a8c3311dc30c4637803e0064064453f801618e431b43818a7e0e027b2c4970c461ca436c4009801200047b24fb985d218a27dbc4dd039214c27dac4ef0a351c36264815c87e70b9c31243f187e20fcc22d463d8a0e066a31ac6930d2e18d431e870d0de2175424e85189f6708dc15b4fb188e60ea27d7c5b30be53c1e117827c9daf3c1c76985dd1dad3c1e2f485e11e0d1a567d186948d8f18f43638434866b0bec08e83348c5317fc3144fad8e061a5a7d5c2f902a201440134f9d87ae116a129c24f04a60ada328cf9d0869001e00380010ca11bf638c86fc990f3224643845a9f533e8c3764fa789d2014418d46ad8dae1ab27d2c5090669194607b865108693e8e38d86709f430d847cfc5051f2d19e607582b68c7f18fc33c409d826e02727b2c4351eca0c327cec6f11f371c0c3634f6f81360322331cf6f0cc53e6617d832e9f2f0bec1984f958a1a08627c7c2fb1f1d3e4e0b180269f173e2c3314f918ace0872398c3bb0c8219a2322c6450cc5181e2fc86068d871cc4361419d8bfe067428586289f1f14341984f8d82a606727c5c72b0db13e2607d8101004d3e1e0ef821c9f0b11cc1fc4f8385f60cd27c0cf71092d3dfe17d8f7d8a1a0cd27b1c1530a1a0672329c7030ca51be638786f88ca33d8c3284f7b8bfa18627bcc71b0d513dde286819a9eeb197436d46418c821b0a322c6451ee71b6424b4f718e3e1b6a7b7c72b0e393db635686d70ced3dae1648f449ed314ac1bb4f67886a3d963548f638e361b127b0c52b0be918962ff86249ebf1aa438d86ec9ebb04dc0644f5b8b2a0afc3054f598d161c5c3914f5783be08627aac1df0aae14de0b281fe8a6b14d425185369ea712bc25a85769ea3128c25285769e9f07f415b8159045609227a6c6430e493d2e04f85431e893d26394871c9e7f0af479f4f4782aa055c15b4f4583be080a7a1c67b0e321a9a7a0c5fd05a2156430d4f338bf23cca79fc5f908e21654305465d8e42197279ec161059a07f2344c7210d113cee078858d07f53ce61178f3783be0b3415b4f35826211c409d4f3388e2182a798c4e5063915fe337857d8e3219ea067c57d095a15fa066c0cd002e033a370c6350dc21282398c7070e613cbe07480269e5b0f5c1fd471f8e421c7a795c72b0cc53ca6399866b8dbe19aa394c72b0e513c9e14e827c9e4b0b340ff4f2388fe120c4d446438c86197a790c47f092d3c7e5cd83c1175d3c762a082b308b5) (q (ReplayFast.packedGroup 6 0x3efa746c07b1ec53a1617c8fa69ceb11dc7a04e3d9d063a5427a82069baf01840338e348e270e6418d46f5855a0a9c13e46cb830a0332191c4f305e64124191449d87ae104a0cdc0790252066a103c34f1d51060e27a814b1bae060a0cdc079033601b473a820700ca3a742868f971cea081c0328e9d00f20d7c74b83370336017471e850d1d1a01b40a9808b207241640cc420780f2066c0368713093a1434371420184020a7c103469980c6052c84d901d20451a0e1a78698865f01bc17d8403065d066e03c8e751d0a018c0cd84f51d1a06bc8229078893b39d4389807903363a342f4849d1d0a052c27a81af04d2408c34186a30d961bd47e485191d2e130420d83e1208a10d224ec49d00f23e3c389456580de3e5a24ec71300f2022c1af81530e2601e474b82f10aca098c0cd8e8d1cea17a475684f10816127481d5039833607042f4807909de3aa481d503780761a627bec1ab1ef940862848f969f1f01bc7c74f3989c2423a34fc2e51e71197e32f82990dbe1a7a7f5c6a30d053fa60e085168e2701e409587129f4b06ac0a58fb5041a3fa27bec14b041a3faa755cfe70a2d397e2488fb88e273a740cd8e8d068a397c7558e7501ce1c4c7564eab825201e2754c03b1f923d7c34c4ea7835e177c7fe8dd79fce1462389c2f3206d1ac629f86b28d330bc426390388cf700c4040465785e64292186c2f1061919360a581828c6b052c840821120b501e66eb807908061ac474e819b06b2070c2888e8d03b23ab432686c91d0a427c31a464d9d1a193408e8e748c6b17a42788635052119360cd83590386015c3268e85029613d484f902703063a9c33d908d20a5193602b84030d623a740cd83590386054c2b282630cae397c32680810e2600c474b464d84c6066c2f481c30c9a1b5c34c82908caf015c707865721351ac60cd835905e613cc02d86b1064d3a9626285e32035383e016808080f3408417d819b1bae0d642888e8d0bd23a941bb8ea91c1e39d403c8eab00f2066c75684f11efe40947424e0f85f6383c742807b1ef9383e0cd83590386409c75380df2116383a754c19b1bae3a342f4902105f60d6472f812d00f23aac03c802d05f6066c0e180810c9e1a8c37a8fb51f4a3aa2752cdd71d1a066c2f4851103b2408417d8359038628548228e7500f204941998e5f0a1a00b474280591d4941162058eaca043375c74e819b0a220dd41ac81c303b228542038eac9ecb052c8224ea585f6066c0e180810c9e193435186d70dea1a047da8ea51d5214241994eab80b23df47424ea5833601ec03a8e851c7a13d482f471b812e116a38cc4c709de145a389c04f05f2054c06c80df1c7a383c03980950c6e009a358c19b069213cc0e186b90d621b5c38c86f30c8e02048468ea70986145a374c68309421a8c37446ff8a0a1b8e17d90be8d5315c425086ff0e361b8a198c06320410c7623983fa83371c4c752850503360cdc17d831d00de0cc218ecf651d0a3a3438982fb03360cdc7528dd700b206b4854800d00f239d41348ead09fe102c1a886a920423a5c7558e5f09b60fd418e50bf866e0cc2354c1ad00b213fc2ed86a8a1531c4c0cd83371f3e3a927b2cea50e26141417d819b066e01ec1984eaf89023d9238ac2450bb63f1237bc71b0ded1c4e3898e9d1d4a066c1a38dd71d1a1c5428390a91d091c560cd833b1d2e3a9419b83471bae3a342eb90bd1d0a019c28081a71d5a101c1358ffd0d061a8c38a85d50b0a3aba85ec4db2177072c2984fc5835a1c3e1358fc51ff91c063878700a16f07cc266838d213942ce00f80d0a03f09cc206901f20c11c4e74e819b1d1a1c4c74283471bae42a685481a70a02019c2049079a04240ea389c19b1d4a0d1c19d8dd720f23a5a34dc72b0d360a6234bc7130d2d195e32b87138e06192a0cdc19b0e2601d471e806f01b2375a858c527097d41be282906e8e271c4c0cd50ad81ce0fac01d80f6a14f0fb421a505f829606a482f47139d3a1c4c036806b00a63a142808e8d1cea0bcc8564fdf88123f7a84ac4d720e5420627c83b906491c4e6eb8e8d1d3a1c4c03b8e85035a428475647139bae3a3474e80531cea10247ef87131d093f7e1798fde8e271c4c6eb5037881a09b481b4fdf835a140485986588e2701cc7ef465984d241820cdcea5212a375c389819a8c7b0bc424e419ba12a375c75281291d1a3a740cd808b1cea18f4204806506d63a5c32c903a8c7b098c134863c8cb342c432c419ba1523a340329081011a004c02280411d2e397c85385d7216e3a1420485070336098c32c50a7a10202340208e5f008a3a5c009806505e610248538e850a02069c81050a78a0e066c29982630982428a840c065214d1c4e17d850506ca0cc2364c1530ac91aa67fe85850baa4204341463d9d0a10060a9863c87fb0ff42208400893b0fac01d84350d8a1b2438d86d70d521c4c186849d0ba9428603390a0a1730b240fe465981ce0fac08984350cb21a8c36550b79d1a09a4280806505e6102419386b70e06195c08980e7207542d617c831ca167413419350b18bc23ab2857c4510896104a856c26908120c9c35c86d70d02069c83050ab855a085a853c2f3033e072c742814b0a0209a48538182a15304a473a50a78d061a8c35d90a588120c9a83cc50703960dac83c50a380760fac073830d0226) (ReplayFast.packedGroup 6 0xc2c0f480b09c833bd47208e5900be13d476d85e90306081c1348e6b024e39fa71ec4f51c7939060d78eda9c7713d40d88180875b01640d88e0e874f0e9c22183ac8c7b102427e826d0c7938e62808067041a0ebc80e4e378a02019c2be905d030138b6109850b1f1938a61098fde9baf41146fd453f89e61bb43758f791fb23f3c1e183248127375c036853f01263dfc71d40938a7e375c04983371c72390427c81291c5a019420486570d6e3ddc0958e291c6e426c1368e449c7f39b47ed4e3981160bcc03683370a1641ec131812b025238a471680650812426c7bb86b70cae126427990a31c7e0dac71c465780ca195a74fc59d097d18f62f0863c9d33161482085d50da21aaa745c22f04ad3a1e11b8f6283cf079c25f4e77841e15c271acf5f0a25375e29f81291c5a38d40498e771c7614046eb833708120c9c35d8feb1c6e3a0e0d386589d03069c8504e77866e0d941af8e3f1c7213d40d5902d0dda3de4352812b1c5139ce7a88fdc9ce3140c26b852e9cdf0e1c7e74e6d9f361ada730c4c30a2539762848f829cb71af432d4e4380be401271ed03b205d02c61c180b08307131c2f481829c0f13142f285189bf700dc80f4c6d89a20c32416c20b03010dfe02284db0635024e7cc882d012600fc094837f0a7e38b471d840900ca04ac71484331c6e38d41348501213640c4193437f9f3220b4049803f02520dfc036853f1c5a38fc71d84f3081201941938fd90dd6023471b819f0d3317a428e437f9f3220b4049812902560dfc7168e291c6e38fc71a86991c7531a6204833086ff066c6348e6f06fe3a2a634cc691bf60ec474f8e5d1d0606bc6364dfb96ce37ec2048e829bf701741348dfb035e3a7c7308ff908121adc7bb909a9bf709a48128e9f1cba31b62f487111d4238f2634ce731cb639dc73685e9035e13d47fc82071fb239c43758f39209639e25b1c3eb207120b60cd853f20be01bc7d290268a7f03740cd449595ca04345654433839601b404642679d0e3a3c0d58e808127024c094819b04ce381c6fd8e391c5a0e2483c8e3b08122d8c0958e2907d610cc5b74493a09e0c9a219c47307cb0fe422883a486ff0ec42048b6684cf3a540378fa51d31024e0948e071c5a37ec1bf819b012638fc8298e3b081204ac7148e3716ce3fc428190bd1c6a044628081a70661024e7168c6918da011483c8e3b05e6019420484f3105a0c9c35986b71eee3e6c2198493092a04ac7148e3701ce00cc84d85e9022214fc13384350126051c1f2866d087910ce21b84330bc60f8472150799c5a01bc1998e451c6a09cc20582811669383618d831909ca0fea703cf9906fe04a40cd8e070762383228ec51d0932146a703cb671c1a035c2048e068d3306bc13484090d31418637585129e630fd4798498b9292262c14589969f3301bc7cc4fbb96ea043459c4f7d8bbe3df21bfc19b06fe3eec829905f868238ea829c06f1f493eee829806f1f75416e2818530a0a70dfc7d28fba8e2b039c38a4fbb83360d04706c0d71c190dfe0cd905300de3eea04ec37f013941666788cf308b5414e0cd8f991f75412626b8530a08b3d7c816503b9fce40b274cc35506963a6281cd02d098e00ec3768f7906193a8679c8ea0a06f3cac0a2502f80be082c27a8180a05b131c28b502786aa38fa812cf41204741347de4f279e4e0bba80fc3891f9d40767f48f40a03313142f2851ca00b3fe4280820b1fd1390e85a84e51c853fc61d883af1c813fa635d8feb03013a1e0e081a71d0d3f7e28581989d2b0d2c1a08e949f8b194c0054fbb86aa0d0474f43338a1a0cca7d2c505066518e623286389efb13d48124f5b80b23fc278ec34920593a9e27a8f7c9d4b130c7f4472b89ea3e92390c4f51d4d18d627c86348e2f01647e2471580ce407a389c0671fbd1c460d79026833b054c0ce470d8c063c72383c2f90e251c0e1a28ea48dcf016438a46e580b2417a36fc067212d1b76179902e8cb3019c32c46d782921c3236ac5f91f7502de2fe80b6827704c409d4141826605020a3c133028d183e2fc860e82b705240ad415f8292057a09ec131027904fe098813e827304c409c430985e20c22187c2f1061d05160998144828704cc0a1417d829605f2193c2f3064d06060a5818082ff052c0bf461f8bf6187a310c5fb0c411b4e2fc8f5a8c1717e4305460d8bf21832311c5fb0c451a961a790368cdb1a9433646618d4a198234ec6df0d391a8e36f86dc8c9f1a8c327437b8dae0dea35cc6d70d711afe38386be8d171c5c345463b8e4218ea14cc72105311af639586bc8d1f1cac34746d18e061c42250c6e709411b3e37284a0887b1b5421e46cd8da210f235ec6cd08791a76369843c8c771b3c21e437b8d7a0dea14cc69d0531002e31d800a9ff3140403383b106493f2e03090809f7b019c8304fb7868e4212130c2fb04c13e9e0a890189ec71804802415d899e05727a0c0671ff10e0617e83808c3317f430c4f33891a3ef2756c1bb1f953aa62838fb681df04d4077458b8c02162a313c5ff0c4d06660a98198832f054c0cb417782a205da0bac15102e905c60a8817082e705440b9419582a6065218cc2f906310c7e17c831e8a83180c2a046178bfa185a30ac5fd0c290cce17d83328477055c11d461b8bfa186a74ec2c51e650c6e17c831a862f0be418b4e9785ce))) (q (q (ReplayFast.packedGroup 6 0x191c867808084a703a405890c31c523b1c28081831bf20164840857d1fb23ef419382630806048a04cc00f0132094c0ba50cf806200ac77a8e27012a3eaa852c0b1218638a476380751e0614040c18df900b242040388e7f219e3c541a490d30d02429286bc64721ab3f6432b50d38d72195a868c0b1218638a47638e7f030637e43898edaa19f02c48618e291d8e01d478180711cfe003484084dd02ea08f476d865904d219fc7d6828f0bae3f72714c0731c51056e120815a8dfb13a437e50cd839205d2865c58704753c6e8608f1aa117060c6fc81c30a393e3e14186f31f1d40b602684e704aa05d218cc04b06313d7e26480349e2f13a4028831e8703025c1c04e97830637e419b833f211614c273bc0b11f0615ec0678403096a129474b85e9086a0f842e0862b0b85396626484ef1c8a00d26dcc0591ec902c60588e270306037c6fc46fd80a242d206dc0db0101126e7af830a81b719247d18034816302c478a81831bf20d646dc9081030637e48658e5900aa02048658e5901b63c0c78b80b11e2a13bc840864705061bf4379902d0a2e3bd424d84c11cee40ac1d98f0ca197036c7818075200143267869055830603946fc4db981b63c0c0c18df900623bd40178eb109d236e4815c35b0d7d036e0c18df900b63c5c0588f1509de420406d802900963bd42638db5a056145a06dc1831bf2016c78b90811b6a39647e586bb0d72193c37980811cb2060c6fc905501b63c321c7c4c7071d41560588f152102060c6fc802f006200b47588ef51cd613a41cc831f0e070fd43818f189b6b02540c18df91b6a00c477a80af073236e60728f0c9b6b02546da8ef51b723c341cc80ae9b73060c6fc805b1e2e02c478a84ef21020ebc82a83249b6b060c6fc805b2102424c0588f15098e060c6fc805b013e3c5c27790811b6a36e404086471fb20c9419383b5076e0ebc1c740b1830637e40728f0d01be389c7988ef50062430c8428f03068642040588049008e3ac473584d50926060c6fc80310686016c84940b1830637e40728f0d01be389c7988ef50062430c8428f030686016c84080b10101431e26a830b1faa0e0c0f4900e8163060c6fc80e51e1a037c7138f311dea00c486190851e060d0c02d809521023c5c6dd8db70c92191c7bc8fa30afa3d947638073204e3ac426a80b09e63136c1b386be8e0f013c79846bf80961c1a1c7c30d0616119c1ea838f0d7e1b32813c1c9204d3d9627d8f64a187430c72c50c588063e0a861c18301b237e285ec2432179430626c85eb0a5942fe26a830aa10b141484250bd89a6057a854c57d214b060410480cca147040c12d509f86fa150284bc22f04fd1a5634a828ea11f0fac81d4343830637e41a1833f00963bd2846c071018d422e26d8ef4a10b0d8413050458a1a06621a1c1831bf20cdc1a1833f2089420676d8183037e37e283cc3391c85417e7af8516806b00d40f78fd4a09f00ec120815ea097018c134864ca08f139c0ba5031807a0cf40af8fa92035407621f84169fd30b347a24fe782063cb27e7c11701dd3f1e26e81729f4f06ac4168fe71f913e3e28e8f7f8bd23b6a722cfa30dda145a720c03d09aa124c12086af0c7e057a249c3eb0619060e0948e7f0306389c01f8e451cb201742498f0300de390478a836508663e940468ec70806067c1058edb04d205f433f8f7721363f3a720c4931e0601bc72084ed1f2e124c781901d1db617a419b835f1dea14743768f79208d39062498f0300de39147c784031c823dfc7634e41880639047cc4f8f9cfe3e3c76381ab025639ac1988eda9c830cdc7204f8f89263c0c73f8e451cb201747c7833706be3bd417884c701161b2413190a31f9d3e3e2498f8f1e05124e73f8e451cb201740c18e27007e102481884931d8e01b4219808d1e2a067c0e384f3068a3b6c75883270bd213247d344938812017401f820b0a023fa478a8fc708120c9c249833b208b3c3477a84db0e0d3fa6280834503563fa41935031866e39fc2048e5900ba40c478a84f3064e1acc7bc90451e1a0da477a90478d4a3f3a822c0dd1cb140c672c836d01ba3c327e3c6bb1fd63a0c76d4fa7a08e406a750c213018d39160c1832f1c4d124e2048341064d0cbe0349000830739fc06a8e59092640c40cf81831dea01140958edb1cd6039c0198ea1065e3ac4120815b0cea194c07b83e107da42d42728f18865f04ac7358edb033e071c0e68ec71e2a13d47228331065e3c0a750c045033e07a40f782231d62071c0e68fa71d8e3c5411e84f50bd23f1a0c1d031033e01a401b8ea1208a07bc75881c7039a060c76d5045833e04ac76d8e6b07d640ec75881c7039a060e76381831e2940ee26a8fd51eda0c32818c069013e023402280431dea3ac410081ef1d4227540d98eda9d430d2c1a7833b1e1a3a8478a449381aa39640348e7f0116124a80ec1c11db5124e19b80e31e1a0d8c80e836d02563c0c77a8f151cd60194204803709e6124c34150278a0e1374812d07b033205d434f8172a03f13a40ba501d808a0da4046500589d205ca7fcc65708121b1e36386b68d63039c04880330d6139061af8e408d630bcc35886569fe300ec17880e71f8a42b27efc06f1f3d3f3e0958e6a9d433e847814e6d850209a45024e458a0204a40958edb1cfe31a4735418380c609a40c140b19faa) (ReplayFast.packedGroup 6 0x101c3639056a1e7029c09e50f1830a075a877c2ff05f61052876c15502a6085a875c4810bf604c4232863aa1d30f5c1fc50e783ca0872872c2f905fa0e8a871c5a50b6e12fa870c4af0946170286fc465043d389e16b8e26a1bb0f1423f90db88ca087c86ccf75092d112e228844b082d087e16080a10279086e10f82a70435435e0c28280a1a7061437ac6f50431434623186d2a19f0f7407750c980e60652863c11d04fd430e16e848f0c453c360788f0c8e6b17ec2e3822d0e6a18827c8c0b91f2142ce0c2827ca15308b414482489c4f120471346d588da1b52758c5991d6142962d68616a11706448094fbd890e3ef273bc7271ced420e15f85990c1542060b081cea0a708bc12d500ba01618827f5c10307f53f960bc82749d630afc758860a8ccf1a443334fbd8b8a18827c7c1fd1eff138c0ba4f6782c23cbc7acc61103fd3cbe0b082589e370f5c20a4f198b8e08b40bd86211e2b402c13a4f0d8b1a096a781c073004d3bd616e86211db73ca40a34ec78ade188a758cf5904951b0e31186c307793a5e15681fe9cff0a9c0ff4e778b263a72735c69d0e6538de170821c9c5b174c3104e278b8e188211fc23f0d3504fe15d8467014e03d409f4df99ea2416a0b8c4e702e136ee26f85bf146312d42ad4703820e09fa371c185042d1b2e32083ba8cb301641a3850101023f94193403589aa00d2326c1b302ed192e1f5803b1ece0c3228dc4dd0687010c0b9433586ca414a129c4db210507e685e82430d29060e26c8a3082ef00f485e8f6d2081036e023810481633b6c19a8253068602c406d81f902ee140c84081831bf202043248fa3217a3c6c78c43358162430c06d84371e06060c1a38df884a702c486180db086e3c0c0c18df9068e05dc1298eb11db6060c6fc80b12186036c21b8f0303923b1c280834303f242047868f5b0c8e08242be8fd906690d0e05890c301b610dc781817704a6060c6fc8029005e00c4016802b1d623bd47358e271db605440e482f9012a0d0c76387131cfe01c479740db82ee036c1b390c886bb14040c043358cb23ef419383351cfd036e0c18df91dea00c419b90c306ba3c0c06d807300e23b1c73f850121ae193206dcef506ba3c0c0c18df900620cdc0fc90812186146c75884d501b6389c04a864d0c8e4204861864b0161193619b81f91e19192e71b80cb04263b1a28dcef506ba3c0c0c18df9006205dc129833703f2420486181c91e1a3b1c76d86470a0215f47ec904b030219341938e7f04120cd6131840320a907e605881770a06430c0c18df900a6015c02c805b1cfe3b1c7818213066a3a320bbc253218602c40c18df902ee016402d8ec71e06084c3658e8c82ef3c547bf81f91e063c540588509218601d437181831bf205dc735802d1e1a0a0c379908a86bb060c6fc8e971f1d0856075823a82ef3c540fc8f030162142486180750dc642040c18df902ee3bd401884c70102192432582831ef23e6c37990411e323dfc1ae8eb104aa3c540588509218601d437190810a3213d476382131d1a39dc76d4177830637e46db8dbb0162430c1ae8eb1009a01d40bb8f8e83f30d747588f15030637e4190851b005200c4016802b1dea39ac71384e903f2085485a8f1707320dd20fccf1509e6060c6fc83490a3600ac71381f90412430c04a86f3019601c48698e7e842b420438141f9a186060c6fc851b0056389c04a80311dea0be40168e6b00523c541a484f306ba3ac40a89081016207e419386b70d763ddc7f5864f1c763b1c0398e2d004e098c07480031cfd07e60c18df90a3600ac713802d1cd600c477a802906ba3ac486180b11b7636dc0bb8071081239fa0bbc09509d20be40a8802701d603e40bb81f903ee0adc10a80ca9c5b01cc716505580e242cc091451b830637e478a83491e1a0a0c3798edb1e2a060c6fc834909e642042f4851a9e1b42040c180811bf13a5e86180752002430a1aec18302b20764129c0b121863a5c21b835d030637e41298eb1005e38a4763805921024154786908506b63c5477a8fed1cd642941048e3b0cfa037c7bc8fa31c4e011c86350a5a1863a5c03a81831bf2032c04a8f8f81be389a74bcf030162430c1ae81831bf2094c758802f1c523b1c02c908120a202c48618e291d8e14040c18df900b242048544a318a0617ac297435da18602c40c18df9066e10dc781834906ba3c5221bc07520410d7605885031d2d094e05881831bf24294129833720423c0c1a48f150a06137429842539f1e39ac8168f19030637e405890c31c523b1c02c82531e064294810835d1e2a131427a85091f06100c84085e30a321bb43788f791f36418c77a835b1e1a17cc51883c5086d0d7684081831bf20d7477a90938062424c8204f8fa14a094c78180b10a12430c7c18403030637e47148ec700b242040168f8f1dea433c78a808107d6192c7cd84350bae137429750cf830637e405890c31c523b1c02c90811fdb00b47078fed0d053e3e85282531e0602c48619021030637e47148ec700b242041ae8f151f1e383a129c1831bf2094c735802d0162430c7148ec70a02429476d8f5b041242cc05890c31c523b1c28081831bf201641298e6b005a420404086471fb20c9c201857d1f7a098c86890a5024531b61f78c6c84a702c485281831bf2430c7148ec700b2420486880e904a6)) (q (ReplayFast.packedGroup 6 0xc9a629cc5b18a6317e06f8c3a98b73004629c4c7026a07046298519040e1bb47bc8fa30f662fa45f88037006a0c348208bf907c230740268c5784aa0412629c4f10f6630825f3c53b1fe529ee2048830905f04d409b882f1062009a529c4e1139d27d627885dd0a31275e09a813709763c124e7c39706351f7602d81b901011ea60d680808dcb04d409b90988b0709ac4fa43cd880e1962027c04f189e035412fcf5d1909031609b85010dca4172027c0c505420acc1018459088e115402787b304be1ea4022804300820eac1fc83cd0b0612144eb836d06c635643ee8d508b0707cc1c68a890b0603547ae8c62879b1154223804500820fe422c83ab0086097c0f983cd071a2a242c189cf204232922c1c8c705420abc2c143cd808a0f344ebc0e31aa91f7626781b709e60d143ee49cf88b2111c180833b075629ea3eece4502b91ea6062804f0f660a84159820304be3d74341c0d517d9160e07a825714b9097e0148459088e2fa4022804300820eac61f8be7186630ac3418c4b04be160c3d48c2b187e111c22a83f907d62a222c1c50306da430462f425f985630cc61f82a1088e0abc22a8c5704be0ffc2c14683836e1b5c33b86ad0d051ece06f90f48e7f07cc546470d826e3a82360c6fb0d5a0c2a339c1b31801160e1f7824714bd12162428051008a2fe2242cc05008633b2027c2b30552013c187cf5d0439013e027873f026e035418780c717d90c3e06f804f8e7e0a841598203018a0c3c3608be7088e113c22c84550e1a00a46198be9099e06d47ea866f0afa013c6dc8c36809f14e461984cf005206d47ea86730df2152c7d186ed0cde0524009801505420abc3d98c4b0a0e30ec0278c3f0f520bc424286e10b0612fc26c8c5704b2090c532448589f2310c8428484809f30ec61981490026005415082af009e136c6158257097e09042c187ad0dc213dc62d47b389de0d6428b473f85420acc10180c5061e1b045f3873f18661ecc0cf81b70342312c0cc8c368f671eec614820f010e273a39fc44708b2031402283ab05420acc101830f0d822f9c09b873f0f66057433986f9216e03540638c768f67011409b8ced071a294c10780c718d51cfe02287b30e7e33b23d9c19f008a06dc0d087b3071a35640cc8d0c8f67089452946c197ce11642238c5319fa1ecc3ee8c19008a0eac6b0838d13ae06dc0d086c08fbb037c62947b398a6037c0438c18861f031415082b30406116409a844708aa04dc7d58043009a0eac1878d6118a6306465a838d03e6231c3d9816714ba03d41fc8a888f67275c0d481c30d8334846d081998a0e0662187c44708b204dc09a8fab0756031402182a10566080c18790f703e61b0439fc38d14a6113c1548629152615bc54346c183e630143608d0d0332141c6ac81c313b91b0610681a9139d0c3e0268043026e04d47d5802902ce43dc18780df18090c3e0f9838d099a42dc52988c714ba1bec10686ad06160c3c07a8c9917e207241a98cac890b036461440c585420acc1018135055204dc062848502a205647d58385004e1b0439f81f31b6a314c61b82190e8708343f5473f888e11641d582b30552313c6d691070432347410687dd014e1d0a360c2a10566080c2428137026a0544013844708b23eac1d587b30e7e1b040518c4e8d830a841598203088e116409b8135090a3eac1d58151004e056406282a91b6a08643604485818a0a841598203026a0aa409b848517ce3f4c10c81530f8a009a7e9cbe7026e43ec3608dad041e031c64246c1a1f604dc0688135026e20b40a9802705f21b025f3cbe721f2313a242c0c505420acc1018459026a0aa4223813707560be4013815304321eec41690fb17ce12146274be783de07cc67c482d905a083c1058d20905b1164227844708aa31bc1068c868f7704dc0684485986e30a4619820b03e243ea1c2c135026e1212062c38505420acc10190fd026a04dc06281f103e630cc0a880271eba12dc25887b985660aa47e9448582e605442548026818b0a84159820321fa0e14242844708b20eac7ae80c48f6704d409b87b30f6e009a3d4c7a907160e1c61f47a9988e0e346aa40c5856604d41548137042e43ec36080270f721d6c06287b28d831eec3db875d018b031463b838d1851121615082b3040604d409b82f90f86009a233c467036e06ac673446799ea068468c43d585660aa42bd83bd9eba085a1c2c135026e313c1c2802702a233e40f782a10566080c3e1438585420acc10190fd1a3a313c2b3813705f20bec6ae8d75006e1404033838519f207bc26a81a11faa0ef43374385895205cc1c28d9d039a44121dec57d105a41721c2c19f1a3a0bec6ba80670a020be46ae803717ce0acc09782a9067a131c88486ad0d720c341858dfb064a0c9c233838507aa121431d86c1077a02e410582170e86029c3d4510980ce140409b8681205e41760c0905d1909440e28881d6a1fb116409a8447026e054c01382f909520eac87e8c4f220633e40b99107838e441606f8c14a20707bc3db80a30e7d43f687e8db4a20306dc87fce450dad43f60f887c49b6b12a417d82f91b6a07cc3e24db5987e310c61984cd02e6067c0e381c917d2312c018835300b613cc6da50fb826a04dc3d487a7004d43e60f88c32a1ef010c5f490f5826e03640648c28816f11d416780b68d8f) (ReplayFast.packedGroup 6 0x36740708d8b188635742638a7b1aea40846d681a5005200fc0248c1519f20d4c0de826106160e0c674426181c2362c6218d5d1ef21bb438c41a5992236740708d8b14f635d48108dad09de0bec6218d5d098e04d409b86e5015a311c013826103d234740a88c8519f2017c108803d034a0f52621c04b0732401a53dcc911b3a03846c58ce90732357419e832105660a842278455026e329460a803f015a04a40ff8cd7082a29ec6214ce985660a8409b80af016601240ff4c9199223054652cf5d194303646424c919922013c64ac03f0119324615982a1026e073401a81ff007e02b2623c135026e054c03d802687ab0f547ea40e1988e038462783bf05660a840ff8459088e04dc05980ad00960e8a623c0e1189e0efc22c8135088e04dc0248c47192203746424c9180d2039460a4c479f560e8c80340e1988e038460a4c4781ae321404f8069009d310e09a813720b930fe006804e986f123c0a34c339a3a06c46ce4c31898606c428b4c2b9b1e3d9468a4c2988e20b143064be9821a174c6704b3b80f641124ebc4710c1925de0d481c31a3120be33087270c1920ae1068ad28fef09ec0d3826913c91eee7e280f68f6314248354747872e080a389c50b20d5119e1dc8ae48223044423380d501b22fa2233c111006a119c5f48c2900ea01cc0388c43186e30c461d83470e251966204865888cf044406f8bed01be044401a8075181201cc038844f08aa105406f811117ea10245fe850101c6303401a805305660a8415482af180209ec1348e8311ea1a0405080a30d7229c459d832704060cec1cb8c04822300d4035806d00de01a42338747081204ac3d880d518e631bc0888c628f6330ec61b811118551dae28083308e8f33a462144679862035463240d192ee030c4d14035988e034401a804f090a022c2334035809e0344623848508ce0a84159803503fa058c372816502a2275c3dd8551097e0bec0e681c702c2113c15482af08aa04a40958f85116a09ec20a882b0e8e1dac3fb8811105e03d40868c90806b013c0688c47090a119c09a8137006a054402181c7039a009c17d844f05520abc22a8129116a09ec20a87b10e8e1dac408882f01420434618403598661eec1c1804f01a2311c2428467033e035461f8c4b006a3d7a625cf5d18d500d601e84d5213200d261fcc3301aa013c0688c47090a3d7463b834f067632047d08c7a9867013c0688c47090a119c61f8c33189630fc0cf812b187639046154c4b869e0cec6258fa11885273e20b8f988f77013c0688c47090a119c04387ba916b273c1a788b4939f35441a28d58916b0cec6b847bb826a04dc3dd84a90956009a3ddc04f01a2311c2428467056604d41508137116a009c25b87bb039a3f4a3ddc137026a22d401384b7009e157c4e78137026a22d401382fb0dca013c0688c47090a119c15982a1055207f40e38c95194a35446868ca1043235843dd820d1f4e31da64ac2b30552325417d8d711a320acc15482191b421eec1068c811f4f0ee43ef4ca585f60acc1548ca504321eec41687d7067a33a606a8c7a994b1b94650c2b3055232567ae821720d5273e09b8135116a009c25b82fb009e0344623848508ce0acc1508c3f1886157c0fe81c7039a30dc6258c3b09ea019c7ae8c290bd23e9a45ac04f05660a840a884b91fa51216270804506d2273a233d0f505660a84242815102a607f4233878d116a07bc7ae8153186e0aa48768c2904161e3a45ac73b02a20284619448599d20a8415980d121f6010c0fe90f7090a010401488b5185632840f78ca5069e22b433b80a30d5a42fa45ac455088e01041fc8043116a41cc1a783eb0112284a45ac2a1055e276445680f504ae2742242c041008601fc2238455090a30cc64a83f907d6276405088b499d3034487d804321ee07040db8ce8a1f743dc0688135026e009c3d181c105f6113c2238455025604a41fc8c9d082a331c6978d3307d643e6204885aa1ef43d46258f5d01aa320287acc4701a2013c15982a10552135c1b685310a06141c372821900861eec0fe882d13da0acc1548219044e295284ccf6d06150e160218384a0e741cc61f50698a7641a2842c135026e0be402280268c5718ac30b4c47988e3d7484280dd185142160718c4695870acc1548ac2a0e707bc676505d82a2010c0134c47988e03547ae8c7e9fa707f42af4f95848627427afcf5d18ed3c166128611183939660e785309c8b054c0e74db986a20d5c6aa4c5f823a04b2561c2190f751ece0158031187d034609b8c5f01a11a0e0da81bf19d10c3e1dc8fa1181103460688be905660aa418787bb0d0515fe1228ac287ab15fc0c040d1809e14ec06883d50f662fa406a870d17d903460688c4b01be304265ac1bf1a7532b6281857698bf032465643d58a060f52629c351068e3542068c04f056604d4150813718a6034465a8db51f5607f462f4db5866e40841ac8c09067a301265acc5306b20d5460640d198a60d64629833717d203545f680d1068a3022068c2b3055204dc0688f9504c1317e2708c5e995b036406f8c28994b06dc7af4c53809e0acc09a82a1026e314c3d98be9180a13847d581fd17f206dc7af8e591f463064376853b194a178c60e8c250c221572652c137026a3eac5fc81b70a39317e1cb907298a7314c2f48c0118a617a462f4c5b80b6)))) (q (q (ReplayFast.packedGroup 6 0x1541ac812e871f0544024802680ab0154097c111025e003406c9001190104be02780e5034a361a02ac11100fe013c09b805505f603941c78029006200bc6238977025e02d442c81fb00f10e3e072805502220e3c1da863f0f620ed417d8c470e1a012c53d463f82220154072838f076a0bec31f8c4700962f9231fc11100aa03941c783b5009e04d409b8be51f5621640cd8d8f1a2a132431f4be59eba29ee06c8c7690b3138481543b5809e25dc0069006871f039402a8111009e0e3c0068075034a1aba1c7c3b500aa0e3c3d8c04f077b0acc15483bd0f610e3e1da84c71eba0364637838f0c7f016475343b581ca015417d8111188e012431f807b00fe0acc1548f5d076918fe17d8c470092011c03d870d076e18fc357c0d918fd18fe069804f073a02cc0f480d9211e31aa1dbc0d918c50ed610e81d916750e3e22c844f088e11547ae8c86825f21646764055822204bc02a80290062039453d804e80ab01fc069804f026e015407280af034a02b41da81e903f61abc1c78078876b0e0c353897680ab013c069800d076a02cc1c180551ef21a9c0728976876b012400680d303d201547d186d701b2312a02ad091026e016c02c80551a223a8463d438f8c7e1b5a097c111009e1164227844708aa03640728c15025e321c6c781a5064f00347ae412f89e6034c027812f12ee401c0598029009601240f48ced099243fa097c4f300b6027c069812f00621c6426386ed0dd63de47ec830b064a0c9c1c183b7076a401c1c7800d20022f9260ac0d3009e35e46b6839d034a310c0598029009235440f48cf10e323ea436b4a7ba00e25de1ce83a11aa925d60fd80b490b3075c13046b1889e0aa415784550b16184431346a7898e0c2a341cc6b1f9633f2339c35b092919667c0860c892b0e5c74240d381a6013a249c1c31969119e0df8d3281a7067c069811104c3012413040d381a61a0c3398bf887ab25dc6088bfd035e3002130c4e303f605ca069c129025609841c2819f089e11541ea849506d60d9420a84670cb2124c036819f006a06cc0698cbe8cb301b40cf8459089e111c22a80350366034c82c4493826e04d40368153004e10244334467889e115420a8493034e115422383f9026a04dc64c8d1108ce343224ac19f070a0f5421981a709ae067c0d98ce702e607ec0884493834e330a1eac49308660f546844493993a331c09a844f088e115409b836b06ca0fe469784151a66119e1f5840910b62164042802687ab331c031814b193a113c22a808d00d201bc63984151a66102428083d5090a3ce469b8c3b06821ac21eacc9d088e11541fc8d2f07d60cec5b7426184c20e16006803f006909861c28d3b033e09840d38d18870b067c13081c103563422130c135026e054c0369085004e00d417d81a504bf0dbc04641a5873a401a070c211077212544ba40db889e0acc154822108aa10546328cc3199e336467084070422119a069c1fb0709031668a81ab1b0d013e0708d8b034a031467c804f182a0db46ce80d3037634fa069c1a501c2362c0278c1506c635d41b68d9d0cb235740628cf909aa0cdc0698f790dda29ec80d40d3834a03846c5804f182a0d8c6ba836d1b3a19646ae80c519f2135401e8337026a0c3424983e119620104082823d1a7e17a4818404f809e35d402d86591aba031467c803d034a0cdc06981b50101034e0278d7504c2191a027c6591aba031467c803d034a0cdc0708d8b06c236740de804f0102034c65880c519f203846c581a506c236740de86591aba135401e8337026a19247bc8fa3061a057c1f0823d020a036c61f404f81a632c417d805300b234746238047009d034e0628cf901c2362c0d283611b3a06f432c8d5d066e3fb4029805504bd0316062800d0092013a062c6591aba069419b80e11b16034c6ce836d06c230546ba803100b61a9c627902d033e07240408d1d0c8e0f542be80c4989f069419b80d31b3a03846c583611aea0db460a805b196219646ae83eb1a7e36dc619c5e10d8d1a9e0698d9d034a03846c583611aea0db460a83370cb235746d890630d4e09867ec8fb71b6d034e0a886591aba06940708d8b026a113c2238455026e034c60a83631aea09846d883f707d230cc0428127004e335c87790f8986703846c581a501a630541308db10bc619646ae83631aea13cc2638151066e04d415082af026e32c401d8493040e1a9c0cf8fd90cae335c03580270952096c0ba4261834a03846c580d3182a0d8c6ba86591aba131c19b8d3f0bd20984658864b080e36da130c08b2059034e32c8d5d098e14440a881a5066e04d409b803101a635d417d8c47004e30cc0298fed196202043248f79061a418c1f08c571b61034e0e184f30cb23574263826101a613cc642805b0cb2357401881a5066e414402d857d1eba0334039820903023472130c05b0cb2357401881a5066e04dc62780d9190a02bc7ae838300e60c2c0668d1d0d4e08241304a7b8bd234fa0d2c1a51aba19660708d8b18860442130c57d030106960d2826100da30540398ca084c306941308c150062196468e8c1507aa35d232cc261182a069403a8ca087ab06a432c8cd700e23282130cd1d04c20694159844f05521154034806f00d6321410b8d7519ae1054105840915b509861308351182909860d2806f067635d20d2c04f1922) (q (ReplayFast.packedGroup 6 0x163474e827f0e3a041c81b47b1859e040c2dc825a8e270614809470d890e38b2371c46b043d0e7e237839e8d6316cc1fd4091846215e2019c09100661eea357c4830bf6125c75786d90ace3cac80680b9028d192617286e2889310fc224863d8b663faa31ac5ad0c2915fe156829d02c207fa2bcc219043a02547814565859a3a5c12c43bd88e204f21dbc4071c650ed62ac8618873f028c09e43958b4212fa1c7c395073e116a1c2c4df17cd0d7601884c709e6020478e86490c8e3de47ec830d0846316a187c02f09923c72154c0eb2195069602c8e3a8303131c83185e31c6904be1b18c94821f141c85d40db8cae413482540d3826a04dc1c740938a1215da02aceab0301013e2d58616805301540498029181a036c06e8bec8053036c02a80930222034c02782b305520e74087812f042e08741878c11034a302417d8c4710b200a40238049180a36d45f88bf901660fac0f4903a834b0154049830f1822013c088834509e606940258974861f013c06d82b3055204bc10e853b042e043c02a809302220e7406984d70f623cc47d090950ab62fe46028c0903d200f419d903b07d23c12097c10f01b60154049811101a6013c097835d0a0e1ec4187857903490c3e60081111e6230145fc815317da04d409b8c19041e0c3c612838518120cec3ef8e41004e011c5f8438598023cc460285070542111c157845505f6311c1b0804721822fc41fc8257183a0fac2bf435d825e054c08780550126036c5f6811101a6013c608835d1832083c277838518120bec6238859008e30145f8834f16c50e1609a813706420d141dc87df15b2009c025837286bb04bc389804e825f043c02a809301b62fb4069804f17fa082c02f812f18120d7434086b9070a30441a2905718410e1602a8093009e043c06d8bed17fa017c0978c090222034c7988c05067618d48348c18825f2ff40888859077a301460c838518220d840974385898e0d3c753412f85f604d409b84d70a0a0ed401381511cb1043e088804f001a069206dc111009e3d7400681a500aa024c7ae8075181201c45fa807317fa034c60683410dbe3082049c0db006a400406d8035070a013c3868093066e401c1d08137015a07a41c181a501a61abc1db812e81b70214049c111070a013c2278455026e0694056870d1e7207a406d86e500a601bc036806900d61054049810f116a140c358410f826e02b40f490070706034c1db8be481b7013c1c28f390e1a069406d810f011a159417d8c4703a11596803804f026e02b40f483830e1a034c45a8a7b19ea35641dbc4d5076d043e1c29007009e04dc056855103d20694029806f00da01a43dc86b081b70e14803804f026e02b42ab85310106013c1c281a5200e04dc05685570a5a15942198135089e0aa4157845501b6009c087841304fa048c317878110ce207c5f4888e821f0a8415482ee81b70a8415482ef009e04dc05690070aae14b42eb8f390e1a034c09a82a1089e0aa422382af08aa17ac1fb8259082609f4082812301b6404410487b3103a043c6678ccb19863384663833b2141043e087826904e6352a087cd111a1a34246938c99068218f206dc455089e104c803804f026e02b42a881e905660aa410b87b901b620b435887d3021e1f925f2cd511aaa34347218c7694f704dc0578383015a07a453d84c7076e3d740974a7b9eba1aba1dbc03d076d294e033863492eb3014263804f073a034c0d280b30052011c02481e917e22fe403c903b0cee3e8c1f786ad0dda307428c84df0bae3094308803d09aa42fc186838307c2410a3d9cd150336365c69b8cd31ada364c27e90148d63034c3d9804f026e02b40fd86b08f671164227844708aa34846b08d8f1af241e464346b1825e1abc03c866f0afa3d9461580dd18dd1abe6aa80dd18ed04be0cd80dd18d501e601e84d51fa901560888055066e013c79c8db9009e04bc0d24055825e015408881a5009d015602a8079064f03946b64079822201e480086ae80f301d435740558222013c02a812f0d620c9c0178079009e04bc386c13703f602b2193c02f006204dc19387b319da0e744ba46b1825e013c08881a50d62044438686af12ef01cc80047b183920982386c2b30552086406686ae8d630444027805509ae14ec358855b0aba0e740fd8079009e0e74281853b0af6082438682130d5f0394357470d809e0e741c1805b01a6039468a897706ba3d0c85f407980fe039403c46b1809e04440978137015e15640564683803a3fea1dbc30b1eda3f52193c36714a504be00680350092012c01480d3025e1ac438683270f62016c5f283b714f6020456186471fb21a0a1dbc00d006a011c1db4be581b231ca561c6ff205219da3d8c0d918f51c3600680350096314a358c0550e1a141c0068035002a013c26b853b0d623fca386c7b1001a00d40098015009e015426b870d001a2b0c06c8c6e8f6304bc006803500960154069804f02f2016462987b1158620b45f286470afa3d940c085011af12f9601480808f63003401a8013002a135c386c53b0a0612fc358c63f0a761ac42bb45798026005426b853b097e15e4358863f8ab602ac2ae412f80aa00347d0812f001a00d402480470096034c072863e8dff1354827463f9aaa32a40cd8e411a6d0ed6282800d006a01241b081cf209104be00686ff00ab) (ReplayFast.packedGroup 6 0x18cc2ff846920f6324400e806d129e361c7ee8493892630440e08c0088d30edc16682ef0c662f642ba900d1f7202e423d89bf08d2051c16a8b5088d31994719893281330b341db82ef0c5e12b40a98bd9013206440c984690c0612dc6da4469845e3464166827f024a096c2d084bf0efa1d3443f82dd091e1eca04cc3b7059a0bbc31784ad03be2f643648099043a159c285907b00ee10645ed8b5105ae28b439987290cd611a46614a2da186345204cc4ad0d920edc16682ef0c5e077c5ec8073190a128c283900103fa02645ab4a079e5611a204cc0c90132281c09682550be5026600f81230be60264229844d0825281e05c8129083226fc5e48bf10ba62d42256c2cd05de12b416683b705de2f645d683b71eae077c10b8ea117b218cc2ff85730aea077c10b80711c5e01a400e8f571172253c7ee83d51931253e0068017059a05bc0ff81fd0aae02ba45cc94f140e22e451682d5058a31ac69086649d4318cc0ef82cd0bfe03247ae9001004607f40b78d869b270b746c94bad859a0bbc783862f1d422d5e4e18b5712720b545d684689d433d5c2b38ea108d21ca486189be9d4323dc45182d51b2538ce1628d209c5f08bc13d4db9813e36e2693c2c508e2349a6c7ccd30779183e393860e9a131ca43864c818252073a1dbcbd91b1e39640b08d33076e0b341178257024a09fa1dbc161059a0bbc74683b703b2141c7c6807300ee342445188f719022fb42f58935083224ac08685c91c6532060068017055a08cc2bf8f3d09ae02bc2a88682876f3a340368c811a12228c47b8129083224ac08683b71c5d393660181c1182536c629782cd1c99363e16682ef1cb212b60b081cf095a0742699c161059a0b146998bed04ae16340788e9d1e9a3cd2699c471058a0ab42bf8f3d0a8634ca256cd8f02c20b34041808b0256095c12e8157055a08c42bf85eb09b23cf429684b1095a36c2234c471058a0b3432d871d1e6a0ef4234860d01e2027c12d8543055a080a73bcfdd0c51396657e8e57844a290a6c7c161059a010401f8d8e9c9b05bc26c82589c8726946e98e57038a39320bdcafd02f63ae41458bd69c7b0b1479a86611ced05ee0bd8b509c77122416e870d021a3562716c56f1751375e078812c9b73190c1de4db7807e07f26dac69f19da04dc0148111004e150c0558ce89b27077c10b8f570172159c6c98c369b43141c10c4d9d80da41ea1cac12b04ad024617081df1e7a05841ca80911b410e560b082cd03be07fc2a1802903a23d5c29385210a7636743008c988123077c79e803f02c20b340ff81890256095c1ca853b012136c601380a90ab536b632e81389b4307642f58bed04ba08cc11880470af236760b085270a4217ac25f853b0ac9364e79490c29b0f0ba46c34d8f9e7a0ab412b45d188da0e2c30645cd8b9a17443709060832b3a340ca807708312eae6358baa887310e409e4d8b8b6633f6081825c872b33f41ca825c9b0f15d42b98c989af3059c12b4d758b7230c26b8c48b1d8d2e6649a839f173110e621c86209adb048c0964d61823635761958418975b3cac6358bac81230a9415680909ab33ca40a247038e0605126aac44108a20eaa69fc157193934ee8618f91186d34ce04f8d278c1a3d341de4d218e3e197423883bd0c1a027c2a18fe89a3b180c0f182b69a330b340b785b104b1345638689b698ef123c63b4d1180d20232686cab1187e24ca684c8a3017e238267ec16f0b62097267cc16103a133d6115869a99e30b640a34ced826a08c479b4ce788e20b14669813a99b314942d885f299af05b407f825c98a702fc16c8c5299a73d3474e4b3d91ee0e7c59e4ccf862243a2663c5bd04b5330e451891b98d6246a636c47318d932fe12e882d07f932d6083812c99630b34156824d03f932a6156829f0566079a652c2ad053e0962650c39706e5248e119858a90e321c443a84be88d316342d9860b1d3a11a44914c9d8462009a64cc2cd1e6e3d1c11984be989711cc1888c4b07ed325664a865a905f0b0c238882f187d3256795814699230864642821c83cf3d1c0f382b6990f20b41b94c8580e641ea640cfc320223cf2065c683097e008c0654c7b84660ada63bc0bf028d2b9e15b8f4703c612fa4d2c9a515ce03044bc49a5817e030c4d24c7380960c7a637c06d032931b618883a298d70304246814698cb15d425f4c6383c6427a62bce9d01e216341fe4c538912051a627c10d09120512625c4510745311e08183fc987f11c410f4c3b905a05cc021837698630c441fe4c2b82c2076229fc1df03fd026609b809886730ce429f4c258bf63aba1aec33d06b906061ac8180821f0db408740db8a02036a60cc4f518611ea602c87a88fbb0d1c3ee4c1589aa40c21a6c34d1bad30361a68e3c97fb13bc7304bf985ce431a5f8c48f1de92fb61668f2e875b0d641d6415b8072056a1bdc2f506f52f96160846e8f77123c3dd470d85ae1c3231ac2cf0c690ef616283bc825f01bc0974b63807a42fa53dc0691eb925d6234908284a7141412948b586a2418a01dc03b18d9223e26e90cc90b306ac81746dd80ca1b722b8c3b909f2083c29c857085530944154482d80a2401228dc1cd0a350dfe1b5837e866701ec19947e585ba3cac2478145020e105a237c46f21e51eee16e86208f730b14238865d0e3e04ec7868e9c8f67))) (q (q (ReplayFast.packedGroup 6 0xab43894f27987e19843938f6d05ce18bc1118afd030a3c9a5abcc3f0cb62d5c4df8afd05ca3d645ed4489858a12227c8c2350e253e1e0f5869a9edb3cbc79f8bd6851b0a345214f678322085a146c28d17b13b6e0ef8f4503fe3966024848b89ba05d2146cd211db60bb472c848b05be077c7b385ff0c5e0244592893317ae0afc1468f3f0b2a1c8c392868b0c860ef404f81111e9d3d9e72c8edb05da122c16f8f5e86ef04ac1bb4f5f926626fc7a58bda9db7122c16f8edb05dd3d6679587290e060ab469d4f4b83be3ae439686651a753d0e08e828116761062797c09116493c3626e82009e0b19843938f3e9e0716342f84ef58b5e167c0f6448b89163b6e1648d209633099458c446b857a11ac07a813a9d6311c407a8eb09d730b14238865d0e3e3ae2245cbd909162d4269dc2dd1a75122e72c89331a423b1c795848b137d313e16a8c4e9d8f0b14238865b0e3a3ae61de8f4b0c1903b6076823a9d5f197409d466780a2407a244c65d0e3e3cd41228e9c84ef043424482770cce0512755c4d90b7d3a9e17082ee9d4316bc25f460f88e20b1430783bc9cff080c0ff8049208d395e0108013015d32960db81b51bcd3196024804704ad07b62b98c64816726fc5038bda8123329417080b3059e238465282e1012207b45ed8ca501660b3c17082ef0c6226fc503cbd7175203045034e43804600540564e3d84e2196a048c0911a4138ce24782dd0289385616785b908ea186a6eec12b1b6130de16e8c369b6b11cc1d5845107fd36c6550804304ad363e26e84d904b935e62b380b9043535661eb8d3386223e12686c4df0ab933d60aa815304312fb62488628956b430c16e848f1db52ace06490ec9543095c6698172919f138c2ae46218c0641922d0c3d708e60c441fb44eb987e196c795848b84ca2ea2138c7290b4217ec16a81331e561ca461b827101721a6c0ed821c8167329404880b31a4209be17081ed845e42ca059c091016609bc6ac8bd916a224cc5eb8d0d0b1a164c2fc82c3026220bc32d8bbf03da0b1c08189bf04b60b5467a426585aa31aa059c0b304ca09bc050893284df02445584265858e329417082ef0c5e024469081111a6616345588bd917b621d45a889330bf2343416182d7026220bc32d81ed0e521a6c386822b1792096423481691752122c310826504de30f470a818903cd09c616b848f0f7609c40a240b3858e329417082ef0122027c0598bed0c5e34846bc8d330b1a36c480b80ad21da08740118137012e15cc2ba8c7b097e05a412e88cf17b224cc5eb8593105e2efc2a18473062a13ac1d1852907a1233e55a8ab31542233a5f6c091194a0b846c78db1202e02b48738567137e2f645ed8d0d17da430a63dc60118f536c6023804904b9363e04f80910b1a34ce6ac8d329af30ab40f280ad008e35e249cc93511ee171c49c4d5997b22bfc4994d33956a363c4674d219486089c5584d19843a085c285907a8c570b3c2d6862a9a2b11cc7ce4cd787ba116a381c48f05ba3cac3814cd384ae139c12d4cc383a207640368f8c994b0244642cb5715f92a8607881031c7a2a82608c47307452fb63218732975b08bc5fc4b5784462ac257fccd3187d183e330860e93870b6416d89c294f704c432f4a2d887e0fe24bcc453088a0fe24a7c65b05b63cac63b49239ae22ea245cc5030c511b0e24586c28ddf1be4377456580d201b410b44ad8232422a1eac2ad049e07fa048c091059a0f540b084ad05c2077c1778f671e7a07fc11985550ab2184412e90352112087410b802317cd12b6166809107aa058445c82ef095a08bc5f682571ece16942db81e3024a38bc0c68870895b02441ea82cd11720bbc0b085650ab21844652825d095a3cf22b2c161059a15fc0ff856504ae078c2d285b70256073c0ec85070d063e3245cc161059a0a9415382df04ae3d9c79e83b5095b12b409581ce8efb39fc17746e5896212dc2bb43d59486024472c81df059a0b8417786310bfa1b9434f80290a8607fc0a8816f07aa06443be43d592460f52372c0911cb2077c16682e105de25e431686310bfa1b9445c8233145a142c83d8017003a253c5f38fe903fe02bc1278e74945b26fc80680b917ae2f6c503cbf10b8e2d424bcc2cd02da3d6466b48b9937e364c5ed46e583be0b3415b80290222150c67481ff015605bc37283d51172124a1eacf571fba0f52372c92300da1b9483d492383be29ec10b48e18c5a0bba45cc5071b6105ee162839e81230244170817a90ff06fc0e181a91d6d1ece0d38ddc8b43159c861417b81220b8c0bd4197858a3cd20bdc09105be0a9c15282cd02f6065c0b08f3d17da07fc12b84df02c23a342568551073a0e8409581d906e2141c7c6852d0b421a0a0cbc09105be05ec5218197219231bc28382eb1c8512b684480171f1a04ac28381d888d30f6c2d0892282f70244152817b059a05841ca81ce876f17ac319417b934a05ea1c2c129083105ee0bd8e5715fd05ee5ec809105be290c5a882d305d605ec72b897911c2281c61b409985ba123c6ac90c2812312b41db8bd90132077c166816103fe150c014818705de34cc79e81530e9a024431985ff20023cdc7c38233070a361c12e84d70256076204cc3b7095a11a40c88099059a0bbc0a986330bfe1df643a8db488d32f641db82cd05de22e404c84ad03be) (ReplayFast.packedGroup 6 0x3a8c19d8e9a9aeb08bc85146e98c621ba26b8c51f06dd33d615e813a86bb040c6ba430f80b60d720dec1bd061d1f7601787dc981b06ac60645a985a216a21efc2db1ae10ace11c83de85430acc01485430542080a357c2dd0d5d15e667a85788e6b0b5c39a4f19850e3c6274cc5d91d3139b60838e6c8cb3118c32c468f826a1a3a81bc25920631c1c12b502f8586182a814c11d08313ace240848312ad379e212842b10b5378e07c8de68f671ecc75981a91bc51ece0df87b2937b1204241847d13793d367a686d499e302fc67845339c8a14ca80fc0d901aa03746e64dcb81ca038c6e54f2f9e5e125a80ac50d097d31ce241865b0cba3cac36d814701ba125a1d0c3a118e5404e8098a13083e2852809c42b084a28d2805c45108860fea802c2cf0c353fee152829b04b13fb60d081b51bbd3e460a88f90944f118c2308a269fd7118c232890a9fcb0ab41178c9081fb004411880fd15413a5e057816d1d2e31927b1c2331ec5393672681bf038634f27eac2ff08253f4e3228c369f2305540ff456389c6158a717c5430051379e1ee8f90916722cc21788bc9bc307c40cd4ddb823a38ba663c3c9198d2f5626c84dd04b109e68058278978f0b7c1708e8c921f1194230845f121d26ce2e388f4935f26cc213842d135d26ce4d9841f13750f5616683d4977b2f1c213842d17792f1e5ea841f178d21fe43f8de1035607046ed4de190fe37840d38de69e3b179478e4e4582a239127e7c0a3112d050e241864502853eee21284271f750d0e27183429f2308c47e74f818b76096248bc46308ca118448b4f638b4e3d8a573c2cd15cd24a6231846508be24a27afc65d027931ce2708c729eb3120c7c04f4f80de010c0464f2f9f16051244dc0a50142226a78ac0431a213b1e03880731c5d32767a38c9d056d3a8625784a30b7934ee03880690259348624b8f8b028d331e1e38a0e971b118c230845f171931de6698cc697bb419c6274bab80320034082459f8b3e3a824ebc07708291a46162865d0e3e0ef44eb809f1e2909d6348827496ab08b43444119823206441404ac385c60bba4c1c4e70b7d19c60188ac2849302043388fd48167260c12480b296a7138c0ba8b27801e00340644b19803e0064063461584760ada2d4c5550b521852586c37307a124e60e88939039d09de16a8276956711d41fb4115822a3e424e1c5b3214502ce5ed809101662c92146c2bd09d502ce499898301660ed45cb82bd073e196c795828d03be0b8434689be851b2bf416d89c2816702cc14649c398ee26fa4e0c2db18ed260e0598d20926f0b947ac493585960b7c7d046e98596013a059c19f0165052e0a586e902fd1a260ee82bb0531092e33286890495246e0e585f4876b0b441da48f782c634ea476c2d10b3a185a451c02100362aca1d4c2d1056d050618e845108e60eac0a083a88d0f138c2ad46098152081221cc0210036031a0a0c31107a102ce21c80b3028218b4124c2e31e95050605984390282290c164809117323d3c4c188ed126a24dc47b88a30b2a08b414482d504923cac48d4249857e1a1c38e8249138618224c1cf4f059202444e08b2713062c3458c8ec693833d3c17182c917322d4c4e08bdd05122d524e0cec71e5627041448b5096a72f640ef85ff16a6165479f87250c860ef404f81111e5d2d4e7638f2b138327045a982d517553d3e17181df05920614324898d21ae09f408c812902ae08dc064900121e2008c7a284d703d9050621c82e3016605043168f4b85920bba797c2bf1e9e080c34585430e46182258ccf2b16313c562a18200934b161c2df414192663cbc21c80b317b20b245cc8fc515fa26944df8bd7177e0b6479f871d1e56314c0a38141179211ec083903c9a7702ac0fe4b9985c618bc177443988722f6a2c4c58907ba08ea59ec2d10ab239fc73a4a0785c20b247a544398872290a4cdc18505ca364a4c6c18505ca3d5a1efc3df0b1524e6045852c9247395406c8df68d1f180411c82b68c3f007c00880ae8873248c059809105c23d7c21c88ed114624d437a82dd1b2623dc49c8179045a0a2478a87ba88733d7c1648ea705c202447e98633164a077c15e84390c3e1a3432d8b9909d62cf2346cf2b0e5234ea30fc2bd131a27044cd82d7045a0a242e3839f0cb61ca4347861f04ea159c0bc8f568873156473a8f450a7e163404f8159140e0af44c689c105ae08b414485c704921a1c34687290c8610e27afc2e105923e847af8bd89fa71bd44df49c38a86056429f492397b62bf44df89c318ee19ac39989229e6b16ac73a4b579e6a3a740788b569f8b11ac7a689749f87058c04381d89f73164483f4fa782a2054c0e8404f88ea013a716ce2d17b53e8631882ee9f3b058c05582009c5b38b457e4f6d807e02ba275c5c709d518a67958729186e430c05c86289d3f022c0964c85866e0f42314c567044113ae16b8289045a04cc24787bb17e21cd439780b903b61a447f282168167290c2758629190a18c431689bf17b61bd40594629990a13ac30cc2cb1d4d0b9e17386288aa711dc30c86170a9a154c74f4f2d85be0bba793c505097d11be116865f08dd13ae5ec84eb12651bd617281851e4e19ac39990c30ace1bd2793c2dd091e30dc0a280b9020e3db43244b578b1a3cb2275cab116ae26fc2758b5096af0a347938b569edb)) (q (ReplayFast.packedGroup 6 0x301c17c84e90baa3fcc0c4818d1836104c7e5905517dd20ce0be814b00561a640e48321088a114c18083731066139c60f83f707d22dc2419c14b005605f40e48c13033e300c2f4832106020dcc26386990a3a1bb47bc82f30c0618042ff81511056305c41b8b7f10663fcc25f8c1b031a14e459b85cd184520ae30185fd119e156c0fd838317d600dc353469982fa07240a5802b068a304a015c34702fa072434c8d3d00b620ac6d4886b0d76193c7fb802b189a30cc1f080e51e2e0e646c4486b8d3205f40e4882b0baa36a4301860105f213a47f98da3031a06242768c5b1f961b742018c8320aa3352415c05b0d3205f40e48d5b00623fdc3238fd91f6e36a234cc19f069221ac34c882b033e0d2402d86eb1fb21bcc14180e51f6e383c06f8cbb1b32317406c8399206a3232435c349033e35342ee851d0dd63f647db483b80621bb47bc86a70706037c06c8c3d201e31d2418cfb71ad120ae0be882b01be310406c897718f120ae0cf830e90330d5460748118c0617f40588c5d03f6233a3ebc5e31ac91f56263835320d9160630182b5055617fc2848437042e16023a1c4e901be313481580e51b1105f60a581d702fa148415182ab05de1a062fe833f8bfe18ca0bec15109ba22143ea817d0296180c30085d5097e0cfc6a980312066067c6898d8320ea1a0414187a8867f113415585ff0562114c415833f04fa1d0c3eb852b107620442e9841310611f5e2ff87d7103217844484819889a114c2e985c7082621aa3ebc2b1055609f422685ff08a6104c40c4743856a0aac69487d704321d0c6e04b4fa0463b42415cd691a1e067c84c90748fab42540be814b02a2304c26e882b0baa1f54603482b97fe0ad415582b10a0609f461182191056306a3eac8850c06180425f8c2317fe180c15585ff056209f45a787d521092216301860105f63c9a0bec14b110a34c42ea817d1a6a427e28281d682fb221469885d50296300c0cf8321212a34f42818d4d02fa426634086b91f6d22160a581d70296300c84c8d35067e342c15a82ab02a2137444285230a0608646a1820d15b922166858603056a180415584bf0fae08643a18d428faf17fc37247d5856a0aac2ff8567041a08643ea87f30fae171c2958884a133180c300815105f6425469e84dd1e4d42560a59102a1230e34185508f8c06422e2ff8092a10b15dc60d467b86a619ea839c34906a6354a28ac4c30a2920a61358b36904335ac19f8c26903320a440c85c51041412e2e98d4d1a5209a46715033969e301c1a38d52969f0cec1a88c0a939f0d1469a417d9a16350c5648f64829704a40be814b038e07340cf89cf089a114c20e907f05620aac13d833715a20d1437e8d351a2633446c18b3504d2102c1988b4f194e0fd42f949cf8252052c19b844d08a6273a7dac34f06aa355a72ecd4f0bbe372259ac5dd0bd23532415c26b10552b461a2834f1aa505fe2428db282fb04a40e681c71a3634f466a819f02fa35cc280812b18d232ba0bec1cd038e346c0a58337033e04a40be820d0416368c21b8c8282fb346c69e8cd5066e05f421b8da309f604ac6578331081636a20becd1b1a7a335413482b1055609ec15a8217089a114c5688417084a2b3a0a5c1cd038e05fc0cf814b0afa34f468d817d10b304a466a417d8c0617fc031904b04d23d94276817d2106368a0bfc14b0afa067c0948b3509ea21647da8cc918ce01a4671844d08a609ac850841702fe33441068e5d19b53ed682590331a992cd609481c7198a342c15882ab04f611342298d29082e102c136808b16692b2669a80671a15176e68b80671add052e37581c7039a067c8398d3d1a36052c6b990a1039a067c37590731b511756301860102a20be427484be89ff132c1f483870611052e0e68da9039a071c7da8d5b05e20bec68d8d3d033e180c30082ab0bfe0ac40a884ff04d609f456484bf0982138c2738d9f1b4a176c2c2814b1b461754841c2090b01175668d826b09fe01bc0cf817f0cfe1b4486285d48297083429c814a9593346c13582b50556142410c8da3041a022c5644fb585f6346c69e8603056a180415582b102a213a41af84bf1b5209f4284826b0432368c1068ac89c0f180c2ff8e071a621c640498d429c0f0bec301860102a2381c25f84ed0a12420c6b18d690bbe3ed2841c4c70e3214642ef8dc0a03336bc38c8d5e9c0f138c2738e0709ea40646924e079d4a381c6d9507f89e613d468950738d3241ca83ccd77090a35ba839cd4d0bba1472834cd731ab60cfc60944c5898e13146b250658356019c02a405f80be06ac1058054a0c701b402181c701194186263833d2035074e281850b03a541761f484d10b35414620384fd0ba9413e27a851880ab13d402a4d878bfe361a826c48308c6348232cc4830cb13bfe1648eb89bef197438f87098c723a72362c031099a0c32124c1f1036a092206dc1a301b5127e7fc8409093e10d42cd87090d891fd613487f49be337c41a383571dfd37c66fb83411be13b067608eff06963b92824c3ed13f13b0619083411d813fde0cf80809da314047fb46c1871a00dc36090b69d9b3b4419d8ecca08b3b3c19d8eca9d833bc419d8efe8e171c2c0af4ebf9d820cec75f504387a23b62228c45108860fda785cf0b07d23ba281dc3c9078e2d92751c47307ed1df6164877c9d37) (ReplayFast.packedGroup 6 0x3f2466f90d50dd525de229844507ee192c0158a368933192c065832102fa00ac226844508a6356c24c83f71b4a0fa4509837312ee049c20a8cd5081228d24bbcd3d1b4a0a8c1588caf10b3096c12289f88933032c6ad864b064205f4015902d0d2e25e465783eb142612641b9469789ce25da325c0cb1c9a032c0be802b0d2e139c81689770932216432581c1193d2166015817d01961a5c81684e712ee281424c464b805605f40658697205a139c4bb849909e6175c2638e350d4912662eb8d5b195e0fac0948cd508123fe424c864a800f101c0038c328d2f032c0be86971ab6369442c8d3d0bce1344204864b16e304ac65746978d2e07046a34b6f998a06bc6644acb880e34a250dc3e90013101c00486c68d2f114c22283f70bc6032c2f981c1089a0c8422984131a9a34c42038696940b070469845999436284c2cc89f693cb34f4190844d05560ac42298cd5083a09fc206872184da2812359c27d035a3f5a341c0670e41126e68d82ab056234f413e81ad04d62822245cd41038a305a065c49b0916032c341844d0642114c209802b080e3edc3598f7913ca2b2c45a8d30959700ac065848b089a0c8424d845308261a0c26e8977080e351c4f2c5e1037e28fa34bc3e917751a0e26e86030c02054428f84bf089a0c842298413080e219a245c49b019613740be802b0c0618040a889e50a3e12fc341801509161a5c5058d308d2f00c434b4a0b837e1e8a34bc23d0bae016c505907b04c635340df828f0d2e0202505cd2903521e8a4f2cd6908a6111426e897707ee032c0158dc507d214bc2838a37035234a24c1c1ad20e925de01586010bfa40b44bc85bc92e336fc8168cb690b732cc8168db2893700ac26e905b02fa0ad41558ea90432285c1128adc81c32da42b78b7e819700ac065804306da3c54046806b10b5032e070802b04c2180c2ff8c0717d6126c656803709ba05f40158603056a18041558151183613e406a8bef12e214bc0658c9104c6309c2f58c23183e101c74c49718bfa17fc28f8633184d126e26e817d00560ad4155905b1d52306c5ff8219041a279c0d38c0281c3038424d8c1681c31374190802b056a1134155845300860db482d8f15011a01ac83180e090b71134190802b09ba416c15a82ab08a63aa4070c22101c1126e190844d088a114c60384cd0936307c42d83f70826308c1f485d9080e2eea42dcc23183e301c26e832102fa180c300844d088a114c0a883f708260fa42038b6f10b6233e28f84be8937301c26e817d005618042fe902d17e625e42de85d71846101c32542738c0617f42ad417d84e605f419b849b0dfa40ca358c02b08ae11141d282610745126e358849b00560134081848a907720ec60583571add1ac624d833700561ac429a483b868e0d0460746b184e605f401586b10cce40ca358c44508a61ac224dc49b04e605f43fbcc13068e35ca24dc27302fa0d641a28c0a867b41cc605833d180d0ee61078ae884e70aac24d806900d601b40be82b505620ee463e8d1319a2085c10582851b0609cc56580c112e10ee61a2849b055601a4226806b00da05f401582b508a6085c41d87f70a06038620e82ab05620a140708cc519b63324633820b0772069c4f540e181c231c463a88cf191903860708d0b1a52348c206826d041e2b3a070c0e11a863704467c1a7081a39b23fbc2ab056a085c6418d1b0416335468d82ab05621fdc69e483b89360074301860102a2175425f84dd0676356a24dc02b00860cdc04641c986aa0d046b9417d866e05f40e4849a8fab06ac10689ec8e8700ac0b582b5055605446ad84e90baa20cc2848d1b1b46086410689ed034e34f20bec17d02d60d646ad816b0e8519ce2ef8d30898309ac505449b82fa301c19b816b18260d54607802b105a13a415a82a30ce60a4635f820282fb0d3c0be414b98362ffc15a82ab043206ac0a541c980563d3a0bec02b02d60d4460983371e9d05ae0a884dd1109052e10689e4805705f40b58337207e05ac015817d0392052c60583591ae5063e0928ca682d705ac015817d052207246b98d35031e052c0cf86010bfa126c2608c2b1076147437686f31ef20a0c3ea889107c233442e181251afe0fbc653483b8c0217f42eb85e5130635fa260c16b00560a4406f8c450092036480b8c7c893705ac015829102fa037c622804901b231f40c781c91ae6131c69a8031033e139c0b28d7f201e17941c1849b0a3905ae0c7829102fa07240cf81511066139c0b2816b0982037c06c8c4d202e320a260c0df01b2233c41d84c0919f316480b8c8a9123015c33d486b98b24004645483b8bca14743768f79116913066a3883b0bc614720c7c18f052200ac0be81511aa620cc0b2816b01be0364620901718f1063e2608291005605f422682b108a6054427485d5106606240c6818f1ade104c06f80d9188a31f41cc9035012a41540778faa9067180c30082fb202913060728291805605f40e4814b0c0618040a88c1318160bec28685d5097e1304273816502d6067c6018c1f0bca14743788fad0dda3de4603807b0a1a0fa48208309006e0e0c5f588330522306a419c6030d3317fc2bb4291833e159c34c8f8d04c60a4234cc2b50556403c10e402b82fa07240a5819f0c0618042268453064200ac6098c0309e61a642f4851d0dd63f6432b8bf71066))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb406a8c7d1c52344c0d5904f0bae18cc6c2410f8056098462284e3021e037c605410f82fa00ac1b6810f1a26285c0d38d3480cb00ac0b580651b3e098462680df0196304a032c6030bfe024c0324171a07e1602032c15100ca05c441984e3207e0d8c2454171805606ac0e18bff01970d8c7a7406580ca05f401582b5055605446af8d6309c620cc6b48d0f043219cc106872b13ce01641b18c0680cb05f40a880652032138c4198e0680cb1bb47bc817d005601946d7826118aa00dc352904112e101963768f79098e05f401584ef142e0d8c03284e3067220ac1c18031061501960158c170d4a060442d40058c0617f435883051aae01846b7816b1b12131c178817d0056032c6ca85e31a7200146c8853909de2ff437581c10f3e1b842c28d98800b01940a886010c0601846b782fb0a1212fc0b7816b1b1234e40e080cb1b2a178c0be802b0a3a1bb400284f11b3100166ca8d571ef2362426382f1088a17f422983f720820fa40028309147627e42a28fb8819701846b7816b1b120bec6ab802b0c0618040a884e7205a20cc25f8cab09da366468b8d39035e177c10340659aae01846b7816b1b12131c358817d00560a8c15881510196312412f8d8d08463de437680651b2a139c8168171106636c468b8c19181d01962c6806484bf180c2fe8562819701846b7816b1b1200ac024817309ce09846c686b100cb09cc6ca8d57088a17f422983f707d2287c4ec85491475018603080650196097c6c48273838234e212fc0650d62137413984dd00c2032c03286030c02054412f84bf0a0e345c0d38d3884bf00ac00a8fc700c2019412f80cb0d620ad415182031a7200ac00e82b5055606fc0d38c0f1a2e0ffc10e819884bf180c281869880c3180c2ff8307195a0c1c0308571070e0e2403286b10672367c12f85688ae30194358832102fa0dbc5b245698c060ad415585ff0aee033c285821684bf032c0328321005638a42b480490ae2070c12f8bfe8ae306ac065425f80d2097a2b4c1ab187113e664181ab18e10ffe0219008860f0c1c190806500c21ac40be86030c0211342ff845302a20ce46d7838707fe368c26e8843173e2d9425f851f1b822e6c2e2841317210ffe18380cb07df07046a1430780ca1ac40308321060e0ebc0be836f16d10c1e1d786030c02054426e83ef09ba0ebc30185fd0a0e156c19282b5055608641834325870e2e0a183cd1f051f0834574406180ca1ac430185fd060e356c26e828f00ca355c2b48d63075e15a46b184f900ca01846ab86b102fa2e0c1ff838b0e0a310435c8095064a014c064456980c200ac7148d0f0196069c69843ff860e356c26e815107fe13b428185071ac6343c29c907087ff180c30083ef909e12fa030c3071ab601946ab817d18f20ec403083ef0d69018603086030bfe0c947e584ed0aee358a1f7c6030bfe1c042b88cad1ac50c1e50280cb81960c1a147c55b1abd032e065806502fa00ac0a884dd07de0a3c6b443ef9aae180c3008793097e140c6b183af14210a3e26e802b0c0618040a8828f005605f406584dd0bfe175c52590870b8e17145a78d0e851f1e8c4678a4681970194358802b019615a418384dd051e03c4032817d00560fbc4bc86010bfa16f42e185d7047a366469c83eb000d0fbe078844508a60ffc6ca83ef146d15a61c38a22860f0194190817d00560dbc50b40cb80ca1ac430185fd01960c163438d8c81970a3c0788065064205f401586030c0205444bc830509ce1a5c1f58a130f2e032a182c28f01e225e4032832102fa00ac182851106de0fac5094305851e03c44bc80650d620c840be802b060a191c1f78a1306de0ce4183430580560e2450f83ef0ad23692147c02b088a114c147902d07ee0c12323c02b1b66098462c4305860a0a3c032802b205a36542e6c3e9146d108e01b90908673180c2fe8686860b00ac147902d00ca1ac430185fd08460e1c18284dd0ab60c1e26e817d0056180c30081511b660c1c25f85070a06347c71c8dae860f0fa43cb430587120e1c015902d02fa17345098305060e04ac3238c3d18b231345f585e500b60ce48304647805640b41308d411b3e36cc78e8c168b9b0194190836e88470194358802b0846287a2b4cd4700561e54301860105560ac40a884dd097e141c13e8d251b8a09ac4ff442380560194358879502fa283c19086030c021134229815106de137425f851f144a104c2118a20898b00ac1c38389093332cc1308c2e851f327c032832102fa00ac15185fd056205444bc828f09ce13746698cb906de1662147c3210c0618042268453082632ec20385e10f36285451f80cb9ae212fa032c17d005618042fe864b093213cc06584e7205a1a5c4bc85d70b8608f403284c71f92081c37586f1193e3f647d68cbb09e60c8417986030c0211342ff8453080e1a0c209879b14821e647ed8c9b1fe632dc2b485cd051d0196065802b205a1264279817d194634c42628ccd00ca102432b86b71eee426c1368d68898b032c015902d02fa192c6518129180e016c70786471fb220c2065c49909e6192c065832102fa13144bb87d71aca14643758fd90cae333442c83ed1946049c4188c0690b33594229844507ee05f401582a30562284c1b981271946216469849778932192c18784f302fa25dc1f483eb1a8e307c65c85e9024e) (q (ReplayFast.packedGroup 6 0x130c02a809500be2ffc0d590650412308c36f908d17ed017e190803b01ca013400183bf09d20be40be86030c023fcc60d83af06ea2da202acc130c060ad430082ab17de017c5ff850d1fe6302c60d821d00aa0ee2026c02b000620b42a182b50546080c026832f0ad101360158003105a150c15a82a304060aac026832f043a01545748225145d0136032804d1af50196015800306be3d3a026c03b0a8600ac001882d056a0a8c101804d06be35cc0308181145d0186001804d06be0ecc1978c7c809b00ac7a78064807700ac00180e50baa13b4028817d089a0aac2ff82b102d6140c283803b06d61bf40468f1500d640f4142804d00fe01561d883af191101365b38b6d166638ec4c8403b9816306c5ff8539075e083483b8f40800b0dd40024031880e28f2002c17d0056393450b4003800a0394001400580060efc3588061056a0a8c0a8800509ba05ac6a98c0b0a3601546bb8203070e00c46bd8b8307fe0132018c6030c02140c42184be800b01840028c0b000601846a98d7300aa35dc02183bf0d6205f40158031188a00ec6898c0d201231f201dc061005605f40018d531ae601546bb8031188a0efc358803b1af60ffc192804d876631f201dc0610056000c71480dd18f900c626386c101aa00c46bd8e2918f900c6689907f0099001600183bf0d620014018803b0672305a01dc03b00aa180c8458dae80ab000c1df86b1067101360d5834c8077000c015803b1abe09840718c40807713bc001817d0056131c02685130dda3de46fd86a50076191c8168498807705f42778003098e013428986ed1ef200ec1f4830902561312026c003077e1ac42eb86970bc60ce46d94031800a000c0158d9f04c2038c626400585f6000c0be86030c020544002804d0062356c6d18509097e139c6d284ff0d56194c094812b19aa32bc69e8245215900c60188d6302a2180430182fb0a1212fc2738d6502fa00ac222845307ee01546878d31035e1c4466681271a620a8c1588ca319a609148244055800600ac71480dd18f100c60a880311066139c001802b00aa36fc71480dd191501560a880311066139c229844507ee000c1c383bf0d620fa40a8883309ce178c2f98b8a8063000c1c382fb077e1ac40be802b0c061804222845302a2024c28484bf09ce01540188d2480ab06ac27a85090986180c2ff85170dda3de4737800121060152049cd230356288a026c04d000500160018005009b301c1c383bf0d6200ac7268a22800b000c1df86b102fa00ac02180050986032c1c386c101d2402402684e701263162074ca230ace0ad4155821d16762b8410784f88197130c2b382b50556032c804821d18f22cec02f8d0e8197150c15a82a3040631041c5873e8127032c27f404d808600ac0b981e90986000c0be804d1ad23104339838b17fa1bbc84e404d808600ac0b981e909de130c001817d070e427437d86f70d5a1bb46fd8e610bba3172002c0031ab60e1c6ad8003077e1ac42228453000a139c6d2803187ee0fa45c4400582fa000c1df86b116ca159c01582ab02a220cc61d8d1b1eae0834570400380c200140018031012635cc0268c12812700ac26e816b18160db482d807f80ca35ea018c00300c200c46b9806100560aac1588d3500fe024c283851f1b06344c13e85e1035a1302049c0611a6a137401586030c02054450584be80ff34d426e817d0056180c3008151006e12fc0df8792806f34d415582b10a0e360c3598d12806305ac001908f1b46356c0188005006e13340be802b056a0aac3608c4d00fe2cec03d9001043901fe69e8da31a3613ec1068f5a80070184001807f1aa6423c6b1407f8006001403f806102fa00ac2228453012634d42f481c10a3a1bb47bc86a5194e40b46bf83f70b99024e30185ff009a024c60d407f81d2018403f851102fa00ac69a81c506e6285a074c2fb00fe1444002817d0c0618040a88e4d031e13b425f84e704223de40d280e90a390846288807f1c9a05f4376851d034b178c2f48d46831f144403f8e4d006e130c0be905f0a2201fc7268037098605f428b80e98de60a0c0be80370986108c01888b50d4a03a43d480d90cf6063c029886a831f00ac0a884e7205a063a074c02b1a62351c352902d193d032e7bc85e30dda2ff2032c0430ace05f401582b50556418c6888d1318fa08841088ad9018225ca026c02b0195000e002802b00ca032c002806505f613bc01b8567098605f401582b50556054412f8c070386145c37586f10de615f432a8f9b050606946878b3b0a1a1b2403d883304c63e0c27384031aca1f5c8538ca301be000c0268c41199a03a42bc41a5841a069212fc25f02fa144472687190dda3de400284ef006e00ac22284530d8a40e45f9902d07ee28da12fc17d0a22393438c86ed1ef200ac12f86a507d22fcc8168c1e84bf05f400287190dda3de401886a707060f3a0c7c83319350196030817d1aa6019438c86ed0de63de4141825f181605f44488cd104e635fc01d818e84e700ac139425f80c2354c0be802b04be09ce352902d194d097e6a98d7f0076043e0958ca680cb01840c0403780c201946a98d77021e35cc01b8181838234d201bc02b04c2311401b810f1ae606046bd817d0e321bb47bc86a707060ce20c0c02b04c2311401b810f1ae6131c0be85fd0bfe0ce41c186a71ef2) (ReplayFast.packedGroup 6 0x207c7fd8f0684bf032c17d82f9033e3b741a78ef7039a3b3c0cd82fb05f23b741a78ef71d820cdc25884a90a5a43042eb8efb1dfa090c2c28054842303a406582fb05f23b040cf8337096212a41a0833b068a3b9c0e681cb1d96066c75e806704223bac7e890c10bae3bb4777858504933ff4135867f0da24142108c605096e12a417c8f650cfa3e8c1088c291dd21c94321855d032e07a40ad42119eca19f47d186f7002a0be401184cf03e214e40ae854b1c3e0e0c05740cb81960bec17c8210838b03a419b801d002a02340e242218a623bda0e2c1ad01d20bec17c81c5042307e46f483411bd507e61a5833b1bdd07160d680e901970d4406541b19e9a2f920d6cc8501d106ae0a6814f053106060608c3682fb0bec7ea40e981d211c417c81ad02fa1b6c0c081aa835b06b443041818302125a0d6c0e908e206ac0c084970db6197438f819707da3a720c0c48308fe1dca074c0e9106d052e045852e81d30efc0a581a503023f14074885c834b069442141ab896e12c425484bb10e106961e1884e83030244400414b877e052c0c080e910ce063e20f886082970efc17c82fb06e206040a5843f025243ba0c0c84f0782210a0bec65d0e3e315c0cb416b8b1a03c4673414b85fa0be487283a50a86043604f8d2681d30bf417c82ff08e60fdc60883a50b1a150c04f860e81970bec17c8357068e3b72040c4cf0491018629d853d04390156269803d0e164172028c3d7145a3c6a01dc5b91ae900c62f281f8805b06cc769402b872e0f2a002c03d0619000e229844d005605f400184e90cce175411e8005005a00ec69c805107c201546c481c100c214346b78d99082600c2030cd1700c2106c60787171b31018668b81c11ade42846cc4055805a00140018d390baa05f40b585071ade36647408d1680a300b40028d39000617540be80511b1205ac2838d6f0bb630cc6cc4051800a00b469c802b0076000c333823d02fa070428e86f11f5a0a4a01dc005005a34e42f08d98805b00ac00184e9105a0ad41518081000600b41b380cb00060d9c01685d70bfa17fc3198060805b000c0a5803b06b600b201dc003072e0ce2016c14b00a20154016802b0006199c01d902d000a20b40be82b5054603a478b8399040503a611e82a30bfa17fc15883e10b660c440748a45149e29345138481092e1b6c3dc88bc81d30714074405180aa00b401580030cce01440be844d05561114158845306d2418c7a7808d0dfa18f40358a191e3609ec5b78b75167204344c540558056000c274882d056a0a8c02a8369090a0a4202ac02d0056000c333823d0baa13a40be815100aa06040b588331826346c38b8da88303302c6b98367006d01560158003105a0ad41518055005a00ac0018667007640b411e817d07c2052c1b38caf000f001c6d4414b800613a4015882d056a0a8c040c495052100b601580030baa05f40408c03005a34f40b5850706ce00dc6a68ac90dfa0f8436340818056000c2ea84ed00a205f41b48f4f011a1bf469a806b07c23fe4664402d8056000c333803b09d205f40a88c03005a34d4419835b1a161bf40d885b3143100b6015803b205a000c64f8c03005a13a417c817d0c06180402d8d4d1f6e1b1c35d86b907c2193c3798f17075a02041cb8d0b09163fcc5fe8d4281d32fcc60580071845032e59a8d3c80c317a46d5403b800600ac41682b5054600ec02acf1707321d1a026c657199100ee01580030cce0a8c15890a2800b00ec026851100061754015866702fa11342298faf000a015459a8a3f14320ca42094055800a00ec01580030cce01342888faf0baa05f42268453166a01fc286841316ea2e9c18883c3172500162018055000a000c1af8f9880ab001402a8409080e04a467140559b06102c0948cd080770014015800309d20be43018601089a114c20d80551fe6104c01d8a2f147a0184049403b800613a402a804d0c060be43008ff307de000c2748005083600ec030c3af00c2038c62240939af6101c6e0403b800613a4002841b0baa0154226845308262e942ff8bb3007601940c98b450ba6038c4084065844a2ba202ac44d000613a4002841b08a6104c0268511005601540498065205a06942f9807f148d0156226800309d2001420d84530826013401580548127113400184e9000a106c2298413009a00ec01582ab05620f9c1f6827d0bfa17fc03f8a3d1412292c524870d1e92181a03fc1ab0382342a032cca71976326c20381ab1479017e2c290572006166a02aca37177206ac5658d12809b0014001805f06d601346b984e905f205f43018601089a114c69e80551a363fcc6d18da908260ebc2038ba480bf013400185d50056199c0be82ab05621bf402f8d731a6a141c6c1827d1052344a02fc10307c208f415182b104b616cc29a8d3d195e36a42f0800680ab069c8508da8809b000c1808742800b001400185d509d200ac15582b102a203946058c0302d620cc2848c1317fe09f4611826b0295001619083bf0006175402685070009013600185d5009a039415a82ab17fe304c281821918360ebc147404d81ca05f45ff8c2300ce3df4601403b80061754274802b02a2039401d804d00be0154605405f98260ad415588330a122ffc60d82190fa901560158003105a150c15a82a3040605f417c84e90baa039401d804d1826))) (q (q (ReplayFast.packedGroup 6 0x40fc13e4301800607643648d1b1b52000c0ec8c1302f2126a003c00319ee34f430082a30bfa0ac438384e504ae32bc2df85c30482175c1f0800684d7313479c8d9e83930d6440c41b9839206e2105c44508a638320dec00317f607c460b41b986b63632049c0030372024c67d41b983e207bc628415d80060ad415181fd1e720cf206dc4cd007a07c4880409383e630d2040c00317fe2fec60d8c1703e2083452a405780060ad415181ff08a611342098c1b0126015c1a38a7e80d7038456e4057800633fc0f88dae80ab139441940318006341c02a8dab00ae01ac6138031207e06f46c2403180aa372401885ef1b56353c0018d0700d6309c0dc8d2d03aa260c180867d06a63e8c6b58ead0e0e32f2018c0551b5600c402b806b184e000c68381bd1b0a02040ec86c88103015c6a780031a0e309c0dc8d2d03aa130202ac0571a9e000c683806b184e06e415182b11b9202046e382590be2090c2c28b13100e1c5c02a83471a5a35ac6c284db106502060048dc900d6309c6a780031a0e06e401786030c02136404084bf110a141c6c283cd1a5902066e4806b184e353c01880570006341c0a98d2d04d61c5c407824106a232f43838d6a80af353c2f08dc8806301ac613820b1b56036c0a9815d1b0a20cc0018d071a9e00bc0dc82630062371c2728d6b06a6137c6de8333023a339402b80808417036c0a9815d1b0a20cc6a780031a0e01ac61381b9005e136426d8dc71ad642f433b86ad1169057600480db02a601ac6a780031a0e180c15a860105460ac40ae8dab0a0e12fc26c84db09ae2f546e388211b7a07fc12181f114b505760018d0700d6309c72e81bc81b70aac158827c80d7353c15a844d05560ac422980db00d201b4037806b191e085c6968d8519ca09ec10582691b9210742068ace81b7036c696903f089a114c2098d8502ba000c6838d4f036637242f0840716ea246c50a415d8012054c3018601068a0cec6d58d6b0a0e136c25f40db8006341c6a781b3025233941978d851d06036c33e8fa302b90cbe67281790006341c6a781b3089a114c6e4841708163e940e88e6c82bb000c6838341068a0cec6cd8dab1ad63cc42428c6102ba36f2180c2ab056209f47eb42fd878a3c8217cc009040607fc04a8f9284f3002417281df045e1a7c6768137054231940138ec71ecd099e1718bec84c300242718be684230024069803482fb380c6e68e211c36388c3738e1681d30f7c7948f32819708bc3814023845a09e200ec2df212d002600484b1003a03a40118f8d05be3d2c0be8875065e032c130826681d303a400482730fd621d43aa87810422119424182d9028e3cac36c82f885f70b8c17e42f990ea1e042418261092d09ce1708f5680470024074801d004603248064267892e1b647958729001203a400e80230192403413388570fe63ccc3c5426784ce1dcc4e087de84cf06041ef87608397120412441a588c640ba004c8750196002443a875d0e7243743b9400980120efc43a8483092e1b6c32e87c5043e1d520a5c267036606dc0d08eb6819711943aa40b18d1a3dca00ac2e30c49002613980cb05f20bec1b784b70952157c0d2833705f60be41b8851b0336052c2eb801503960e2477c8ee90bd613547858009016100560d2814b05f20bec1b8851b033612dc254855f0c62005417c80231e1e02d4180835f1c490e2625b84a90abe072c787438785b615bc06186c286d7000c67783e91a010d7e0fa87b686b7000c6f0433d856a0cf21abcfed03350d360f88e1282fb18b40be434b9ebe1b6a19ec00303fd0ce616790a484bf0cf4834417d84be222a074c75501d2222c43a817d0dca18b41da884f21ba1f120bec3cf02f90cbe24084830f150c9600182b5054607fa0bec8750dca05f40a580ca85fb0b2c470414b85f60be40a54273896e12a417e82f91c860e941d384770ab9052e1b884b109520bec17c814b06dd063e16382ee82fb05f412f8867111609cc0c7430d8782125a016c1b700590c2e7958c4e8613320413d430780064092182c2c720a509de2e4827686033bc41c68e2485ff0b7c13d42f1858e2b0a130c3c5109d097e074875484930f1c24b42218b66311a0e5c1cb1115032e065883684231e0405f87ea8397210c2a487c4838b0b847f140cb81960cdc25884a905f60be40e2821104420d0464282ff208a14c429690c1033e072c2eb8eed1d7a3bbc2c280670491088619b83d1042207140658337096212a417d82f905fe3b2429890c1039a072c77082f104c23aea108c337096212a417d833b069e0d2c642825f044107160658337003a005404681c50422067c06582fb05f20c14772834f025204ac7808e7d1cce07340e583eb1d363afc18082410dfe09a42178694860b067c17d82f906760d1477981290256072c73d8e650ed63afa108c2fb05f23b320e2c4250852100c108887704e621ec07481c486030bec17c885d00a2219217fc2fb05f20bfc76f83551db90bfe1a283411dcd0bc617d82f91d2a066a065c33707a2032a148c34706b20d4476f428f8922116a142c33b068a37b2139c5ab05f20bfc55942119bce2194210885c82fb12440be41c5884a1d320d6c48305aa3cba074c0e9066e12c417d82f9035a071476080cb0422097c1a583551dbe07340e58ec91d2a3aec8608ee104c33b8c121826b100a) (ReplayFast.packedGroup 6 0x90c2f98b12806f001c2648b35005e00dc018815b09e6406c37586f31fb20a0c32b803d024a332201ec2430fba337c0938c1e806f000c15882a304b200bc0f8833d14b500160178007007e01542648b35000a34c46a981bb09e6406c37686eb0de63e8c7ec82831d5a195c3ee8ca3199a049c6034005966a001469a81b709e61324187901b040e300c3758c9f024e3f640264005899217a40dd8177006e015c1878d7f00b600f426486010bfa3de47d1800500f2057c1f0823d0b86137c0f88d7680af1324300844d0bfa114c6058c1f182a406c11e86ed1ef23e8c0028b6300f20f842e184df182e104c6118549080e2dda01bc1bb006e015a02dc6ed13ea360a02bce41021d00de0dd8e4102ee17a426486010bfa305480d823d0dda3de400283e1025632e42e184df006d01560018457089a11142298cef20b213cc0018ceb0bd20704187820717f604ac64b403fa07e00aa01bccb3197613c406d402f8056001c01f8007005600bc2c6800305620a8c12c8359068a0d5481f8cf3006e302c6b784851aee000c679815d03e22992017c153005e273c6a3834f10661394698402f86b200bc0a9834506aa0d3c02b805500b6018c419907915a1018e27284df1abd016e6ca817f1ac9015e1a7834502a6015c419805b09ca05c46df405b82e2358a02bc0090c0618045688d7f1af613947f940558bd20d1400184ef207e2b446bf8cf30e0e06ec65385151f523ab201fd03f15a100be0a98c1f068a0d3c6058055180d00ae003851100060ad415182b100fe00fc0ea80570392016c017835917f6307c1a78c0709ca1c1c01586bf04ae2fcc60b8beb040a09040fa89d080b70d64601402f80060ac4151858d04b214440ea835917f6090c0174057800e1444001803f03aa01fc50b403f800e1444001807f03a200fc50b82ab056204a413d80030a22074403f8511166a015c2f98a4680af114c2268417008a057428880030c060a8c2fe82b10e0e343412b820b1f32273c02b8093073206e202bc5ff13a6278c4ed89d10ba6016201fc0070252000c28881d100fe180c15a82a30bfa00fc02b8ad11f6a04bc0fe8d0d0126277202bc5ff143a0aac158827b13fa113422984172096285201fc2ab0562001c094827b000614440e8807f054611142fe845304b20fdc01f89fd0b32351c692826919bd00fe00180070a22074403f8ad100de00fc020808c807f000c15882a304b2056c4fd4037868a00c66bf82431a6900be611800317f6300c15582b117fe09f40d18582800f001c01785fd0c0200c401f80630006180c15a82a300da016c01b84db09ae07fc229844507ee000c2fe80570102019c0478d0119de0d442cc406788a611141fb85fd1a8e019c2cc408f811e07c46af8db306a21932047c9d513a2090c1a88d648103015c0018c0317f606f47ca8c1e80af000c02b8c0303662fea01bc6010c06016c01b84b30a6100de00486010c06016c82d85fd110a12fc283808f02ba05240ae82b50556141c10c86010c06016c040803710763cc404989dd00af000c0da81bf19d500de28382b50556086404086010c06016c2ff8add006e038402b408f856a0aac82d82190bfa180401f8063000617fc819806b1a8633fc6df864d1ac5016e0048e4500b501b62fe833f0061019e6988351180500fe00480030c06180415182b104b22f542f5803f097e141c0e78534807f12cc299402f800e00c40018601054611342fe82b108a604a40958257011e00fc2198417066a00bc0ad80638bd63aaa017c453089a105c00182b10546095c031802f000633ac6648d0b1a9a34d40368714805f0aac158827b000603dc6608cd1198a338c0368067005d03de00180f71a52340c6c1806d0a0231a207bc26d08162c2a031c003193e326c64b8c93197606cc031802e811f000c15882a304ae00c430182b508ae11142fe85ff08a607f40a48093011e03dc1bf83f9034213640ad8a5b14be0c0c6b283ed1945056e001815b19d634041228c96834317f4300800305620a8c12b8453088a0fe42e18aa306d629940adcfe10486091c64f414989ae157207bc44508a6115c15a82a3000607f41588257006217f42ff8093011e0dfc5488a5d118e0fe47e28a88811f0eac26d8045216a0edc1fd406d83660684685405b8a4242c202cc0031a06090465d402f8bc21c3a003c00305460ac469e8007005e3e9c0e8806d00b2016c12b8009000633dc657803903660ad415182b108a604a40438cd501de039c013808f189a07f40f7815b14b619d432980f70856298a047c08f195e000c67b8149012a320c02e8ff11ab6082c1cc80dd1b11016e095800680b3001c0018cf704be34f2017c007000633dc69e81b300b6356c017805904be27da02cc059000d016e0018cf71a7a06cc15182b104d640dc02d426b800633dc12182411b4a1c1c657402f805e0cec6b9402f800e000c67b8d3d00b200bc12fc24116e1016600182a305620e52017c00319ee34f40d9903f1a3634f415582b11b5209f42c14007800633dc69e81b305460ac460981d9005e001c12c8da5048642f44fb866f0afa016402d903f04bd016e0018cf702ba27440f881ef04d50166609800319ee34f40d98d1b00b23ff46d440078602000c67b8c1303b234f40d98d730fee016c0038d5b0ce232bc6d4812513c90c0615582b10602)) (q (ReplayFast.packedGroup 6 0x26471d8107083a22da02cc17705c233b40ef8f370d3e016404f809100be3c941ea816f009201342b3805b00fe39d404a817d127e1204069417d88ca05f42408c25092e0a541a5417d88ca05fc36d817d1dfe2d820bfc49709060bf44d6417d8db21b6c7958eff139a09945db40d381a605b623284631279034e24b86db0cba034c5f18eff127d034e612829505ae04f447c4095878a2ecc48e89a7140e2ec203fc1df02ee1a7c02c82e11e6e017c2bf8f250092034a02fc2e1058e0bbc029805903f609740ef8c7b09be05dc01e807f00be400203fc09503f6097426f861103be14ec31f8d3b00fd00f610e803d042d034e80480171a31023e2ac863280b30b8416381df1e7a07f404781770d3e3d1c63d8fe909c6034c0be816d09c60b8481382730a76140c02c40d381a61b24139417d85c205dc79b82c703be07f412785f302fa04a420c82e103be3cf40bb8f37011e1a7c68c80b9045602440bf81a103670f144d341a185c205dc34f8f370456077c79e808f1a3202e4048817f138a0b8416381770d3e3cdc11581df1e7a023c68c81fd02da02e40be809102fe023412780531daa0da41fe89ae82ff120c0bf81a10366099479586d9092e11940ddc92d036f109c49d41b3969a109c5ac41a1968a120c16a81471e561b6424b8465123905fe1e28baf145e2e945a2828b04ed05f60bb82e1058e077c0fe8ced1e7a1a7c0478d191e6e093c7f484e318f6014c177817d007a1b240d981a106ea17cc05c816d09c605fc18d81b507fa04b408380912076243c76a8143132d06ce1338d6c82fb05dc17082c71e8e077c0fe8f37049e3fa42718c7b05de09cc069805b034205fc1ba82e110fe077c79e8053012225446638d9302fa28a405188c083430f3c65083d0811f0b8416381df18f6017c0a480531a75017e806807304e5014e0ef8177058e0b840298cb105420ada029c17705c233b40ef82c7047a011c02681a11e4a3e440b78161049a095413c82b7007e014c2b281b3037206dc82d83371fba175c092805f0732023c60080e51a6d023e0dd8c1d18122fd40478c20837706fc14986931fb20c9c7db80e51b2d017e22a844f082606ec02f8dc31a8a35f466e8407037e1c8202fc0290996017c6a884672125017e02f83e91ace34bc665808f89fa1614136808e80bf127c02f8ce0837730746048c051842134450d41b785c2077c0d08f25058e05dc12682b7007e06e42b281b718862c320dcc07500f6085a0dbc1df03423c9416382e102ee093415b803f088e06cc22c83a30aca05bc0238375020642d20d9c2e103be068479282c702ee093415b81371d2d06860bb854300521a7c17081df0342128c2ab9035042e06cc00b907a836b0a440fc82851bd106ce0d084d7025630aa0d1c1a3036607040df8dd88367068c74781c31ba9068e0d98ca483430b840bb854300523cdc12881df058e31ec0238ced009a0bbc29d805900b600bc28181c5201205fe2ac85f30c6505de17082c705de0ac42fe8601056a180c001800104b2095c0bb833d03fa137c0bf85bd074217ac2ad839d06ed05fe16382b100060b8412c82ef0bfa17fc2d9863282ef0b1c158800304ae096430182b50c0217f42ff82e105de05dc002821d042e00bc2d8863282ef0ac4163800304b2163412b86030bfa17fc17082ef0c660edc68685b1012605dc00186030c0207447d38189004d05de07885fd02ee04ac726417793c2339c4564017802e0034057417184423a146c5415f838e36720aec1811f160bf20adc48319e105260ef82171e8a09840fe412f8cba1c7c5ab41278a563eba087c311166d03de32e871f032e3cec30540e184ba20b46da40db85a223b42d48f7b0a9e009a069c53b0a12009a019c19700660ef2047c6dd081a41f2004c00915cd02060048d3e80ff002464e40798012167a036c0090aa5019e00481ec80c7002477a405b8012361a02cc0091931015e00481e680ab0024654404d801215e201fc00901a500f60048be6807300247c440378012438a018c0091ffd00be0048ff2805700242d14027801212fa011c009004d001e31980b2800b011c80b40018002001c00181c1036e33aa000c02b207e0014017802b000e14440018457089a11142298b35000241642798031047a002422984570006113422290590046054c30186010bfa17fc2098b75142a2de42f984e51fe612fc2e18cff03120f8456d84350ade38fa018c00108a6115c001844d088a41640118007166a0014017851105460ac42098b75161e40c42f940238006101c68140018012001c0158b35000a00bc0a980030c061804151844d0bfe0ac422984c90046139438384bf04ae13b428c84130dda3e8c00089f7162a2c3c0af818d00722c242e98cba8003002400384c900562cd401786010c06054c002802309ca12fc27685190de23e6c3758fd90dda3e8c2fe800305620a8c38382570b860f84229844d082616342ff8031006e415c2038001142a2de45bb832308621b5c0c48463205e2b6c38e872907bd00de69a8241194d00c602c8d4c8047002400384c900562cd4002802f02a605e428880030c061804151844d0bfe0ac42298259006e138425f84ed0a32104c2f986eb16ea28645c08b131fb2121c0c680310cae2ce420382d7004500de00182b1054609640038b35005e144401b8d411b66) (ReplayFast.packedGroup 6 0x51c06b813c841f1b2c366420d841a030e06180bf134d083657480c112f5066e0cd889883e707cc21d8386841701b4103cf750069072e23681ca840b0bd417b863a83f311cc6738e9d01e21c946dc83e483eb125c2408483139610b44da41f385b60f142b78c2480db11840e54013802601b206dc01301b501e600982f880cf004c03c40638026019a01cc01300c500de00980388057004c01b4027802600aa012c013004d008e0118013804a004a0f8c48321b507be23182fc83db2e841cf894280db18c4165806c83d708d486741e7846e09fa0cdc8a912ea227a016c02d0335072624881c883ab0d440fc41c9823a40f20dec003204d06e61648ea6834b0b7c783403b859e00ea02ac2a700a9060e2a88c6282ef100c7dd4157854a3f9202ac2b500a90556248815185c605420a9c3c9142d05463168626827f119445d40f5878a28ba05ac46308ca22fa056c2e30c5e3efa053cd8b105a0882012c025110e05540a882c903fa027c7c885431a4e1d42049c5fd075101fe17482b6804b17f400981b905d605dc012405f88be125a01ac2bd073d00960aa8151059607f4009402181e23aba00dcc371af2430a009c15702a2006c14d801304ae008400d82e100fe1e3c111878c804304ac722401380360b7c40e80210266004c01a801b05a6017c3e180251005017e00d82e10fd1009611682bf0bf212e425984ab097a07743508727034a21c2010c01b05c21d6c111875e8027006c00982e10ebe1d6c3b181dd05760b7c3b382d3045a0b8c3c485fb0ef61cdc098865f21bd004e00d82e105c6004c3e682230fe1004e00d848f02660b7c16980130042009402f89c1045a17ec332866b0d121ccc3e38e270f810086099848f0026006c16f80250042017e11187ae804b088c3d540218bf604cc116818300360b7c16980a70d121ba4049401380360b8401085fb05be0b4c009802502a21e9c3f787cf0fa60aec116805f0dd21f840828741015a1b8c05080f50391017e16f82e10fa6054402f87ec814f208c3e48b55101100d600d82e105be0b8c1698035014e1f2444988090f0a208c0de87ee814f029c00d82e105be0b8c16985f9027e04cc05a880d0f9a209c3f882bf03ba08b414c866502b502d609f80a708c6006c17082d3016a1e9c3a08c73187d02d609f80b500360b840a981d5218610e4107820d1c91075609f87330cd6270209fc0b5014e118c2fc801b05c20b7c17182d302a605443ad87630f121d9c3af82c3090208b40ee813f0e3a18340ea86230e5a1a240f88d0483ab15bc3b8413f8e521a6c311820d1a5502d6175801a814f00d400d82e105be0b8c16987c110fa1dec40d87e70ffe21e40ee822d057e04cc2fd869b0cb630fc3a540358b1a00d431880130042006c14d861708ee02d401286e9020a0b8416f82e305a6024c0ea880d104e1e243f888470eae218c15d822d0266077409f80a701ea196c616869a83ab0094009810503aa088c3e741d58bf60aec0ea876d0eea1d9c3af8737027e08b40ee8a7a83ab0aec2fd813303aa1d243f08815107a077423741d582660aec2fd815103aa1f4c409874503ba04fc05380f50cb608fc70041d582660aec2fd8151045a06f43a087d908d603d405381c98cb63e1c70041bd845a04cc2fd8689030719944e0409380360b8417187cd0f561d6c3d387bd0e7a253c235403580360b8416f82e305a612cc255815302a200d43e687ab0f8e1ebc3d387c109023c6449c878c806b006c44082e305be0b8401a888d103a12040a885c710060a246a4805f8b8e0aec144873503d63a4a01ac87d0ef6206c3f387ff057604cc24781dd0e69006e00d87c3095617f425c8013004202b42ae8092803705540ab801b059600d200dc7c300be0bb400d818302a207cc1a6418380260084056405f82aa055c01ac035056d006e0148f470036391403f878d0446228c3c7401b858e054c0a881c90036052c3d0401b8026006c0468021015a0db40958129030601fc02f873b0f4a1e443ce8759037a0ef416a848301ba32520e4c1c9058e0ae40a882ed03ce038c0cd81ef03a9079e0098021015a054c0ab815101160c24094812b037a02cc1e48834837b054c0a8819b1c2e386c70481bd1c0507260098021015a0b1c15c815302ae05441df81c9025204ac18481e71c22386470e8e0b037a38120f3c15302a207540f780a11d123a4473c82690e8907563e487c10cb21d6a0e4c4b9095615720dec2410fe900d6009801b004202b401a41b982aa055c1648f911c5e0ada0d0c31b07f1060e0a9815705fd05fe1168eb082fb14ac2f941778026008405683b51cad05be08e828081a7124481e40999f2e106203fc227044a1e9c17088a280bf1e34050873a80b7021c0b181ce80b316e47f34053a03e372c6e880df1bf901361e28a98807f08240f48059054205dc1708ced03be0b1c1578c65009a0bbc029825b04ae05840c1803f0aca06e40a8827900fe124c669809500b618bc03380910b4e28f450485c9083e28e202dc567089e0abc22a82c700b6017c4ab8a0d1482313c2e48665149e1ee43188a50812b113c22a841280bf113c22a805f128e174c209894c80ff124c0148c211b4e36046a5834909e63a94342822880bf159c22784550132430c0838733083a19ac02f8be90302280202fc1811455016e46088951162)))) (q (q (q (ReplayFast.packedGroup 6 0x33d4073811301e6002a112cbc9137a26e411286d9048f091c24b40cb819615645e48e15179e0a8e2168bb8844b3cac394815b15f22bec7138ace81972f244de8243044a26e424b892d17221b6436d8f2b0e5219740ad803515f22bec5628e2701962b3a068c0d1019a395214ec391079d0a6e1e48b72850b056c61b8afa8487090c5e44247848e2f2202bc19300ad09367ba82fc80173ddc005422588ca1184488420f8aaa153c01240e381c62f42084cf530475038e5e480e3041e0424496822508c60a6c5cc8247174a0a7486e8965050a41340a182d5020e1c4c126429b93720a6c5e94225947a089c555420f95ee08161118aaa81c72f24112803f0592083c10280e3125a2c845e78f050779089623182c9048e24b44dc82250536120c5e9849717321b6436d8bcf1e561c7c3488cf10da60584562429b8906118c16e8c73077a038c06a8fd2844b2bdc1128a3c839705ec7ba81ca85330af409e429782b63cac36c8483049311841244293802e4002148c5431aa90a2e6dd8e7e850b25940608a9685071a8c17e424d96864374538410b81a64272084c247049a118c4dc8497125a1b6c1628bcf21b6197438f860b085a1b4c3df81970b1a2984078830514e20b540d68109021600cc826424d89060932102c463040a3ae436d81ef092e120c4d1420588c622847ac820484b30dec12c420f837218bc4dc820f17a509f617e8f8b04c909ee23184971ee21b5213cc92f136624c213bc3c921b5093623f89a281a30934068426da0ce437a135c94f02f509a6241864502b5095612a896484bf18047d940d38df2097a019c0d30065002e069800a84bf034c367425981a6128212acaaf03022a5a126c0bf01822b92123c3c517490816102892e84870f1c5c8423f878a07ca114c2290c15085e06982c305ba118c24b8c250db21b6c79587290e3e06043dd902f0c1a161427b84cb0a8e1aa2107ca071259081636988ea83f308bc3dc40d78cca38cc083801c81a71dfc43984830ea6119409882f705ea034c06b85f9058a10f434e86610e4a3a7431c885e81a7034c2fc80d7841e2222069c20f10e6120c3a9846502620bdc17a869d0e4a035c069858d1d3a222206bc753026221cc241846505ea0bdc21e8661041e03c41238cf50206202a069c75310e6119424182f505ee04c421e866d03f2083c06b8295057a0b1410b880b020e0c144128c4f01a621b206bc3fd0ea604c417a82f710e61194241869d0e4a083c06b8543185208144228311063a20e41eb842510d908163a9813105ea0bdc439846509061a7439285431852081436d820f047d035e3a9887308ca120c17a82f7026210f4330813d013e402c10286db092e0efc34e8725041e3ec406b8c29108a08fe186885281af1d4c439846509060bd417b8131087a198409e809f040a1b6c24b820f0716211406b82d90fb63dac61f87b481af1d4c4398465090604c410286db01ae125a107c23f02aa07e60fc820f10a908fe439823f041e095211fc6e9110621cc213884b041f1d4c439846502620f1410741f98ea621cc23282f705ea17ec24090eb0e5a1b6c24b81f9047e093412c824305ba09a44348e27102e00ec12f87fc84d30bdc17a88730ea643ac39682590cca430c24084650db6125c61b83b305ba08fc12684750bf601643fd825f857a035a12cc23f049a11d40fc875310e6119417b82f504be198487586db04b201643c18765085e33d43b480f1199e01b43b7425983f21e0c43984270ef10936126823f03f221cc240875308ca0bdc17a90eb0db6125c09885fb0d3a1c9412f86610f061e1c21782c5048e0ef474e85d10ed203c42c68c310edd09360fc887309021d4c23282f705ea43ac36d8497026217ec34e87250cca1cb48618c370f760ecc42888530bb23a7211fc1f910e612043a9846505ee0bd487586db092e1994396824d218630dc1d98851085a21220fcc1f910e612043a9846505ee0bd487586db092e17ec11f826904d60962134c2690c6207e43a9887305ee0bd412f866121d61b6c2f885f50b5a147c009806d04d908fe13486310ea621cc17b82f521d6199415e82c10be216b43b287ad186e06e411f426d8ea61fe4235883e84d307e43a9813105ea0bdc4398465090217ec34e872504be198442f8889058a1c220fcc87309021d4c23282f705ea43ac36d8497077e17ec098869d0e4a097c33086e903f204ec09e80f1013e09a474e860d0ba216342a1900b04da3ec43b7426d8ea60bd417b887308ca12042fd81f921d61b6c24b826b85ba035a134c78705ba1d4c439846509020bdc17a90eb0db6125c2fd80d683f31ba43a9887308ca04c415c82bd058a0b0440587cb1b16112411085b31f5e35d40b0882503f2094c24e886c84c316cc182425f8ea621cc232813105ee0bd42fd84810879091e3a9813105ee0bd412342598eee10ac3b442559096107c42442518a3e17d2126c777085a1e0a121c2f705ea04cc73582dd0485087623f83ba841f0bdc17982f5043a03042468297041d091e0cb84711cb509162dc8e748487085c120c40b0f750876060821c847f1f4405f876483f317ec17b82f5090e39ac386410d862207e42c68c4b08a2150c0868fc08453163430685431895087617982f5091a1cc40a3421782660bdc17a843d0cda051206bc13305ee0bd421e866d0cc2) (ReplayFast.packedGroup 6 0xe641cb82030832358408b8030805f0b7c0008061018e0b241708043005e00fc0ef80ad011a18dc0b7807305da3d7415b416f84e637e443f408d8002018406382c905c2010c01780b9007e077c31880ad02a602d475984970db618dc13a808d056e432c11d85f3094e12bc298408d826e11542278111082a02d408380cb028601244aa86911129010e0ef8565011a010c6db402f85be0b8401f81df015a346408d812d175600bc227903c818f033406340df9bee1992063c3d1015a18c403080c71e86065406f832f038e05bc0298357015602a472c84dd0196378c2988419065a09e206fc32f015a18c403080c71e86037c09481c7005a3d3c20c41c7816a254413489ec81bf0654029887f013e02ac0548eb3016a032c6eb8352818f031c81d80691e8606541bb80df02df04a4089cfdf0831037e1ab80531d0a005c3d98f9f03aa2b72063d03b00d23d0c0ca887f005a010c7a7808d02361062034c91712a209a445789f113e6072c4f44061800201a41708061013a031c05580a9019609d420c40c785920b840ef811102260adc31b803f015a0b7c11d90cb1ea617cc7548272813b0b8401f81df0c620b2404e8017201200447e1805b00f2149c0c285430ab600a425a823b0c41027617081df05923dac0888113071a156c15b84b50a762634139823b042a071c08b812c80c30b840ef8001059240340e2850b030e018404e80ab015209e406581a10d1e04b415c90630a7d02760ef8113029202740b1868f004501860ef8649038a0b8401f80010c620b2403d80990a4e3aa4030853e81333f0c80380af056e007c146407b85c2077c1648f6b071a0186030855a80d30004164807b013201a458c8fef018e404479e81fd026e07340e3816f0be6432c17582b6813301ec06f8087010609e408b83310a420262198c07b010e037c0418279022e0f740cf80ad080604ac0778239046a069c0e88165019e0f44197816d83060094276820d1c62392c71583311c8d01ee06680df00f617ac29385210716027c05580a9019604b4169844b07a203c40658631072240f423d832f02da0d4e24b86d90db63cac32e813906a50e4685a83a3057211a4159810480f7000416481d903ae3f0c1c580a903ee032c09682eb034209e403d8418834304d433c40df81be0684290903b0c62245c05680831f2e0ddc20c897b020e0dea0d0c0cd07a6014c00b80df2076068412bcf9f083106863188917015a041c1bb837b12f5037e0668fc307a6037c12b812b02520f5c2f982d30b5e068212bc2eb07a6037c164812b02520e440b08cf904ae08bc0d3439187a6037c1648129010618c41ca8f6d03c217cc1c884df0a6d0e561c884a302ca0e3466182ad04fd0e462f984190b8612bc7cb40df9f8600041648c2b03b2075c02981fb19d207dc05782eb056e007c06f82df034f3a3420c40df823a0a3206ac0d51ba6037c6ff40d581b203546e74109834e377a017c2e1059240340e281091ea63d44310802e82130b840ef8d19201a0064084438d8406138c0fe438b87a2014a1c4c25f0571003e0ef80c92002003c0fe82031efe138c2ad853b21a50e1e2298589056d0dee24184970db23cac0a18e3301822bba1bbc2b106da245c134436d934e08fc4e4436b878e2b821afc3c7144504862d6833906be110421f84130bda0ca41968f9e80b311d402c411f8242047c13c4369820635621afc20f0c690a162dd828486b70d6c216889f02b623721adc8e502b6229a184c3090be50d66455815b11d10d561e3891286a722940ad88e286a32464216891e869f0d3c215842f124d0d3e481842d12110d364a0842f12150d2e0788d58869310b449d43479f8a2ec21a2c3c5163505ae2d0816b1ab107ce4bf898903e625ba1a0c9a9139607cc4be433f935210bc4c842f985fa0be424b433d815609e219dc4170826046c81043359bca036472543338a5a13740e7432f878a0f245b4432780924022191c3c704d10c8608b811b019600c4304430f826a335a184c2d10a3e17ac107861a84f309e4054802286073c7c24b407f8bfe077c03f41a99bca06a475a43018946129c252823b1f990bfe2418d2085f3120c791842d13410bde2168af085eb10b451b42f3841a3952176c23b095e41ea16fd029207e05ba169c44120390aee2a080248573155c2a8802484f309e401142b58b5a39d2158c3c5078e2e0a157caf1085a2c02035c0cf00d63c4a155c51f0a4a0092146d0cb0be50a1618a8ea284f300c404e4275a07e10dc7ab426387b6162a123c12d0197046c0654243846a024a112c321083105e65e2842b16fd044e0ef81fc81e70a9486740d187ae11cc31e40cb822e008a05ec00b0372002c07183b504860f3c068400b9792002c071862d125a11945558bd31372087c16e8c728017038c318862d05d6002c0ef803f017a2c7c4db8bcd179624ac15e868d09d6196c5a5803513362cf45c740bd807e077c318862d059602f449680cb0ab22cf43248115023201e2065c465137a090c24b86d90db6197406589371302082c4cc40cb972a00d459140bd817a26e45e98b21179e0a345a640bd914224bc47a893104f223ac16a8e27051208b46c9872f02f209d2005c2eb01c618c43168bc9137a032c4968465044a26e4131824708ca1b6436d8f2b0cba0a140ad80bd01761f8c57d8ac51c66)) (q (ReplayFast.packedGroup 6 0x9a44a8401f865e000400485350c5a007c023c20d1c9e0704725401f816a007c2178002808324a40238109011a01040c083bd15d9012e4f589f302ba2512022cdf301b2393a00fc9e704d22522001c9ef04d2254a000c0cd0002022c00f800100ce007c000800307ae067c0048403010e020c094812b04f2069c7c2831d1bc6433c11c8315134a0f44197862d019e05b2020c13d11c9007e001801f08ea00041eb8041011604ac1fc83fb0b6a0c6a020c04500820fe200fc001000600243198491025240f2000c2eb0012000406280030002002400f404782b60d040f990d1004f26ac11f89cc803f0f5c17582c9003e014c08883d10b420c4469982a91a3a011c01383290a460dca023c0530c66124402881d706c2104a00fc0ab0152032c096803708320cac04a40018006002400082eb008e072431983cf08ea07241648053023a007c80380cf022604b407d80af0062025c12f804b0652148c0c6850e809711d4107861b0a82009a023c11d01b6106200fc3d70096011c1fc400180060024000816f05d60b241e78053200e047c2fe862d08ea033c0a59089002e03ac00f81e102c207ec15b90cb0c35052e23a83d707f60fe4308814b06ea148c01381e3215e15020a5ce8d20de075a08fc3d70c6617fc248805103ae073c294816103ee0adc4d2903d01db0f5c09283fd20de104a000c00907a60004029400381da000c08f8067823a021c033411f800603b41758009018b047c31985591f3a031208fc49105ce052c062c11f0189052e0b18f9d03a641aa001c0030116052a001c0ed0006052c0b281a708320d840eb416f801a058c07541658236045c075816304f1052e1e88002827b239c36988d88213066c1de8299130d03b61e7800281d707640e785231f190316140827f046a062c13c40959d1a0422000c01700020bac06284af01b603ac2818507012a099c02d81cf210218cc05781f70126007c11d40eb85d60b247e181d91856401c05781f7003e185206dd03f021101be195807c80cf020c06d400385d60b24037806701da02ac054808b0196000c07581138656062c03e40eb8006022c05480ab019604b413c80eb04fd000e04580a90156032c0968d61015609e40d381cf000607dc0d040ed80de022c029406780de022c158806f0012014c04f80ed121e0be436c86db1e5619741ad813d02720a5415e80f1025a041c2078411023a3a340e7908100b6000c033862d03e6120c0a240ed86e20dd40258529063d01be004832f01da044c0948419207e01bc7cb90211f3e12bc251826719f2170473a863282270024029809f015602a41a7846501960be409686db01e236b2076c0ed02260e12076c113065e00240298319002e40a400082eb059203140768507036a3b5c5bd40ed895e073c0b0821103ee106407682b6818b3e340624113865e002481f810900de3e5c8108f9f0946099c0e88ed7062e0584870890f068201ac1348af28213427c06240db825607ac13c40c58666075a046c359077a04f415e8b3080d300c403c406788f202bc803871a80a312440ce8e8d13ad002616480091d4e0142030cf6b064e07fa028c05100120ed416482ef054e02b415883cf019e17d4030851f0a0a1064094806880c316a406d84430be2167430982ba80a300241648f2d015a0bbc15280cf011a270c0848f61032a0184062851f00ce0ac41e78051013903162fb887f02960224823408d80120b2406680ad019e0bbc15382a51e5a04247b0819500c2044c0c185f5055611a413180c51cfe023404e839d01a902361e2808d168a0a1c58d411385620f3c04e80c50be9042600482c91e5a0f441978109032a018404e8129022617d2084c32f07a2002406685f51246020c0948256813b06a40df8108811b0f145d88b45123a2c6c0bf8ba280e3180415c832480a30dfc094812b00a20d94089406b80d60fa41f5812b1cd101ae776812b07da398a033c5a10306019a034cdf100d500f6614860d005f0afc4774009805e002401f803d00d202345938099200201d403884188133077c1648f8f1ed5023601e82e103be0b242958f55011607640eb80030426062403981831eba009415b85870be501a601e803f03be0b2403482931ed62d4c0fe4069807a14ac04e808b0006076201ec2e1007e077c05682c9201a071428580691ea63d442bb803d0292180c0ff80ab015205d40658187011604b40d0827880d30714806850b05c200fc0ef8631015a0b2403d80171ea63d442bb803d0c0633a40ff8049037a0c1c3248098801303340044043938e30a44524009808600bc31880ad019e023400481831e860214044819504f2378c03485eb05660aaa034c0610296411c2f94009811a010c0178631015a0ac40348009018b0d941c24009879e3d0c0ca808902960314175812900120dbc3338f1708923c6a004c003065217cc82384e708d2093c004408d815a033c021802f0c6202340c18f4300c2065443f85eb055616846b082b3125209e40558053077e0d8420c8107041a050c063c36d12f502360568631122e0f3c1588053013e02341bb835312f603c465a837a811b120424189c880d30d7c034406181ea071a021c02f019a14ac04581d902ca075c6158fc30c620b24021832b1d1a2f1c08e90c702fa079c09682350b860fd413c83cf1ed1010e1b98375079e) (ReplayFast.packedGroup 6 0xf240868ade803f007c06cc41f001d027636c86db1e561ee4627822f15a9017604e80d505ee295430288e3036210bc02e842701c50176570836915b900ce02e8033027503565818b01084e0abc02c800b016d033e23b8052803f239400f8aea819705a47c040c5877a30a404f8290817b107c5d140b9883e109c49340b585b63ef449d40af8e3e197416283bd032e183404f80f10a860382055c3c721b502a62bd8509082502962138b0081430f14574409d884e003a04cc8e714b24374576409788c611944784095878a2472049c46508c22452047c42508ca2422022c48100890236232845f124d022e55e90df128100461e28bb0801b00440068122811308bc5ea90870349021e07c80ff004500e601c85f0810b16b42f840838cc6313a03fc469024101f60a6814f0d3501ee16280f680f3077c17282428067039c0194075814229b2039c1e5004501c63178f2c808f0794023406f855a0a7c12d406b963a1ba45944067832609ca032cd090db10186386898e80a718c419c4051843e2a32024c3c704f5011e1728ff4808b11fc54f40418262197c10f4037922e1ba44874031814a3f3a017c47f090226b2016c2c5005d00ae47f8be514f1007e86e8a56803311fc230830c801f000405e4009858a04ba001c2cf0056185a000c003000206e2001c0cd0032000c000800f059202240428129025609e407982ee8007003c00f82c900023cb463780090a6a0f441978002801f033400f800100320ed400482c901aa003c04f80ab01520e4c1cd83bf1e5a032c1e8819500de09e409a83dd1bc6021c01880fb1ab1007e00080190012007c06682c905de0a9c47b82e301160ed406a800f013e02a41ce83bf01961df409681610062358401b401f8592000400c80cd05de0a9415388f7003e00b2018c92905f21b6402086da805b03341e8800e803f04a40958083219e09e200cc001002f03341e782b105e5003e49180e501ba374a001cec51e123b640d7813f0bd2000a000c0090002003c00b801904e601cc8008f6b04ce023a00cc0090002003c00b803f03be0b2400c8633011e2cf47b588f70152032c8008075083100660008009001e005c109803f05c2077c1648491164e006404c80a90196105c22a8281070d00660048001001e005c31b862d092217fc05c803f03be0b247aa806307b6105c08d8f5d1ede01e468a8543003e041c00c401f878a2c6c5d18bb11f8a247200cc92905f2050c36d871f0085005e80681c50a1600fc0ef82c9002e18cc7a8808f1ea639d459e8f6b03fe170432488f7030e02a40af8037048d005e0e2900d05c20b2400b819117f208dc11a833d0291005e16482e1201a071400b850b03be006415c83db1a321b2408d8030802f077c47b8016803340340e2850b00e200fc17081df05923dac0ff80ab0152032c00b8d190d9205d400c803108aa0c0200bc1df1eaa061c031868f04f1003e000803f05c2077c164801f002e047412f8061005a01141078119001d00b600b8001038a064480682c9003e077c170825f0292192408e8061001200b42bb86331ea2153c0ff8049060d00b615883cf00024034164801f03be0b8400b825f02921924004862d03922e3417c86db0cba011c0fd8e71005a0142023c0090562005c0e4862d0002007c164807f046a00fc0ef864905160f3c80682e104be052408e81ff1db6012433381051daa04b40358bc08063124420e4017800200c40228017003e00fc17081df00120b2431980930c220a4c1e782b1164e18dc0fe823b1ea609cc4478ed500a6011a018c001201a005c00f803f05c2077c00482c90c66024c7a9823b0c3e052200bc001003e00fc0ef82c90c5a01fc00b8045052618dc1c68a310475005e3168001003e0b2403f8491007e077c17083870012100c806807b079e0ac41c08017010e346423c819f07c240f419d811702520cdc86580ed006101860c9828080a72e6c5f089c508c20572023cb85176a26a423086ae808b077c16480608063011476a86510a39007e01481110a8633a2000c047003e00040048065019a0f3c0298363025604a4042808904f20f746f184150062124459e863280a70f3c06682eb0592014c3198e7500ce068c43f902d18be0652033c4770ab20d841b38d61215e10641d581170679014e0298b3b20520652029c4910bfe0f3c43f8361117214bc2ab84dd00a6019c1cd80ab061e09e4190807c810f17fc1474067879e0a741c9820080cb0334000801f008e00241e7813f00ca356407d8101024a357413c4065877e0bd40014047819a011a029c4d71e19012e194841880630ab40778030808f012c02383c500c9011e029801f009604a420c8365008d012e000813f0096002407a800300ce014a025c0f50095019e2168129092240f451b4053803e00040048053013e019c04380ab0152032c09680f1011a0f140d98ae9123a056c23290670271023619a809d03822cec022837109b6421a043c05305620cd404e81c1008a005c0cc406780a6007c000800901ea0cd409f80030bc217a42f3804500ce2cec0cc908706e20c4c00b4067866e019c2978fdd06523c4477e8e5314a63b0a033c4d91bea0364728401f819a007a028ca49117605ec511401f87a2007a020cf2b0cba1c7c020401f803e000400480510a6a0cbc023405182a622cc232804b8096))) (q (q (ReplayFast.packedGroup 6 0x120c09980eb109a2e8c3dd8c372186163c1f184f70176096435e403188d200c472f404b914a259c024d0dd134d00c666c8062802b06146ed4005800a005401881031c2a16e41a1825c8063001400a85fd059e015c03a8031011a026c03b4031800a00542fe82cf00ae01d4018805d085a2a8c2328088806300c4024804b017224ba025d0df0cb63cac5e78c4f16b101260408aac8063109c1514015810e040c00a80310906012c65f858d0116038c024848301920d3406d8369122d032686d83c90191036e490827d11f9032686e90db16d60f1c1b48b868093118c024902f15fe1c9435182fd092e0f2448083691219022e21381170192022c5ee8b5e819340bc57f871d061623ea018c015010e040c65f858d01ba039c8178aff0e4a0a0c44e4015810e005402580308107109c4698abd14ea020c74e40318192040c65f858d015e109c217803101c50326231846511a900c60188a9d04fa29da018c031119229f474e816b0e4a2a1c321817a8063003417e82d500621b6a057c117153609f453a4015810e037444b896b002a028e36d82fd12c1021e03a804b010e24a4044842d01372ebc00690dd05aa23ea044cba3001a437416a88f2810f24a403bc07705aa00340704081883e109c552407794de10b453a404b858e012c002407581b6089c07b40318e3e197446183bd1d3a01dc03a40158cba1c7c1de8031002a01de2c680ae80e7099448e4057845e01cc6d8404b845e3772018ce9d205e225a00ac0311136257a006c3c501820bfa002c2c705c20bbc00680c90bfa0b1c0398125002a0014084887f0a6a012c29785b709ae0b4c8024005801a03242fe82c700e6040c002809b0015003609682c70192005402b800d023600140518d8f01e63f74043405785c217f411784ad20a63a2c0448cd30b4a21fc1088056802b03242fe82c7000a01dc081807301ee04fc07a81f50db21b6c79587290cba04843dd80150b8e10b4501407781920014096808100ee016408380f7027e03d40fa81ad0db228347958e3281ef252c2168952810304b4163822f095a00ec745811d105a02240408f8303260692064c2c7000a0b84094409b977a26bc05c84271c76044a043c2e1164e0324550817303ca055c6d081a280ef0b1c006c00d15420a94118807681030dcc8094073845e12b40238086800b0bec07d810301fa049407f80f9023e0b1c1748123092204ac364887f0a6a3f1c07b8e7706c2094c195808109ae0d5c039809b0562001416983aa825703ec08181250832048e0718101883e109c5e040fd917603d451b842d025503ee096811f058e0ba409780fb01fa01dc082811b020241ec6c7887e80ef00340918aa11a7601dc85540fb823e04bc16382e901f6028e43f81a301461b24643412f917603d4095842d146e109c07183d7020216ec6c78285079e3b52095cf2321b6277a08fc003045e12b416385ff008e021c6698e8b20a6047c2d380c900c60ba42ff821100ae086a08fc089175a08bc25685ff008e021c745882d20a63a847c183730146404a015c02b1681028e19783d10145005608f89de800718b417080150c4e15d42b9843f000504a631982ee81f7363c2979087095e03ec63b4047826e011a090c957141a0994519411fa1be22f208bc46308ca2502051c0a31bca070c76940a3838206fc6f94075814601d2089ca7521ba2d1a088c8ab043e25b206bc2c701ad04067b1810082131b2420c41058aea099a080c06304cd032e31780ee80e701cc68c4055855a032c02a40fb855a08cc031821881ef2f5473b40f39ce6100410d40ef858e3a9a075c93f1576033686e8bb2815318b405b402f801e007c102801f01520a5c01740a9803e00041118966813b10b42158b7a805f00bc00f809d0152245c02c890e81530004028c48319e209a433283550cba014204ec01f005e02a4077809d01a20da431980cd065e0f4405f8e54813b000449480eb013a0b64241820d028e199406f865d21be2ae2077c02f003e02a400080cf00b203bc216809c81df088c55b40a9803e12440a880ad0bfe000406680ef07ae11cc081836907f602a47c2832f07a20df41f880bf18fd03be49480eb01da03bc5d190dd154503be06f815a81db2f7c2168bc281d7025413440a987ae12440548266805f007c0758001015a00ba075c0eb0c3a000401740eb800203ac111895e81d72724248815101d603b406e832f067e11fc07284970db60f5c239807b114903b61b480e481d70004073c0e712d500be0178961047e25b2073c8a921ba26aa017c02f0366436c44e823f115503964e2842d1361038654d842d1529037e16280de81bb118c23288a881b725a42168962814324942158906813b2e8c0748bc480bb24ec21680591249007e563801d803e036c4bd8b05003a0284163800f00ba027406bc1f901ad027671d8ad280bb003c163841f00ba237403fc22f13850076050809d08ca01fc4bd800f01b203742408e3b092e1b647958e33020e007456b86e9159901fe0508b070c621ba403f8af5083e2bea04ec0a101b20272050c97b11c6295424180a121b503761b580cf1605036e00f80d58c5e0bc204ec8e70dd2237202ec8e91c76236a00fc0d500ba25f4163801f15e6239406d8a57001e120c231809d084a125c56f83bf078e043457140db8906012486d8ae3077e) (ReplayFast.packedGroup 6 0x124009800311de24ec21390d101c61c740e4803080bb001449e805102aa06ea002c051009224fc49d891d084e03040c0892d17e23cac2e386d911f204740024055851208b4125826480a3012402880130082120c02a805721b50166062807a80ab004c02886e900a9015e1df810d0561015686e8bb080a30124009848300aa24fc317809500a2118c24b86db0e3e3c0c817405580920154231805c8083015c02090dd16d1015e024848304ee0106483805708c60124241800311de1d3c1e48041092e24fc36d871f0da640bc49d858d0c5e17c202bc90700aa10bc49d405580260146374893c8043008436d40138026002c5514037878e4362012c20b150d008e46b80250045002e0058013085a2ada005c013001602b420f8aaa8017004c028800b1576015422f815d090611ac32e86db006d015622f808c80a3004c001895908be225c235865d0145004e009892521ba2e8a009c01300aa014402b8fc50115015e02a834880a3000c028405580260154056841f01c50156009805500ae43741a3405780e6015a02ac00300a9015e0018013130a22947e289c68027004c216893b00a743745d74051885a2ca2009c05308be012402b8059078e004c028836a80b3120c13490db11c5015e3188618802718c4128801280ab23bc86e8b1a809301244524053813a10ac20f8053015a26540bc845f02ba2da2029c905053607c44c94047939601844dd4041890609a410b403b883e26c2002c2dd01820f1463582fd0cd210ec3208004806f013402f8a94802b109c00a40339e561ca41208e328057027c14c40279aaa3e12012c3c71525008e2328003152629a4103849680370bf45a24015884a2dea005c00314c90016112821c80070014005801508ba000c31580dc80070054231845d00160014001801d00a6009a00ac2c7000a2e641638003003a00540ee800b000a006c01189c3138e229411585f90586272416d8040804708f4001802f083e002c4d8401592ce002e0058005004600541638070802b008c117801b047a0014001802f08060b1c4e1841f002a2a9c06b88ca8047008c06a8004804708f4001802f157638ec539401b800a18c40424005847a000c0028025005d00160158005047a000c0178427022e0b1c00e82d902060f8423e80331aea1634011801b128240bc3318c5280472af446982c500463a72019c427022e0b64019801b001a247a019c427022e10940418a810b1a0c8c6188a8e805708f4002803b0b72000c00e82d9020600bc23e8427197e011c0a286650cba08f4001802f00ae00a200dc26d18a50016002800b8006088c00e4005847a000c040802e8007000c00d88a48007000c00285b302060c140058003000a1ba4053805501c611f4232801b019600dc36c86db0e521974031870d0221002e00180050dd2029c02a80e308fa006c0818261019600dc4ad80651391001600d88a5000a006c00580e3004b109c4e2400b800a006c00180b7001611f401281b321b500962138968800b000c02c800501de009431940238e3a1c947958643028a3cac2fc8133028e01f4019401b8056000c01180a700aa038c241801b006f040c2d9806f092e00dc2128c311fd501be1588c31065d006e0018023014e09bc01580030046029c02a80e30db23cac62786db0206018c065801b14f10156068812702e1011e0838e9f02ed006e17082c70e523cac346801b03120152014c427156d008e002802b0006040c01480ef0d0218cc163802501c601bc7458047045e0454256802280df109c5ac8c4f0cca197402bd0df127500a6002802b00062adc21380e300ae009601280290ac1018e32e90df11f1015e015809a805317fc08183d7092200947c2854300520e3a012c103058e041402a802519fa096c80581690466018c15d402585d216ec2d38063004a086471b8541030e3dba02ac0550b4e01ba015c0030dd2000c241802b00b202dc005805700ea0d74213808f092d00ae00280030b7233f4081806f0f620a94119816900b202dc005803b1c2a1b647958c4f0056153401281890c5202a45ae402b8006016405b800b0db23cac62786db0cba16e4081806f0f620a9401d80a90d1a00aa03ac059016e002c02b835d065d015e15884270126125a00acaa9083e2aba001c01500ae000c55b842d1545000e00a800300af0b84318818e8007039402b892500ae000c039c45f00e9015e0018483002a015c03980cf01562e22039c2c108ca2f141708005043e09bc32d82711691015e001801500ae107c2328483043e436c32d83c700a6033c220843f173e1f945c8405785821194001842d17c20b84002826f043e38f45ac400380060052011c167004500c6795807311f1005602589290062021c02b808101c60b8400a807680af015c018809b8c6603ba02bc03100ae02e40718bad009624a41a8800d05aa23e202bc03100ae03b2045c42d17bd015e86e8aff175e164c5d14031809624a402b808b1196107c21588cd118a00c446b808d82ba2322045c483011202b4071841f154e0b1c0268a95092e003436d82d503f229ba044cabb02ba2a6202bc0570112022c01880a08117038c20f89248113012c02b892900eb24fc02ec15d1239015e86e8057015a02f40714057809624a486e8bb10906436c10f865b21ba20bc57f84cb0a8e17e43948f2b078e)) (q (ReplayFast.packedGroup 6 0x72c58b8009084a2c42008c0011656003c00b83e10002109c035400f800200bc58e400d800223ba005c00100222cb2004c47308ca0112000c001000a002400b847d083e109400784650016004c1648019140e3ae436d849703de0efc0068ba28033271c00282e108ca38ec0198d930cb62d6c0c98299013e006a009c00b001e119400b847d0012000400280130592281c75c86db004e125a009c20b1739002e00c8013001e005c212801100162dfc2398465002e11f40224019800200445f14013801e0af4232801708fa0004008801900262e7a00cc011174200dc0f6400f8002003c49e8463002e11f404a84970db200cc4524001859600141708fa1003a005c21380050012000400880190042119400f85591ed6027c14c865b0e5200cc023401f802e109c00e8009000a006401081df05c2007a010c01711f638ec453401d802e109c002800903be0b2c1708023126a006400e801f0ab22cf40c2805b0c920464034401f9e3e0094105899e803b24d449d401980222f82007c011127d00160088005018d00360868994800b001400182cd003a006416c815b052e1994335865d0e3e1ccc20f8425001a38ec7de800f003e091401089c3044208bc087402197be00a449d401f852e056c3358733083e199432e871f084a003471d82d91f7a003c00182cd16922f0415a8bc303f22492007c003059a2cfc5c4807f173500360018011173e2f145bf8103048a0c446998be3018a24fa002c01f000a003400b841f15e2003c581846302ba2ba2007c42716023cd4004400d8076001600f815b0cd61ccc006823f000a008423284630012003c05a8f351279008622f8ba2800b056c3358733001a430c05f8bf1047e199400f8269079200841df856b0ada17ec2418133000a002400785cb080a18ec1bc802b0ab231b45b4402b877e1c7c0158b2b162200b4114402b877e1c7c32e82d9070604cc01582bf0c1600f40d5803880572df449e802b1f81008611f8009017a003a006c011001a119449f400d85b200440068bb2801700445e280d90015007e018803b15c2007c010820b11be01b401986d8807700445824031804200440ad8297017e1994335871f0e6600c4302846301c62e7c58b884117e2430c15f80050b96173c2b5860b0c1a00e62cb810a806302fc14b803117e22e745c885d30b8a107c2128009167e2e6c5c48b6505a2013c2d584751d0e0c22018c29700222e7a017c0d9001100860008008802b0b8c00d857500cd00460048011007e0bec00482c91732004400a8009068a0004071847d012e125c36d802105923ae44774021801200040718015084e2cba00ac011002a18b40dc8008802b0054008800905922e6448b800f005e1b6c01081b6805f11f421383028043197475c80351739005600482c91732005200dc1df05923dac1508388802b0024007823d084e00540808117175e24ec126801a802f003c00440118042004431680168043004431683b500410046004801105922e6400080a501c500a623e8463002609a41df8427002a04040868b9a802300442318029012a09a445240298012004400080e308fa118c00982c5005206cc4ce84970db6197438f83bd0276010c74e809f01e2150c2c68141007500a623182d904d2056c00683bf05620cbc06f810d17450046581893d138e11940088268804f0f1c4ce4025890211940584023826a01e2002c1e90009006611e802e80270f1c86c817a80130014009800312ce120c00482490db6197400c817b11a1002600280091519006646a803514cd004e00480050006004c0aa8029151623345308a97040e0062009c04b000a0024241802305ba004c0018a65001a0094464401388ca118446340098042009c071804b001200c42328013000a000c02080ad039202bc01c816b0b4235645338a9d14ee163407882bd00a900e653e827d14d5009e0258483004200c4232801308e60014001804d0622012436d865d0e3e00e400d805914cd006e1888cf5053203c404f801b1862137c0134039800a004c01880210096120c02680490622010431780388093119402440398906119423986d90db63cac32e871f189e33c402c809914ee00e41f9404d80820084004803108ca00140018a5b14fa2a0c17e83c5084e1b6c54084890c5e410a022c10d06220efc24b86db0cba1c7c02c404180960084004803108ca004c00280450622120c23280410093125c17e83bf021a2a72020c4730db21b6c795865d0e3e01640204021801200c40098005000600a4532802102aa2aaa010c021090611940268045092e1b6436d8f2b0cba09541a58cf4808b29f40ae8a8480431194001895912c225944ae82bd05fa00846ac4029800a004c3748028801300c400980050012011402480e300a2014c0e4842f015d014e232842f1536057455f4051885e25a2024c03108ca0014024808912cd01260228009000a05542178aac808b002400280288013004c374803108ca11cc002842501c602b402280090792125a004c6d90db63cac004896b00832a740c08ac080630014468401b986234cc1ec85be800b006c02480050026010424190dd21b6015c5d8401b8092001423280510906014c01880cd21ba437c86d865b0cba3cac39486db02b6389c113801b15d21bd407a403182aa43742138ba4800b001402e860500a2) (ReplayFast.packedGroup 4 0x2004409882fb001611c416285f9000e0064006862f002e0024007822d1e7e165439187250e4e1a2c32190a902b2008c16a821f077a1a84010809f03b642e2000c001000a001c00c800305ae00340098023091e00440a38bf10cca171c32e8029140e30fc0104013803e030401140018186000c0118ab504120002003c0110046001c009802b0005004e0038027002e00340118009001e18b40058f3f1f8a1c7400d8f2b0392314c0124007804e005c0068009001e001400380030c5a002c79f85950e4a2bfc3218021006a0ef400e809f0029001e002802700460024007861d126e1bd4003865b002600d400e82270042077c59e4027801a008c004800f004e175c3178029000611c40168005126e281c32d821f004100b64e080bf044609ac3328ab50e3e15ac2b68c291d3a132c84e859101a500ae074801e8053002c31880168003000471640078002001a013c00110dd00960008bc8804700044df402180022ac200fc001175100760008b96803700045df401980022d4200bc00117ad004e0008a4280230004499400f80022c92006c0010165002e0008bd880130004048400580022bf2001cbdb00030004001803f00090006008800f0002005c23e800b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28859 : (runProg 6 (evenMask 217) (s28859,get4 s28859 0) p28859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h76 h80 h92 h96 h103 h108 h120 h123
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28859 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4452 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1144 u88 88),(R Z5355 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2188 u108 108),(R Z5986 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6903,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4710 u56 56) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1410 u92 92) u123 123),Z5470,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u45 Z2385 45),Z6146,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3505,(R Z7490 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5149 u78 78) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1712,(R (R Z5581 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z6392,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3821,(R Z7786 u64 64),Z3821,Z3821⟩⟩,⟨⟨Z959,(R Z5241 u79 79),Z959,Z959⟩,⟨(R Z1920 u103 103),Z5787,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2839 u103 103),(R Z6594 u123 123),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R (R Z4240 u56 56) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4504,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1200,Z5384,Z1200,Z1200⟩,⟨(R u44 Z2244 44),(R Z6022 u123 123),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3234 u64 64),Z7013,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z5067 u78 78) u79 79),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1487 93),(R Z5489 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),Z6194,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3596,Z7534,Z3596,Z3596⟩⟩,⟨⟨Z558,(R (R Z5170 u78 78) u103 103),Z558,Z558⟩,⟨Z1765,(R (R Z5639 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2663,Z6434,Z2663,Z2663⟩,Z3875⟩,⟨⟨(R u24 Z990 24),(R (R Z5285 u79 79) u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1969,Z5816,Z1969,Z1969⟩,⟨Z2976,Z6658,Z2976,Z2976⟩,(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4605 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1321,Z5407,Z1321,Z1321⟩,⟨(R u109 Z2314 109),Z6064,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,Z7091,Z3335,Z3335⟩⟩,⟨⟨(R u8 Z309 8),(R Z5087 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1508 29),Z5508,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,Z6240,Z2522,Z2522⟩,⟨Z3682,(R Z7604 u64 64),Z3682,Z3682⟩⟩,⟨⟨(R Z745 u16 16),(R Z5190 u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u44 Z1823 44),Z5679,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2731,(R Z6516 u92 92),Z2731,Z2731⟩,(R Z4134 u78 78)⟩,⟨⟨(R u24 Z1007 24),(R (R Z5304 u79 79) u112 112),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2032,(R (R Z5847 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2996,(R Z6696 u123 123),Z2996,Z2996⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4660 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1359 u92 92),Z5437,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2331 45),(R Z6100 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,Z7209,Z3458,Z3458⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z5110 u78 78) u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5555 u56 56) u120 120),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2554 113),(R Z6286 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3765,Z7738,Z3765,Z3765⟩⟩,⟨⟨Z920,(R (R Z5214 u79 79) u103 103),Z920,Z920⟩,⟨Z1850,Z5707,Z1850,Z1850⟩,⟨(R Z2784 u120 120),Z6554,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4200 u79 79)⟩,⟨⟨(R u93 Z1076 93),Z5325,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2136,(R (R Z5870 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u44 Z3062 44),Z6812,(R u44 Z3062 44),(R u44 Z3062 44)⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4462,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1148,(R (R Z5359 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u44 Z2198 44),Z5994,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3180 u64 64),Z6924,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4715 u56 56) u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1417,Z5474,Z1417,Z1417⟩,⟨(R u45 Z2395 45),Z6156,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3564,Z7496,Z3564,Z3564⟩⟩,⟨⟨Z524,(R Z5154 u78 78),Z524,Z524⟩,⟨Z1733,Z5588,Z1733,Z1733⟩,⟨(R u113 Z2613 113),(R Z6406 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3843,(R Z7807 u64 64),Z3843,Z3843⟩⟩,⟨⟨Z969,(R Z5246 u79 79),Z969,Z969⟩,⟨Z1937,(R (R Z5798 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2939 113),Z6608,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4250 u79 79)⟩⟩,⟨⟨⟨Z35,Z4512,Z35,Z35⟩,⟨(R (R (R u24 Z1223 24) u32 32) u56 56),Z5389,(R (R (R u24 Z1223 24) u32 32) u56 56),(R (R (R u24 Z1223 24) u32 32) u56 56)⟩,⟨(R u44 Z2250 44),Z6030,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3263 u123 123),Z7039,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z283,(R (R Z5071 u78 78) u79 79),Z283,Z283⟩,⟨(R u93 Z1491 93),Z5493,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z6202,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,Z7542,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5176 u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1799,(R (R Z5647 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2670,(R Z6444 u123 123),Z2670,Z2670⟩,Z3880⟩,⟨⟨(R u24 Z995 24),(R (R Z5289 u79 79) u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1974,(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),Z1974,Z1974⟩,⟨Z2983,(R Z6668 u123 123),Z2983,Z2983⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4623 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1329,(R (R Z5413 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u109 Z2318 109),Z6072,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R Z7106 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z5094 u78 78) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5522,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2526 49),(R Z6252 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3730,(R Z7688 u92 92),Z3730,Z3730⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5198 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,(R (R Z5689 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2754,(R (R Z6525 u92 92) u123 123),Z2754,Z2754⟩,(R Z4162 u78 78)⟩,⟨⟨Z1019,(R (R (R Z5309 u56 56) u79 79) u120 120),Z1019,Z1019⟩,⟨(R u8 Z2048 8),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3009,(R (R Z6712 u64 64) u123 123),Z3009,Z3009⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4683,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1368,Z5442,Z1368,Z1368⟩,⟨(R u45 Z2335 45),Z6113,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,Z7269,Z3464,Z3464⟩⟩,⟨⟨(R u65 Z434 65),(R Z5114 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1594 93),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R Z6358 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3774,Z7743,Z3774,Z3774⟩⟩,⟨⟨Z924,(R Z5219 u79 79),Z924,Z924⟩,⟨Z1857,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1857,Z1857⟩,⟨Z2801,(R Z6564 u123 123),Z2801,Z2801⟩,(R Z4215 u79 79)⟩,⟨⟨Z1095,Z5331,Z1095,Z1095⟩,⟨(R u44 Z2150 44),Z5954,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3072 44),Z6839,(R u44 Z3072 44),(R u44 Z3072 44)⟩,(R (R Z4406 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4476,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R Z5374 u103 103),Z1167,Z1167⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨Z3195,Z6954,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z195 1),Z4728,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1438 u12 12) u32 32),Z5479,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u109 Z2420 109),Z6170,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3575,(R Z7517 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R Z534 u12 12),(R Z5159 u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1749,(R (R Z5613 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2628,Z6414,Z2628,Z2628⟩,⟨Z3855,(R Z7813 u123 123),Z3855,Z3855⟩⟩,⟨⟨Z979,(R (R Z5269 u79 79) u103 103),Z979,Z979⟩,⟨Z1953,(R (R Z5803 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2953,Z6616,Z2953,Z2953⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1286 93),(R Z5394 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2263 44),Z6038,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u96 Z3303 96),Z7060,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R Z296 u72 72),(R Z5076 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1495 93),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),Z6214,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,(R Z7559 u123 123),Z3642,Z3642⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5182 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1814 u103 103),Z5652,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2677 u120 120),(R Z6496 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3884⟩,⟨⟨Z999,(R (R (R Z5294 u56 56) u79 79) u120 120),Z999,Z999⟩,⟨Z1984,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1984,Z1984⟩,⟨Z2987,Z6678,Z2987,Z2987⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4639 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1343,Z5417,Z1343,Z1343⟩,⟨(R u109 Z2322 109),Z6084,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,Z7149,Z3413,Z3413⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z5098 u56 56) u78 78) u120 120),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1535 93),(R Z5527 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),Z6260,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3738,(R (R Z7704 u64 64) u92 92),Z3738,Z3738⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5204 u56 56) u79 79) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1833 44),(R (R (R Z5698 u56 56) u112 112) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2770,Z6534,Z2770,Z2770⟩,(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5314,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R Z5858 u56 56) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z3017,Z6740,Z3017,Z3017⟩,Z4371⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1376,Z5448,Z1376,Z1376⟩,⟨(R u45 Z2339 45),Z6120,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3489,Z7310,Z3489,Z3489⟩⟩,⟨⟨Z459,(R Z5125 u78 78),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5568 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z6366,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3797,(R Z7747 u64 64),Z3797,Z3797⟩⟩,⟨⟨Z931,(R Z5223 u79 79),Z931,Z931⟩,⟨(R Z1866 u108 108),(R (R Z5770 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2810 u56 56),Z6578,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R (R Z4222 u79 79) u103 103)⟩,⟨⟨(R u24 Z1108 24),Z5338,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2170,Z5962,Z2170,Z2170⟩,⟨(R (R (R Z3101 u92 92) u108 108) u123 123),(R Z6855 u64 64),(R (R (R Z3101 u92 92) u108 108) u123 123),(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1196 u88 88),Z5379,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2239 u108 108) u123 123),Z6014,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3208,Z6966,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5060 u78 78) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1483 29),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2490 49),Z6182,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3586,Z7525,Z3586,Z3586⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z5165 u78 78) u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1760,(R (R Z5627 u103 103) u112 112),Z1760,Z1760⟩,⟨Z2652,Z6426,Z2652,Z2652⟩,⟨Z3866,(R Z7846 u123 123),Z3866,Z3866⟩⟩,⟨⟨Z985,(R Z5279 u79 79),Z985,Z985⟩,⟨Z1963,(R Z5808 u112 112),Z1963,Z1963⟩,⟨Z2965,(R Z6624 u123 123),Z2965,Z2965⟩,Z4289⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4583,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1299 93),Z5400,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2297 45),Z6052,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,Z7085,Z3320,Z3320⟩⟩,⟨⟨Z300,(R (R Z5083 u78 78) u112 112),Z300,Z300⟩,⟨Z1500,(R (R Z5504 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2517 113),Z6224,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3649,(R (R Z7587 u64 64) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5186 u78 78) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1819,Z5669,Z1819,Z1819⟩,⟨(R u49 Z2682 49),(R Z6504 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨Z1003,(R (R (R Z5299 u56 56) u79 79) u120 120),Z1003,Z1003⟩,⟨Z1996,(R (R Z5839 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2991,(R Z6683 u123 123),Z2991,Z2991⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4650,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1355 u92 92),Z5429,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2326 109),Z6092,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3430,(R Z7165 u123 123),Z3430,Z3430⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z5102 u78 78),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u29 Z1567 29),(R Z5543 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),Z6278,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3758,(R (R Z7711 u64 64) u92 92),Z3758,Z3758⟩⟩,⟨⟨Z883,(R Z5209 u79 79),Z883,Z883⟩,⟨(R u44 Z1838 44),(R (R Z5702 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2780,Z6546,Z2780,Z2780⟩,(R Z4190 u79 79)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5320,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z2115 109),(R (R (R Z5864 u56 56) u112 112) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u44 Z3055 44),Z6800,(R u44 Z3055 44),(R u44 Z3055 44)⟩,Z4386⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4702 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1386,Z5453,Z1386,Z1386⟩,⟨(R (R Z2381 u78 78) u112 112),Z6132,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3496,Z7315,Z3496,Z3496⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5574,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6382,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3813,Z7771,Z3813,Z3813⟩⟩,⟨⟨Z936,(R (R Z5230 u79 79) u112 112),Z936,Z936⟩,⟨Z1871,Z5778,Z1871,Z1871⟩,⟨(R Z2835 u120 120),Z6586,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4231 u79 79)⟩,⟨⟨Z1138,Z5345,Z1138,Z1138⟩,⟨(R Z2184 u108 108),Z5974,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6876 u123 123),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4454 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1145 u88 88),Z5356,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,(R Z5988 u92 92),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6909,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4711 u56 56) u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1411 u92 92) u123 123),Z5471,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u45 Z2386 45),Z6148,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,Z7492,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z501 76),(R Z5150 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1723,(R (R Z5582 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2602 113),(R Z6396 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3823,(R Z7789 u123 123),Z3823,Z3823⟩⟩,⟨⟨Z960,(R (R Z5242 u79 79) u112 112),Z960,Z960⟩,⟨Z1924,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1924,Z1924⟩,⟨Z2893,(R Z6596 u123 123),Z2893,Z2893⟩,(R Z4243 u79 79)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5386 u56 56) u120 120),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u44 Z2245 44),(R Z6024 u123 123),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3235 u64 64),(R Z7014 u123 123),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u8 Z262 8),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1488 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),Z6196,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,(R Z7538 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5173 u78 78) u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1786,Z5642,Z1786,Z1786⟩,⟨Z2664,Z6436,Z2664,Z2664⟩,Z3876⟩,⟨⟨Z991,(R (R Z5286 u79 79) u103 103),Z991,Z991⟩,⟨Z1971,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1971,Z1971⟩,⟨Z2978,Z6660,Z2978,Z2978⟩,(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4608 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1322,(R (R (R Z5408 u56 56) u112 112) u120 120),Z1322,Z1322⟩,⟨(R u109 Z2315 109),Z6066,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3337,Z7092,Z3337,Z3337⟩⟩,⟨⟨(R u8 Z310 8),(R Z5090 u78 78),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1509 29),Z5514,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),Z6242,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3684,(R Z7610 u123 123),Z3684,Z3684⟩⟩,⟨⟨(R Z746 u16 16),(R Z5192 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1825,(R Z5681 u103 103),Z1825,Z1825⟩,⟨Z2734,(R Z6520 u92 92),Z2734,Z2734⟩,(R Z4136 u78 78)⟩,⟨⟨(R u24 Z1008 24),(R (R Z5306 u79 79) u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u8 Z2034 8),(R (R Z5848 u56 56) u120 120),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2997,(R Z6702 u123 123),Z2997,Z2997⟩,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4670,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,(R Z5438 u112 112),Z1360,Z1360⟩,⟨(R u45 Z2332 45),Z6102,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z7249,Z3460,Z3460⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R (R Z5111 u56 56) u78 78) u120 120),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5556,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2555 113),(R Z6288 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3767,(R Z7739 u123 123),Z3767,Z3767⟩⟩,⟨⟨Z921,(R Z5215 u79 79),Z921,Z921⟩,⟨Z1851,Z5755,Z1851,Z1851⟩,⟨Z2785,Z6556,Z2785,Z2785⟩,(R Z4202 u79 79)⟩,⟨⟨(R u93 Z1077 93),Z5326,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z2139 44),(R (R Z5871 u56 56) u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3066 44),(R Z6829 u92 92),(R u44 Z3066 44),(R u44 Z3066 44)⟩,Z4397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1154 24),Z5360,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u44 Z2199 44),Z5996,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3181 u64 64),Z6927,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4716 u56 56) u120 120),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1422,Z5475,Z1422,Z1422⟩,⟨(R u45 Z2396 45),Z6160,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3566,(R Z7513 u92 92),Z3566,Z3566⟩⟩,⟨⟨Z529,(R Z5155 u78 78),Z529,Z529⟩,⟨Z1735,Z5592,Z1735,Z1735⟩,⟨(R u113 Z2614 113),(R Z6408 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3847,Z7809,Z3847,Z3847⟩⟩,⟨⟨Z970,(R Z5248 u79 79),Z970,Z970⟩,⟨Z1940,Z5799,Z1940,Z1940⟩,⟨(R Z2942 u123 123),Z6610,(R Z2942 u123 123),(R Z2942 u123 123)⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,(R Z5391 u103 103),Z1254,Z1254⟩,⟨(R u44 Z2253 44),Z6034,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3291,Z7045,Z3291,Z3291⟩⟩,⟨⟨Z292,(R (R Z5072 u78 78) u79 79),Z292,Z292⟩,⟨(R u93 Z1492 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z6204,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3637,Z7543,Z3637,Z3637⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5178 u78 78) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1800,(R (R Z5648 u56 56) u120 120),Z1800,Z1800⟩,⟨Z2674,(R Z6445 u64 64),Z2674,Z2674⟩,Z3881⟩,⟨⟨(R u24 Z996 24),(R (R Z5290 u79 79) u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1975,(R (R Z5829 u103 103) u112 112),Z1975,Z1975⟩,⟨Z2984,(R Z6672 u64 64),Z2984,Z2984⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4627 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1330,(R (R Z5414 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2319 109),Z6078,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3355,(R Z7120 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5095 u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5524 u103 103),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2527 49),Z6254,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3732,(R Z7689 u92 92),Z3732,Z3732⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5201 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1829 44),(R Z5693 u112 112),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2757 u56 56),(R (R Z6526 u92 92) u123 123),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z1025,(R Z5311 u79 79),Z1025,Z1025⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5854 u112 112),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3011,Z6713,Z3011,Z3011⟩,Z4363⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,Z5444,Z1369,Z1369⟩,⟨(R u45 Z2336 45),Z6114,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,(R Z7285 u123 123),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z440 65),(R Z5121 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5563 u103 103),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2574,(R Z6360 u92 92),Z2574,Z2574⟩,⟨Z3793,Z7744,Z3793,Z3793⟩⟩,⟨⟨Z925,(R Z5220 u79 79),Z925,Z925⟩,⟨Z1860,(R Z5766 u103 103),Z1860,Z1860⟩,⟨Z2802,(R Z6568 u64 64),Z2802,Z2802⟩,(R Z4216 u79 79)⟩,⟨⟨(R u24 Z1096 24),(R Z5332 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u44 Z2151 44),Z5956,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3089,Z6840,Z3089,Z3089⟩,(R (R Z4408 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4478,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,Z5375,Z1193,Z1193⟩,⟨(R (R Z2236 u108 108) u123 123),Z6008,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3201,(R Z6958 u64 64),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z201 1),Z4730,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1439 u12 12) u32 32),Z5480,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u44 Z2440 44),Z6172,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3581,(R (R Z7520 u92 92) u123 123),Z3581,Z3581⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z5161 u56 56) u78 78) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1750,Z5614,Z1750,Z1750⟩,⟨(R Z2649 u56 56),Z6416,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3856,(R Z7814 u64 64),Z3856,Z3856⟩⟩,⟨⟨Z980,(R Z5271 u79 79),Z980,Z980⟩,⟨Z1954,Z5804,Z1954,Z1954⟩,⟨Z2958,Z6618,Z2958,Z2958⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4573 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1287 93),(R Z5396 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6046,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7066 u123 123),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5078 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1496 93),(R Z5500 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),Z6216,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R Z7578 u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1815,(R Z5664 u103 103),Z1815,Z1815⟩,⟨Z2678,(R Z6498 u92 92),Z2678,Z2678⟩,Z3885⟩,⟨⟨(R u24 Z1000 24),(R Z5295 u79 79),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1987,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1987,Z1987⟩,⟨Z2988,Z6680,Z2988,Z2988⟩,Z4334⟩⟩,⟨⟨⟨Z88,(R Z4643 u103 103),Z88,Z88⟩,⟨Z1351,Z5422,Z1351,Z1351⟩,⟨(R u109 Z2323 109),Z6086,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R Z7150 u123 123),Z3417,Z3417⟩⟩,⟨⟨(R u8 Z354 8),(R Z5099 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1553,(R (R Z5528 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2531 49),Z6262,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3739,(R Z7706 u92 92),Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5205 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R Z5699 u112 112),Z1834,Z1834⟩,⟨Z2777,Z6536,Z2777,Z2777⟩,(R (R (R Z4175 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z1038 u88 88),Z5315,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R Z5859 u56 56) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3018,(R Z6747 u64 64),Z3018,Z3018⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4695 u56 56) u112 112) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,(R (R Z5450 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u109 Z2360 109),(R Z6126 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,Z7311,Z3491,Z3491⟩⟩,⟨⟨Z476,(R Z5131 u78 78),Z476,Z476⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5569,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6368,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3799,(R Z7758 u64 64),Z3799,Z3799⟩⟩,⟨⟨Z932,(R Z5225 u79 79),Z932,Z932⟩,⟨(R Z1868 u108 108),(R (R Z5775 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2828,Z6580,Z2828,Z2828⟩,(R (R Z4224 u79 79) u103 103)⟩,⟨⟨(R u24 Z1111 24),Z5339,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2179,Z5964,Z2179,Z2179⟩,⟨(R (R (R Z3102 u92 92) u108 108) u123 123),Z6857,(R (R (R Z3102 u92 92) u108 108) u123 123),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4494 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1197 u88 88),Z5380,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2240 u108 108) u123 123),Z6016,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3209,(R Z6984 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5064 u78 78) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1484 93),(R Z5485 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),Z6184,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3589,(R Z7530 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R Z5167 u78 78) u103 103) u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1761,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1761,Z1761⟩,⟨(R Z2653 u56 56),Z6428,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3868,(R (R Z7848 u64 64) u123 123),Z3868,Z3868⟩⟩,⟨⟨Z986,(R (R Z5280 u79 79) u112 112),Z986,Z986⟩,⟨Z1965,(R (R Z5811 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2970,(R Z6628 u64 64),Z2970,Z2970⟩,Z4292⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4588,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,Z5401,Z1304,Z1304⟩,⟨(R u45 Z2299 45),(R Z6058 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩,⟨⟨(R u8 Z302 8),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 Z1505 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R Z6228 u123 123),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3651,Z7588,Z3651,Z3651⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5187 u56 56) u78 78) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u44 Z1820 44),Z5674,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2708 113),(R Z6510 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4126 u78 78)⟩,⟨⟨Z1004,(R Z5300 u79 79),Z1004,Z1004⟩,⟨Z1999,Z5840,Z1999,Z1999⟩,⟨Z2992,(R Z6684 u123 123),Z2992,Z2992⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4652,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1356 u92 92),Z5433,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2328 109),(R Z6094 u123 123),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3451,Z7174,Z3451,Z3451⟩⟩,⟨⟨(R u8 Z360 8),(R Z5103 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1568 29),Z5545,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),Z6280,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3759,(R (R Z7725 u92 92) u123 123),Z3759,Z3759⟩⟩,⟨⟨Z904,(R Z5210 u79 79),Z904,Z904⟩,⟨Z1845,(R (R Z5703 u56 56) u120 120),Z1845,Z1845⟩,⟨(R Z2781 u120 120),Z6548,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R Z4194 u79 79)⟩,⟨⟨Z1042,Z5321,Z1042,Z1042⟩,⟨(R u109 Z2121 109),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3056,(R Z6807 u92 92),Z3056,Z3056⟩,Z4387⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4704 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1407 u92 92),Z5464,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2382,Z6134,Z2382,Z2382⟩,⟨Z3498,(R Z7361 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z489 76),(R Z5135 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5576,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),Z6384,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3816,Z7773,Z3816,Z3816⟩⟩,⟨⟨Z941,(R (R (R Z5231 u56 56) u79 79) u120 120),Z941,Z941⟩,⟨Z1894,(R (R Z5783 u56 56) u120 120),Z1894,Z1894⟩,⟨(R (R Z2836 u103 103) u120 120),Z6588,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z1140,(R (R Z5348 u56 56) u120 120),Z1140,Z1140⟩,⟨(R Z2185 u108 108),Z5976,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6887,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4439 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4456 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1146,Z5357,Z1146,Z1146⟩,⟨(R u44 Z2192 44),Z5990,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3158,Z6912,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4712 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1412 u123 123),Z5472,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u45 Z2393 45),Z6150,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3547,Z7493,Z3547,Z3547⟩⟩,⟨⟨(R Z510 u78 78),(R Z5151 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1729,(R (R Z5583 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2604 113),(R Z6397 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3824,Z7805,Z3824,Z3824⟩⟩,⟨⟨Z967,(R (R (R Z5243 u56 56) u79 79) u120 120),Z967,Z967⟩,⟨Z1931,(R Z5793 u103 103),Z1931,Z1931⟩,⟨(R u49 Z2895 49),(R Z6600 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4246 u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4507,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5387,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u44 Z2247 44),(R Z6026 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3259 u123 123),(R Z7015 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u8 Z263 8),(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1489 93),Z5491,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z6198,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,Z7540,Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1788,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1788,Z1788⟩,⟨Z2668,Z6440,Z2668,Z2668⟩,Z3878⟩,⟨⟨Z993,(R (R (R Z5287 u79 79) u103 103) u112 112),Z993,Z993⟩,⟨Z1972,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1972,Z1972⟩,⟨Z2979,Z6664,Z2979,Z2979⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1323,(R Z5409 u112 112),Z1323,Z1323⟩,⟨(R u109 Z2316 109),Z6068,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3341,(R Z7093 u123 123),Z3341,Z3341⟩⟩,⟨⟨Z320,(R Z5092 u78 78),Z320,Z320⟩,⟨(R u29 Z1510 29),Z5515,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2524 49),Z6244,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3726,(R Z7611 u64 64),Z3726,Z3726⟩⟩,⟨⟨(R Z747 u16 16),(R Z5194 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u44 Z1826 44),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2742,(R Z6522 u92 92),Z2742,Z2742⟩,(R Z4142 u78 78)⟩,⟨⟨Z1009,(R (R (R Z5307 u56 56) u79 79) u120 120),Z1009,Z1009⟩,⟨(R u8 Z2039 8),(R (R Z5849 u56 56) u120 120),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z3005,(R Z6704 u123 123),Z3005,Z3005⟩,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4676 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1364,(R (R Z5439 u56 56) u120 120),Z1364,Z1364⟩,⟨(R u45 Z2333 45),Z6106,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,(R Z7256 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z5112 u78 78),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1590 93),(R Z5560 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R Z6292 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3769,(R Z7740 u64 64),Z3769,Z3769⟩⟩,⟨⟨Z922,(R Z5216 u79 79),Z922,Z922⟩,⟨Z1854,(R (R Z5757 u56 56) u120 120),Z1854,Z1854⟩,⟨(R Z2786 u120 120),Z6560,(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4203 u79 79)⟩,⟨⟨(R u93 Z1082 93),Z5328,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z2140 44),Z5883,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3067,(R Z6831 u92 92),Z3067,Z3067⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4466,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1155 24),Z5362,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2209,Z5998,Z2209,Z2209⟩,⟨(R Z3182 u64 64),Z6950,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4718 u56 56) u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1428,(R (R Z5477 u56 56) u120 120),Z1428,Z1428⟩,⟨(R u45 Z2397 45),(R Z6164 u123 123),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3569,(R Z7514 u92 92),Z3569,Z3569⟩⟩,⟨⟨Z531,(R (R Z5157 u78 78) u103 103),Z531,Z531⟩,⟨Z1736,(R Z5593 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z6410,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3850,(R Z7810 u123 123),Z3850,Z3850⟩⟩,⟨⟨Z971,(R (R Z5253 u79 79) u112 112),Z971,Z971⟩,⟨Z1943,Z5800,Z1943,Z1943⟩,⟨Z2946,Z6612,Z2946,Z2946⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4565,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1255 29),(R (R Z5392 u103 103) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2254 44),Z6035,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u96 Z3294 96),Z7054,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5073 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1493 93),Z5496,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z6210,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,(R Z7544 u123 123),Z3639,Z3639⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R Z5179 u56 56) u78 78) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1811,(R (R Z5649 u56 56) u120 120),Z1811,Z1811⟩,⟨(R Z2675 u120 120),(R Z6448 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3882⟩,⟨⟨Z997,(R (R Z5291 u79 79) u103 103),Z997,Z997⟩,⟨Z1976,(R (R Z5831 u103 103) u112 112),Z1976,Z1976⟩,⟨Z2985,Z6674,Z2985,Z2985⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4633 u56 56) u103 103) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,Z5415,Z1341,Z1341⟩,⟨(R u109 Z2320 109),Z6080,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R (R Z7127 u64 64) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z5096 u78 78),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1531 93),Z5525,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),Z6256,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3733,(R (R Z7696 u64 64) u92 92),Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5202 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1830,(R (R Z5694 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2768,(R (R Z6528 u92 92) u123 123),Z2768,Z2768⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z1031,(R Z5312 u79 79),Z1031,Z1031⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5856 u112 112),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3012,Z6723,Z3012,Z3012⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4687,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1370,Z5445,Z1370,Z1370⟩,⟨(R u45 Z2337 45),Z6115,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,Z7307,Z3467,Z3467⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5122 u78 78) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u80 Z1648 80) 96),(R Z5564 u103 103),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨Z2575,Z6362,Z2575,Z2575⟩,⟨Z3794,Z7745,Z3794,Z3794⟩⟩,⟨⟨Z926,(R Z5221 u79 79),Z926,Z926⟩,⟨Z1863,(R Z5767 u103 103),Z1863,Z1863⟩,⟨Z2805,Z6570,Z2805,Z2805⟩,(R Z4218 u79 79)⟩,⟨⟨(R u24 Z1099 24),(R (R Z5336 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u44 Z2152 44),Z5958,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3099 u108 108) u123 123),Z6842,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4486,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1194,Z5376,Z1194,Z1194⟩,⟨(R Z2237 u108 108),Z6010,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3206,(R Z6960 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5057 u78 78) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1468 29),(R Z5481 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2446 44),Z6178,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3582,Z7522,Z3582,Z3582⟩⟩,⟨⟨(R u76 Z541 76),(R Z5162 u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1755,Z5616,Z1755,Z1755⟩,⟨(R Z2650 u56 56),Z6418,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3857,(R Z7835 u123 123),Z3857,Z3857⟩⟩,⟨⟨Z983,(R (R (R Z5273 u56 56) u79 79) u120 120),Z983,Z983⟩,⟨Z1956,Z5806,Z1956,Z1956⟩,⟨Z2959,Z6620,Z2959,Z2959⟩,Z4280⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4574 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1292 93),Z5397,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6048,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3318,Z7082,Z3318,Z3318⟩⟩,⟨⟨(R Z298 u78 78),(R Z5081 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1497 93),(R Z5501 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z6218,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,(R Z7580 u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5184 u78 78) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1817 u103 103),Z5666,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2679 u120 120),(R Z6500 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3886⟩,⟨⟨(R u24 Z1001 24),(R Z5297 u79 79),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1989,(R Z5836 u103 103),Z1989,Z1989⟩,⟨Z2989,(R Z6681 u123 123),Z2989,Z2989⟩,Z4335⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4647 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1353,(R (R Z5427 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z6088,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3422,(R Z7151 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z5100 u78 78),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u29 Z1565 29),Z5529,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),Z6272,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3741,(R Z7709 u92 92),Z3741,Z3741⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5206 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1835 44),(R Z5700 u112 112),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2778,Z6538,Z2778,Z2778⟩,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z1039 u92 92),Z5317,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u45 Z2084 45),Z5861,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3023,(R Z6795 u92 92),Z3023,Z3023⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1382,Z5451,Z1382,Z1382⟩,⟨(R u109 Z2361 109),(R Z6128 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3493,Z7312,Z3493,Z3493⟩⟩,⟨⟨Z478,(R Z5132 u78 78),Z478,Z478⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5571,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z6378,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3800,(R Z7761 u123 123),Z3800,Z3800⟩⟩,⟨⟨Z933,(R (R Z5227 u79 79) u103 103),Z933,Z933⟩,⟨(R Z1869 u108 108),Z5776,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2831,Z6582,Z2831,Z2831⟩,(R Z4226 u79 79)⟩,⟨⟨Z1114,Z5340,Z1114,Z1114⟩,⟨Z2182,Z5966,Z2182,Z2182⟩,⟨(R (R (R Z3103 u92 92) u108 108) u123 123),Z6860,(R (R (R Z3103 u92 92) u108 108) u123 123),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4498 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1198 u88 88),Z5381,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2241 u123 123),Z6018,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3211,(R Z6987 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z244,(R (R (R Z5065 u78 78) u79 79) u103 103),Z244,Z244⟩,⟨(R u93 Z1485 93),(R Z5486 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2492 49),(R Z6190 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3591,Z7531,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z548 76),(R (R (R (R Z5168 u56 56) u78 78) u103 103) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1762,(R (R Z5634 u56 56) u120 120),Z1762,Z1762⟩,⟨(R Z2654 u56 56),Z6430,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3873⟩,⟨⟨Z988,(R (R (R Z5281 u56 56) u79 79) u120 120),Z988,Z988⟩,⟨Z1966,(R (R Z5812 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2973,Z6654,Z2973,Z2973⟩,(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,(R (R Z5404 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u45 Z2312 45),(R Z6060 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3324,Z7087,Z3324,Z3324⟩⟩,⟨⟨(R u8 Z305 8),(R Z5085 u78 78),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u29 Z1506 29),Z5506,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2519 113),(R Z6232 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3668,Z7589,Z3668,Z3668⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5188 u56 56) u78 78) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1821,(R Z5675 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2714 113),(R Z6512 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4130 u78 78)⟩,⟨⟨Z1005,(R Z5302 u79 79),Z1005,Z1005⟩,⟨Z2001,Z5842,Z2001,Z2001⟩,⟨Z2993,(R Z6688 u64 64),Z2993,Z2993⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4656 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1357 u92 92),Z5434,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2329,(R Z6096 u123 123),Z2329,Z2329⟩,⟨Z3452,Z7206,Z3452,Z3452⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z5108 u78 78),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u29 Z1569 29),(R (R Z5547 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),Z6282,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3762,Z7733,Z3762,Z3762⟩⟩,⟨⟨Z906,(R Z5212 u79 79),Z906,Z906⟩,⟨Z1847,(R (R Z5704 u56 56) u120 120),Z1847,Z1847⟩,⟨(R Z2782 u120 120),Z6550,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4196 u79 79)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5323 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2122 109),(R Z5866 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u44 Z3060 44),Z6808,(R u44 Z3060 44),(R u44 Z3060 44)⟩,Z4388⟩⟩,⟨⟨⟨Z139,(R Z4706 u112 112),Z139,Z139⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z5465 u103 103),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u45 Z2383 45),Z6136,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,(R Z7369 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z495,(R Z5136 u78 78),Z495,Z495⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),Z6386,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3818,(R Z7774 u123 123),Z3818,Z3818⟩⟩,⟨⟨Z957,(R Z5232 u79 79),Z957,Z957⟩,⟨(R u109 Z1905 109),(R (R Z5784 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6590,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R Z1142 u88 88),Z5353,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2186 u108 108),Z5978,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6893,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4458,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1147 u88 88),(R Z5358 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2197 44),Z5992,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3179 u64 64),Z6918,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4714 u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1415,(R Z5473 u103 103),Z1415,Z1415⟩,⟨(R u45 Z2394 45),Z6154,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3563,Z7495,Z3563,Z3563⟩⟩,⟨⟨Z512,(R (R (R Z5153 u56 56) u78 78) u120 120),Z512,Z512⟩,⟨Z1730,Z5586,Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R Z6400 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3830,(R Z7806 u123 123),Z3830,Z3830⟩⟩,⟨⟨Z968,(R Z5245 u79 79),Z968,Z968⟩,⟨Z1936,(R Z5794 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2928 113),Z6606,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4510,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5388,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u44 Z2248 44),(R Z6028 u64 64),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3260 u123 123),(R Z7029 u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z267,(R (R Z5070 u78 78) u79 79),Z267,Z267⟩,⟨(R u93 Z1490 93),Z5492,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6200,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,Z7541,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z593 76),(R Z5175 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1789,(R Z5645 u112 112),Z1789,Z1789⟩,⟨Z2669,(R Z6442 u123 123),Z2669,Z2669⟩,Z3879⟩,⟨⟨(R u24 Z994 24),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1973,(R Z5825 u103 103),Z1973,Z1973⟩,⟨Z2982,(R Z6666 u123 123),Z2982,Z2982⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1327,(R (R Z5412 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2317 109),Z6070,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,Z7099,Z3351,Z3351⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5093 u78 78),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5517 u56 56) u120 120),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2525 49),(R Z6250 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3729,(R Z7625 u123 123),Z3729,Z3729⟩⟩,⟨⟨(R Z748 u16 16),(R Z5196 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u44 Z1827 44),(R Z5684 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2743,(R Z6524 u92 92),Z2743,Z2743⟩,(R Z4152 u78 78)⟩,⟨⟨Z1018,(R (R (R Z5308 u56 56) u79 79) u120 120),Z1018,Z1018⟩,⟨(R u8 Z2045 8),Z5851,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z3006,(R Z6708 u64 64),Z3006,Z3006⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4680 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1366,Z5441,Z1366,Z1366⟩,⟨(R u45 Z2334 45),Z6108,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,(R Z7264 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u1 Z408 1),(R Z5113 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1592 93),(R (R Z5561 u103 103) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z6350,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3773,Z7742,Z3773,Z3773⟩⟩,⟨⟨Z923,(R (R (R Z5218 u56 56) u79 79) u120 120),Z923,Z923⟩,⟨Z1856,(R Z5762 u103 103),Z1856,Z1856⟩,⟨Z2787,(R Z6562 u123 123),Z2787,Z2787⟩,(R Z4206 u79 79)⟩,⟨⟨(R u93 Z1083 93),Z5330,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z2149 44),Z5935,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3068 44),(R Z6833 u92 92),(R u44 Z3068 44),(R u44 Z3068 44)⟩,(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4474,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1158 24),Z5373,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2230,Z6000,Z2230,Z2230⟩,⟨Z3183,Z6951,Z3183,Z3183⟩⟩,⟨⟨Z194,(R (R Z4720 u56 56) u120 120),Z194,Z194⟩,⟨(R Z1437 u12 12),Z5478,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2398 45),(R Z6168 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3572,(R Z7516 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z532,(R Z5158 u78 78),Z532,Z532⟩,⟨Z1737,Z5611,Z1737,Z1737⟩,⟨(R Z2626 u123 123),Z6412,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3854,(R Z7811 u64 64),Z3854,Z3854⟩⟩,⟨⟨Z972,(R Z5255 u79 79),Z972,Z972⟩,⟨Z1948,(R Z5802 u112 112),Z1948,Z1948⟩,⟨Z2952,Z6614,Z2952,Z2952⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4566,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2259 44),Z6036,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u96 Z3297 96),Z7059,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5074 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1494 93),Z5498,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),Z6212,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,(R Z7545 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z618,(R Z5180 u78 78),Z618,Z618⟩,⟨(R Z1813 u103 103),Z5650,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2676 u120 120),(R Z6494 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3883⟩,⟨⟨Z998,(R Z5292 u79 79),Z998,Z998⟩,⟨Z1983,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1983,Z1983⟩,⟨Z2986,Z6676,Z2986,Z2986⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1342,Z5416,Z1342,Z1342⟩,⟨(R u109 Z2321 109),Z6082,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z5097 u78 78) u112 112),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1533 93),Z5526,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),Z6258,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3735,(R Z7697 u92 92),Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5203 u79 79) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1832 44),Z5695,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2769,(R (R Z6532 u64 64) u92 92),Z2769,Z2769⟩,(R (R (R Z4173 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5313,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R Z5857 u56 56) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z3016,(R Z6730 u64 64),Z3016,Z3016⟩,Z4370⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4693 u56 56) u112 112) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1375,Z5447,Z1375,Z1375⟩,⟨(R u45 Z2338 45),Z6118,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,(R Z7309 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z455,(R (R (R Z5123 u56 56) u78 78) u120 120),Z455,Z455⟩,⟨(R u96 (R (R Z1654 u88 88) u92 92) 96),(R Z5565 u103 103),(R u96 (R (R Z1654 u88 88) u92 92) 96),(R u96 (R (R Z1654 u88 88) u92 92) 96)⟩,⟨(R u49 Z2576 49),Z6364,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3795,(R Z7746 u123 123),Z3795,Z3795⟩⟩,⟨⟨Z927,(R Z5222 u79 79),Z927,Z927⟩,⟨(R Z1865 u108 108),Z5768,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2807,Z6572,Z2807,Z2807⟩,(R Z4219 u79 79)⟩,⟨⟨(R u24 Z1107 24),Z5337,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨(R (R Z3100 u92 92) u123 123),Z6848,(R (R Z3100 u92 92) u123 123),(R (R Z3100 u92 92) u123 123)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1195 u88 88),(R (R Z5378 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6012,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3207,Z6963,Z3207,Z3207⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5058 u78 78) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1476 29),(R Z5482 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6180,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3585,Z7523,Z3585,Z3585⟩⟩,⟨⟨(R u76 Z542 76),(R Z5163 u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1759,(R (R Z5621 u56 56) u120 120),Z1759,Z1759⟩,⟨(R Z2651 u56 56),Z6420,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3861,(R Z7844 u123 123),Z3861,Z3861⟩⟩,⟨⟨Z984,(R Z5274 u79 79),Z984,Z984⟩,⟨Z1962,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1962,Z1962⟩,⟨Z2964,(R Z6622 u123 123),Z2964,Z2964⟩,Z4288⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4576 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1293 93),(R (R Z5399 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6050,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3319,(R Z7084 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z5082 u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1499 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),Z6220,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3647,(R Z7582 u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5185 u78 78) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1818,(R (R Z5668 u56 56) u120 120),Z1818,Z1818⟩,⟨(R Z2680 u120 120),(R Z6502 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩,(R (R Z4122 u78 78) u79 79)⟩,⟨⟨(R u24 Z1002 24),(R (R Z5298 u79 79) u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1994,(R Z5837 u103 103),Z1994,Z1994⟩,⟨Z2990,(R Z6682 u123 123),Z2990,Z2990⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4648 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1354 u92 92),Z5428,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2325 109),Z6090,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,(R Z7162 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u8 Z357 8),(R Z5101 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1566 29),Z5530,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z6274,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3756,(R (R Z7710 u92 92) u123 123),Z3756,Z3756⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5207 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1836 44),(R Z5701 u112 112),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2779,Z6540,Z2779,Z2779⟩,(R Z4186 u78 78)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5318,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z2110 109),(R (R (R Z5863 u56 56) u112 112) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3052,Z6798,Z3052,Z3052⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4700 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1383,Z5452,Z1383,Z1383⟩,⟨(R u109 Z2363 109),Z6130,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3495,Z7314,Z3495,Z3495⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5133 u78 78) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5573 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z6380,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3811,Z7770,Z3811,Z3811⟩⟩,⟨⟨Z934,(R Z5229 u79 79),Z934,Z934⟩,⟨(R Z1870 u108 108),Z5777,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6584,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4227 u79 79)⟩,⟨⟨Z1127,Z5342,Z1127,Z1127⟩,⟨(R Z2183 u108 108),Z5968,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6862 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4500 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1199 u88 88),Z5383,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2243 44),Z6020,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3233 u64 64),Z6993,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z247,(R (R Z5066 u78 78) u79 79),Z247,Z247⟩,⟨(R u93 Z1486 93),(R Z5487 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2496 49),(R Z6192 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3595,Z7533,Z3595,Z3595⟩⟩,⟨⟨Z554,(R (R Z5169 u78 78) u103 103),Z554,Z554⟩,⟨Z1763,(R Z5638 u112 112),Z1763,Z1763⟩,⟨Z2662,Z6432,Z2662,Z2662⟩,Z3874⟩,⟨⟨Z989,(R Z5282 u79 79),Z989,Z989⟩,⟨Z1967,(R (R Z5813 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2975,Z6656,Z2975,Z2975⟩,(R (R Z4297 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1316,Z5405,Z1316,Z1316⟩,⟨(R u109 Z2313 109),Z6062,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3328,Z7089,Z3328,Z3328⟩⟩,⟨⟨(R u8 Z308 8),(R Z5086 u78 78),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1507 29),Z5507,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2521 113),Z6238,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3675,(R Z7596 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z696,(R (R (R Z5189 u56 56) u78 78) u120 120),Z696,Z696⟩,⟨Z1822,(R (R Z5676 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2719 113),(R Z6514 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4132 u78 78)⟩,⟨⟨(R u24 Z1006 24),(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2030,(R (R (R Z5843 u56 56) u112 112) u120 120),Z2030,Z2030⟩,⟨Z2994,Z6692,Z2994,Z2994⟩,Z4345⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4659 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,Z5436,Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R Z6098 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,Z7207,Z3456,Z3456⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z5109 u78 78),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5548,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2553 113),Z6284,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3763,Z7735,Z3763,Z3763⟩⟩,⟨⟨Z907,(R Z5213 u79 79),Z907,Z907⟩,⟨Z1848,Z5705,Z1848,Z1848⟩,⟨(R Z2783 u120 120),Z6552,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4198 u79 79)⟩,⟨⟨(R u93 Z1070 93),Z5324,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2128 109),(R (R Z5869 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3061,Z6810,Z3061,Z3061⟩,(R Z4392 u103 103)⟩⟩,⟨⟨⟨Z141,(R Z4708 u112 112),Z141,Z141⟩,⟨(R (R Z1409 u92 92) u123 123),Z5467,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u45 Z2384 45),Z6138,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3503,(R Z7390 u123 123),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z499 76),(R Z5137 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5580 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),Z6388,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3820,(R Z7775 u64 64),Z3820,Z3820⟩⟩,⟨⟨Z958,(R (R Z5239 u79 79) u103 103),Z958,Z958⟩,⟨(R u109 Z1906 109),(R (R Z5785 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6592,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R (R (R Z4239 u56 56) u79 79) u120 120)⟩,⟨⟨(R Z1143 u88 88),Z5354,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2187,Z5980,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6900 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4450 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28859 ok28859)
