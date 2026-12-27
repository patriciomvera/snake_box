import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s29494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 134152767569976) (lf 57349)) (node (lf 8117414155484147122316) (lf 864770297587630096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 1144037459110920232) (lf 12953575583) (lf 12953575583)) (node (lf 16040911047) (lf 747687708499165220) (lf 16040911047) (lf 16040911047))) (node (node (lf 13355901063) (lf 1008895936929988632) (lf 8560172056890246201400) (lf 13355901063)) (node (lf 7046766601) (lf 6641602569237720039448) (lf 7046766601) (lf 7046766601)) (node (lf 57730333810761) (lf 7379517383576880857140) (lf 57730333810761) (lf 57730333810761)) (node (lf 140753663541480) (lf 1071964473856475204) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956871) (lf 123158389325864) (lf 9731956871) (lf 9731956871)) (node (lf 7717953587) (lf 8264916049926136627228) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834406036) (lf 698136016694919176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445881521099734106302) (lf 118756383326216) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7822122132367603810436) (lf 131954281570368) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638497305) (lf 7084360459103108497438) (lf 31339638497305) (lf 31339638497305)) (node (lf 1153045214564942040) (lf 1044920335231418382) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211569) (lf 1153052356020912142) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3416479) (lf 2097232) (lf 1335431)) (node (lf 1351843) (lf 9371729694952907980816) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 8264961094718503436332) (lf 140750441922744) (lf 140750441922744)) (node (lf 132506789388489) (lf 1130537657895387172) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84122371432581) (lf 864780749122306076) (lf 140750642348100) (lf 84122371432581)) (node (lf 3020201997) (lf 7084360455804573614104) (lf 3020201997) (lf 3020201997)) (node (lf 972888033719779464) (lf 16107601972) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547829) (lf 1130538759688732742) (lf 16443547829) (lf 16443547829))) (node (node (lf 5435957263) (lf 131952939393068) (lf 5435957263) (lf 5435957263)) (node (lf 93089501971846011145191444) (lf 1080962877084827676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272217) (lf 1130522262853320712) (lf 15101272217) (lf 15101272217)) (node (lf 3227907) (lf 7231952413996934955016) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488007) (lf 1008922877850550356) (lf 100615985488007) (lf 100615985488007)) (node (lf 11584834534455200006170) (lf 9371900839435329765406) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990885) (lf 891797948303196180) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 882786896194338836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 107212047712272) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 1368103) (lf 16107307024) (lf 1368103) (lf 1368103)) (node (lf 13490495621) (lf 9371954890327439704108) (lf 13490495621) (lf 13490495621)) (node (lf 132507057823917) (lf 1130531060959739942) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 878296495940796446) (lf 1155085) (lf 1155085)) (node (lf 3154468879) (lf 8265096191712208519192) (lf 3154468879) (lf 3154468879)) (node (lf 16040845455) (lf 9371954895824997842998) (lf 16040845455) (lf 16040845455)) (node (lf 17249001705) (lf 1130538760896692312) (lf 17249001705) (lf 17249001705))) (node (node (lf 12013707411) (lf 864790095440904244) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 9371900838335818137628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 1130493675819008012) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 140746615816200) (lf 3211535) (lf 3211535))) (node (node (lf 48932092846089) (lf 5756068777307456864272) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150015983770) (lf 864786790262095912) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 1044920335768289302) (lf 7047258149) (lf 7047258149)) (node (lf 3178833) (lf 7305658333195195957270) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617319431) (lf 131954482741264) (lf 1153040262869221412) (lf 2617319431)) (node (lf 22542605918217) (lf 7379409281792660979736) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 1080969475362652206) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735727) (lf 1130522266074546232) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11611021453) (lf 95668450738216) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 774704900767809564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1080980472223924296) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153056760913526968) (lf 7305577260705321746440) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 99516071190675) (lf 12214362166) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 6641602572536254922782) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523603999) (lf 1098963530625744908) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 82472901722126) (lf 3359007) (lf 3359007))) (node (node (lf 972878684850667656) (lf 1080949682139791376) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058205) (lf 1008906378532012072) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 2056272) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 129753378816036) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155655) (lf 3195253) (lf 118760409858116) (lf 155655)) (node (lf 86441664369572064459407374) (lf 131951059337232) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 7379481350381815316524) (lf 17114325175) (lf 17114325175)) (node (lf 15503777959) (lf 882795697320525860) (lf 15503777959) (lf 15503777959))) (node (node (lf 22541666230281) (lf 734173611149213724) (lf 972878680488017976) (lf 22541666230281)) (node (lf 3020251147) (lf 1080958478769815576) (lf 3020251147) (lf 3020251147)) (node (lf 99135164195684672269221896) (lf 7822284277342989189172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577896691) (lf 140750642962500) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 139651063988264) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 6715398554930970476572) (lf 16308936883) (lf 16308936883)) (node (lf 1777753) (lf 738675560167014408) (lf 1777753) (lf 1777753)) (node (lf 17249067249) (lf 6125057697579801018376) (lf 17249067249) (lf 17249067249))) (node (node (lf 7822230220957885309060) (lf 954873083104755784) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107974297) (lf 1080962877219045406) (lf 101717107974297) (lf 101717107974297)) (node (lf 843877) (lf 1130534357884059662) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 91269397528596) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3359103) (lf 134154915053656) (lf 1597579)) (node (lf 1351717) (lf 100065222246416) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 9371810775139363586092) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 140748495478820) (lf 7449976939) (lf 7449976939))) (node (node (lf 684626317392527492) (lf 954870333855924252) (lf 1153040265016705092) (lf 684626317392527492)) (node (lf 130303739125925) (lf 7084369463003828371480) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 1144046258828066868) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023543) (lf 138004279394384) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 819750800632234030) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 100066027552796) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 1071941932593037320) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 1153022668803866632) (lf 3350935) (lf 3350935))) (node (node (lf 819738705199775878) (lf 15033172035) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548443) (lf 1080987066475216926) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 1130533258775068692) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 1044916484390387732) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 878297594512916496) (lf 8560118002699601379364) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 6641530511643681980440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 1080962878292787246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 1098969578946330662) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997285959254020) (lf 819744752982736926) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449468943) (lf 1080987066072563736) (lf 7449468943) (lf 7449468943)) (node (lf 15973728398) (lf 9371846814931498893376) (lf 15973728398) (lf 15973728398)) (node (lf 16577798329) (lf 1130534364192292972) (lf 16577798329) (lf 16577798329))) (node (node (lf 7748434236364146507923) (lf 12080930868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1080987066340999196) (lf 31339772698647) (lf 31339772698647)) (node (lf 761941) (lf 1130504670935449612) (lf 761941) (lf 761941)) (node (lf 3277077) (lf 1153051256106614792) (lf 3277077) (lf 3277077))) (node (node (lf 84122774184073) (lf 7379382255796850196496) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 131953072652328) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 11141341222) (lf 7852564517) (lf 7852564517)) (node (lf 3424597) (lf 882787995705966614) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764852231) (lf 89620398538776) (lf 1153056755543883812) (lf 4764852231)) (node (lf 7046766631) (lf 1080950782188306456) (lf 7046766631) (lf 7046766631)) (node (lf 48933703852103) (lf 1080973873409228846) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943791) (lf 1130534360702631992) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611119757) (lf 100066497314856) (lf 11611119757) (lf 11611119757)) (node (lf 4362461225) (lf 864776894657396764) (lf 4362461225) (lf 4362461225)) (node (lf 102762089264516544363790356) (lf 1144046260170244168) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153055660596461752) (lf 6124994647185017716744) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 117110136283283) (lf 131954483052598) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 94568603549726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2089183) (lf 9529679886) (lf 2089183) (lf 2089183)) (node (lf 3522847) (lf 118756785979406) (lf 3522847) (lf 3522847))) (node (node (lf 1286299) (lf 6420178585559972954128) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 1144019866924613672) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 15570108443) (lf 7047274535) (lf 7047274535)) (node (lf 3195235) (lf 17181212708) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 13288210502) (lf 286739)) (node (lf 999903581552459926) (lf 7084324422609508073488) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588483047582) (lf 7084360466799689891884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1621353597059760168) (lf 972867689868099620) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 79791760533807327459983364) (lf 774708756574732316) (lf 1153049060304551992) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 7084333434206809341976) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 9371810779537410097204) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852679253) (lf 972886381565771846) (lf 7852679253) (lf 7852679253))) (node (node (lf 11745353871) (lf 819749701120606252) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 8264925057125391384604) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 828747552714588168) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358904001) (lf 9002749773083725561864) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 30238650327059) (lf 13423370312) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288703129) (lf 7822284265248361283614) (lf 106115288703129) (lf 106115288703129)) (node (lf 876647) (lf 10403086356) (lf 876647) (lf 876647)) (node (lf 3178809) (lf 9932767252) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1089541) (lf 3539327) (lf 135255500439656) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 9371810759746200797200) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 9371846803936382615596) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1130511269750145062) (lf 1941613) (lf 1941613))) (node (node (lf 900803498022609030) (lf 1008895937198424092) (lf 1153040265150922822) (lf 900803498022609030)) (node (lf 846771849111306380) (lf 7379562404179991855128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15906611341) (lf 8265006136212335362102) (lf 15906611341) (lf 15906611341)) (node (lf 17114783975) (lf 138005084799056) (lf 17114783975) (lf 17114783975))) (node (node (lf 79724123619464) (lf 11677491246) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 105563585773596) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056413) (lf 140747891343368) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 8560172030501967134728) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1966275) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 810742494416699432) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 738675561106538518) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 17181098006) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 864780748316999696) (lf 8560172045895129923620) (lf 11074117765)) (node (lf 127005875364007) (lf 85772107743256) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 100067235512366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1648386740300070958) (lf 140748629696550) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 95118293049483) (lf 10603749406) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015105872015) (lf 6346391615862070296604) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513262256791027728) (lf 9371900858127027437632) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17248985273) (lf 76974940848136) (lf 17248985273) (lf 17248985273))) (node (node (lf 29139004497941) (lf 1008913530995081268) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633159703) (lf 819741997224230942) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843421) (lf 85221547048972) (lf 1843421) (lf 1843421)) (node (lf 3326231) (lf 118756651761676) (lf 3326231) (lf 3326231))) (node (node (lf 119309428007063) (lf 9371630615761105649680) (lf 119309428007063) (lf 119309428007063)) (node (lf 499765) (lf 900818886352863272) (lf 499765) (lf 499765)) (node (lf 15638241477) (lf 13153894427) (lf 15638241477) (lf 15638241477)) (node (lf 3359067) (lf 1153040261929697302) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 810737553325326360) (lf 972868784883367974) (lf 9597689991)) (node (lf 3825541157) (lf 819738698689347608) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964745) (lf 9371900848231422787630) (lf 48933166964745) (lf 48933166964745)) (node (lf 9372026984762366017710) (lf 107762542051396) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 25840603750407) (lf 109962102112296) (lf 25840603750407) (lf 25840603750407)) (node (lf 3020234769) (lf 1008892084880736284) (lf 3020234769) (lf 3020234769)) (node (lf 117112149942421) (lf 1080987070099095636) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914994790460) (lf 8559964864919107715080) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 99516071190661) (lf 900827140743299136) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 6641611579735509680158) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457348696) (lf 747682759824424974) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309861) (lf 7231862345302922264590) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 7822131135164449013776) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 14227767336) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 16846258284) (lf 7986798663) (lf 7986798663)) (node (lf 3211625) (lf 127554489745446) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 17181491270) (lf 1204357)) (node (lf 303139) (lf 6641611572038928285712) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 9371756731943835041836) (lf 106115624304824) (lf 106115624304824)) (node (lf 1621353596925313064) (lf 1130533259848810532) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 79791760605869320014209028) (lf 810737553593761820) (lf 8560181070686570725444) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 8264925054926368129048) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 8265096207105371308084) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443662549) (lf 1130533262130511942) (lf 16443662549) (lf 16443662549))) (node (node (lf 1140973581) (lf 11543273516) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 7084360458003596869660) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368585) (lf 891797947497889800) (lf 14564368585) (lf 14564368585)) (node (lf 141303419248833) (lf 7969741112153366380552) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 87421443301511) (lf 14228414548) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845495992472) (lf 7822320294045380313118) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 548899) (lf 747682760227078164) (lf 548899) (lf 548899)) (node (lf 3391803) (lf 17181081620) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 878287698908119056) (lf 17181868148) (lf 4630585349)) (node (lf 1026919682631049378) (lf 1080973871395962896) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940559313576148996) (lf 123156845821996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177963) (lf 137999850012710) (lf 16175177963) (lf 16175177963))) (node (node (lf 9597722763) (lf 1144003926019784732) (lf 140753058463824) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1080969473886257176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15839494284) (lf 123157516910646) (lf 15839494284) (lf 15839494284)) (node (lf 17249001717) (lf 1044953871208480856) (lf 17249001717) (lf 17249001717))) (node (node (lf 1204243) (lf 1144009973803499566) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1080973872201269276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 698140415009931276) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 8560181037701221892104) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846103) (lf 131956429054048) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056371) (lf 1008900880973791272) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 891797948437413910) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260743) (lf 8560027923010472411158) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 9664225296) (lf 7969885242734605287460) (lf 13221798021)) (node (lf 1035927981061849222) (lf 711652306692849688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 7379562416274619760686) (lf 13490512007) (lf 13490512007)) (node (lf 140203907735783) (lf 1130512370469748792) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95117487743109) (lf 1144003926154002462) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 7822131141761518780444) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 1080987068756918336) (lf 16309182611) (lf 16309182611)) (node (lf 17248887001) (lf 81372987424776) (lf 17248887001) (lf 17248887001))) (node (node (lf 46731190509573) (lf 864791188308672547) (lf 46731190509573) (lf 46731190509573)) (node (lf 101717107957927) (lf 10603528222) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810589) (lf 1044920335097200652) (lf 1810589) (lf 1810589)) (node (lf 3391773) (lf 8560027917512914272268) (lf 3391773) (lf 3391773))) (node (node (lf 828746454143238280) (lf 7084252365015470014480) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 1144013269854748712) (lf 12953559221) (lf 12953559221)) (node (lf 15906676901) (lf 13288824902) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 108862657576996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 954852741401444376) (lf 1153049059096592422) (lf 10134610055)) (node (lf 57728185999397) (lf 10200875032) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 1080987067548958766) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419347177) (lf 1130522266879852612) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96216999387275) (lf 1335336) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369119578441187344) (lf 6641602571436743295004) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 121510330671253) (lf 17047617662) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 101164197019656) (lf 2089087) (lf 2089087))) (node (node (lf 117108525670533) (lf 12885450816) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 95668115193886) (lf 35737953558553) (lf 35737953558553)) (node (lf 141302345490649) (lf 1130512367651176462) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260711) (lf 9076536752677232869390) (lf 3260711) (lf 3260711))) (node (node (lf 846763051944411276) (lf 774698303698042896) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341871) (lf 15033172008) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 16846340214) (lf 16577798375) (lf 16577798375)) (node (lf 3178861) (lf 108863999754296) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 17181376568) (lf 90117)) (node (lf 1302559) (lf 900799095143464976) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 139654083887144) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015))) (node (node (lf 13356032135) (lf 1008913529116033048) (lf 9002893914660080746552) (lf 13356032135)) (node (lf 57728185999369) (lf 7822194189957278826520) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852041) (lf 7822239241346715402292) (lf 48933703852041) (lf 48933703852041)) (node (lf 140753663525096) (lf 1098986071620747332) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 96217938927759) (lf 16107462696) (lf 96217938927759) (lf 96217938927759)) (node (lf 92487031301390908245950482) (lf 1080958479038251036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9002984002601856041108) (lf 9127026696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445881521099733975230) (lf 127552476479496) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7822230220957885309074) (lf 1144019869408149568) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953443865) (lf 7822230222052832739358) (lf 35737953443865) (lf 35737953443865)) (node (lf 140752589668572) (lf 1130531059349127182) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244337) (lf 82473304375316) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3441021) (lf 127557845188696) (lf 1597575)) (node (lf 1368227) (lf 7379508356586416799760) (lf 1368227) (lf 1368227)) (node (lf 140750441906360) (lf 7822284272944942678060) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241481) (lf 1107975678689460260) (lf 15638241481) (lf 15638241481))) (node (node (lf 110510650499205) (lf 878307490923020316) (lf 8560262135479863541828) (lf 110510650499205)) (node (lf 7315234853) (lf 98966247473176) (lf 7315234853) (lf 7315234853)) (node (lf 1044945627757707400) (lf 139650057355316) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443416757) (lf 118757658394704) (lf 16443416757) (lf 16443416757))) (node (node (lf 1140957193) (lf 1144008874291871788) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 9371756723147742019612) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564270233) (lf 1044920334828765192) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 7305739390291907379208) (lf 3260675) (lf 3260675))) (node (node (lf 6715326495144419672198) (lf 131955623100483) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 123155906297886) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 1130512368053829652) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 8560172037099036901396) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 774708755769425936) (lf 8781397866791225835556) (lf 4630683653)) (node (lf 30239724216359) (lf 139647641436176) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 7084360467899201519662) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177901) (lf 1130533259983028262) (lf 16175177901) (lf 16175177901))) (node (node (lf 24740957888523) (lf 783715955963707422) (lf 24740957888523) (lf 24740957888523)) (node (lf 7449468971) (lf 123155503644696) (lf 7449468971) (lf 7449468971)) (node (lf 15973728454) (lf 7822320312737077985344) (lf 15973728454) (lf 15973728454)) (node (lf 17249001689) (lf 1130533264412213352) (lf 17249001689) (lf 17249001689))) (node (node (lf 14161191059) (lf 900818892459933748) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 123155772080156) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 747682759690207244) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 8560262102494514708488) (lf 3244303) (lf 3244303))) (node (node (lf 10330428896601853558792) (lf 5829855753602429288464) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 900815587817930792) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1071941933532561430) (lf 7852630117) (lf 7852630117)) (node (lf 3211601) (lf 1153012774138593302) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764803079) (lf 1144003925214478352) (lf 8781695104366632828964) (lf 4764803079)) (node (lf 57727112241189) (lf 7822131139562495524888) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 9371810776238875213870) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194287) (lf 1044936279022436408) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293049477) (lf 107214061027368) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154485289) (lf 783712100156768284) (lf 3154485289) (lf 3154485289)) (node (lf 64327403610133) (lf 123158724870216) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153056760913395896) (lf 666607517010395144) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 7084324430306089467934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 1107970729880502284) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 6051207674188580175886) (lf 3408159) (lf 3408159))) (node (node (lf 972878684850651272) (lf 9371648630159615164432) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12684992669) (lf 900825483422728232) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 14496235547) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 130852890460196) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3228021) (lf 127556503011396) (lf 548871)) (node (lf 105014031999119) (lf 1143993478645350416) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 95669054717996) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266164902) (lf 1130511269615927332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 40133852274697) (lf 878288799225069596) (lf 1044936275599687736) (lf 40133852274697)) (node (lf 7181017131) (lf 9371720692151699734552) (lf 7181017131) (lf 7181017131)) (node (lf 119310502125765) (lf 105565196386356) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577880275) (lf 140754334285892) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 783720904101576748) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 7084333436405832597532) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 1130493675550572552) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249067233) (lf 6789140484234552836104) (lf 17249067233) (lf 17249067233))) (node (node (lf 1237015) (lf 954873077803057219) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 100066161770526) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 1107970730014720014) (lf 876645) (lf 876645)) (node (lf 3359031) (lf 101165002326036) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3383707) (lf 135254426697816) (lf 1335443)) (node (lf 29140078370853) (lf 7379562399781945344016) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 7822320301741961707564) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 828753601303609382) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379382255801213173892) (lf 10940022812) (lf 972886377069412422) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 100065759117336) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611397) (lf 7379562420672666271798) (lf 15906611397) (lf 15906611397)) (node (lf 1684411689229664310) (lf 138004547862608) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 79724190736521) (lf 878301994572759086) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447589) (lf 9371765730346996776988) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765570287955020955674) (lf 1130534357481406472) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3416479) (lf 7305793433487435923464) (lf 3416479) (lf 3416479))) (node (node (lf 819742003801809030) (lf 15033983072) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 2056381) (lf 9371954882630858309662) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 1130537656821645332) (lf 1892547) (lf 1892547)) (node (lf 3227973) (lf 90170020102166) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 810737552788455440) (lf 1153022670682914852) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 6715317487938654404632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 9371756733043346669614) (lf 1630279) (lf 1630279)) (node (lf 69826438324271) (lf 1130537658029604902) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321394720907) (lf 864780749256523806) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049810471) (lf 9371954879332323426328) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783495310) (lf 116561118134336) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577667257) (lf 1130537662727225452) (lf 16577667257) (lf 16577667257))) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 774706000279437342) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 882790748511567884) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 1153052355618258952) (lf 3162391) (lf 3162391))) (node (node (lf 119307280507029) (lf 7822104113566684741648) (lf 119307280507029) (lf 119307280507029)) (node (lf 532541) (lf 1144009971319816232) (lf 532541) (lf 532541)) (node (lf 6778560549) (lf 16845684774) (lf 6778560549) (lf 6778560549)) (node (lf 3211609) (lf 8560172038198548529174) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2617434119) (lf 107212584583192) (lf 8560118003799113007142) (lf 2617434119)) (node (lf 31338833174537) (lf 774702701744554008) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 9371846805035894243374) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718439) (lf 1130537659237564472) (lf 17114718439) (lf 17114718439))) (node (node (lf 6346382602072256233604) (lf 107214597963816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154452497) (lf 900805692213231644) (lf 3154452497) (lf 3154452497)) (node (lf 102762974726248130400632852) (lf 123159530176596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089211) (lf 7231799291609604079624) (lf 2089211) (lf 2089211))) (node (node (lf 86321931657349) (lf 1144014371850010678) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 8264916051025648255006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826975) (lf 10403037198) (lf 1826975) (lf 1826975)) (node (lf 3178789) (lf 17181032462) (lf 3178789) (lf 3178789))) (node (node (lf 1302683) (lf 6715326490739862650896) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 954873077803057192) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 15570526312) (lf 7986864231) (lf 7986864231)) (node (lf 3228003) (lf 101166210285606) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277175) (lf 118760544075846) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 7379472327789397770256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 98967589650476) (lf 1581121) (lf 1581121)) (node (lf 13282128667113555558440) (lf 1130522264732368932) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605864921497911300) (lf 878296495806578716) (lf 1153055657374416952) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 7379481339386699038744) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 7822320306140008218676) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564533) (lf 1130522267014070342) (lf 7852564533) (lf 7852564533))) (node (node (lf 6420178585566483398790) (lf 864785697394393132) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579221) (lf 1080959578549895196) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549287205720621080) (lf 1130504670667014152) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 17248952545) (lf 1153011673687425032) (lf 17248952545) (lf 17248952545))) (node (node (lf 10256632912558071889926) (lf 1008916280780783688) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953526453) (lf 105563719991326) (lf 12953526453) (lf 12953526453)) (node (lf 843843) (lf 16845537300) (lf 843843) (lf 843843)) (node (lf 3211577) (lf 118757188632596) (lf 3211577) (lf 3211577)))) (node (node (node (lf 872488965) (lf 100066497421366) (lf 17181769832) (lf 872488965)) (node (lf 99517413499013) (lf 7822320286348798918672) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 7315742765) (lf 891803996086911014) (lf 7315742765) (lf 7315742765))) (node (node (lf 900803498022609028) (lf 1008913529384468508) (lf 1044953867785797712) (lf 900803498022609028)) (node (lf 1062952877763674276) (lf 7822284261949826400280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15839494340) (lf 109963377180726) (lf 15839494340) (lf 15839494340)) (node (lf 17114783927) (lf 135250333057104) (lf 17114783927) (lf 17114783927))) (node (node (lf 9731948684) (lf 1008901984982138926) (lf 9731948684) (lf 9731948684)) (node (lf 134702859460757) (lf 1080969474154692636) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810587) (lf 698136016963354636) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 1153029265873731592) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301653) (lf 17046986878) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 864785690750451752) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 747682760361295894) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 6125057705276382412822) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 900809545336029200) (lf 8781532974780047196196) (lf 13221601413)) (node (lf 819750800901554310) (lf 8264843990133075312664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736542807803314182) (lf 8264961095818015064110) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140203907735787) (lf 882806692436803640) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537246859) (lf 1008895937332641822) (lf 10537246859) (lf 10537246859)) (node (lf 131404458746023) (lf 6420178592157042720796) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 123158187999296) (lf 1728595) (lf 1728595)) (node (lf 16443580633) (lf 1152998479547695112) (lf 16443580633) (lf 16443580633))) (node (node (lf 46731190542357) (lf 131953476263988) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 864777994169024542) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101304989) (lf 137998105182220) (lf 15101304989) (lf 15101304989)) (node (lf 3408153) (lf 129751768203276) (lf 3408153) (lf 3408153))) (node (node (lf 101715094446217) (lf 5829873768000938803216) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094009373) (lf 12080021544) (lf 4094009373) (lf 4094009373)) (node (lf 15638241445) (lf 13154607172) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 91270471270436) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 819744752580083736) (lf 140748629082150) (lf 10134560903)) (node (lf 2751766537) (lf 864774695634141208) (lf 2751766537) (lf 2751766537)) (node (lf 57729259986953) (lf 123156980039726) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192107241) (lf 138001863278660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81604190059559036492267526) (lf 109964249595944) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362444817) (lf 131951864643612) (lf 4362444817) (lf 4362444817)) (node (lf 121510599237781) (lf 1144046260975550548) (lf 121510599237781) (lf 121510599237781)) (node (lf 208914994659388) (lf 1153003977105915912) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 117108257235077) (lf 954868685058244672) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813353) (lf 7084333437505344225310) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457348688) (lf 1130494775464869902) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326245) (lf 7305649321597894688782) (lf 3326245) (lf 3326245))) (node (node (lf 10478020865789331144716) (lf 86871082516496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 1008922871206674472) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 15973179502) (lf 7986798631) (lf 7986798631)) (node (lf 3228009) (lf 129753513033766) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 14496235600) (lf 1335429)) (node (lf 319523) (lf 7084333429808762830864) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 7084369473998944649260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145191) (lf 1071946881670430756) (lf 16175145191) (lf 16175145191))) (node (node (lf 84122371432583) (lf 878300893853155356) (lf 1153030369411907652) (lf 84122371432583)) (node (lf 3020251149) (lf 1080959578281459736) (lf 3020251149) (lf 3020251149)) (node (lf 128106595131529) (lf 1080980470881746996) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662517) (lf 1071965573368102982) (lf 16443662517) (lf 16443662517))) (node (node (lf 44531361898509) (lf 13087637548) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 7822230220953321111580) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307448473) (lf 1130512367248523272) (lf 119311307448473) (lf 119311307448473)) (node (lf 1157564758318907584) (lf 8560036922513145774088) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 100615985504407) (lf 14227767363) (lf 100615985504407) (lf 100615985504407)) (node (lf 516157) (lf 109961766567966) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 1130494775867523092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522875) (lf 1153011674492731412) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 734173610343907344) (lf 6789149506826970382372) (lf 1409392645)) (node (lf 1026915284114751620) (lf 9371846788543219826704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 16107536428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507057873069) (lf 972868789379727398) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 1144021518205829148) (lf 140753461166160) (lf 11476770955)) (node (lf 1062952877763625100) (lf 9371810764144247308312) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 129757137633420) (lf 16107618358) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577896681) (lf 1130533263338471512) (lf 16577896681) (lf 16577896681))) (node (node (lf 1543675923) (lf 1144009971319988270) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 116558702215196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 10403020812) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 1153030365385375752) (lf 3195149) (lf 3195149))) (node (node (lf 31337759285257) (lf 131956429316192) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 1144008871808172072) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 1130512368188047382) (lf 7315726437) (lf 7315726437)) (node (lf 3293511) (lf 8781388851895389683734) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 1008895936393117712) (lf 8560181053094384680996) (lf 1105927)) (node (lf 8486322024707295297670) (lf 6346391613663047041048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777927) (lf 7822284274044454305838) (lf 15503777927) (lf 15503777927)) (node (lf 16175194343) (lf 101165472284728) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 1144021518340046878) (lf 9731940485) (lf 9731940485)) (node (lf 1071952929991475342) (lf 86871887822876) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089987672217763986) (lf 9371954901322555981888) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 17248886969) (lf 6051198663690790535176) (lf 17248886969) (lf 17248886969))) (node (node (lf 46732801187861) (lf 864791194952532022) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 1008893184392364062) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 1130531059214909452) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 140746884251660) (lf 3440925) (lf 3440925))) (node (node (lf 972861642219094152) (lf 7379400270195359711248) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 864791188308672552) (lf 12953559213) (lf 12953559213)) (node (lf 16443547845) (lf 16845946950) (lf 16443547845) (lf 16443547845)) (node (lf 3375457) (lf 11006509092) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208351879) (lf 10200834072) (lf 1153052357631524902) (lf 11208351879)) (node (lf 57727112224777) (lf 1008889885857480728) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 9371954891426951331886) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153054011731837160) (lf 1044942876092203076) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956875) (lf 548904) (lf 9731956875) (lf 9731956875)) (node (lf 1369129474045837328) (lf 7084324429206577840156) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 134704470204565) (lf 1144046261780856928) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884563509310) (lf 107761266884616) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772715033) (lf 8264925058224903012382) (lf 31339772715033) (lf 31339772715033)) (node (lf 141302345474265) (lf 85221681266702) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309863) (lf 1153012773601722382) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 783705503087001616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341855) (lf 1966120) (lf 8523341855) (lf 8523341855)) (node (lf 15638257863) (lf 2097179) (lf 15638257863) (lf 15638257863)) (node (lf 3244397) (lf 12348686392) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 108864805060676) (lf 548869)) (node (lf 10551960982613777399830) (lf 954842291477217296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 6641611587432091074604) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 828752501791981604) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122313) (lf 131952335323160) (lf 1153029269094957112) (lf 1122313)) (node (lf 1400875) (lf 94568200896536) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 100067638165556) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986913395) (lf 1130537660042870852) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671497359) (lf 139648916504616) (lf 10671497359) (lf 10671497359)) (node (lf 12282405043) (lf 9371720694350722990108) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 10402988040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445881521099197104318) (lf 134149546344456) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7822230218758660702340) (lf 1144019866924638272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511025036863824265240) (lf 98966650126366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140752589668568) (lf 1130533258372415502) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195187) (lf 675621313334919188) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1204363) (lf 3506557) (lf 129756868477016) (lf 1204363)) (node (lf 1400995) (lf 98965710602256) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 105564659515436) (lf 565315) (lf 565315)) (node (lf 16175145161) (lf 1130538757407031332) (lf 16175145161) (lf 16175145161))) (node (node (lf 110511187370117) (lf 900827138327379996) (lf 8707836088069808390212) (lf 110511187370117)) (node (lf 7315234829) (lf 8264952076524132401176) (lf 7315234829) (lf 7315234829)) (node (lf 8560262138234951729288) (lf 1080987067951611956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 134705544077493) (lf 138003205521488) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 44531361882121) (lf 1144021519279570988) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593222676) (lf 7084369465202851627036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1008925627771322520) (lf 1130531058946473992) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3285391) (lf 828737103596027912) (lf 3285391) (lf 3285391))) (node (node (lf 711652314142883974) (lf 1144030864524427348) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548467) (lf 16107421726) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 85222083919892) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 891794095449096212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 878296495001272336) (lf 9002758795676143108132) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 1144046256412147728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369674949) (lf 98967723868206) (lf 15369674949) (lf 15369674949)) (node (lf 15906676909) (lf 1071947981182058534) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957921293) (lf 878297595452440606) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154436111) (lf 16107372568) (lf 3154436111) (lf 3154436111)) (node (lf 14899789966) (lf 109964048269376) (lf 14899789966) (lf 14899789966)) (node (lf 17249001657) (lf 1071984265065775208) (lf 17249001657) (lf 17249001657))) (node (node (lf 12013723795) (lf 900827139937992756) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 16107405340) (lf 31339772796951) (lf 31339772796951)) (node (lf 794717) (lf 1130494775330652172) (lf 794717) (lf 794717)) (node (lf 3293455) (lf 1153040260990173192) (lf 3293455) (lf 3293455))) (node (node (lf 10330573028832560988180) (lf 684626310882066448) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575925) (lf 11677319208) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 11007123492) (lf 7315693605) (lf 7315693605)) (node (lf 3244369) (lf 7305739397988488773654) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543626759) (lf 1144021517400522768) (lf 9076843009546522525732) (lf 1543626759)) (node (lf 3825541159) (lf 86871619387416) (lf 3825541159) (lf 3825541159)) (node (lf 57729259987013) (lf 7822320302841473335342) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718443) (lf 1130531062167699512) (lf 17114718443) (lf 17114718443))) (node (node (lf 10537246853) (lf 98966985670696) (lf 10537246853) (lf 10537246853)) (node (lf 4362461229) (lf 810733698323644444) (lf 4362461229) (lf 4362461229)) (node (lf 64327135043605) (lf 16107765832) (lf 64327135043605) (lf 64327135043605)) (node (lf 1108019664322756792) (lf 8559955857719852957704) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 99516339626131) (lf 1008906383028650038) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 7379472335485979164702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114603743) (lf 1130538755796418572) (lf 17114603743) (lf 17114603743)) (node (lf 3440927) (lf 90169483231246) (lf 3440927) (lf 3440927))) (node (node (lf 237595) (lf 711647908646338576) (lf 237595) (lf 237595)) (node (lf 864795044384964764) (lf 12885426216) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7986815079) (lf 14496784472) (lf 7986815079) (lf 7986815079)) (node (lf 3539297) (lf 134151425392676) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3309941) (lf 134153572876356) (lf 155659)) (node (lf 855771350710796430) (lf 6420241635954756255760) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 8264925065921484406828) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 891802896575283236) (lf 1908841) (lf 1908841))) (node (node (lf 40134926082057) (lf 89620666974236) (lf 140749837041720) (lf 40134926082057)) (node (lf 11745468587) (lf 6641611576436974796824) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 8265006135112823734324) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224480056519836713138) (lf 108862053679174) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480967) (lf 878297596391964716) (lf 10671480967) (lf 10671480967)) (node (lf 16308953267) (lf 7822203199355556839452) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332377) (lf 747682759421771784) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067201) (lf 7969732104954111623176) (lf 17249067201) (lf 17249067201))) (node (node (lf 17044108140563) (lf 954873085252239432) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526455) (lf 8264961087021922041886) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 1130538755930636302) (lf 942181) (lf 942181)) (node (lf 3408183) (lf 107762072190996) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3408255) (lf 17181638744) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 7822284257551779889168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 109962706092076) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 1130504672680280102) (lf 16040943787) (lf 16040943787))) (node (node (lf 900799099506311300) (lf 10469531676) (lf 1044943972181082182) (lf 900799099506311300)) (node (lf 130304812884133) (lf 8264961083723387158552) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832672909) (lf 7822284278442500816950) (lf 14832672909) (lf 14832672909)) (node (lf 17114783987) (lf 130852286480464) (lf 17114783987) (lf 17114783987))) (node (node (lf 79724123619464) (lf 864786796906020910) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 7379562406379015110684) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 1130537656016338952) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 882780299124572168) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 1966243) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564851) (lf 1144046257351671838) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 10403102742) (lf 1892515) (lf 1892515)) (node (lf 3260741) (lf 101165136543766) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 878300893047848976) (lf 7305793448880598712356) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 7084252369413516525592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1468229558448218178) (lf 7379517380278345973806) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1648378493627318318) (lf 1107976778201088038) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 95117487743115) (lf 954852741804097566) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 1144046256949018648) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 8265096213702441074752) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248985321) (lf 1130538762373087342) (lf 17248985321) (lf 17248985321))) (node (node (lf 29139004465171) (lf 13087703092) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508503) (lf 783713199668396062) (lf 65424767508503) (lf 65424767508503)) (node (lf 761885) (lf 891797947766325260) (lf 761885) (lf 761885)) (node (lf 3211543) (lf 90169349013516) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462601) (lf 83572547584016) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 819754091852234792) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 12349300792) (lf 15906709733) (lf 15906709733)) (node (lf 3277145) (lf 1044917583902015510) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764917767) (lf 774708756306296856) (lf 1153022670817132582) (lf 4764917767)) (node (lf 57728185999399) (lf 783709901133512728) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453641) (lf 116559910174766) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 891820488761327684) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 105564055535656) (lf 1171471) (lf 1171471)) (node (lf 4362461201) (lf 954848888546983964) (lf 4362461201) (lf 4362461201)) (node (lf 119311307530437) (lf 16107864148) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056435) (lf 7305586267904576503816) (lf 2056435) (lf 2056435))) (node (node (lf 99516339658901) (lf 1144021519950659638) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 1080958479172468766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587295) (lf 16845488142) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 6125057700878335901710) (lf 3195173) (lf 3195173))) (node (node (lf 1269907) (lf 7084261372214724771856) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 13422362664) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 16846225512) (lf 7449927751) (lf 7449927751)) (node (lf 3260771) (lf 11140726822) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1106053) (lf 3342711) (lf 127556637229126) (lf 1106053)) (node (lf 8191210140077751713934) (lf 94567664025616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282128667113555558440) (lf 1044925283906158628) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605869319544422404) (lf 783715955829489692) (lf 891820483728162884) (lf 79791760605869319544422404)) (node (lf 15772016811) (lf 7822203197156533583896) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 109963242962996) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852433461) (lf 1044943975603830854) (lf 7852433461) (lf 7852433461))) (node (node (lf 1187857) (lf 878307491996762156) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 9371729701549977747484) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101272277) (lf 882790748243132424) (lf 15101272277) (lf 15101272277)) (node (lf 17248952513) (lf 6789149491433807593480) (lf 17248952513) (lf 17248952513))) (node (node (lf 87421443301523) (lf 131954818441288) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 8265006123018195828766) (lf 12416622745) (lf 12416622745)) (node (lf 876611) (lf 738675560972320788) (lf 876611) (lf 876611)) (node (lf 3277113) (lf 127553281785876) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409359877) (lf 734170311808974864) (lf 135255768875116) (lf 1409359877)) (node (lf 125906229502117) (lf 109960827043856) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910847266882) (lf 8265096202707324796972) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315693613) (lf 1130512369261789222) (lf 7315693613) (lf 7315693613))) (node (node (lf 1006739467) (lf 131952335355932) (lf 1108004263508508752) (lf 1006739467)) (node (lf 1062944631225090188) (lf 105563317338136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14765555852) (lf 116560447045686) (lf 14765555852) (lf 14765555852)) (node (lf 16577781943) (lf 138005219033168) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731948680) (lf 1008913530592428078) (lf 9731948680) (lf 9731948680)) (node (lf 134702322458773) (lf 9371810766343270563868) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 698139315498287116) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 891787498379329544) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346069) (lf 17046683715) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 900814488306286632) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 1130494776001740822) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 6789140491931134230550) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 954852740864573456) (lf 9076680879959936892964) (lf 11074183301)) (node (lf 1035927981531652258) (lf 1080949682676662296) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1468229558381068294) (lf 1080963977804431406) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16175194347) (lf 1130511270958104632) (lf 16175194347) (lf 16175194347))) (node (node (lf 11610988683) (lf 131952335372318) (lf 11610988683) (lf 11610988683)) (node (lf 131403384938639) (lf 6641539521041959993372) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 16107700288) (lf 16309199059) (lf 16309199059)) (node (lf 16443580601) (lf 78074452492296) (lf 16443580601) (lf 16443580601))) (node (node (lf 46732801155093) (lf 131954483036212) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 900806791724859422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810645) (lf 972862741059141644) (lf 1810645) (lf 1810645)) (node (lf 3424537) (lf 17181016076) (lf 3424537) (lf 3424537))) (node (node (lf 119307280490633) (lf 702640709391581200) (lf 119307280490633) (lf 119307280490633)) (node (lf 499757) (lf 1008905279020367912) (lf 499757) (lf 499757)) (node (lf 16443613413) (lf 16845930564) (lf 16443613413) (lf 16443613413)) (node (lf 3490139) (lf 101166076067876) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 864780748853870616) (lf 8560262118987189125158) (lf 11208302727)) (node (lf 7046766629) (lf 900803493189976088) (lf 7046766629) (lf 7046766629)) (node (lf 48933703852101) (lf 16107552814) (lf 48933703852101) (lf 48933703852101)) (node (lf 141303419363565) (lf 972885277557686299) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961448974183116652550) (lf 116559171977256) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362412049) (lf 1144000075715117084) (lf 4362412049) (lf 4362412049)) (node (lf 134704738771141) (lf 16107962464) (lf 134704738771141) (lf 134704738771141)) (node (lf 208914457788476) (lf 90169080578056) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 117110136316053) (lf 954870336271843392) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 7379481342685233922078) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401457315920) (lf 882790748645785614) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 8560027918612425900046) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020038606868) (lf 1080950781651435536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 131955623100456) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 16846274670) (lf 6912794663) (lf 6912794663)) (node (lf 3309929) (lf 130853024677926) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 15570108496) (lf 1597573)) (node (lf 352291) (lf 7379481334988652527632) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 7379517379178834346028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404873) (lf 1130534359360454692) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110510650499207) (lf 819744752848519196) (lf 972885277557784644) (lf 110510650499207)) (node (lf 7315234859) (lf 9371729699350954491928) (lf 7315234859) (lf 7315234859)) (node (lf 128107668906121) (lf 9371900851529957670964) (lf 128107668906121) (lf 128107668906121)) (node (lf 134706483601589) (lf 1130534361642156102) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1140973577) (lf 1008900885470511148) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864341) (lf 98966515908636) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564368537) (lf 85221278613512) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 9002758780282980319240) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834823) (lf 14228676692) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 116558836432926) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 1130504671472320532) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 828743700665794580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 878288798419763216) (lf 7231871364596804927524) (lf 2483134469)) (node (lf 1026919682161262724) (lf 116557896908816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14295834821) (lf 139649520484396) (lf 14295834821) (lf 14295834821)) (node (lf 15906726061) (lf 1130522264866586662) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476787339) (lf 89620801191966) (lf 140753863868496) (lf 11476787339)) (node (lf 1433647) (lf 109961363914776) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 139650191573046) (lf 14966907023) (lf 14966907023)) (node (lf 16577896665) (lf 1130534362850115672) (lf 16577896665) (lf 16577896665))) (node (node (lf 3422740499) (lf 1144021519413788718) (lf 3422740499) (lf 3422740499)) (node (lf 9002839869819446395028) (lf 8265096193911231774748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728667) (lf 16845471756) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 972852292208951304) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 1144037461594194016) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056363) (lf 810743593928343592) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 85222218137622) (lf 7852597349) (lf 7852597349)) (node (lf 3342663) (lf 9076536757075279380502) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 1008913528579162128) (lf 1153030367264423972) (lf 1006706695)) (node (lf 2751782949) (lf 6420178589958019465240) (lf 2751782949) (lf 2751782949)) (node (lf 1035937878814244998) (lf 105564793733166) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192058031) (lf 138001057972280) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293082253) (lf 94568939094056) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 8264852999531353325596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1144046259633373248) (lf 1744981) (lf 1744981)) (node (lf 17248755897) (lf 6789068426640514777096) (lf 17248755897) (lf 17248755897))) (node (node (lf 83418980840614172431630340) (lf 954863187500105782) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 1144001175226744862) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523620447) (lf 1071941932861472780) (lf 8523620447) (lf 8523620447)) (node (lf 3490077) (lf 1153040261258608652) (lf 3490077) (lf 3490077))) (node (node (lf 972878684850667668) (lf 7822122127965194256400) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559197) (lf 900819985864507432) (lf 12953559197) (lf 12953559197)) (node (lf 16443547813) (lf 655387) (lf 16443547813) (lf 16443547813)) (node (lf 3408225) (lf 118758262374436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 882806687403638840) (lf 13355835527)) (node (lf 3825541129) (lf 131951596208152) (lf 3825541129) (lf 3825541129)) (node (lf 48933166948361) (lf 1144046258425413678) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507124990184) (lf 1130531062973005892) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87420906365063) (lf 1597480) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 7379472334386467536924) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 698134917183275016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884026638398) (lf 108860778528776) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117110136283269) (lf 1008911880586788928) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542185) (lf 1080959578684112926) (lf 35737953542185) (lf 35737953542185)) (node (lf 1153045214564942040) (lf 137998239399950) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 140747018469390) (lf 3326247) (lf 3326247))) (node (node (lf 990895282651873428) (lf 810727101253877776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575607) (lf 17046683688) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 2097307) (lf 15638257831) (lf 15638257831)) (node (lf 3162479) (lf 118759604551736) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 90119) (lf 3178869) (lf 13153992772) (lf 90119)) (node (lf 10551960982613777399822) (lf 9664004112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 7084333445201925619756) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 1130504672546062372) (lf 16577781927) (lf 16577781927))) (node (node (lf 40133315338247) (lf 1144003925751349272) (lf 1153030368606601272) (lf 40133315338247)) (node (lf 3154485291) (lf 8264916047727113371672) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 8264961099116549947444) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852679219) (lf 1107993270875504708) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 139646432993320) (lf 11745239183) (lf 11745239183)) (node (lf 12148170899) (lf 6641611578635998052380) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 16845438984) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9408965512754617893054) (lf 17180983304) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7822230220957683957892) (lf 1144021520621748288) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 8264952079822667284510) (lf 106115288719541) (lf 106115288719541)) (node (lf 140752589652184) (lf 1071941932995690510) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277107) (lf 90169885884436) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335435) (lf 3539325) (lf 130856380121176) (lf 1335435)) (node (lf 1466531) (lf 7379517363785671557136) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 1080992019110461640) (lf 140748494503963) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110511187435657) (lf 954852741669879836) (lf 8781623064364780814404) (lf 110511187435657)) (node (lf 95119232770189) (lf 1080962876816392216) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 9371954894725486215220) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1103514964915290292) (lf 127553751547984) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5435957261) (lf 810743601377476654) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 7822239228152575868956) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 1130533257969762312) (lf 778333) (lf 778333)) (node (lf 3318163) (lf 8560117987306438590472) (lf 3318163) (lf 3318163))) (node (node (lf 819742003801809042) (lf 1144030866671910996) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1548459) (lf 139648580960286) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 137998642053140) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 8560181044298291658772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 783715955024183312) (lf 1153012775078117412) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 702645107438092312) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14295801989) (lf 8264952088618760306734) (lf 14295801989) (lf 14295801989)) (node (lf 1080994218402152620) (lf 1130534359494672422) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887652990688889487364) (lf 810737553727979550) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 139648178307096) (lf 7449468967) (lf 7449468967)) (node (lf 15973531790) (lf 1080973874617188416) (lf 15973531790) (lf 15973531790)) (node (lf 16577798361) (lf 1130534363923857512) (lf 16577798361) (lf 16577798361))) (node (node (lf 14161207443) (lf 954862087988478004) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508531) (lf 139648446742556) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321693) (lf 828747552983023628) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 1153049057083326472) (lf 3326223) (lf 3326223))) (node (node (lf 10330573028832560971784) (lf 7084234350616960499728) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575917) (lf 1008901980485435432) (lf 4362575917) (lf 4362575917)) (node (lf 7852564549) (lf 16845668388) (lf 7852564549) (lf 7852564549)) (node (lf 3260753) (lf 828744800177422358) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2617368583) (lf 734172511369134104) (lf 1153049058962374692) (lf 2617368583)) (node (lf 2751782921) (lf 8264852997332330070040) (lf 2751782921) (lf 2751782921)) (node (lf 40136939708425) (lf 109962840309806) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 1130533261190987832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988677) (lf 107214463729704) (lf 11610988677) (lf 11610988677)) (node (lf 3154485265) (lf 819740897712603164) (lf 3154485265) (lf 3154485265)) (node (lf 102762974726248130400632900) (lf 139651399532616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153056760108089528) (lf 9002677715489687502856) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 117108525670547) (lf 131953610481718) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 7822194193255813709854) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321375) (lf 698140415144149006) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 9530114062) (lf 3490079) (lf 3490079))) (node (node (lf 253979) (lf 6346391609265000529936) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 1008911876090232872) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 16846094424) (lf 7047274567) (lf 7047274567)) (node (lf 3162467) (lf 135250937036836) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548875) (lf 3211639) (lf 17181474884) (lf 548875)) (node (lf 999886538786652302) (lf 6641602564839673528336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 1080959579623637036) (lf 17114325151) (lf 17114325151)) (node (lf 1621353597059760200) (lf 1130512369127571492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79790579942186610048679940) (lf 107212853018652) (lf 1153040264211398712) (lf 79790579942186610048679940)) (node (lf 11611234443) (lf 6715398552731947221016) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 1080969475765305396) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007157) (lf 138001997496390) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 810742501865848876) (lf 11745222791) (lf 11745222791)) (node (lf 16308920467) (lf 95667980976156) (lf 16308920467) (lf 16308920467)) (node (lf 48933972287513) (lf 1130494775062216712) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304358904033) (lf 8560027915313891016712) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 30238650343447) (lf 13422362691) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 7379562407478526738462) (lf 12416639129) (lf 12416639129)) (node (lf 827459) (lf 698140415546802196) (lf 827459) (lf 827459)) (node (lf 3424567) (lf 108861583835156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 134155988795496) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 105562780467216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1080973873275011116) (lf 1630403) (lf 1630403)) (node (lf 1126030764565946538) (lf 882796796832153638) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 900803497552822404) (lf 13087506460) (lf 140750776565830) (lf 900803497552822404)) (node (lf 130303739076749) (lf 1080963976328036376) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906414733) (lf 105565330604086) (lf 15906414733) (lf 15906414733)) (node (lf 16577880247) (lf 138004682096720) (lf 16577880247) (lf 16577880247))) (node (node (lf 79724123619464) (lf 878307492130979886) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 7822284264148849655836) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 1130538755527983112) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 7969876220142187741192) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 1966147) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 783720896249823272) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 16845553686) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 118757322850326) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 819744752043212816) (lf 7969876235535350530084) (lf 10000375941)) (node (lf 100617059360903) (lf 7822122132363240767512) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468213065706651654) (lf 7822239238048180518958) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1648386740300103726) (lf 140748628738075) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 9731940491) (lf 10940039198) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971431) (lf 711654505716105244) (lf 131403384971431) (lf 131403384971431)) (node (lf 184723389874192) (lf 1080980471687053376) (lf 184723389874192) (lf 184723389874192)) (node (lf 17248985305) (lf 1130538762775740532) (lf 17248985305) (lf 17248985305))) (node (node (lf 46731190509587) (lf 1008905283517022260) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633258007) (lf 810734797835272222) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101305045) (lf 1130512367516958732) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 9395896332) (lf 3277079) (lf 3277079))) (node (node (lf 119307280507017) (lf 1080947483116503056) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074909) (lf 864790088797028392) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 16845832248) (lf 16443580645) (lf 16443580645)) (node (lf 3342681) (lf 140747555340310) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4765048839) (lf 783715955561054232) (lf 7969876236634862157862) (lf 4765048839)) (node (lf 57727112241161) (lf 810731499300388888) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 1080980470479093806) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718383) (lf 1130512371275055172) (lf 17114718383) (lf 17114718383))) (node (node (lf 25840603766799) (lf 107215269134376) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362444841) (lf 10469310492) (lf 4362444841) (lf 4362444841)) (node (lf 119311307530389) (lf 139652204838996) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056427) (lf 675614716265152520) (lf 2056427) (lf 2056427))) (node (node (lf 117108525703317) (lf 900825489529700416) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 9371720695450234617886) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 738675560569667598) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 6789140487533087719438) (lf 3227941) (lf 3227941))) (node (node (lf 1269899) (lf 7379409277394614468624) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 131954817695784) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 15838961772) (lf 7449927719) (lf 7449927719)) (node (lf 3178857) (lf 118758396592166) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 134153707094086) (lf 1138821)) (node (lf 1335331) (lf 9371720687753653223440) (lf 1335331) (lf 1335331)) (node (lf 141300197728441) (lf 1080962878158569516) (lf 141300197728441) (lf 141300197728441)) (node (lf 1621353597059530792) (lf 1130531060825522212) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 79791760605869320014209030) (lf 878297595318222876) (lf 7969885260326791331908) (lf 79791760605869320014209030)) (node (lf 8633859947400709554314) (lf 95667712540696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 116560312827956) (lf 128107668906181) (lf 128107668906181)) (node (lf 13724904574675183108148) (lf 1130531063107223622) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9346855575561) (lf 954870334929666092) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 6715425576528734748700) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709622493337) (lf 1130511267736879112) (lf 123709622493337) (lf 123709622493337)) (node (lf 17248821441) (lf 7305658325498614562824) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615582834835) (lf 1144024269602144328) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526425) (lf 9371810767442782191646) (lf 12953526425) (lf 12953526425)) (node (lf 942147) (lf 1130493676355878932) (lf 942147) (lf 942147)) (node (lf 3359035) (lf 134150351650836) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 878285499884830736) (lf 17181818990) (lf 2483101701)) (node (lf 810742502000967812) (lf 8265042144118633463824) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953868501719538221060) (lf 1080980470344876076) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639370194860933164) (lf 91269867634726) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 2885804043) (lf 131954482839580) (lf 140751984590928) (lf 2885804043)) (node (lf 1062952877763674252) (lf 8265006119719660945432) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15839297676) (lf 1080980471015964726) (lf 15839297676) (lf 15839297676)) (node (lf 1144050111280365750) (lf 17181139024) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 9731932296) (lf 131953073610798) (lf 9731932296) (lf 9731932296)) (node (lf 6936804533563976614036) (lf 109961632350236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 1130484879725854732) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 7969885227341442498568) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301641) (lf 17047249022) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 11543085096) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 882790749182656534) (lf 1990819) (lf 1990819)) (node (lf 3227975) (lf 7231862349700968775702) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 10939924496) (lf 1153029267752779812) (lf 13221666949)) (node (lf 1035923583015338118) (lf 9371648634557661675544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794375) (lf 9371765740242601426990) (lf 15503794375) (lf 15503794375)) (node (lf 132507192090799) (lf 891813891691561016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321394720901) (lf 131954482855966) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780147877691534) (lf 7084261378811794538524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 139650862661696) (lf 14295916691) (lf 14295916691)) (node (lf 16443449529) (lf 1152999579059339272) (lf 16443449529) (lf 16443449529))) (node (node (lf 29139004465157) (lf 1144013272338382900) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 954849988058611742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803997) (lf 1130522263121756172) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 7231862344203410636812) (lf 3375389) (lf 3375389))) (node (node (lf 119309428007049) (lf 6346382602065745772560) (lf 119309428007049) (lf 119309428007049)) (node (lf 499741) (lf 131953475354664) (lf 499741) (lf 499741)) (node (lf 15906676933) (lf 13288128539) (lf 15906676933) (lf 15906676933)) (node (lf 3539291) (lf 107763145932836) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355786375) (lf 900809545872900120) (lf 1153040263003439142) (lf 13355786375)) (node (lf 31338833158153) (lf 954846689523728408) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 139649654702126) (lf 57729796874309) (lf 57729796874309)) (node (lf 141303419363561) (lf 972885282054144068) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87420906365067) (lf 116561319460904) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369129474180087848) (lf 6420241642551826022428) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 119311307415701) (lf 139653010145376) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711431637323710524) (lf 91268592222216) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 99516339626117) (lf 12885426211) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558569) (lf 7822203200455068467230) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401323098192) (lf 891797947900542990) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227943) (lf 9002749776382260445198) (lf 3227943) (lf 3227943))) (node (node (lf 10478164998020038606860) (lf 9371657637358869921808) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 1144030862041055272) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 16510050422) (lf 16040927463) (lf 16040927463)) (node (lf 3342697) (lf 17181229094) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 16375513168) (lf 1204359)) (node (lf 417827) (lf 95667175669776) (lf 417827) (lf 417827)) (node (lf 140750441922748) (lf 100067101294636) (lf 140750441922748) (lf 140750441922748)) (node (lf 16175145189) (lf 1098968479434702884) (lf 16175145189) (lf 16175145189))) (node (node (lf 110511187370119) (lf 878301993364799516) (lf 1044942872669454404) (lf 110511187370119)) (node (lf 59926403964941) (lf 6715425574329711493144) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296258756) (lf 123157382692916) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443547861) (lf 1130537660177088582) (lf 16443547861) (lf 16443547861))) (node (node (lf 44531361898505) (lf 1008913530458210348) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 8264952078723155656732) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 137997836746760) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 1153012773199069192) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 1008922875703066708) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 1080980469405351966) (lf 516123) (lf 516123)) (node (lf 1925349) (lf 882790749048438804) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 7305793440084505690132) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 89619861667856) (lf 7969741127546529169444) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 123154966773776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576645) (lf 1080987067414741036) (lf 15369576645) (lf 15369576645)) (node (lf 16175177957) (lf 1044926383417786406) (lf 16175177957) (lf 16175177957))) (node (node (lf 765696608578928779) (lf 774708756708950046) (lf 1153052360986968152) (lf 765696608578928779)) (node (lf 3154468903) (lf 116558433779736) (lf 3154468903) (lf 3154468903)) (node (lf 16040648847) (lf 1080987068085829686) (lf 16040648847) (lf 16040648847)) (node (lf 16577896633) (lf 1130537661385048152) (lf 16577896633) (lf 16577896633))) (node (node (lf 10134659219) (lf 819754099167117364) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1080980469271134236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126021967398977690) (lf 738675560435449868) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3162383) (lf 1044909887320621064) (lf 3162383) (lf 3162383))) (node (node (lf 48932092846101) (lf 139654084190334) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056347) (lf 819750793317302312) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 137998776270870) (lf 7047258181) (lf 7047258181)) (node (lf 3457353) (lf 1153011674626949142) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1543577607) (lf 131952335257616) (lf 8560262117887677497380) (lf 1543577607)) (node (lf 31338833174565) (lf 7084261376612771282968) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 8265006131814288850990) (lf 1646665) (lf 1646665)) (node (lf 17114734831) (lf 972878684984377400) (lf 17114734831) (lf 17114734831))) (node (node (lf 10537279629) (lf 107213926793256) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664227982) (lf 1080950782456741916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 116561655005256) (lf 64327403610181) (lf 64327403610181)) (node (lf 15638143161) (lf 7231790284410349322248) (lf 15638143161) (lf 15638143161))) (node (node (lf 86321931657363) (lf 12215148598) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 6420241643651337650206) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338079) (lf 1130534357749841932) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 6051198666989325418510) (lf 3522845) (lf 3522845))) (node (node (lf 7969822186296669536392) (lf 85771570872336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685058221) (lf 12214255656) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 1269840) (lf 15369543845) (lf 15369543845)) (node (lf 3473761) (lf 127554355527716) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 7969876246530466807864) (lf 11208417415)) (node (lf 7046897705) (lf 1143997876691861528) (lf 7046897705) (lf 7046897705)) (node (lf 57729259970569) (lf 7084369478396991160372) (lf 57729259970569) (lf 57729259970569)) (node (lf 140753663541484) (lf 1130533261996294212) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 96216999387271) (lf 123156241842216) (lf 96216999387271) (lf 96216999387271)) (node (lf 3557187603) (lf 94568469331996) (lf 3557187603) (lf 3557187603)) (node (lf 8117540287063797563540) (lf 1130480481410842632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445881521099734106334) (lf 9127460872) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6641530511650192507012) (lf 1008913531800387648) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 9371729702649489375262) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709958095064) (lf 972862741193359374) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178801) (lf 1153040261392826382) (lf 3178801) (lf 3178801))) (node (node (lf 990895282651873420) (lf 819734300642836496) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 131956428505128) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 2097403) (lf 16577847527) (lf 16577847527)) (node (lf 3211631) (lf 127555697705016) (lf 3211631) (lf 3211631)))))))
set_option maxRecDepth 524288 in
private def p29494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16248be521b891a189a90cc79d1029485e40d87e90b351ebe11182588e4f1c9c3d75215800603d2909c7b52335468e10d8061013317cc8d14097812e000404c521186be0962902c42d2409483e2fa917ca41b1d643b1520b852a0f02904c4bf026946268c487a8a40b015c9025207843617d4125513d8bfa44f2902c4970891465610d81b70692465404b5203858a0922900c79d0f7a466a8ffc42708a547f61888384a3f7103c2b691528fef1fdc3be474f86920c748b0874ea3f313dc0c051f78fb21dea8f9c7bb23e6183a2d7c5af0ce147d68f88614a3e71f643fa51f1a2e21fba8f7c2c7049147b621285c709be10ea40fc42f091e207a8f5c4e10875176e2ed84f522e9435621690d48fef1e743fb861088a717c422951c3a386018c3fa80950e6f1f6439b51e9839e479e03980ae86d7181403b845c86d30da41d6836a80830864020474f84361d3a8f2c21b069609b412591810c2d1d0e4088742a3c716d42d4845ca3c3006400a81a2a3bf00540d2474f8bd201ac125434190021d3a19ec341074a0cf28eec1e70aba0fec37d90c70409444e0419112a3b705bc2ab8500a3b3158c2c1511d8ad2197c37f4c11881a44720d5c3cb07aa30420d3c1ab003e069a89dc6b32275475e8eb91d91fbe09dc7ff51d984f60a0c7ea51d79e063be413c8ef4a3ab40e47f4831f1f31474e76c8f05063e3bd28e8c22100a208da8e7c38106e60df455451cda39a3e4c7fe81b31f5d47368e68f8b03723e0a8e6c1bf036a3eb28e5c13f02fd46ce28f91b2a393147c8e3c7130b09471601280d321b9470e2f38614a383177c11f44f189e214fa8dfc0b901d546f6084802ea377192426151b9885a177c11f816501a600ba8dbc40506c546d609f81a48b3f16742cf8670a3671c5c2c251b18a6e1312108c1eb22be08428d7c79d0fed46b62eb91068e3f01bc30a871f0fdd46ae05c8112a1d707ac875853e84b7088c303825a8b0f14b426142118ad608422c2c5870a5a16123cdc3a10f4e1e6a3c7c8170f1d084e205821283ff07a40ff51a98ace15fa8d3c4d50d19202640d8808a34b0894147802ea2fb018c8be51a38696092a8d0c3ff0831467e08081348f671cc438fc71f0f6611428cec0210b71466e2fa8451884e11428ccc305078145460e79150a32f088c30185b8a32b092c8c9d0d30e6146460a384daa31f158c262518d8c0601d412b518b81261db63b6918990361cca8c3c7f30f0720443c151858c26460e1249181a1a61fba8bfc8190efd45f6213845101261ecc40c8730a2f712142358d1aa2f30a3416b4dab9cd60c646d5517780e21312273c4e710461f2640b87c8a2eb10b424c881f809a1122345c5b90dda1a2c29f472b903e1cac3ee8570a2e70f2420a46f187961bc221cc42508711136213844ca2e320643d9516fa2de3fc412e8fdea2df09d41348fd2a2db14cc25a516b86962f72117c219045d45a613e89c4a2cf01c403b84c4a2cb10942df84770871458e2b1857e80830c642e08041046145861c2877510321e4205ec28d017a044a8afc13f030145762b6840f0e09435e20390d6a2b7155421e84b4a2b3079c1f9818f0409455e3128682a2ab1f843f187a2a2a707ac108442388061c120c4c1e50ae2138c0fa4183830600640c444218442012c2ee832f047902ce21183a3084102c605980150161454603980b0a29f1bac35687030a6a1a328a6c57322971bf48a4c8290fb51d5640b8754a28f103438351458bc6185a8a1c5c1045d45061118256a27b088c89e513f8446182412b513d86ba096289dc4090e0144e611185fd04ad44de18683c0a26b155425c51338d461b92898c30506c91f3602b81848e4b1c943e685128e0f1bac383479590021e52129c22304a53626216822100b200ba406c5550a7d1ff640c87fc8e4f1c9c4064d879b12361c29f512f8fb21eba892c81b0ed91dce1b88a6e8e531ca43b940bf83de02fa3b4c8010f991cbe3b485730e5e1f923b0d1250ec144b632482dca257088c12d512982220b72893c3e303f9449641587da82f305e40b3802e82e7058c0b9802ea2470a3416e41fd8aae07f2890c55509fd447e25f9010842715ac0f58111042544360f4910ca23b1bac2b4866f0e09446e111860904b544661ee841e8e7b204439e47ad82ba1eb43a4c8010e911fee40887faa22f154425a511590361ea2889c60904b144463ac87dca21f43343ee510d8ab20f740ff510b8f5e1f643b847cb8f52206c3e5475d8ab21d72380c6eb0e0144263d4881b0fe1441e3158646a20b1e2440b8822a2070a3416c51018e5a209287fc0c10c6243c287ec17d088e141a87dc829103943e61ed8418a1ef0e4486250f581ca07fa879c225044e0f02878c28d056d43be8708414a1db1e843acc8210eb143ae0a38210a1d310c429f50e7860a439614683df0781438e0f2854d03e9438686687a0a1bf0f840b690c0a1bb07fc0fd83e10309436e2a686f2a1b305d40f150d783d6066c10850d58bb61122869c8190ee91e9639787a48fcf1c7c3f3859aa1a304fc01750cf83d6084a866c821103d432e3cf90c990561d82863c82f0ecf1f8c3b34829905620a2862c3d90831430e1ef82b28ebb07a407483e303fd1cb6396875c83fb07a40b781fca18307a40fe457783ca151c1e481f48aeb079c2af83ed0409149e2bb85270ae9) (ReplayFast.packedGroup 6 0x46c93d9283826628d2900cfd31faa48041a48faaa40348041368fdea40348047ec52818bae12e293fc6d11fd149f603b8818a4f7013427d85d10892147493d807723ca3f6a93dc04d026602b227dcfdb09f601dc8f544fb9fb613ec8f552799c1a383c29f52778682004a27dc04d05763f6c22e836b0b3a112427d81d7192513ee28e81dd09f61b92107c56b041d48ce919843885770aec93c4f738b9a113633986268577113415d804724ee3f6a226c073089a206415d8049009a00647ed904d039e06940d48407219e14d429685670a4a1b4c2824f719ee611847b8527980e60aec00c882aa4ef028451a811b9eca046c7a6444d85760064039882b00e607340e7844d1fa944263bb824c9eb344249394f579eb211dc7ab5051890211d4828527580ce0b142f48248a4e716fc30952718c021172937cf7508d63dca81ecf7508ee3dc22e7d04108ee40f215dc5cf00e60aec7ea505b80ce1faa649cfdf09023f722e7c0731fb602bc8f481c9089a2064263921923ca48c42fb85cf0c4e19dc7f445cf9f0e3f741b785d10b9e3f5c27f833d1fca138418e8c92889b3f747ed8fdf0902416c7ec827f0899416e7ef848120b5470e03491c2a28b45148cd444d8bce185c3f791710899416e935881b1eca3f7c7e9905b1fcd492e09f882aa46314d42625203880a0d928f5cfdf08d63f628f2cfdd08d23f62065c0cb005d470e8cd85f5058a45128dcc567219d46563858584a30b154c0fd50598aa2160a410c82120b211ac82f51458f7a1df4124514384fe099482050fd8c064502826d04d20b21184827504d88ea11a482650f58e2a02ca86ec56b081e433a3a4c7490025416e0338816905706940d484070ad6433a410c48108d2416a40dc60908b920662fd845c8313151c0c447cf836a1f3a40bc5e923c9204e23991c2902309ac8ca4805844246e2400c1e921b91fb62f491848fd717a48a240998bd202623f1c05d24951f86030920288a701bc22947d980de48c210cc21922851f5e2aa90fc83eb07940fa420783ce081a3eac55921e908b610c822c8463086411841f783ca07da0f9c1e503e510d62128434886f109421b420983ce0822102c1e70409093610d824c848b086c122424984360922123c21b048d115621384548f4f11ec8f5475f8f4e1d7a3c3c7e30f0d1e763f187e08e8f1e743a347398f3a1ce23ddc7d90f751d163ec87448f7f20143df4789902e1e223c2c8210f090e8641083a08f3320ac3cc478b90561e2a391c8010e451f4e40088128f8b20443e2430390360c0a39dc81b0e751c7640c871c8b371fb42cd47d18fd6166a295c7d70a551e663e8852a8f0f1f5429547858fa614aa1d0c79907410c0e3c283028e471e1c18140138e46004a390c72100251c7638e8012a2ff07a48bf526d8aa646a28f1c08123c5481e037920686d710bc1b551c1844247028c6c2232319469e37691a6a32310c48c8511d8dd644728cdc06f2335010613c8040a1f30ffc87c44238dd6108a0a4c1ed02911a36376868c852f089414b46ff8dd61bfa381c6eb0e051c16375870484ab088c12a41f983d207e20fdc1e903f508060f48200847f088411f423d844208f211cc221047108ee110823a8c5f1bbc317445d885e117226dc43109b508de1108236841f07ac107421583d60852106c1eb0419436e1eb90daa28f15a48a3526b8c0a1ffa89ec07f22794576375915ca237020c88d5269876a0ebc1b24257805e16ac12b5267832a00ba932c0f7005d498e2c5864ca4c301cc15dc1cd015d092e2f4821b2302092a15ac2b5074e0aea92fc6630cf949760a581dca3d7010c8f5518584d2461292dc1070265486629684c4a1cf101487342d3809a02ba12cc0750446463430182cf05a609628c1c07524211df63ce877c84b309641acc35907814516134821b228a0b1c8c1518584360b1c8c2474f84da1d3a3a8c6ab24321d4204cc26d013246068c08614a4b31fd4307511384460e3c889525784460d7c3038254a4ab15ac26151c58ab24712908c223242147ae21285bf23d513e62b4853e89e313e4278443b884a10ea3d9c5e70f65045e08b8092a4a7179c228524d84464932928c035037a0252927c10b005d47be10d91eea49b0d74889524b8bd2480a924c5bf0bc6184a908c607242146be39c91af0c25491e8d78738a28f19bc8a35189a3120252922c13b036a064a909c1d32425490e8c9808ea443020491044ef89de14fa920c4bd0a7d1ffe217808108b91fa6326859b0ffe206c3f4523f8aaa1402006c00d01e945361f788158aba4532008c5eb0c521aac407881510361e743f487510b3600440c9523d8b8e139434b473f90321cfa91dc77505f148e60ea9212a40b174490252378e1e15942c1520589ee48123cbc82b0f2e0e8291ac4030e22107a901c21b04ce480a919c58908a1113e213844ea4630d24903520180de4804903522f8446444a283c1c9015d140e281852f0a0d47de03791f6a40348043be522d87b60ac23e7c13b09c2064c28987510f3a1f3a909c049015d11262168448a2ff155c0fd47a98f52206c03792128eeb45fc3ba474b90321d2a8fbd1ff23ee026610d8098a45718a431b52218bf610bc91052298b56489e2d6802e88a7109c1a88453240e47de8fb87baa44b12b429f5223885e17e4910c49108b9487e35685b8a43b)) (q (ReplayFast.packedGroup 6 0x49962e09108a497024c7ecc7371fb146be2f38473006e17048d74fe38b82178c7f19108822f00cc02e8116a48b122c40d523380b211228d7d1af01253eee2e58fbaa3df17bc8f752018ba647d6196823c8ca30c6c8fa464f8c9e164432851f58b9208c28f9c5cb087147ae2f68033024a45f28f2c30506cd46368c9824885570cac155518788d6184a884c03d054208ba832c043063208c2831c5dd04793dbe7b787f0a0b70c142028366a0ab0be48c38616a0a7167411d505187be43c281ec0e1096d3f9e2e9823a9fc744943f886129fb31fd430b4fbd808a172c7dd83190f621ca41184fbb89c210ea7dbc6a30a053ed687d86fc85570aac11b4fb38bfa174c7bcc7af228208f4873823a9eef177c11e47b98bbe08ea392c7250f713dc602582369edf44941184f6d809a126c0564f6582da3d8e1f0855921813d7e30987f1222a10e27acc5e924e53d5e2f4826f049121ee2fa806f058e45123e2c609020e45023e1c6430cf91eae2c384b48f4f179c235874388a229bc3db4619827e49948da460f85aa43f2279cf59007d13be27984ee8007000c7b246078ae21e143ee45f1899e1f0c3e0911522e248ca2c6c6072281162e01d813b036a491443d887f24ed10d614a85b8827314d42644099829200ba001c13900d2186404c8003086a460c22f8fdd1fce127424c85f11fbe3f5c22885bf23e5134629c84c4886b000c09c80690132117c7ea8fdd093a12647ef8fd704fe10d2001c00302423f6a001c0990c3204e4225850909a210cc24f80750bfa1ebc1a19141057a117c7f480030d823f9a001c0690be247fc3da87b70f7244543a187d301ea1aac001858d0871134626880991fae126c7ef44d1827201a404c845f0bce11448b887ef09a2026422f85e70c1e16f493f8fe489a301a42f3845122e21fbc30b827f1fa90a5e2f1858a827304e47b18fd8817718b405d8296827304e47af8fd882733f647ed81210c32026422f848f1eae04e426887c50fe6185c13f8fd70b7e183c2f28fd523063f9a09cc48f0c1201d49179141080a0d0c2178121044615bc7eb8fe9027219bc3318bfb04fe3f541c6871a827316fc15e845f0f563f8c16e80470bc60a4c307802f0fe21fbc09c91150e7e1d2c3d38f8724963eac03280f5000610ec28681929eaf186403a860901323f6c9179141014e04847ab8663141209fc1c78fd49ec702642498fdc8b171f043e287fd0fe619342c5860e8f57117c7ec848f1fae3d343d5803e9ebf026424a8fde9eaf117c7ec848f1fc63f5c2f185bf0c1e324e3f98a6f8f8a133a3ecc401083d186630c8f648f971a8c27e46199fa63f6c09087cb0132117c30c849d09363f5c7ee806923360b143db874301ea000c3da911523da470c1328fd50daa3f923e5cfd301321f2c30cc09908be45bc30c8fde8f571eac26747cb892a3f623ddc7590aed1df61d381fe86630cc427e4619a4ea434c30c47218fde11568b8919a886b179c22885bf23e90b4e3e584348577154425941d589ca337a04cc1d500ea026422a424d82d2052201fc03f22c907567b28fd305a6026415d81d51f56466c3de877d0bea01a455e820f0b9e0d0c12645c78b8e10ea126c2c504990b4e169927d1fb1173e5cd818f19650b4e0ea8fb2859b0b1412441d581323f6c16681d51eda01d440d82d31ee1075616681d501323f6c2e786df059a3f6c04c81d505763d8c2e7927d1ee248147af85db1eee3dbc19e81b3063a099453745cfa4de324c81e42cd81320b3403a8455815e011c09980b086d71c8407a42cd86d6075436f8fd5059a0aec7ec8fd31f5609942fa80650fb21dec3dd845486d747ac166c09905763f6c03b836b103249c422e85e11ef2019405780b1009a011c08a85cf1eae02d47da82cd1f6e03d41a8874322113ede832847720a93ed6831847720a53de61698fb699270134410c077015d07567ed81d523c91fae869824483ab01dc40c8c92813320840eb81d50fd6026415d8f790da60cf47c38fe5192a0c747ea4f7983ae3de403a8fd5098e180c7ef91410cc64a127bcc1d7240120867b28fb50fd6026415d8f7901363eec2fe91411042131a7ddc0990fd63ed47dd81d31fba48648288cdf0daa3e1c2718fe49f772fb47e982651fa93ed67da80990fd6131c410918c9f7309fc7ef4fb581323ece8b78bec9ef3131c1078a35173603bc63388218cc633923f5c2bb01323de403b92711036206441080651fbe3f4c3f58fe290433ee47d9905b1f7502667ed80991f7913ee03a80ac81333f6c7da809903aa479204cc4fb1042026402385d10a3a11228f5d1eb1fb5450e11186030f5e00bc185814890433ed404c804705763f6c0ee88210ba211242aa9051a4621b542804fb58132011c7ed8077103211742ce84490a3a324a7bad143209209a481d411b8ab207ea04ccfdb24f6046c15d81d71f7a026490c84b4813301dc1b5881910360da404c8f631ede3dd47da8f6c81330da404c8fd51fbe3ed47e94fbd9f7a3f642308fd69f7b01dc40c8fd708ee3f7a390c7430e413ede7dc84771f6d046e7ed811b24f6414494147ab8f8a1eaa7dac34904da2f7204ccfb91f6a3edc7de8fb30b7e019c04c5051a09a01dc40c9051209e11dc82f4f799ec601dc1b5881b1ef23db41a88cb3071e0da230cc7ef0c2f18642c48616a50b09fc5f7527b9fb6) (ReplayFast.packedGroup 6 0x1f8468c53ad80c2099c091803303da07bc16391ef0eee1dec3c1873705f2024c15084791c2a362473d53ab825a27ea731c27d1cc54e8e01980391a954e162708724a4cb09cc13e8e049b8700dc0198d3e9a3312fc6c04d01a70a370c0f681ef1a2a36249d18cfd1a123474150803d04ea4994235876f1a321cf425f93831a014e8e6e1938508be121423992711d194e166e181ed03de4e146c48d159a2a11fc2428e709a2b347423b8d14a70b370c0f781eb270a33f46948d091a3a0a8413a9265024e1dbc3c1936f05f2340415e9393826e044a9c2c487050211fc242847326f239c47518d511d5a3f6c74682a124ca1dbc3c182f9058e491471b4dc39a0a0a049b393791b8635449d18d3f006e4e4c39aca6f0e69370e29981ef03da4e946e1528da71a36da6e1cd0526f24e149468dc31b894ea616a8e00a51b0a0429c85330a7a49e49468fe300c2017474d8e330c1e35da9d3c1ed0a6607bc9d2cd890969370e1409265251a3f8c3b8805d00be1cdc94581af271a370c25f8d66a7274e4c04981af00be4e9a9d1c281274610bc0f681ef044217646c4802f1a9600c402a8d35274a4e4c04781af274f4e3469c53a58e661cdc88a87f50b8e49249398d611aba17942f4862b1ac6350c3449196a74707b40f78d4d2746179c0318d891a9600e49b9d37324e54e160199384a74734fc6a691af80c646ba9d0c09300c637629cfc53909854e7603787eca73712fc098539984ea49929cbc2750c2d4e563f88616a727025c94581291aa14e463159196a71f10b421784a4866307b40f485330a7a0604198817ea71b07b40f581a48c2b179430a538b84660ac204ac26b03820252914c1ed03de48a29c4c5390bee17ec261538786320d2c5e641d183da0ec41db81eb034a06b40e88364a70b0a049ac408f80be06c40475383816a04640635381890a12fc74a4e898d9a3a229bfc73b018d387e71486cd1c3d4df634d833aa6f744943c053798252048c6a8537786ba47826d8c1ed03d606bc0dd81b11c0a36c41ae81a2a6eb015c6ca5373a48e024a9b8c55f26694dbe164811905f14db616385ef00c20be43ba824884af088c12b4d879b0e0b241628e449b0f14e4299853d1ae20b1c6c3536b9c5e0b146ba5369885e13129b1c1ed03de4d8a9b3c53309714d968c98092a6c708ec11085a3005d4d861f68414a6bf4d6c24d935da6ba09741398d0ca6bb38041338d08a6b74d6c13a82691c014d6e70a825d1c7d4d662f3917ca6af44943f886108e4b1c948ff535582f605bc1cc463f8c7218fc2dc53538bae175427e53518a8a43bc37a534f8dde14fa9a6c22504460b5a9a5c54725553ede0be8fb6a693110425453478aba07942a38784a68b10b425953438aba335a9a0c4070336083299fc4070342083299ec54721594cee2a390ad222215c299cc547215a44442b9533781ca080299ac20726671d842b85331905243241fd931b040e192407684caa15b0f4c06281f6972f15742af8b969e7f427c79f846721594cbe3598409265b15a438142df82da0cf216dc2df075e0b6a995c16f22fd4c5e1f09316a64f041c33182dc8e1f1c3c3309326a65305bc27f5327881a1c12992c55321bd4c8e06f81faa60f0e5c983532180f6094a98fd22f098d4c76935881b06c913ae2758822a6370fec2b086fca63305840b8802ea62f05b40fc53158bb208ea962c14b25894c4e1ff90f68b5f16a42d753118aa6458a987c0ed22594c362a991d8a6170e4c20e42398bb208e2882c71525610c8e8828322a46f154491b53098e1a3042983c3dd0839443606f910ca60b154c97b53038e12198489d53018cc6041c26452ff85de2d52275c7c909d546de12791b6a5fb190431d85b8a5f71a3c86d52f987de1bea97bc71323b14bd629091c6a5e7153c978c51522c54ade38a92b6a5df0f4434a86f2a59f0f8c06e81f902be05ac04d91a5259d4bb632f867ea5d3036497452eb851a041c337840d05b94ba6066802ea5cf03ec05f52e5896a4b8e2eb8448a5c31aa40c58368a5bf05d428052dd8f1e1d9296dc60304a94b6641486fca5af15942bf52d589ae0522969c24f01fe0b5a968c39708314b3e06e81f9056e0ac40b592cd8bb208f2965c3d70a9a18c437a52c982da0cea963c3db25454b16347833a86ab090c1aa52c38e2a4b061cb80b2a57f052c19e52bd82ea0cea95dc07b005d4ace2a992b2a573190c07082b6a56f0e4c05952b588061c3420f52b38e324762958c3fd071a107294fc40b253d4abe1fd86fb255b431c10352ab82a207d2954c33f254f0ed415952a582f64302951c3ff083d4a861ff82dc8b0314542c0529f820646e22c0c54f0b014a7608182dca53703740ff529987fa0e1c8624fc180aa08da78bc18b0d520d9a774cfc11e2e01bc0368ee89e2f3f0478b806b1dd93f0602f806100c63f0294bc1c923694a461389290a4fb125493e529580ba04740475293837641943b68096a5230114328910b23d9434603c90d0a2134424091918aa51f1624124528d806e048c8c59264a517048c04b52898bd217043095189a31247b22e3c4e50b8d183e03d860ea50f014411d52858bba08e2941c4850c2d49fe2fb8626a437174490d52338bbe48ca2e4c2730b920c7c047876d0461480602a9200a4f7177c02c8f78a4ef450487387aea4df01542ee83350479))) (q (q (ReplayFast.packedGroup 6 0x38ec7178d9909c206d455f520f8dbe0cea079c0f30e61464e13382c5036e0d2494a919304891ea63d491f2a3ff07b40f78223010600ba8fcc5cb008a462e8c5822e8e3b0a0c0db80968437146425340f384361cfc8698249048a03cc2c981910e3946ee2b08206a33711b49c0513f8b7609bc3094d159a2a4dcc738513d9d5a47bc71b512f8a9a0f5c37a4e5184ce3942884d0cb08293a46041913e9cf737ac1348dc89caf07b40f491f89c57099c1408e3e9c470b144fd4e0da7324dec17c4df384fa38aa6dcc46d23d5352e01080230bee4e6a3a4c2c7247647ba226c5f7089905763a4815c9a7f00fc69d8119024635ac0388d049a3334fc68c846508f63a4269fce6d1cf611bc73b4d199a323a52699c5a30b4a00ba694c2c511c134662318eb88f7b11ac23b8e6c845b4da4017403f8a6608b401f82231c191d1621784c2892b37141388dcc807f08b49b383bb07624e9c3de803f05b24e7c217874526b617349c484950c4e19e46fe474583da07bc3a288e1005d1d162998d4a807f00fc69487448f7b00fc69483a907764e9c1588ddf045a1ef469f87708f7b4d6c3a287bd1a3238041638e1a9a330a8468c8d331c7e38bc72284771fc534ce1638e811d8a11dc2f484f28f7b350c1638d5c8ee337241638df28e8b12fc6ec403f87520eec9d382b11bbe08b49b38d330e8a361c3de935b0ef60a8444a93990ee244bc68c803f26d534660268d18912b36041628e3e8ef738041628d6e8e8b377c699812707620eec16b83a9274e0ac49b381e90a72388c2d285b31216225415080c31c0235bc03384c901ea1d143bd8db91c024d6c93a8e149c4708b42998e0d896a36860f681ef085a01340174d339a5208b40f6853303de35342178d33005e352e02684b49a67377c1d883bb05ae350c6998121058a04cc4234d2988960ea41dd93a70562377c11693670a6634a49cf8d3f096a4d6c0268dc50542346269fd3670c560ea41dd93a7056217346dc4d29889614e46a18d3f1a5235643de84c29a5309742358721251134761dd83b103de07ac08984bf05b134660f681ef11ba237c0174d0180964d8a615c44b273d162618d8bb0845b08b468e85891d1a30ac9bc8539098613146808d0d0c1e38da680c589045a3a3468e8d011a324d9c1dd81ed075207bc23387bd1ce236241584d239c5e3436133920e985707b40f78dc31b124e8a116c1ed0a6607bc1168c2b274a3422615c5890a72130c1d483bb04520ac49b38d010b1234643dec5cd1c1908b69b38d010b1234642e683bb03da0ea40f7822d08da11e47368d8905621ef47068e9a8f7b14e48dd422da6f216240f681ef045a353403187bd04e634fc6c493a30be2352a3dec06303da07bc3de8d3f1b124e8c6a5891b81261ccc88a921d08711ef603180370bdb1cd4049422d8a6612d42f687bd085a0ea41dd822905624de40f681ef045a00bc09b8842845b0ea41dd8229056209cc01993790b1207a402b8441088e2bf4615891b1b42054c0ad80970eda08b248dc2730066018c68647bd8bda00cc9bc8d010b1234649b383bb03da0ea429c85330a7a07bc9d382b124f2018c691827d26ba34a411187bd0e72024448d8db1005e4dd48b64d238b9a47ac72b45ed8b120a842f6873122e2348c9d38d298a7214cc29e92791c0a018c694921123fe388a691c2a105324d9c68085891a32173413e8d2323d64e9c72bce1b1c1b18ac6dcc6730c8d34a68cd8e009a470a840f6853303de4e9470645ed85420a649bc8d010b1234642f6806300c2017c7198e0d1b724d8c89e80551cae368413e81bb012d17b6150803326f234042c48d1901260244133827d0bda38cc7068e57227a48046dc81b11b4117b613e826705424de468085891a324d9c0f681ef099e1f048b884510bc217b48b6842d1b12380470d8cfd1c0934666ac8d231d4e3a549bc81ed0a6607bc68c93a51c293466031846d006609cc686d21d2211162668085891bd533f6111939a8b1314cc2c484b49813302473b84791d45302623e84831ce116262c4848d103517be1d883b7244648841b3458983da07bc68c8cfd1a3a343409393930b1234a416385ef22da3624684803d05420be43c0877f224a1ff4931822e8b13302422f85890bf64eb2604d3670b123024299921b0969302668c8d0d19fa16241dd81ed07520ec40f782d91a520b1c8b68d89091a0ac468482a118114e4e0f6853303de4e4a9cdc5cd076e14f431585b90daa1b243464d1983da14cc0f78d1927274e949ae4d198a6612d49cd93931a8601849bc81ed03de362468c8dc31aba4ece049919323dd4e6e9c98d431aa24de42c481ed03de11e42418d4b1aaa362468c92052442370c6ae8d351a7206c49215393a73616242fd93929a3316242fd8d1926cd4e4e22f83bb0a720ec40f781eb275a0b649c984c8a76338dc23c8e2ea487018492191eea75f3ab423c8e80a75b3dcc9b3539b8a6612d49bc858926ce0eec0f683a903de362424682b124364e6c03093aca73707bc0f68d8927364eb670082a1185e19e4728539b8066024c39890d303de07b46c491ef1c360a845da521b8bf63466339921a8b1334041dd81ed075207bc6ac8d231d4e38fc0918267275a3b142c48e7b1b120ac470a82a1273627e22c4d3ad1d8a01841338123006611e404987330e62445486984390b12) (ReplayFast.packedGroup 6 0x114c22881291ce1114600a803f00a2014c704804f1b3e01040188c09244236dc02f85c90da63a0a020cdef08a201046f5848508fe1252229c1af03624a3208bc22100a200ba020cdeb08a237bc02081170072125208bc45100821ca402086bf0662114c08b805b00fa1d0471b411788a6010435f81171c6e018419884bf0e8335ec08e93650fc5045e22985bf0866010435f83310e82361c3da805d022e047404941178e621cdc86987f51eae045a3dacd711d5a01843f64741810a347475681150bc638dc0308d1488a7010435f845108a622541988def0e821ed43f84895897e204608e8d7a88a70cc435f8451008237bc22987330f6b44543da4453885e47fc02780510b7e34040498453097e1d069248eac88a701746bd40418d7e1144198874108a6014c0278051102204a444a84bf008216fc30b8d01802a1fc43fa9115224a1cdc21d8093012e017c0d78d01271a363a680cd011b6101060f58e091b3e170474085e30c261fc43fa91250e6e010404b808f1ca606bc9bb8db6912b014c0948051009e10bc1988def1a1238246cf8d750b82017404987330e6e44943fa82310c260c7c2f285e31d063a1c44a8e809a1304a4198916503d61ec488a87390fe2024c04b927300ba017c0d785e51ace362c1b091e09a03055411848958c561a242ea9196902304a422980150e820cc44088093012e018402f81af271a36ca408c45108a60144027805300361d0435f83310e6e1fd440888950e6e1fd43999115085e0cc46f78e2f022e366431586010b8e49cc72485e50baa393434485b8912b0cc439b87f5251120467048f591c01114e3a086bf085e11441988def03da07bc8ff84af0252204444a80930e661cc488a90d322ca382471782210fc600bc03e8452912b07b40f7805b00c200bc1108e00902311443a081290d7e10bc8ff8331102237bc25783310e661cdc88a87f522ca4a24717481181261ede0308dc88e83114439dc73b1bdd1afe2288def273e1afc39dc039095e374a394c4951bdd1afe1988def03d207bc39d87410d7e045407587b505320abc3d887291fb51afe3a086bf1d191ed644a84948e830cc409487410e664e823a0d1150e8245946e94741895e37ba39dcdef06620054029805101b61cec88a88951cda12547048129235d1cee39d87b524a6376239dc1ef03d6018c030805d1c6635dc16a81128e531ca410c46bf86624d6224ac4af1ce1114e2578d7488a30cc401f84950e7601ec228874108a6350c7198e4523d638da229c331007e1cec03d8451092a1d043db807900b634fc2f48d010066353469c84531aba4e7440885bd1a8e1afc6b04d01807e016c69f833101261cc48698f57058e0cc42f48d3f22fa3a6a3dbc03f00b634fc6ac8e3f1d8a00cc9d94451807e1cec03d84951a7e34242288e951ab238fc0198d0c88a30cc424a873b1a1200fc02d8d3f1a02179c8be845100661edc5378d509a030cc424a803f00b634fc6804d09a3363a9c2398e8c88a7356469c8d431ac611cc2294d019d2a35347468033090a492a44ac5bf08711d063a0847308da3a9a3a0ce95090a3a3239dc49509a1045e71f8e45249238ba079cd7b1b7a354471b8117006602d416280f2822f045c69d44cba21e1bd224ac03f00fa020c69f80850662125444a84cb00fa11640988a028997121471b82c51af512561d8803f00fa0eec04182d71a7e02149d543319bde0cc424a8e2b0e760d0c01f80830662125439d8343007e38ac03d84ca8e770a041398e148997125429c84cb0c560cc41db853d1c56340414082731d2a360470a8063023a17641a1803f1ab2008c00a8033016a465c11e823b065e0a643469257057a03d43a0873b270534061408e6286630cc429c8d01068600fc6828d111a12020c03d84c49a231b2468883311a020d0c682803f00fe34246a5803f010214e403c84ca9a330e2c1ca81a69a2334441988d050bfa342436d8e509a2334041a1803f002a173411e83311a0a344436d8d4b071639441dd83b100f60b7412a4d118b9a34041a1803f002a08f401183311a0a08841dd83b1076e14f41b38d0900f6095416e862b0b721a6c3464d0984ce37ca1a1c051068534061988d191a120cc41388d011a21346613992650db638a2680c6db1a61003600681928f9f015c72b47278e4e48f224ac3311a090d0e2ec82af04750cc61a18dc900ea0cc401f8d0109290d0e19882651b990cc619881af03a6075c0e68dc11eda088c9088da126ce0d0c40d8d191b5a37646f28d911ba637dc03693848687088c6d081cd03ae074c0f681ef08be0294914802f0f5e10bc1a18dad1bb236440368dd30f9e37929b3c5fd26bf0e3c3d74f6d9eda49f473d4f6d9cf63704268935b1eda0cc29adc12b007d3db636481cd03ae074c0d78f6d1b5a37246ec8de51b22374c6fb806b08c64e126e0c07100ea01dc73d853926b50cc629c833126be01c403a807700e636cc1348dc0a6bf0cc40f681eb034a36b2680c2af1a0137066e0935b9a96132a94ac51f0afd0cc61989263802a011c01f521d83020cfa699c1ed03de34ca198d23b0661486e03884d08663498c90e80af015200fc095929526b61274198921b04ba000a94ac1ed0a7207bc111822ca4c7487491d80af1b42088c9af523b8a72459a90ec5390bb208ec1579167007d486e29e853309fe)) (q (ReplayFast.packedGroup 6 0x3414020803f00b701c49ad403f9bde016c04b803f00ee134201fd26303da14e40f7803f095e03cc21791ff005e13246ef8dd307620eec16b847708ea3ae46bf8e3b0ce60b1449b40f39ba637942318dd8812f0104198809724c607b429c81ef045a0ec4111934d11c237241628d6a812f02745f64041a4c60cc46f781ed03d207bc0f9845f092200fc0758453095e0a640208223005e10bc22a80971081010693181ef03d2124401f80eb053237bc257845303e6117c19881eb008246ac68e82bd0712017421c4041892200fc9318def08a607cc22f84af03de07a4075829906620eec0f683b105ae025c020877b108e21240174041866207cc22f8def24c6124401f8453095e07bc0f480eb0532025c02081ed089e10bc42f802e812f03cc02e8096892307cc22f9263066237bc03b807500e2281c69f8453095e000c227c1ef03d203ac14c833100ba113a0f9d263247602b202ec5cb03e5016e02d805d24c601dc249922908b911360c78dac80b700c4682805b1bde498c90d803f095e1254248803f066237bc29c84c3098a041c3318453089912560f5853903de13149ad811289231ef474684651ce1016e02d8dea88ab14e49ad85c90985114e0f481ef055e03aa227ce6d1c5e470c6ba444d83d207bc075829903da14e4299853d03d61134017844f0b7e07cc93c8fdb0bce461c3f78861012e46ac22a93a90985113e29c81eb1cda38242f385c10c2621843f780f308aa46ac71782d5098511360f5822309a246ac15e83890b8207cc21cce6d010e38ba1c4c5390a6614f493c8e01010f01bc04341f3808a07ca02dc03100b61274682405b80b637bc2e6927f273d03ce73881211ae9025e7ed81211add01760188d0480b737bc339939e808307a40f7864301d500c66f7804100b6117c2e6844d273e00c40208def077614e41d8842f23fe017401f807d05ae0e24264405d80b637bc257842f006247fc19883bb03da0ec40f7805d00fa12fc9d893af005e0b6416388e080bb016c6f784af085e00c48ff80410bf60eec29c83b105ae01743158673071219c460486d924461c0a02ec5390991016e02d80971bb1016e0798031066237bc21791ff095e016c02e8d1d022a1edc6e9842f23fe07bc0f6802f0442114c01c80930e62434c8f784bf089d0176217803123fe10e4030805d1ae110e61d8842f006247fc1dd82d70a2e07bc0f6805b005e03cc6f784af066210e46ba8d291c5d10e61108def095e10bc01891ff066200e404987330e624454869845323e610e43bd928e80b703cc0208def095e10bc01891ff06620eec1d8805b00fa0b5c1c4834309210e2601085fb085e17341c444918a2e113c2488e71227a00e49b2444f9c36113c740449188a647bc537877688a73804717844f806e114a079c3310062025c01f8d3f089e016c0118e8d23fe020403e80f2889f00fc01080231a7e00c46f780410b9a02141dd83b10922113c2fd91ff00fa0b5c0988a1d1b0e0e2631586730ce20e242dc444f807e016c69f80970662113a248d16d007e016c69f809700820cc4246844f9a9a00cc2f6409780820cc42278033006a124469f93a31b8634d46a89205240235546a381c10e6a025a248c73b089f30ac227844b1bde01042e683310a7218ac3398647095e0a6415780e1092213142e485ef025238dc3d484948bdf018c8fc8d228b9307bc0f582d500f6044a28bc129102112460318fdb1c1204a448d445180464672227c063066234fc049873122e2018c22743898a720ec41db853d0d5a1c0c366868c83e710e4885822e806300c49cf8def008200541c4803e810f17d48a24031802a00fc02980411bde0eec1d885fb010e09040189223244212447b982d903e6377c23c8dd283e70edc1d8824106da1dc46fb8dad06a23132018c0610bf6014402780530062006c00a801d1bde17341988c0903e611446ca8da50252114e0498733222a47ca228c05318120184018833108a21ccc398911521a647bc21c80511bde172c1c48e1a88a3024c92881291d450e262e6862b0ce6039c32341f3981201841988def1b3e38247388e7708a604a492892430b921cc47408e8321a618ac2dc86891d0e17cc3f084bf1ae9021e6e480870082005401f8051009e014c06083311bde07cc1c4812908a21b6c75b43899bde010400a803f0182013c02880871b9207cc02980310662145c1c486bf037a025c3999115224a17bc7298fbb1c0917be00a803f00a6014401885ef1c12171c70f45ef866217bc3288e891d051afe73b8e111cbe172c94945ef8b9641921c4c53d0a66005401f8053009e13fc2fd801d066237bc1dd81e9076233f49178e9105ba1f1450289d502a6056c4e2838913f9145e00a803f009e3642228ce711b4a3f6c72d8fbd1d4507ce2fd8015075214e41d883b7244648842488f730dbe1c1c26483370bde03b488d810703e604a46d28fdb1d6636f472d8319069a32020f9c1eb03d228ec4ed89ef144615841fd83cf040e1d8c3ac81f703e6151c2a58151146e28cc28b89c8810f010400a803f00a2013c0298451010e010400a803f00a2013c0298031066211e46048da51fb6488436f85cb1b7a396c047876d20c9021e23c83311b4a021c045847918123f6c91192210b963acc6de813b0dbe396c832834d0ed61d2c0c94451802a00fc02780531b3e) (ReplayFast.packedGroup 6 0x438a914c457098d363e75c8d8f072648a291dc6430cfd48a687a8c78a4471a6c6f55221a5fa487e31785b898f32ffc1758c789a9b3ae46a68cd29eaf0fec2b08f572635486e2328f349a9b0e4c6a650c787f6431a6a6d0f91a99485e18283629a9b3ae46a68c5f05d63ae46a68be6a4230aa41e051ff8ad647e68a98079219d35361c98d4ca3e70f7c0bb80e303f147ae02380a8a3c3344c13f8d24817b02f48d582b69a9b3ae41ef84191a9a317a6c8c047015535361ef84191b211c162ab8d4c88ab15a426884550e0947168e2827704d63f4a8e2cef704be3bd28e1d1c304da09ac78151c39fe20a0c77b51c18296077a8dec6fb0f7a20b28d7c3050d660d9274dc3d71d35467602382b0a18f0a3416b910301da19248dd90c72635466e35985f4a327138c379518789be42128c0c28d221534c63208d30a217102c885517d81c60ac21abc18f06ad1fe63fe87f882f7155c0bd516d8cbe397a88dd2db223545962b09158a2bb03a48a7c5590971446e88d9321098d45263848e509fc73f8c98d50d7860a3a5487386ed21ad45161f48379082944fe89f838306f22f8289fcaad06ee29ea89ec3cb0de544a60588f06a217198c8945109875a0c1c872ce57219d3f8e3248fe2a1af0c1487384050dde350a856c6a302ea0cf2832c625094d3f9e32182b48663457432983309ca3197c7284fe381da13227dec07100f2076a7ddc05103f13dce0d681de9edb357441845c9875a0ed42e44f598f8a3d5e86382049e2f1f1478b82049d8b15ac3318111099136de1138db69d730bd45fc4eb784a2440a744c3ef1d113ace98d930f23753ab66fe8dff21cd3a9e88084f09d4714b425c4e9ba19a1d641ef854d0f7a13c437a8e6d876a39b274ac3df046a1a8419c433f8ac20cfa746c6490cf93a2640e88271d0f1dec6ae4e8382da0f7c7384dbd8c4a36f2740c19924cd39c607481f89cdb030431882b69cc708d4350833c9cbf1c2489d4e5b832a4b5272bc10d2379394e384911c9ca315a43824e4d8a9a1bd2724c3f7040d3916087924e9c7f07b418390e49c5f15341eb8e2f03e938ee1198171067938de8398fcf06924232719c177266d38be88090da9c5710fc25b4e298ada435a70fc16502ee00ba6d9c409060a18943848dc122761acc6d986e70ca619642fa836506ce148c2289197005a069270dc7b90a0538561f583ed16f5384626d853e9c13180c702c07f228110d61da83a7077610d26f9c3b5074e0ce26f7c161005d37ae184868c8e4f1c9c0214dc986720cec02a823a923f247448f85b89b8726e44dd85b89b830c2434d914e9b7b148c3724db7860e00ba6d9c6a10dc112761ea854d093a351a6d8c165005d36b617a82f31771365616c8d9505b9369602984a8886b43cc21a83c09b3f01447f34d9980a246fa6cac07b0f5d36461758be69b1f2f9c1758c5e9b171c242e54d8786120f026c0c42d085e127a19fc0ef040d0ae615c833e9aff08d415a4d7ba21245626bbc2f505da2f1a6b5cd6b19b135d603a82529ae308cc15a4d6f864e0f020bdc17b040135ae17a8bfe9aa315546a848138aae204a6b3c709182134a628c8d289ac71acc8a34d6187d243ba6aec7a50829356628d93289aaf0f8c07482b68ccf199c3174d55852218ba6a8c43d0965276e1f089da9a9b0f7c0bd80e90401352e0ba85029a8f15348564d438b7234ec128836485730ed415c4d3f8d22485a69dc6af0d6a16e269cc6550cb616e269ac3e1218134c61ef8235051a0aca694c43d0a05195e32b865d0b71348e39a92ce9a3b099c9214d1580c2464a688c5e9227d34361e59350812b018404a4d098bce461a279c47709e5340600b91c4900b015c40247418aae1d0230ac5bd0c29023e01a808e99fb15849574c8187c24b22615c3cf2555302613a8fe294df09ec8d742cd80ce0b32391c21f0e450c0e10f83028e9f06cc3a747c58ac21f1251dc563099117ce28e85f289e30f5c27844d18ad2134251bc551097128ce02291f2944702049c645c78a924bba021c0430b8d27f6039929693df0f8c94d49db8aae4a92155c051055527260409244923709a493a47d583d21f5244ac3dd03f908562b582148f7301643dc481b8106206a430c0592381204e86081ff017205e2408c3cb0a8a1bcc3f1c561103a432441482070fc30b2498d47c587f61bea3dec3d70a9a1d6486681f5258a436a3dbc54902a60f5c0fa47b58d5e1ad431f47a98aca1024381477b8ac243244148205069a1bea10ac40b022208523b8c60508b91db62ae85708e8305ec35185008e774a0425a45c9860e172239ac0dd262d108e38884228e67037c99547318d660d9a394c6610e12457237fcd571aaa14fa2bec5510af9057605a803b02b91afe2b58689820a433a328c57122921bea2fac56d081e1c0a2f9c52d0a6a17be35192de8bdb066c20383628b97197c8ae45c985b20b7405c92ba8a2f0f7c953833889e315340fb44d18cd61ac437f449d8ebe209c37a425b80f6096a227c44f0991125602b84f125c512462ac81fe88ab19942dc445387ae07da227d1ab00fa130a21cc40d0cc21c021c4c6b1243d0cc6207856d22ba1c0c32c921e849717549c84249806e1704409422d8bb20ab411d41f3891a020c40c411783da07bc08b41d1887a12a204bc08103a101068c08248807f0d2412540318062)))) (q (q (q (ReplayFast.packedGroup 6 0x501e46e88e105ca23b29ffc16102e239129fdc3e91a1901ee03c807b242d3fd699a940a980f0b9c62e4a1b941a286a5d9c2c9058a3fd250dca1b27f6501c5d94a1b980e2f041788a1a941b4ffc50654138c864572a08d413169b504417682f51699504e4f489ed05d22792a08cb7305d62d4a248c0df09215006a00940f96a62dcc1718b62a81b157c1f687618ae61d84103540b93ce0bbc4f2540987ee4dc21aac3f106a9501e17182e71401501699a940385e62792a00d33527fb4ff45a682e516954ff617482ef16bd4cd62af83ed266927fe1c1837913fd28369fe8a0d05de27ea9ffc2f305da0bd45d744898a22022c2668488a7fb0b9417489f8a7f70bac1718a10a7f3155c4f753f7803e00540c3539d8d324e729fac0e122694fbe20386be97570fbc1f68baaa1bb041486e53e787461c0a11cc7b90472474425b53a197fe0e0456452dd871a02ca952c2fd02a20c8496e826125490c8617e83cf02a245949d08320a5bb0fec0c792dca79f0f5c3ac90cd09e2393406093e6a71315ac2008688a5bb4b748b250fba1f61bd29b4d36919710d5e1f9835688a34fac22885b8a51f431c9475369a6d22b0a6b5d19b035108a61148d6a987f07348a94229987e08a420193cea57b012c05450c7804a007c089445188a200a40894e71844e00ac01081a506d935d609f820c83f715640b581fa997f1a8c95e4c7987c639c2114ccfb1a9a32941148d6a8483090c6ba8ff6845330fc1ed822917fe0e5c958900306e632fa114cbff15920e0461f83db18f20a341ff92b1197e0bf41fa822916921f645d49389218e063c3b2824127dd4ee6100926f05610cfe1fc833e967b054459e4861880a4ee225dc23923a2218425d52a587ea15840c792a5040907ee07281fa8337066c0ee53f387961bd2345c6050d150d5e3b2878f06ad4fc614383cd07411f661ee87d89aaf190c6ab435785fa0dd41ab46f787a21bda9ebd1070c564f5a872c56b03d243cc2ac87d521d643929f7c78f06a54fb61bf8f8aa7574eac87153eb804e008408953e98d661c1a9f3c63105694e8e1e78151274630aa9dbc3ff07b64eda6d6c3fb1b593db629684c88d1b0fbc7b644d989b21a329f2c6c30d9e1a329f1d3db0df94f869f0812702523b4a9f0cf5b02463d02759d0c910523aca114c15104512cf60aa8b3ca7bf152c88085c6a7b70f5c9ed53dd86fe495c61553db905a20c49ecd3ad1ab94b4620092d0a7af167433853d586160d9a9e9c81d0eae0f3c871831721b508a61e7854d0452438a9e8c401279f0f6c20f53cd87d20fbc66053cb8bf616e29e4c70d0e054cb620486b30e1a4cb29e3c70923354eb61eb93aca78b030494952818aaa4a029e1c7110b954f0612782d6a77f174c11e53bd861a4eee34c91a6a77343244148f17076a3aca9dbc28d21fe20b43b18eb2a76b10f49d9c631096d4ec60d0931ca75f190c89a53ad8eb24334871831d21b54eae18f90da8a970f3c2a5815b03e94ea63d093a787d2105287fc3d70a9a1d6486690fe9d670fec75942298eb61d7c3c4882706421bd41148631056543fe27890ff0de94e963ac81f49eef01647bb53a38eb61e2419053a18f121d929cfc3ff08354e7634f85b8a0c701448315245a48a3ffa9cdcd3b0d8610c421684fca72701440278336a71b406c780811f1ed14e26564916519f54e160a98ed8a70700a400e80eaa70315841fd8204a6f70fec3bd51bb87f646ea25dc55509754aee29184a89b1f4b1402583369a9b35341c98d8ea19718c492f4dad882a432c8b24d8f9b1e35366a68daca27f44fc65892bb156d363e6c7937987b246829bbc66309914dd61368f1ea6e715b4088936b8cde13229b2c29301a602fa95fc68f257d36b66d69365184d4da60c78ba2a6cf192407682daa63f4c7c16d5121887a44822eac5d50c8d4d961788be69edb3db437e535b852602fa9acc22504460b629a8c24f236e01e416d52dda5ba0d4a956d31b07f6158495652c5866e4b1411d53378a464192994cf090df94c5e18286a10d36350a905c6ef241519a6334866d0b714c3e96d91bea5df20a4977864926354bbe1f981e7219220a48dd834f01da1e5c14282dca5bf06840cf802e869f0fd42b087c5069e08126c3c6ed1b0d4b6e0278051067930fe5ff82f1187d4b3e7818ef704c63bd2719c55907c238ca872c56b21d243920e2c7650eaa07126d8c9db07c207a42ac8f650faa34046d88d34a59307a42ac90e8a50f4b1494383369e2f15841fd90c910523c5a962c3370bba0cea884c40706c93eee2b5910882ef0f840bb8fbb06794aee1bd8be6a55f02040d452ab853e0e82953c3390bb23722952c7650eaa070a94dc7b9096d4a5e29884b8a52718c489a528f80f2068a946c1690675490e2019242a5131c348cd5281899212e42598053237d49fe29186250dd149e68d58015237d49d62b492738cbe1322870d0e121b5499e20090cea4cb155425952638d421a6c69c50c58ad6132278ac40121893c26396882e84f33c5478482791e35490e3888e50a387470c9218ef8a4af43b420a52498a964922927c54b079249260a981f4a48b098c7f542af87be0cd41578200a4230f7c1939210a2fb0f7c119917ca33b0f7c119919c9eb315841fd830506ca485c354818b1eb1353675c8d4d1b1e0ffc66952438502099c835523d87ae) (ReplayFast.packedGroup 6 0x1aa48dfca4319fa27ca3a2ca27045a15ac35191bf0e8a05f61ef922706720cf4113817d1f75489e1ef810d021208841198e571b6e4a328dfc22d0d46289c4ed930f021a04242b581eb0e8a15548ad84b50e76130c22392271b6e0eac6e4417b87c205ea513c715144d38ee2428c08944f1b6c3e186db0cfa18c436e838b072a08b43518e3b13b60dbc2aa87d7237e4c540e884b51da2289c2168a1b2816088c9548e44a8171fb48b7851113894aa668c8f4f89ae093271dc1110e2a1b6c3e18a1a9a230c24954460b88ae182a506c18106790a5e7a78d1084f3039c15c84b6845b0a5c11682790f860e541ef86cd0cf21b6471d851703c2078c110807902c202f4722842f0a5b161c9a24279845a0a5c08487c30ad60e5436686790db21d1413c8516845b0a5c3e18a0d283e0a5c1ef822d0c36187c36086cd0cf2145c110823328160a34812852f0a5a37ac3a29220941b15aca0f82970e8a1f0c08681090c361b0436686790a2e08cca0e8a0ca83f0a5c36d87c2a3c32874288850b14ee272c1758a949ccb478413e82811cc9238e47788e305da2102a05c7c30c86005c05e902500fa161a6ccce1f21811cbe39791ba84f308841198e8104f127b61e481f689e708941594297852e0e5438a822d01da1c246cc86310cf250847b2854509e61424367930f1da227b2279cf65072a078c0f0817125c646fc3d58ed124d61b9419a84f323ae5006501850b140936661ca867d1b32187c36682df067a4c3c0b8940a9feb214c28588549a23406c7809023090a34426ccd2332832366425b4b55a46612da4f8c31120363c048118de71fde12146b7826f1a210a5ea12867d0c620a5c38a941f0ade08b407687091436043c2928ff528521b9434d94270b0e38442a283cb0dea500440e90c92856475c5aa89f0a8570d0c91984b4a84f509c318842f0c7e18248e18e1113e215141e586f5280220748648b55a37627942668b54a85318c435487710986156c708854507961bd440e882925f227c417a8a42a84f08848eb89dca84b1c5411686791436043c40c8587204a12cc02984b89feb406c7808ffd025209f450085451fe9508e3e986aa852f1c54116836f07161b6c36e867d0c62286c15e829728463844813c2f505e62eda14bd01b1e02409c8118129090a0a5c2675423944e144428589caa843044450d541f8222506e38a8a1aa8035034a0089c2a43f186c30f86cd0cf2372411383b5243d505e3188030a80b501457d82ed15ed501617982e716154ffe304863e8b1b4c842c691e4a6932bd48dd8acea0eb099c14090748fdb406c78090271fde40a48118061090a16f43f650258cf212cc7b7c5d1089128868118f01204a3f7430b85bb14413846665850d156934468118f01204a3fbc7ee85bb1a22288601b8f6e93db38442ae85710fb61f7486490cd2376279c4f683c70de9285e50b8a2105ca28c2116c6250f8608b215cc059057108b611686250946419436e85090e2a03b43dc867d095e130c2b58ed123ae27945008a050a924cd2328c55d0ca215c41fc83f50fba1ef4584522f979650245ae515f91ba0bcc4764e1193ee4cd45184a0d87be04246db8e950676060426c821103020ebc015922093e329fc2868bf693bb21a428688f49387270c28689f0897b277428689c089571574328422d885e08b438a85230c4a0e54254867d0bae4d243e184af0476078c76891d7107e28049ff8a0c845b1c5411642d1860e3842116d41708ae10bc31285450cfa4d2416884a90dba1b0c36784bd09560e8c1ef822d237e501419e922f22be0d9a25ec227283512ae953833906763a5431d8221030213642dc42d18c4a19f4318803108ae12f421785d709561f0c31c84af047650141118e91245e0b44722863f0d160c141c5931709b15016076916f1da2286c4fc8a01138a2814088850d28094d2622b842f00364d2424586dd0d861b3c96d84b50c7e14bc6f5541b861218fa9a4c625269138461dc83091c21505ea0b816d0a460e540f1541787c201f421780ed0e1238cca0d85090e2a1b7436186cf283a009405c81090216069474881ff06d250442a09416a83b0f846db833b0672088470f541b87c2189433e84a9095612bc0ff54198ab212caa0bd37107f60fcc65e541587964d82a07c18b1e1d5006a0682f314b614445b253fb8c6219f2513ca2727f628aa999c0db005d0936183824ca0834104824933507ee2f02913c555096a490422e844709ae489a08ec11d02423bfa95ed01d08e63bfa954c69d234d13ce7fe8fdd04e213ca62cc7b909fe0cd427e4017802e00540894a1da552287417a82eb18b1287651582e914394aa65018bc305da2f8a279d02309e6178c813506b83c607840b081aca0bf0f7c9544def809237bc0575049a7fa503a820d371280102660e981cd013140fe03b804b01593c3e2af9333040935be1958d6e8e4f3e4c8148727201109e60ed832d03c100fe035803e84c71ee495e84a884bf097c81f8f0f04c609ec13c503f84be0a0c13682789e1f3c2c137903a84bf3c3c81f825f04ee09e281fd06b04c23c9a787d049208209ac7874f5182e2058472b4f4f9e9e3d44131827b1e313d46786826f207d3d3e82f8f4304c241d215cc3df00a6015c15c44f3a04640247a884f320353b467688f4f02463bfa768c12702523b42a05c449096d)) (q (ReplayFast.packedGroup 6 0x98c33a86770cc6196c15c90d903c607840b88161023a0cb406a82791c0a470ca0040d587be08442178081234a00bc06a82b6865b37946f3833500fe49da15cc23504c619dc33180bd023a0ae41968279052d0cb63318e912386281a15cc11d1e02406c8118335090a3a448328a1c84c705f405e87c307be19e41318139042210bc2fd861f0d821b3447742558a6e132211ac395017a0cb408e82350cb6198c13182790716095415c4235872a1c5405e832d023a198c36d82351d220ae614b8334846b02f419680e7023a05f41ef86750422198c36d842f0e12116425486d107161b1415c8e910822281c8b78e7b046a0c9c69c8d8709b2469219acf691fde1a74711432d8db61f0c0be4279894e098e33b84c684bf0f7c108926304f105f638a832d0cea162c131817d03c2436405e811d04be12b47fa8335243212cc9198650866b10bc93592630dc9097e131817d03c6039c19686550cc6162c0f084a7271e12a422c906b087e1a94372869b066a498c8cb825f280d1a961b087451a750cb605e84c70b16098c0be81e303c24364073832d24d61b9425683350ca3475c479432d83c2131c040842f027248a4835867d023a1944110832c8ca318fc3da92228b1702f433b84c70bf6098c0be81e1010214be312845c8a2f18242dc44bd8abe1d5c3ac90c90fba081c0908572860f3c5c40e426382fa02f41838677023a12b414b906508b2098a196d1d7107d098e13191d7140d0c1e18386a302fa02f47b6813918b237cc1f882dd28350c1e0be80bd098e0c1c19684ad1036470c47944ad9e02406c811848509590cb605e84c7085e04e438a817d065a0e8c1d382dd14350c1e18380bd01ce1c540be870908be18942568e110992156c1e5867d023a18c44e184bd148639341fd881d104a3a24864872d040a081c27890e300ca02d42c544ada71a3c047fe901b20460a0c194cc930c2d0c1e05e84c7085e04e40be83e106520cb440d91c311e64e34183432d8d821b346f5921e86533db41f081ff1a6a07a4263842f0622117c31284a908b212bc40291d7144234044ee8d98860f408c780901b238612145014297a51a28d20bec715144e1c541c580bd02f908ce18882972036408c780902920560cb43dc84850d0a1c9a0bed31f1435047608e8ed502523d9a073c0bd0ad605f41ef84ad0466039c36e86cf0a3a0c1c26240e7846612b4073817d0ad602f42b786dd098a0f7c33a8211085e498c13c852f0a4908ce2568519095a039c33a817d0ad602f436e86cf0d86148c2628517046608d41ef8211085e116413c8d39065213640c0802f234a034415b427987be084428b833b046a09e2297c1cb041d12b605e856b098a02f40be80e7095a083c0409270895b0f7c33a82110caa19dc2b581eb20ca12a422c938f24c60ae429786e50a2e08d469c868b06120cec25682b7075e35d48d2452f87be19d410892630d8a0e5415c843f1a72083c7dd84d910550c1e40d852f0d4a0cec1d683070ca123ce5f6850b17e123be6f582918b720a4491046a5860a101c9d892168d3b41d47a182691e311946957820c8a5f14bc040820e8be3167422e41d18a3218940e8452f82ea05a4415820e89e70f4c0fa445197d22f2c1728bba87e30eb41d1833884f30c2469c422d82da078a10dc061102d05f605e856b24ce084c50d40e7a18a02f638480ed01ce19d4331865b0caa130411680bd02fa1a7410d8517046a1144376830909aa469c35491bf0aaa14fc6ef81291a09086e34e86750d8a499422284510612469a0bec7150e1208b407380bd021a042425f86770c921a8c10d860f04f2470c0be854509e509e6351867507be084436286dd0aaa499422287d7268a34e46db91a6817b1c5405e424d82860602105d31b0dfa27a41f889ea817b039c33a822d07be084432a865b097e198c33b820b0be209348638017017a008c03c92630a2e08d422883090676060422781e124664f9429784b2849b082c2f8854501ce19dc116860f238619d41ef82110caa196c25f86630c921c2412684f324c6145c13c82351cae3eec69c84d90d5234ec50e8651099a4af488f46518a8a2814505850b0ca109361ef8211094e128c36186cf085a0ae41268fbb09b2395a279c84111e6133427945f181ce08b433a915c89e723bc8a6890884230884279420b845a039c25f86630cee19d41ca838b0da21b7430790650eba082c8638017251e06042f8905e84170f7c10883af04160acc2f8d2330be1084613c81eb0422417c91984b723c20a9c4f845f19dd2478480490232036404c78086a5007211dc2f846a5a03604a4780469d8d4a1a742284a278cc6286a3a2d1c3280d113e29184a6849b128c216843f0b7108b607386632835039e116824d144e113c3218d31051a1a8c828925f0a2e039c30d86c1044215549a292210b92469a227c24d0c86093411686a30e8a289c9f583df0cfa02f428b861b0c3e1b04011807d0b0e12e422782a70a6a37ac910528d8a222732913c53709850936513822d0d461d14946810f0216276c98780ed1da2155425a873b097210b422386391b6e4aa4913851d09ee13b40d3833d049a3622913c6790e12489a954c40526b24e6c8d38d429b930e8c6e4528d944e08b4351874513b64c3c00b87091da2155425a84b90cf24a3427b931506794a360769227a266) (ReplayFast.packedGroup 6 0xb143f5406b8d823cec36081f31e3e49ac779806b0c4611242aa85f90c4e280c1328777095e19cc3218ed327c23d2c98a874905423c4a3bbc6c11e3e280c132926b1de60d2403586230bf2189c7a4867f097e3b5c7a084b9058a048412287770f060be414c82a31b3e3c4a51aca3508d211c47a04a359e8a289e23690b68eeb01bc16391ef0eea0bda4f8c9f12152118485b49f1889611a44f84a21a13642c423a89f0943b1b1c360902d201e11d481049c993921b0493e9018941723a4476837111c9272636089c908d240824f4c311047a27a2502c06104ce024a501c6c10d92400a4f8d0a108c642ba410c40f22a5188e30f8623104233924e4c6c10d8e40b2410c61f17f61b04363882104e22722410c9f10d821aec36485d10d8e188c30f908f104233848c3909293e31b2436085d10d8e2812410c6c70ba227c47db86c90ba612b436086230c3e423c8428ce508c611f484388211e5127c630f8ca10d821aec36486230c3e17342e889f114062fbc663837d24ca338434a90929407280c2e885cd24c928168478a05210927262e885d320c2415c4e4847d24fa3c4a501c61f17f6187c4f88cd50d821b1c35d86c90c3e17444f88a0306fa423c502c4752119280e5018ccf06fa4212501c69521060df466a49fba74232924f8c6c10d9202ca169c2d30a2527ae2aa84fc93d33f6c85e831b2119279603a914093bb0ebc20d49d381c20ad24e4d05d08c6415a4e1c18f07e63c3a477c3970e2a49fa408c759219a13c489780c12765203e91e87eda41a08122e4c3090cd21722380c40d0e0113ae2e3869509d516361e781f484130fec10440bd901e1aaa05dc0bd0176037c2c647cb871646ba3a2c38b1b65199e2ab8d58849309ec124461982c6396a26cc2950ccd11461e7934a8787042c9ad430f861e13621ddc3bb006218c41d482b686571584998432780f2186212fc3f9102108ce040931c817702ec40280bc82fb05f4661850d156105f6288850b156502ee05e87e30175036e1e4817c817702f406d8715026e097c1b78709026a041c119838b0db64c8405d834322de11443e58509064e12bc25443278c6234343a240bb84be02f438a8135020e0e2c990870908221b6c08080ed026e030433e864901760f0c8b7832b064d08ce05e8135020e097c368838b0d8a1b7436d93210fda19d41194327864e1ee40289363078220ae29884b284bf02f412f880581c204da3f1c10502691946328893d2812236a328c77107f60fe4462458b87d61f8a12fc25f0cc619dc32480db017a1c2438a8137026a03040768105097e130430791c30786276c2a286510a12129c2c543c3878611443e586fd105a20bc3ac876709e24d223e5c3ef07f22f023b8c55d229615c23a2cbe30a2229ca393c5110a1a337a29ac3ef07d60fa462b425f8e2a02f409a8101020e041407681370a6a097c06d87270cf212bc25487450a8a206c8e1858b20811d163b891328e4f19f4297c61b0a5d162e2c585110a1a2faa2c5ca770a1629d229ac0bd026e131c083810501da161c38a825f20ca1c9c33c84af098614d43e5834323ae23cc2c5472784be419405e8137098e03ec08081070b0e19f430f86cd22724b6c11d833d268a40940b4802f11f21a968e28ef904e63f5234ec42f04464ffa2fdc3d50de5097e38a825f0cf202f42fd8107020a142407681370686475c2c5c5452081097e36c867c83970f4c0fb40db872a036c33a80bd0bf6040407d81cb04be10b481e425f87be084498c825e839702f40e580db0cee17ec25f84a70982041407686630e12183c8e187150b1615144798651878648bc2b887db266241222c6c1370179162e0ba86a31c3612b221fcf090aed0f0e2ae855f16b90cb699481f683971b742fd80db0c1e130425f80bd0cc619dc38491c30e2a04140bb80ed0a1204dc06080df0a8a15c491787db0fba43249988759269227b45a940db817a072c06d425787861bd2105c4cb0ae1072e07087c30c8612dc15a862527ea48ca06dc395017a072c33c86d90c4a186c30f86c10d9a036c08281070202450421f86250db20e5440c832d0b0e082c81240db9eda04e409884b30bde036c22441cb872a1c5405e867d0bf603b40828107020203ec0e5813721b2078c25780db0a8a05842548257238623cc82041cb8202041c08280ed072a1b3c09b83430a8a162c19e83f12386072c2c645fb826a02f219ac3351321162e2849040895b0e54856443f860a372489843358a162672196c01902e23dca105c5f3098505f692b81f682ef15742af8ba681cf15142b840bd82ee19d433180bd0e2a457450d40d589ee499205ec70902ee19d4331864901aa142407380bd0e2a04740be86dd0d8615142b887db0fba20a4105832d13c64c6c4e9432d860a1d6427887bd01820e8c25c84b706ce44c44e49218841705f42b887db10521f744ef820b066a285a0bec55d0abe27da0bbc0d5017a15bc36786dd065a05f40f489db02ee34042638525085e1164a0e417d81aa05f428480bd0e1219f408e86310a8a277c1eb86f5104a1e742b8855d14850cd63ac84f101820f7c15b83b50f790cb606a86dd0e2a05f428480e7017a148c263881b23860b6c2a2811d140227ec4f283ed17664dc215cc3ed22e509e616491ba84c7206c263423581de39220bec6d901ab1c5411a817d017a))) (q (q (ReplayFast.packedGroup 6 0xd0c6dc8d44829318340428ab3144e08fc2ff814900c60a042dd8e43068604a4283924a8b772acc0318a270bfe02143368063047e04a42dd8a048cdb183455985df047e00d42838343206a36a440b84f51ccd16ee11f87b28a0f2acc2ef823f00662d7427a821a82932acc51385ff1eee08fc6878d2f04d201bc40b8d13065e34b43908614810b2acc51385e10bbe08fc29b82210c62021428381491a4a16ec3368d1b0986180c68782690e3d19b669283bd0766145c3008d0f0cfa34ac16c880682932acc3dc8631077a0eac15b8a3914122acc5138f7700b210b429b83b90a760884262866d00e204ac05c8113015236247a88e81029128e655987b90c620ef41d582b7244e282655987b9091e038481f45079566289c2e98c5881ab17fc91340858c620354042421b9ab635146b2821b1a9103565598a2701aa174c300867c81ab2acc5138c591566177c21686ed044234e433e408581aa02143188ab3144e28240638c59094e141a504c0d5010a18c43068a090a0f2acc2ef823f0a6214ec9198bef0972399428384f5247d282630680d5010a2acc5138457094d125e27a850081ab04a406a8ab3050234dc3dc8631077a0eac15b80e1141103565598d37144e28e430180d5092e39041338bfa9a6f2acc51c85df085a1bb41108d3894732acc06a848b244d03563188ab3144e1ee411f85310972038406a85d30c0219f451c40d581aa489a51cc129147103565598a270c0617dc919863101aa08fc6f68dcb1b2616ec01a861384de17a409486129a6b0b1c68b4d318a6e45da68ec2bd058e3a446874d1784ce048c030918d140934561348dca992701a49294c598bee489a5f5d197244d288643d8ec8901318946c0426d9b9609b46e747e797d61a545e844f580aa47d211fc7e718b23ddc22f923309ea08fc40492051441316627a823f1bb6341c2338dd4956714c425a8343096528865108d1b1d1e120c7494a219442347c2348d20944311b42388ea490130eac29883b90a761a8c90785008fcf37b411f84f50e9f45ec68f84731d1d13d627a80710a6e08fc26244f5809608fc22f80af0e9e10b42d1823d08be0eac1dc84f5146a34543698e971cfa1184754474f88be012c05783ab077220243a787e71eed202622f804b015a202401280af047e0eac1dc822109ea48e40eb891b25d24a1c11b491b8a6212d2404c04b08be0ee429d8221005e116c3a7c45f009602bc11f85310a7613d47bb85ef246513d627a874f1d261184752474f88ea118c74744f59cde39cc2348e7888b747a491c8148847f116c6ea845f08b61d3c27a8d05009601dc057903f0ba610bc22586ef077a0efc1d58537076614c41dc853b04421ee42ef8f77144e207c28b868b0c0205d495c91030fce1404210823f09022acc71e880784d20b1c5e447e78bb634523a7c45b0ba61d3c73e80c78ba608842ef85171c821ee41338c58801f201c40587e70e7a003c063474f88b61214243874f0502088473985df0a2e38e451385e10c2201843f790d30896246a3a7c45b08be1d3c73c8a210d9e3a2a3a7cf7724661a8c64944f588b6174c22f8d251a2e3ddc91984f50b7a1a8c69644f58442116c68b85df0a2e343c29b842f0a621bbc1df868b1a5e174c6928d1f08be48cc26e8a270bc23ddc18884811a4213d469686850d2e20243f882690c21116e21786ef0dda08843a785b908b61d3c682847708f611fc22f8d1d1a3d34066958d0f077a0ecc16c82691a013476110842f077a0ee429d804b207e08ec75291e92472052401792e925cd345691c81d706751d3e682847708fe10cc22f85dd1a3e2ac4758804b00ee02bc8f4923903ae36fc6d3881b1cba1d3c71c4d059bda174e11085d3178134061638bbe8a2f1bbc376842f0a2d331e68f84811a41330e30892831925246e48d91ef1d5e3a3c25f8d7c992716f475846138c26491c5024c598532289c03086011d8e3aa4094874897831bbc376842f27952ece217868a96bb00cc01a8d368fef1fdc8d14b538dde1bac33882bd010d2ace7498e791d7a18045134ab1956239e423b8ea4956311ec2408e7294eb379c2408de0847f0ef41d982d907720d9475a8e391cba3abc1a582c718aa1f0c899823e946b28d423584771cdd28d674784651ce5289e37786ed044210b42ef85b8944316fc2de8e84808309a40378040943b019c13482c5008127c638a8393273d27a61ee81f8939317dc33b8626808317a4020427ba59e09ec1378fd28fd715448ec45f98c4617e431347958f421e8c3c8c759219a1e743bcc18921b51dde20193c88a0f0cbc831424580e6012428341f3a2c2481a092c6c10d8e017c50e804d002a17e422f845d024a07cc51390b083e711c424190ae824b3d147a084691e7501ae4f88a2080bf1b1c36089c900be01ac7998f4508ea3d02035c06b090611f4850406ba15211e485b405f8d821b1c2fc86231406272451a845f0c4e017c7a290b103e649ac83b8fd1036e01ac1a481b700c209ac33f84bf1efe0b1468a8245006e1de4830879523fa4efa035c4af0ce642dc7ae90bf024a00cc68e405f88be188c36086c70bf2280c4e48a350c4e01ac24181c100be12bc33990af27c23d6c85d81f300663474839405f8c46280c36486bb0d8217e431390af13d219fc93581f304fa12fc7e78e3720e60e147be805f0f22) (ReplayFast.packedGroup 6 0x158c29f8ab31b8e489c262867105aa372c12e8b528a670d6c23184311bfe161428f88a50aa6137a27bc35b04fe4bdc2a991c91149137e2b1853e88c707a445285390a664a521adc42f085a0d6c26f846301e6376423084f689bf10bc6ed846508c2174c6f6446388c60d6c21884750af215ec29f4475885e11d42e9806c88c70d6c21790190a9e118c27b902c86b7137c217842d1baa403c8028dd308d21264804427f84fe10b42de900684ff0d6c2de85d304fe11ee232901c84ff0d6c22f842f0b7a174c80a901908fe3bf423d9013085e008c00e86dd0d9e3fe480b80af247214747c784e504fe23da2e9c42f2022408426f84630db2406a2dec35b085e10b42a785bb0db211d48028469201111d623a8461202516ee217842d0b764014235900a8b77118423b90148a9f10bc216900f08c2406211fc23f085e10b42a7459188fe486a2a7c54f1e5611a4796454f88ea118c79a423f88fa08fa1acc3592479145e10e821f0741141e1ec89f08a0b2194176898689ef377c6f084992041137e216900686b7264421d835b0a3e26aa24cc57b0af243a224bc42f0ad60414262435b887614242a6835b0fba112a241c3d9083d112e225857088e30fbc20a445b90ba35344a8444b8aba156c21789b70986197c4d8443b885a10bc24f84218c4a26c21adc42d10210d66880912e865f197c26143278d1e052c71742cd8dd6159487442ab81820966753912e847f10bc216848308e2425210dc0471b4907561ad8358839b0b342c8863682eb05540a88aec82e701d4909411780c600dc8c5404389ca010c18e87ac81ab0f74951406d81aa408c80d846b202501a609581d7014e01a488980752426011c036811700062fb466f82751f2a138c270902f21aa402a08bc075242601649198343022e0aac21082590cfa3384047c08f1f1a137c7cb408f89c61384806406d811e3f747c99233084240240ea902880d3029c0958173047e10ec40d8069011e3f7419784210a0501a60d781750876460c0e680a7103601d409581730446011c034901517da0e3c13a87af00061674193406989ba086c392806d00d23d8210dc0751bee40c45f68275043510ee11f817303ba01d4111812b008e033c01781970f5e094c301931e847f05cc053812b008e073c067843a8437086c0014175814e04ac11f851d103605d221dc075044600bc26b845b22860eb41da830b05ba094a11fc173014e01d409580470006045c11f432f81c21ee2193c23b047a3d3c974423f9036086e02c84c7243248c43018f7924f617742824173844601d4067817282eb023c06ac0d5203a11bc80840d5890211a480a40c78a9e15fa049c27504e23ffa047d0131ed2406c2259023011e11ac8f88c92811f408c80985c104ea3422042c045087501666f08ab31eee1ee402c83ab0772023c04280930932176c27b833b03ae02bc058807101c204ca049cab3144e024c30280d48127031c04280930c1a2acc8998f7682930f5c877912e818f02140478ab30bbe14c429d8421092d02160478ab30bbe10b437786ed103e2fac55985df011e207c9138ab30bbe023c8ba8093010a1ee40a48ebb018e38f20a4cab30bbe023c8ba8a270bfe024c30680850f72086c0a4817524de13d4372421b9566177c21686ed044234e467641499566177c047881f012602143dc823f09c60524210826d0436190c74c8e671c8647dc81a421b84da2fea0bacda9018e366a0a4cecb1c96031e321826917f5024e0478ab30126126c6f64093811e34145598f7700b248cc0638537029205d4049414987560ee4351833a818f2acc919808f1a0a177c02c85370a76108427a923f03ae024e8bb80ae811f021455985df0292086c27a8327011e031c5598a270bc208fc74c8e971b460d0c2fb85fd006a353c74e8d351c69023e1938ab30bbe086c27a8f77065e05240428a270bc21ee414c842d047e1bbc37680931d323a7c6d183430b7a00d46a781290502184c3088e350fe61fd48cb87830e6e3a7417c936f011e0af46bc8dbb06ba4c82049c2211566177c28b8dcb1566289c7bb83270442177c28b8281025214dc21685310dde0efc345821b065e02142f0823f00c219b404987370fea330a193cab3029202143dc8299144e177c11f82211a4e346c1a185d30a2e180467f8d251a1e34ac09382691a3a415210dc1491566289c2ef842d0dde0efc29b83b30a620ee4110821b1a36344c2e985170d1618046928d0f06ca0bee697834b1a01086e0a48ab3144e086c3048dda843704a40a48ab30f720a64513821b018e3a5c72c8e350bee09f403087491d39086e0948149010a2acc51385e1047e183473285bb0686086c6a78e591c6a00cc68b8061102e0b1c75085ff1d39086e30681291566289c2f087b90532177c02c842d047e1bbc1df8537076614c41dc82210d1618041b2821b0a0e0bec7348d351c590bee216871f1c8e185c82a87f30fea0b243c187371ae60bec945871d035e06ec4ff8db5064e366a38fc061102e1d2476645bb95661ee414c8a271d32390c30080610e923b220a4c44b0dde2acc21686ed0bbe2fac5598a27029216ec09480631566289c2f0823f0e8516ee2258c591a49052611f81490b76343c695826910f516ee042823f00c60a042dd8fd90252024c019871f0686288238fc87b1abd16ee0428e431c8e)) (q (ReplayFast.packedGroup 6 0x192445d88930aba15141ea86630dea225c40e83f925b11d1e06081328e8709fc447471f8c8e12ca38ec71f0e391d0602c82b28e6310bc21690a1215e119485c472587a60a940fb472180b20ef41d582b2847f08fc231471f8c8e506238ec5b10b4610b49c18647096d1a2e1ee84188b7702a4250447b8b7610bc216900708f64042336c545138507ce21681f3201d1826201860888b71bac2b492c908b518de13f88388c2f09fc445460d88e63cb2304c70d260d17fe2168673283117f66b588208a0b103428245f7a2aa10522f0d11108a11776217832f8ad20cba11ec6a30a3a352a016c5dd10ba240401682f512fd071e04681c683ab1a547cb402d84fe22cc1ee85b10b56168c016801d0b6a17842fb85ff123e08f42fe81d501ba4fe40c281f88bfb0e5c2fb41d590ba240413f88b307ba07a42d58023003a220c05480891a0e09741758ef7126a07543d7423d8b5616c42da85a30bfe247c00e85e1047a240413f88b30046182444a93f9110617f442e460992a2168c2da89a10d4e180e34a8fe48bff240413f88b305e2443442e45fd8152022477a45f7a1ea26ea2f0d2b71375177613f88b30bb710b42ac80df096905ee06f817a8a73063c7c145338c4a02ba282c66105b9075614681d48403156406f820089f3156499144f7860a102439844a5a08a099c788443b814e078a20ed0ed03e90cd61e5914485bf100498541f3885e40642e984652065066e1fc877080df017c2d185b5085a10c40cd843b062207cc4b8806f04fe228c33389750d4e1a5481c406f833611a40f9805f12e201bc217842d04fe228c0f484f708621c6c12fc6eb09f107ce21d831108d2168c00e85b5085a10c41cb81f3047a097c480827f1166199c4d086a70d2a40041388fe484bf10ec1cb825f08061c34983841d07b6168c00e8311047a09fc7f4888f0456224a12fc1f304be09fc217842d05bd0b4e13f88ba84bf26dc21d83970b46007418881f3047a16d4218842d0cce1a9c19a855d04be1a5416988f71faa08ac3ae891684bf07cc21d8431085a199c2a283d10de620943ce825e85a7168c00e8311047a06bc02f842d06361a4c34a82d31fad0cd68148ffd06363f720f9c43b062211a402f85a30b6a264c0f98895131a1a9c34a8335205111d640e85c683e7017c0f9443b80be10ec0f9805f08763d944a2423f8b62168c216823f2831066e0cd847512aa11d402f894511ce129417a884c88eb14cc23a83cb04fe1414447837d274e10549b0889f07de222c71488ba8a67017c4c84475833614142d185b5085a10c433386a711fa10c4216866707960df49b082f508ea20f425288d688eb0df41e5841507d60fbc9d3853308ea24ac39489688a670e3c71490010d2a269a282c19b08d2017c21684310f42433422d85051326254433385c71341141622d87a1219a066c2188545227a1a3c8ed899d0b8e253212fc25f0ae1116e13f88ae85bf127c31288b6833709fc0cd88ae84bf10ec19a419b872a097c0cd868f003a0b7c2d18e830475097e188846900be264c29c845a83370f2c2a2913d104e1e940cd93a706ee23f20cdc39504fe258c18285050a66066c44782f51072129445b419b860a0c442098469003a07a41f0816d19020cdc962819b0d1e016439a90e708b65044471825f05ea2122299c39504fe11a402f8431132622942a2855d0e82320419a868f0a651416182827f00be16ac2d18023003a1414452899703d20f840b686eb0af63de419b4505885e10b428280a709411416209827f0a0a223c17a88388a0b0c142d585a3004600740f483e102da4b1419b80591ef2439c2bd8505127915ee20487ca8a73029c1164475a74e10541f7896c88df157497c406f8ab201ba234c55122c508fe3ae864683e709fc45240f391b603bc49e406f84fe228a035c3ff22f1017e02f806f08d211d42e9806a815b200c3a380f480df10b423a842f200901ae217842d00d64264240909480d711bc234909e80bf14e402f845f003a008c11f80ad022a02bc035857b0b4608f42d5839500de118402c842f085a03cc8448f7904ca41c202fc45f003a008c11f80ad022a02bc035857b0b4608f42d5839500de118402c842f085a017c0798f7920e1017e22f801d004608fc0568115015e01ac2bd85a3047a0e54037846121120074011845f047e02b408a85a30af601ac11e80af035e0e540378461062207cc1a5805f216901be2d1801d047616ac14c8059004610b473b907f1ef241bc03782650e92429c4e490a88af710b4804853908ca408a29cc42f202501ae217901308be16ac2d1842f085a15ec29c86270cf201aa29cc42d0a7115ee2bd85db08c2406a2edc01d0046117c11f80ad085a413c85282a3207a237a2bdc01d004608fc22f80af0b5610bc21685db08c241342bd825d071e1ebc83745db8b56008c7ed825d04e241c49af90888af7413c138907e8a7314e484e8465216514e62358461214508fe11f842f085a14e47978f3708c23cf229cc42f085a14e42368479212d14e6217842d213a119c855441b87fa106c1ec85c711351296217842d0c4a148c05384a48a6715c4887913c89ef189424f446384fe22da1adc40b219d0b362a8827f06b6118c27b8533059a126628f9162859b0d6c4528553059a10bc6ed849922c50b361ad82cd0b6216ac217842d0862) (ReplayFast.packedGroup 6 0xa8c693419b9bfe08c402280330172048c094848505020ca4091c6371d5502e602c80b902463f6c68f82750b8200dc10c91250fe218442f2824a824702e401980991a0e12140948c2f1426482433e40b98066016470b8ea91d8634942e2812904e600dc117876b0ede434c3fd878305f20af49158ec7097e360c0e68e911c8100ce04c80590dde1bb42eb84af0c8e19d434e80b900663f6c68f8d531d5e38e409182c7085900ce1de83b305b2066c1348032833701646878e031c8e38ec6a2403380b217a40cd841b1a1638746a08485058e00cc68b441b8b820a842d88cfe83372ed45d78485058e34aa05cc0591c2e3aa46928d5b1d8e390420d812905424db204cc059077a0eac15884af0bfd01161188ded105637fc02c80451fb639cc13a80991d5e178c2c3819a813339cc02c8fdb0dde19d404c8d1f08fe02e414c85d51d6228cc88a87f10c2a092e3628eb4817311fc02c805d1fb5026648d83b30b5602642d2934d220e12fc14c8a3500b901164158dff0a62375423b8045049619d44ca84b5013316d41de83b30b5602648d8881b05ad026600e8047077214ec09580b9013202aa2d5c6eb0b564f5a2dac0771a61092e6fa85bb0bc611dc0cd40858dba1bfa022c01d1bfe20ac6ea84770b7e016437680450b6a342c13a85bd1a56092c6968085272916f602c86731a1516d64158dd50b6a16ee02c8dc68b6b0a046ff847717de11dc33a86731be901166e584770b7e01641de83b304d22fbc33a82d917860b1c70e8d2b008a184a2d8c485006e184a2d5c0470dde14dc1d986eb0ce2180426280e100e2168e0558c3f2355161e36e8ab08a9f1b7470942318db637fa042c045222a44940428695046114b618d8bd089970ecc1dc86a906ca45aa22dc01d0aa6158c084845b07660eac8a987d521a2430222dc01d0aa607a42b1853f08b6039472b8495828643ac1d190c088b7154c0f484b9096a12548c2443187da0f242a384bd03ed01ee00e8405051a0c148738e3f03de0eec9c9802f00f64f02217c3b5074e0cda216c275054238320f9c01d019e4cca065c01d01ae032a079ca7917e214345fc406f9c22334a02fc01923bd00a61c78860803b0074037801d0a4607cc4c8402382064d0200ec5dd0052142402f80f3085e008c00e842d0b762642014c431005203cc22d886505ea2422014c0f307de00a441b854507961db43f287a5082a0e0c420402980520bcc17a88de805303cc01482f50e8607a41f184cb11c61f943d287dd219a0fbc435854507961bd419a84150c6223ac1bf85ff21ce239a265c5450ed912c62a3876d22aa0b3224bc7bb0fb911ee1e2837f0829118e205929c88974cd4164877081e703cc02f81f383e61b6423d40f38bba03cc218c02912f503ce24b89910a8a176c21780f3098e03b430b93350b7a118a0f9c54f03e50b361e48470805300a4166846280531d74014442187fe440a166d2c305990d0e06e82b0859b1c540798023003a174c05782cd0a9e2642166c0230b5600a41ed871525620b348958299082603cc2178f41215e42ec83982670ee90b3601483db256203cc2d583ff051a365213fc3d3249100c67ba8271248900b608382da805310bc2168031005200b40538523094100b625880f3085a10bc01693830f5500b601880290b4616d421684310ab2199c86f8342805316c42d1842d059a1c741668029006210b413f88930ab200b425a42cd8052443413f8892805303cc217842d00521eaa016c42f004610b431291eb094500a6018842101e610bc2c3842d096618c4263925500620b340168023003a00a4075811307ba0ffc29687310a1215141ea84cb0895174e3128680884310bc07984c7085a04ac21084a28a5b16c42d1842d0e3e03cc2178586896316c42d1842d0e3900c6079842f0a5a1f2c2e98631059a00b42a287b3104a1e744c8803100be14243a084b121d2156c2b847cb81e610bc21687aa8f671bd489783d51125174e3a092c90ab610b4a0c86310bb6264402f8509059a00b43d984cd0ba611ea3d9c84507aa151410547ad8e2a19fa3a0c0f3085e489a398cd810cf2107a339c5e3033518de02c82a31fb517fe1de87408bcf11ac2428f2a81e703cc2eec2cd0059106e139825d04ea3c6a1cdc52108d10d0e35388ee85a71c5406a423fa0ce09a482340f381e608fc217842d05a617fc2ac9419096a19d485090af21721cc42f3819b06863f6a169c27f047e1774169855d01e619242168545102a15cc1cd83ef07ea1f74451889f219a1bd4318926511521c541c6841a833716fc02282751ebd03ce21680f3096650640cd827f047e177445d8649085e125c90c888b0a8303b4956435b82060d6a0cdc23f0bba0b4c2a0823f0c9218dc266827f114a202433185090336225a328c3db25a116f6284880881e71eb42de823f0ce6190c31885dd0c9210bc21687b30bb61f2c4328545099a265c24f86630a1203cc32847cb8f9620bc3b3882d219a08fc2a286f507aa2304422833f0cc624323e5c55d047e192498d86fd07f2198c46247b39176224c445854507aa1ebe87d931a8f5b08fc31886430b7a1eb433a87d90f6615143d786f48f6708fc31886430b7a1eb433a87d90bba207441487b3124a261c1728ec512791ece11f86490aba1bf41f783f90cc624ba3d7c3cb07aa24523d6c23f0bba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26f22dcc90f10da054444842a1854a0a847f045b58456180a2d8cfd504ba3faa03cc079010248622d5c5ab1dde3f1c0dd8f848b5716ac77181b71f3916ae0d981b11e49066e16e819b05ad169e75987da8b470c148db45898ace41622c3c105041d153e32484c68693433c8fc820a804b009400f83488a77151c3b645378aba042e2a1872b0b8d034614680d1021602fa056c0ad0c9910761e4841d059914c628f85848a5b43242ba44fd87de13ee1e2854d27b907161f681c504090ab61f784aa855319ac332803c814b0aa415683c0813f029404f802e83ff433c1d181fe89d7169c1c583050b5216740b944cb8d661ea2243c28d22060e8c15944818c56180401e445b827a0d14181874d032511562a1857082bb48f40ae84f0877315841dc442d8eae2074216441b8a9a036c20d8148886b49b40f485630aa2147c290800108b614fc8dc84c5041e051c20392ae885b13c4897841b818218c451b43b987f6432441491bb0dfa03b43248a3a833b065c0ce81f2871315a433284c8803b0074868434b803a17221a4c01d28390a4600e8290866300746db4329803a37ba18fc01d1c3d0bee00e939c85f3007496f42f7803a3a0213bc01d262d09b600e866884ab00746d8424b803a34e2124c01d08a9091e00e8e44848b007472b4231803a10d2117c01d0661086600e90d68417007440941d7803a0e220e6c01d0f69066e00e939082f3007497e4173803a350a094c01d0cad048e00e8d3a822f007431f40c9803a05e205cc01d25d1026600e8d22810b00748d2403d803a16e2017c01d005d003e0078696806f0e2c898400780aa3eca000c0071bfe1b0c04c8085000200dc01e826d000e01641d583b307720d946e580b900e248e419b8d931b8e373c9c38df8817317a413680590e9e12fc05c84851cba3f6c75a85c10fed02e61dc83b306ca0bec6894099800200dc01e826d000e37fc1de83b307721b0c367836505ae372c6e7805907720eac19c8099177e0b146b6409980b20d2c7128ecf1b1a0c6c1628bbc810b000401b803d04da001c6ff8dcb1b9e132c3618df880cf15142ae820a80831524275403f839e017c8f44007800e00f640d8537244e183c2624007806e00f400380370002016401e826d1bfe373c01f8d211c2638f402084cb00cd00fe02c826d1a0e372c6e381c10492132c2e08ddb1bf249ac01f403d806e29d41d980010756106401b826d07722f8c01e824506c62f746d78dcb0692373a01ec3cb000237fc02c83ab076614c41dc833721822f44575803d0a9a1a3c35c913d06ca209c5ee87a500d30dc49d340678d723b0201fcdcb007e36ba020c05907720eac19c8e611d7e09dc29640379bda37fc02086d91bfe000403386cd00b20ef41d580370ba21734159853b0a6213f402c8085013201a405c8e131c42382c23e87e680d314ec29884fd1cd601a43f340b981720a8c75d8e7f1d9611f494840b9976a2ec418d8e8508fa3afa04cc08500b2344c68581cd0b1234b2042c0590132344c1388d0a806f01641de83ab0766272404282230b5a4d6431386790e2a0acca0380370132342a042cbc10109026602c827304fa381a042c9c9244d01a67308e5508fa344a033c05907560ee43668338808337b46ff800107660eac20c85370a621bac03380410afe1c6a033c6d91bfd01161bc8dac808314dc93e8677098500f602c803d1c0e388418e8d96807b36ac18d831f1b3900ce2e68032806f09c412e8e2c806719e43234007998e12142438ea4800308c46ff86ef0a6214ec02280990002013401b86310bae12bc97186470cea0104003807502e602bc0eb86d10a01001e29b85310a76001c6ad8d5309020212003c05900ce001c7ed80331c2d001e036803d054201a47548e41024e0b1c3a482f9000e4dfc3c0406986de372c9cc876f0f061cf43b590d30bc60a8401e82c723de091c17b800707d20524064406780b23b1c70e8e4704ea17049cc85e926ad01061188045006e12bc6ff86ef0132175c32386750081018e2a680da808316ec6fa8ded181234f201bc01d008a000402682310a62018c05c8041006e13ec0578069097101060268537076630fc34480aa806f018c11880450b7602641de83b30dd600dc15e82d905ae192407684bf022e0a8c7618e991c86170402040378462011400085bb00da02e4031804d013200dc12a80670c92170409182a31b0a287472141238b821bac6188b65263620bc3b391bb143a372a08bcc31255a2d9205cc5b5000101b613a825d1c81018e000853722ce08c4022800100c6013405781d700d9018e026881b00c649c412a40679d523b0c2e282a31c82360c162806702420be43c0877f224a1cfc90a822e80c70ef41d984bf05b200de94b8537076604ac2d140338902153a000c045046237fc02c80330172048c0008fdb1c2e342c707812900c5000608b874f04ea4e5c3f887ef224a45c410c8001006e494c68d41179d523b0c6928e9702521714139846d022d048e04c86ef0bae191c33a92268173026402c86ef0172175c25786470cea048c7ed8e171a16383c6a08e1d050236e2091c2a11ab6354c67f8d4f025229ba05cc0590246073409480b91c323b0c5378e988173073409480590546385c707806380c61e9a019c045046237fc02c8033017207340cd8e1705463b0a0e6c0591a16) (ReplayFast.packedGroup 6 0x248c48788bf121624741e882fd03ce15842a286f3103a20a43cb82c30df9074e1ea826102ea068c01383ff03a6249c470893305fa08ac1b983230469074e1718261004e100445e81d311c9098601383ff07fa244449482e311d1074e0d181e707a2009c1f382fd050e1e6c41382350b8e26b40e98175133d074e0ba871503a508d62a285fa8347098401383ff07fa100c1f3831b082e079c2af81a312ae248c4b5893907a20a1c17e83a10ec64b048ac8886842f157c11a41a3882e0c6c013821725820ff41ff89290802008401581a310de063c7d8421784c2105c2af831b0a8a009c1fe840107ce085c010802b083e1bec98d86850bd6192432584650d264b040d184a51066508c2cd44a587a20bf40f3822304420b1c16190471f861e6c0c7882710da0a8c37a449b85920b1c7bd4465882e0c6c1308545004e0ff449f89532582174c4388943089b14444e1441f882e0c6c130802707fa20bc3b3841f127e4b048b28870883f20bc3b3833f105a1d6401383fd083e213c9608873221a114444e441f905e1d9c41681e7004e0f9c17e93f1258245944364417863609842a2802707fe0ff4201840107ce088c11088bf118e236446488c307aa157417e828711aa105c40e86f50c6203ac37e882d27e20a8c713441790521e5c37e82c71c9d0c6e38a89ac84c305d401383ff07fa10041f385b30b5a16942db891d11a62594499894f0d2a267c0e987151b85074e14382fd07a2079c3cb875727e21e340e988b1112a22040c7837506a6090c47f41d38a9a30ac960888081d7192433f4027804e0eac20f81d3004e16cc2d287150db6191c07541d3804e0eac20c406d8446088468a806d1c2d03ae11182211be245bc6e382a311b9009e11182210a62098401380eb06360f641ee841703a61b548b785fc83a7088c11085fd22de008400d80af03a6088436f86250936173444289530a06119429c4417804e0c6c20b92c0863703ac2988225044e0f0411082a31b8903ae0138225004200ac11380eb07224a641ec886d12220f040f588bf03461132075c02701d6107c38a892083a7006c01581d302fd03ae20b83dd003600ac960817f0b723e62013c02721ea2482013c26108320f741ec8531063602cc38a8221044600c431885ad0b4a006c01580270c4e126c25b80eb014e05fc44289530bca22d218dc4a50165098629885b50b9202cc1ee83d90baa4b0413085fd11b90986111822106361b5413045fd8056006c0bf8221111a239443485e582a217322eac5e5258216e411085d48bcb1a3c00d802b04424b040bf85e523aa243a2f2c22105463e6a2eac2a31fd117361518f868b93107c2dac223044a089c11085b507824d7425245b5882e088c11086a5094b1c54481431b86361292299c10305ad08fe1118221047d14c647c8221044645bc29885b30b4a088c00d802104ba09c41398ef71fd63fcc1cb85330c8d14c6110822322de16cc2d2801b00423f4c7f082670c8e00cc77a8625258202ba272c225044e0f6c108941707810c6e139825d1e3905d60548717261a02a48d9831b073616942db822109ca1a9c0ba887110da21e42da886889cb1c5c0eac5150b0905d6015801b02fe16942db86a702ea17242d2801b0042117c04680af089213920bac5a50b6e1a9c47a88e502ea075218dc0a90e2e0c6c05487170a621614015839b003605fc05487170b4a00842db82210a2a147c35385c9089202ac27285cd10ad16061ed8643042114c605483db04f7089411080e1056102a61cd80a925e621d44a085a5003600ac2db86a7030a16044b940a98736006c015827b0a62061427c839b04f602a42f288348a6309ec2a992f084f70e6c2d2801b005616dc0bf92f30d4e14c413d8899128e054c7cc871312a509ee13d81550a730544453427b804200ac7cb86950baa1c2c265827b0346257429c88cc8bd3088c010802b044e069488481a88bcb006c015839b08d214540c2851f0bca4c144a945e5804216b422e85a50036112427c88550156214c0aa8466815302a48e485a500360e6c8e38515089200ac0c285b70d4e045401080ab0e2608842e484e50b9b022c8ea887089cb088477d8ed923a63c1427289468b93006c01581850b4a16dc3538877128626242c0c15503a902a605481150736088c00d80210056088423485150a3e1b640c280ab04c223b447288f110d20dfc04585c8815302a418dc5630aa607a41cd801b005616dc2c0818509b643041d5853e815302a408a85cd0b0a00ac1cd801b02fe16b42d280210b6e145428f86a70a62117405584490bca119418d8f970d2a250a2f2c9730baa251a2e6c56520b114c61cd85cd10f102a62d685a5015214c4313427b804200ac2b385fc815304541cd801b004202a4111822104c309ec9678ff104c23f7a2edc3710bb5178e17989208bbb088c11392028bb74f3c9d445d78006077a2eac8a709fa26922e8c3ed07de23622e6c87127be219a232c15302aa226218dc2210b9a055418d808b107d0c6e7708edf1db6119477286df0da63b7418d8ee68b9b212c44c808b2709119e2e684671f4a11e47cf446788ce11b47d045cd9dc23b7c2308ee28b93474c36b8ef889d30e0495244d389a613a22e2c37306fa256a2e0c3cf27b916fe41387a508f516f600d802b044e088419c83370d4606022ddc8d90aea)) (q (ReplayFast.packedGroup 6 0x11961f7855d27c510867bb84b6881f0be410a43e58e12147472f838f0d66194c32c82fb0dc506d61e4879f0f4243243ac8575036a07d213bc38b04ed029602c80a4800f016400342df87b20b7a1dec4770b210d760e18a0a868701647d9402580320092199c38b09ed08262b0820884630ebc118432b8e16132a190c63d1aa905ce202817286330f8c9dc4277880a09da148c24b05210b461db82d0862f0dd419042e180b2484210cc38b04310b5e28e85ee858b01646b742bf872a32fa118c3bd046108be384822e84f721845714211851a355a054c4ad0f7208f2043c35d05c101b62fb8570805703847f34021862e00ac010405d89363e04162907a80570f6c1128221056203a4112822107b60ac406082110c6209642c088b48043017418b8225044200ac10882b521860f8c010892d010e08844e94021929201b417680e1004222ac110885b07ca1192036c0211156088415f402b80ba0c5c0368631044a088413d82d7068622ac01080a91266096406082b107be00ac4a440a9844a08841a180a884f709ec49b82ed10bd09ee1108225068609ec45583df12920f9420742bf926600ae1f2802b125102a61f588ab079207943188223044244bc0a4881d104a0dbc39680a9247a252418983190f2e0afc16190470cea410a16bc2d7108e0bd447042d785da0ba441f41d386de3572043c85105d623b2036c06d062d017618b833300ba088c112822100da121c10882b507460f8c06082d7114213c43ab866f0222130425f89830656232a036c6431301017615e805d062d01ae15e805d84460894110842103a60f6c035872100020ac422f84af097e01b4111822109ca021c701805d1c611396707805d1cdd0cce1998316873b10341e0433386660e7448144658056213a207c021137200ac4b343e58792176a1cec2230442190c2994333844a0bd41ce885f02fe218c1e58333221620ea1cec22504420d0c1ce83c911550e76110822506860dcc1ce888911aa05fc01085d111b24f3c469882d0f42157497c8175082a1aa4464836f0bb90e76110822506864bac1998221073a22e49b093cf0f410d0e1f18342873b088c110837704ca09c41be896b1c06380487389568667088c110827305960e8c202836f06ee099413882110062259c33c9046862f088c013891311ba068c17488431242242c1b9817f117e248c1e58273059610141bb8910859715f49b042738446089416c82d70c92150211fc7e12375089e111823f04ba09d483c42038446088436d916e82ff088c112817e83a70ffc27241c38b8a25041bb893e8347457c17a82f112250606276919082ff1034207406d87fe4b1c87c84e50db601b20bac3d706ee1052015c8ab0a8e2524111801b005608840ba8181035e05442e0817f1f0e3e241f6825d117906060ba8223044e060435984091ce20e3c1b2418182ea22ac4a4818100420f242e881a3110e14741c781c3082a0df448241c391b205dc2e883c904421e7c3d090c90eb243342dd82070aee4eac0c580ed0296175a0d1c949115605d42e893db02ee0f240f28223044a089c110846f0dfa1aa40d1879f0f4243243ac90cd275a15dc27893ab094a44bc18b80c103861e5c1c7829f06ca0da42ee903b0746062c15882cb0aea2d7a0d1d3db08de1aa41e48223082a0dbc9d6837d06d21d8c0c58575117905d64a488ab02ea101c0d181c303a61aa4101888707de4f6c237420389fa26ca0e9c223044e0d941b782cd1365068e0ba8407129222ac2098223044e1acc0e985f506ca0db41f2870906de062c0d181c38f421d64228887c8347151c1e48221082a0e749e78753110a05449d181c304e623e20c0c8ab12924f7c4cc41758446089c1c785ec81530f7c19340218042104c05491950e161594290817527ce068a0bac01b005608842908515030205d20d1c5bd003600ac11382210a2a1b5c90e41758d961af419e402182ea104c054846506de00842de83df1156068c1c188dd05e60b9441f88e1253e0de445e853911d1068e43682ef10d105d62328021110e0e0c48240218a4200848e389be804322ac232836f0042104c054832707be4bd40d18175253e233a010c3ef0a420dbc20980a90b5a008401585b7040614e435b81ad03ba0dbc193814b066648f437187570e261dec4b34327844e088419c8327066d14e62b083ef0a9a0f2411182271eb214e41d186a9237914e6111822704421692232c8ab0a72104c0548395044211944d945a586d20d940c583a3040a0cdc3b1814b274914e620980a90b5a088c010802b0b6e089c2d286b7071616f41d183630a720692232c3ef0792153423245a5882602a42d288ab0792257c4d9887d1b5a14e4467446588ca4afc20e45a584460e2c2f483688aff1594387457d8f3e432441484168a73159c00d802b044215442c4857f0dba14543678a0c8a67198c24342a58e2615f2151c3710796358437942a185423d4c15282a31e9914c62af9158894b151489e4465a1c210520e9c1eb03a5107e1e49257249d105e8dd93672635103e33082d886e7088c112840b0a650c8e2ae86fc863718c468642618a1a11520e9c6eb081e43ca0d1c9810bc6217a0bac93712420b944c0402782ea0e4c0598027074605d4113822107260ce411187150d9a00c448141758346009c1ff840308020f9c0ba826103a6) (ReplayFast.packedGroup 6 0x21fc286899a8213151408483dd10fe047c4da870d11a237ec958855f04fa25843b19158823f09244da4109821221fc2128511136a263c4d787090382110c807410993b61514215842911a2079c2af87990f3e21fc4bc894b06fe5052048c00b01221d7448c82ef11f502464bc86091369002e0b7855d0a8a10a4215800b11a2079c3cc87850ec620743ae891907aa1bd44d78631010a2164084821712f20b4c498400b801625e4010c3dd080200763ea856b003a433a005c55d0a8a109408f800b0a2214344c7899b004210f46e8400b90b221fc00587331335002e43f88590aba1514212850b131e029c010800b1ba100861e583ef085610a43cc8785103a20b44d786f50dfa1894010400b801600142c9858f084e375c681848d012237a439b9258823f109421381091bae37440fe887f05f6266c285898f091e3774681811f1ad207ec00e42fb90fe449c179891883fb10946e885110a1a263c21e899a82130f2c1f7855d0a8a10ac2c9858f0b2a10a43cc8785103a20b417686f50dfa0bcc32687f924550076084801c82df22b421a83f10aba1514212842b084e10a40b7887f03fa216430385710fbe1efc244898f05f6252c4ed834885f7109417d839f133507f6886849112f20f841b9894a82df07f44688f6512960bec0b7899a889b0ff438a9118886f100c3889118886b26d41f881fd11a2103e6c589ae87e30cc44d443e58e2a1f620fec55f03ce0fc20b7c16f03fa07ec1f243f1885210ac2a2860687cb4cac1d280d30c32086401783a30a3a3ef410642fb8a920bea0e1c0fd080e155c106819f0196070c1b540fd81fa4cfa1cfc43d0a3239d21b9c3c506fe10ac214806d073e181a124c56d04910dae052917e86bb1c6c114424987ba1004124435180ee17c440f4349866210942138de31bae0d246e8434b8e2a0b7a1a4c48b0a49031e28a80c686870ee42164331935e0ca638987ea864f1c2c3f5431f8f4a0b3217dc4250856171c34a84e685f30de420f42f78c6219ea155cd510c620aac8ad42cb8dea0b163188d508567029c09742a98ec646ea153c2a7058909ae8488f4704d641e2148d0c9105208fa13ec42908561e1213bc6250951010628685c70082209429482738f3a0982138c07d1031070e065877d017d00762b58559038609c41d983ab22a60074860427183d2125429f426d817e0cc2132c5630985006e00d83e484bb006c207409f8036027a0cec01b0339096600d848084ab006c154424b803613aa124c01b0691091e00d843480f7006c03d40cb8036032a0f9c01b03e5007600d801c848b006c1a5423b80360a42117c01b0651089e00d831e844b006c17d422380362eca110c01b05f1086600d82f68417006c13b4203803609b20ffc01b04a9076e00d824a83af006c12441cd8036091a0e1c01b0489070600d822e837b006c10c417f8036082a0bcc01b03ad05ce00d81cc8253006c0bc4123803605ca08ec01b0251045e00d81228193006c6d040b98036045a052c01b019101ae00d80b8807b006c01e402f803600ba013c0a5047500863188e8c8037047400d82030036047411182210062008433b802703fe2602013c01b044604741108031004219dc2d985ad004e1c3414c806b0ce10086111822502fe0b64010417f8042088c08e82210062006c36683f102fe17741ff81c30b6105fe111811d044200c4360801a804300840e08299004d006e0ed811d0446088400d817f04ca09c4823417f823a088c110904b04ba41b200dc11d038207fc12c897d0a8a0084178898110a205fc1b989831196006c4ad840504e5006e08e822700422604312896f06de280c111801b044209f40d781bd045641a4823835104ce3efc9308f1284fb113443a425983fe047411386df238e26020ffc1ff0239070608e81c103ff0bbc01041c1823a24b41718020837b21d41ca89408347197c340411d823a07040de81a2838322f40e088ed03b706f401341c1920606f446e81c1111a0bcc172883f11c205fc4828273074612420e0c1bd11ba240c1e5841304460b94470817f120a0b2c139836f07461014193835c837b0a64010411d844a0884013811d07b61d7415980c1111a18c412c41a391ba23b40d182e5107e0dcc470411d844a08849168026812b0f84248408f81be15642b5810503fd021606f914e80c3432421640558c924b62028d1910a7d010e864882927024b843e240398f720154281403587960112004c221005e0a4c04290532281001e93e8eff06d6406c00392011f2206f4004808300fa02047f6811d026a076c13389c4801349f477f800724023e4401a836b203606f46ef84cb200e0254281808f08fa407c8f687b10e7200241338fed0686493402881db026e3b444e54009a0363bfc7c881bd14ee49440ed8061249a3fb2003d27d1dfe0dac80d8ddf1ff609f40e084370996401c04a847d0072407c24d800900c2010c7f680071f2110de03e8081023a04d40f089c486d71b6481040959bbe49f493780951fda020c1a18051026e3b4436a901b1dfe3e440de8ffb03c645a204ad27d1dfe401c80d926f1f22138401c847d06d61ec439c80950daa3fea1b5c039086d02d603280b506d513de29181e289cb1fec40544cb891a2062186c6af061a0d9a260c4d51019049637181250dd1126e01c847d2311121e00c80150351))) (q (q (ReplayFast.packedGroup 6 0x4cf46158c3b19420f6c1b9c4030e1a4c2a1abc3050f790d3e1a78cf90eba0d5a1a7cba519f22b1463a854507f60cfc0778b450ec64dc41eb8759219a14340fb8241a25e4f146764089a48601542158089152e1d741738a848113103c02a808908560dcc1a7408988560f745328b7916b2022438a92b11e0e09045c5443582ee299456d8b692676127428685110c622e746a88b9a8857109c2158a51152e2b1c2a283f9067e03bc3b193710eb2433491e84f121b644bc27180c10c6244d455f442b884e15142148c77168e085c3b1875918564adc65144298a8a0fec38a92b701660e3425e81a71f62063c5948c2b1909109e5bc82eb16b110963219156881f103c9218c76881f015492183f185d62ff21a9c7650f1e2b0c8828cb926d20dd417e835304862fe21cfc5450aba15cc13084cd19da0b1c6724373889a0dcc3b3882f26361c541a44373867e459462843578a8a2e941fd8c3b07aa2b1463a833f01de1d8c9b890cd0a1a144437a8ced058a33921a7c05506770cec60582f117890cee17382eb176d0cc638687d885bb1c3496042498c3e190434141d78ad2075a11bc35722b1047e00c84da80ab047c4f9805526e6287c124823683af1c0c35681d680ab290c16e89df00aa157451f8249145e0fbc08f89f30aa2106c19889cd0a4246a2198c249145e0e0c50342dd948601542ae8a3f260a2902124c249054b1c5c3f54249947e01542ae8a43248629020b6c5150549015602a875d023e27cc50a816d145e0b94198416d80aa290438a811f0fb227ca086c3dd1bfe439202aca4100aa2904521811f13e6092450a9181143e0fe42b589df07ae05b441486fd0c92132492a810d0a5e1f0a02ac70900a909265208055023e27cc7628a1f0e2a0b7202ac0551486092419d823680ab290419d8a2f07de01544ef83d702da20a437e83498c9248ea19dc055023e4f444f94055942a290408f89f300aa172c521405580aa2902198c213143d015608f89f30ad6277c1e9816d1d8a20a450f83f90dfa192492a84c900fa015216ec2e5145d01561fc852f06420154340429785560a5a164d11d0cbe1ab426881290476096e30f867a846f08dc517411f9482096c384811e858f03a48ad425b823e0924520811f057a394432f911d081240dc16482c71ed6096c7fb42499822287a122c3fb03ce4324414834f0f2d05b63ab87db103a10b4278912f21b628fc0608631031244d451e411f9486047c50f8561052205b45128245142a0b945208a2f079a20743ed85c7064228f44ef92b3112a28fc2a286f5049215c2122c245145e047c11b8a1e848b05b4512811f143e290c148881d0eae290412283db09e248f489780c102a218c44e682b70e2a0e5c4ee416d823e287c52182910ac205b450a82e5148228bc40e87db07aa0c844ef85592566437c51f89cd0a8a09842b886f5147a0926162829682db29040b68245a826277a11bc2e9140d05b61ef811f143e290c148881d0eae13c491e912f21b603040a586310d1e0adc1da8a0706760ba41c98a2e823f290c08f8a41142a0b741698372807308dc9428038823f2904521816d144a0f4416e811f145e091451480451d1227342e391271479091614683fb080a3acc503879f06fa105208fc11f049228fa0b6c00b145e0f2c16e828d22fa0f8c0f481bd1452011474489cd264a05b41ca8a3f1cc6151425286f50d1e18c4640824521e10b764ef8331145e0f242b083fb073e28541468349144a4f6c37e864905ba43fc9d683a3059a3acc3cf42dd87f61d8c3d091bb082a03b41b882dd080a28a21cfc33106e728bc1778a0686930f242b083fb07be43fc503882d0ec61e8437d9381082a1aa40c5836f06ee416c514433193be0ffc1eb93b7142a0c849778a29071a2182190c54d0eae207413ec725225d092638c80d482cf059c890411f8a8a0f441ff828d1d66207437a86310cc61eb2007c3a72561002e1c99378800b002c002800f130a047c109893b05d2241a007c40f023d002e00588d1001e00144da411f80162342007d3c3135d002e1f8855f0016151c0f2842b0852003c1eb852b0f0e09f43af88250fba436c0c4899a801f002c1eb800b03ca10a421583f10a8e157c3c388252596002c1f885470abe10a421581e50a561d7c0fb80c1226900161f8855d0016151c215842903ca1e1c41292fb001e001408f839700160fc42a3842b085207942ae86070a121e1c41282490ebe4d1c3ee83310e2a23bc092832113150cc600581e5085210ac1f885470aba1e1c41282490ebe4d1c3ee89a306430f5c3bc400f87e215740058547085610a40f28787104a09243af832103ee0304007432187ae002a08fc00b023e0f5c190411f885610a41f8800b0aba151c0f2811f0c0d0c8600583f10a8e09243af81f701821574215842903ca1e1c412800fa5261bd2002c97907e215740058547085610a49a387dd0ae607943c3882504921d7c3d085990b2e00142c9858f0b2a0f241f784150aee27b409390db0dea062418e8725001d0bee31086828493002c1f8854703ca10ac214855d0a5508f611286e10c3e4ef401e41fd8a3a0e5411e84ad0d46177c37181790ca60c843dc41c18c6212e20b7c56b020a1322084c38d21e9002e198800b135103962df93f28017002c456409181a60394017400b82de002c0488109023f) (ReplayFast.packedGroup 6 0x159c0f5854d238e05b428f8509199600043db81530eb61d7c3e48827225e18c4259853f0866134a068c5510a3e4b5a022c04501130a9400e4045808a007466a80d10afe335c5c9856326ee03b48dd8763219a47242b193770cc6099413886630e264bcc33d8631011103461628cd48113158c66585490b8e1bd464583d51c6630940748c7922ba034488b822725c6043c22c84c4808b091c00ec055008a007404482411d8a4dcc1ae4241811200746698d7700a903562a68c2a81130074022805501120352088cabd0a162afa044c04505a2022402a82f3022201548c083528223103c02a408985a20154044804502221334672824105e630ea120c3cb22ba31e41638631029633b4286804100ce328467c824108610446168811105e60152173c38306fe2f4a088c2d1008a0b7c205811126e630ec2a2828d19f244b48a642df88620152168c01d008a0b447628cd485a3007466a801d01120b1602a835f28263092120c40b0dd60a341f181eb078215b42ac870505a102260228055003a022410984428113007402a80450112035655a82ed04262a5a044c01d00aa01140448d8b01a907fe1f585c081ab0354109840f07ae4d0c0ff84f10f6e03049d78cca83ff15143ac875f0fba209c162857081ab2cc417680d4821b0b2c59b40d584262c3a044c21301a90076044801d18e60154077c2eb17f1007600e80898426011200ec045003a0cc404480d3a4862b12044d2430ada1ddc354928918ea32ec04481ff19421d5c17e83750f160d545fd40898e1a0b7a00ec04500aa007454b8ac7158a100404483e514a1022638a83f90a8a022455193df157e034c26682ab1579034e2ae88152672192491d8a84803b0154069801d021a1d7407784cd19422d1467293df08f903be2a28241168e328c2f080ee848315742b987dd0eb207fe65084511689043600e805501a61c541f2810d0aba07fc266824105ce109463342e787f20b9c31286830d0218c43248fb5225d0b9e02a82eb17d909062128b3683ff15742a285730fba1d640ff8b0f08a231120ffc54507f20d2440a410d87e231da00ec0550802043461d81ff07ba00720ffc4290aba33e2086c4010e2a043438a805501a609042ae833b099a12040ff849d267618c428682e718ce354463641ff98160fe40ff4481961e0b9c57f433b8aba01542a285730fba1d6419d8d4708a2304a19dc5450aba15cc3ee90cd161e2bfc58e83f907aa171c40a86f5167619242b586312501090663b82e71879034e20080d3099a0cec0448cf919ca15743ae8b4504821f74130847d855633b2120c759219a13c43db824085ef4a4c67641ff8aba0f5c2a28c2d0c4a07fc13082ab186507fe3ed87dd1052433437e86f50c920bda069c40101a647fc0ff40d387260f64069833b01de115e3ee842b8eb243343de84f11cda44ba077c5450ae6149c2ae850d0a2233bc1558ce681a710045a280898e2a120a022c0550112011475c8cd2808b0224077804501a6157c21583ed0796359c5628d63197611361bc8d7a8857022407780451ace3352069cc110e122e92022c0d300aa0114090c2f514f1011602a808901de10ac0698177204e011417a8bfc808b0a6402a8045089a098409083ed0a8a46ec67e876321921d9c866879f105e12949f9847b26361a142e1922b09ca1a5a022c3cb008a0a342a2857305ea1f6c759840517bd11363ed90c9024246ea1a9c2f5176d034e02a808901de10ac0bb8cd719aa2ad42a282bd01a6309414682250fb609842b98ccb099a1d7413bccc505562cc2112d0c91d6645942028cae81a72ad44bb854506a62cc423e84cd198a11341308571199614243128d51087a456c31c8277093e034c22b8077014a0894694444d800a0f543ed87dd10524334226931a88fb00141ea83fb0a8a15cc40a87db0fba20a4866844d8f8a17ec37a86850bd6170c31987e888572e4c17a8b5881df015407784430592286a207c2ed08550e7e62e82eb17c90b1670885110dea0b1466242c98e120b22077c055169a0e7c20780ef1435110e66a843185da31d2077c75d01dd10ae17a8bc481df15140778c5d161e108e21882178232049ca0640ef87f6151410b80ef05da1d8c9b88b310eb24334708851107ae07dc8978cc501824ed206ac35f01a9103e55a82ed152d0e7e63b82ed19ad0d7e1798c0686a7031499d84311c220b6628882298556331206acc0b05da3092044c05501122b0c5d18d4d193e03541a9822907fe198438884230e0248d4059855b0d520e9c11b82d906be32e21a9ccf719ea0d4c1698b4286a72e8c2b083fb1586353464f8151101e04249b440d580aa31cc06a8cf700aa490c114c70d045103565d183f71a9a327c19f8cf505ce30e41ed83528113022498480d500aa02242078ac500aa022406a840f07fe10ac221828d19f2169c1cf444380aa022406a840f086b30ec1788bfa885710ac67c93b7168910ae2af8055187610a65a29339093a4cec26686310a1a33946a88cec881f103c563842905a62942214c3fb0a8a4edc54284bd1a8d103e169840f0e2a4b1a207c55f085230f45a38d470eae43248ac81091979035602a808901aa490c5d240d581aa2e921a7d0ff0fb9035638a92c701aa10d2044c05501120d3c5d2840f18ea1d7402a82e71875103e5628c750a8a085c5a287630eb2)) (q (ReplayFast.packedGroup 6 0xc2c0f94331a7ea110c19845918aaa44d48d684b48b1f065c9ea4581903e04ba2bfd2e7043204ba2bec4051e2d0e26384838902f24472051c0a3013a00ba243c0d91ae10b6e24391ca8407041c10182da8acf029c09b45659b1e076211fc82d0ec608fa016c66300590c2e185816325a914e617782e5178d03f620380fd041a14e40994557820a08322a7d1d11ee204b22a0cc7b1982090c6004539833e07ca14dc29b0f2d0976082856b04b90f0e082856b09720976264825909890856081856b042a13240d0819f098a07cc93883c3096a110412e4159880e04142b5820d099206840cf84c503e6096425c414f888e12d209dc13b02b20012009c14f00250c262b4810726d501ae03580a10a71066e1da830903350866080802e80d71afc2c383af032a066410c806b25cd14e62c38105032a0664035812c8a67147421d452d88124fa2295c09b005d13de2b4840922624794704870682e3029c27b416182c205c4017452983164702147c28f25cd149e10e821f0f2d140e32487ae870b1e4c1c244ff948e0df452444f589ea0ddc3b944f594e20df454f44eb83b60ee2148c2910ead139e076854e89cb0dc452544e181f600ba269c36f0dc5057609d815c89970dbca0a436b86ee29b213cc3ef27b64c6c10b876304f108f62a293f281971c2406541c38eda019c3ee87590e4905fe965915681ef4cbc65d40d7a27615ec704833281970c1420486b31cbe1d141c584390ca6196411e8525070d029607e81c301ee05fc1b580a5074a035c065822125a913060d38fae897b196401e44ad87b64ad223dc43308f512a617789d4894f0bbc57940898e4602221abc38b06ad12761c690f8891f196c3404459813a04c21dfc48f098d0e1e373836706ca186c7024271870e10aa0dec32107963a24122829d225d01ee0de83bf00f502f63428271017906d61e485470abe0fb40da857100da1164787400f8e2a0ffc993800f092911f61ea806687c710148cc41298cba11f2068c40503d20f8c14680dd21e20f940688129023a3ada24dc2ef17ad03ae31880ea892f0e0c5a5407b871601ea0dac3c9092e06d49b08757037214b224bc577079206d40df9360892b041c331931e885f063c1f9842e891b062c407448b8a2231aa244ca5d0a222dd2241c6411afd12061eb83d115a9103e20785110a1a319223ec61d0d0111660d9849681d30f8c07440278bb2009a0dac547036909662d7825883fb1c240fe44438dda13021a8c48f06a10dce1ec83728497101412542718b8609c221ac3d70f2905d61f4817480f70f7c03d443387d60fbc1f68b7e884b151421244318a8e0f24036442f82a2203a216c36f085510a65848069160d09662cf8258884f0f440d54425879601b21f8c04b009210bc8ce40e998f203a41f844238aaa111427f426fa3863a44253426b94aa143459f412184d60484794826f20d9106e3b190c90eb243343ed8778881f2a542858a9288034d3c33843f1856213d41f2c2b70bb20ac21eec3d7105a1e4441743c184c244443db43b98d0219fc30d8128873f151c2a18b2e873b3344648854b16690db69d687dc86bf1f743f287a5042d0d767f191ba86ab2e642868a6086a71bac146839c8693157c3b0434187de1f6c74387e4867f1b8c6de871a86770c141b643318c8a18f401e42f187de11ea090c12104d50bb679f83bd0c1a4252020c155008101a61e2806885d733cc2858ce885a3007c00a8184846f1aa411b42b58a1a30ca132cac70a1a33ba0b3cac50a1a33b2093c11d0cfd046600f845c8027064c1a0801281df135c0b3408b8716416a003c2650116001c9618055086a001c045805507b60464077816b18e5046600383db011605ac3ae80070116015432882b52486109c08c82eb024d0466577811917f9049e5878c770233157c2a283fb097a13c409381190e5d0ad663a82eb17f5001e02a833105a2001c17882f315fe2da41958c38842f0f2c9d69360800f0cc416882ed00aa001c17a8bf905ea151415a82c716b212f410b84f115dd0ad62a28d67168a108c5d2400786620b44176805519a62cc45c9854519aa198c6b38cd707f612f427886430182049c3e18ea30986001c15a42ed80aa0e7c1768b0f18e62de4195c54d08450b4602a82d1204e0bc661282f117c90b46195821100aa0b4466a42418b86090218fc7dd0fca4eb418f433184260cae02a840f073e015216fc3cf03ed0a0e37185f90dd109961cd808a84830994915416b872e4682090c28326e9038e0b580e313d102d60a187cc8117022c02a81210089022e02a8045204e015400e8045016a022c19582c70eba0b7c216841b07060902195cec505a10b7e17a8aee81a31bb489b408ba6e6015438580d10656069c7d885cf011644a2168c2f517f50b1e1f783ed174d0b1635587d3011102d600e8329016909963fd8264823f047c22440b585be0112002c00501690576002815c84e3001469f4013800a004a008c0050021099600287d0811300142cd4045808a00741528ab4808b0224022424789da2032120cb5907722ff2112ca3725c6445a0b6c5490d2a1bda030c00124810116022801d00c23352087c69b0d42076a030c0551662043c5c9923719ae018462e816d184a351c1dc875682db1534321828d044a1d5c61584f119160304828406180c20cfa087c5511662) (ReplayFast.packedGroup 6 0x270c65780cb19ae504c0428c250c6211f20dfc54507ee157c212844b05ca0dbc5a381bf18790d5605c867a8667156404280df25c90626285818915f90be695c80068483004403c824117250b66070856703410afe1aa850b0a22298a137cb670a162d92136c1a1000d09061748b588467151c2a18ad8845f004466a82e917f508b62b78ab505b201ba0eec45b0f2d007640e882521921cb410285292479004600e801105f20044117822d03b908be03c801116e2077450c832b160e504c624422d884231220eec01103ba310c120801c83bb004460282ef17790666032801282eb1d640094011803a01e40088175258606641ec83950a8a31f42ae8b7d07f6001c39a8b1308561d8c3ee9381237615c40c580ed0a1207740f0813303fa026c066822e83334b0c5be8199015231ba0cccc0f072a157c0cc800718fa0fec11685090a1607f4634422d87ae07c42af8545065a15c41c98c5483fb10ec053814b091a0782061c14b018506667b28b1282eb0dcc008c01d00220f7c62e826d045a05d46288305057e31b20bac079003a00440cc8c5d086609b40038735072a2c3c2af83df085620b43b187a10aea50540ba81fc845b0e54003873518ea2c3c0ae85090a162f1463380a70c4a09ba0fec34d0df62f2a0ccc079003a00442a2839516f231741f680070e6a31d40fe823318da31442af8198837f0f7c22b80e680230074054826d003a01e40df8c5d0666286c6368c0b0abe00741ca81af18ee0044284850b18ce029c312822d161e0f743e286a9070f02ec373401187da0f2c2af854501ce4cd47878067055a1dc43ee834100ca18d486680110d221292199cc5d181e0bbc5e4432d8abe151403385710fb61f741228759053e13c2136c07916f106fe5bc8c5d07da15141ca8c750e1206fc119c709060a0ccc359840903160e1c2848f0e837f06fc628419983322c3a0dfc39520060ddc5e2413b8a8e0fb42af87db0fba43243ac8575040e15dc09d89ec8323029c05d415d87be0fb42af85450ae210c421687dc81b701940ae81f481870e441ec8205040e062c07681d90aca026c05083b504d900ee2af90c926f615d410380db083a0644276401387a6072c06181f50076004a00ecc45152e01e42698b79003a0cb41fe81bf04650ff62a2855f0ae2270c1c98c50865b104c8868044803b01e4269924315360dcc5be801d065a143463681bf837e2c3a196c5450abe15c419683938fba1f6c1c983d907fa0c141ab8f17162900762b7910d00390cb62a2832c89a7134c54b44ed80760012269c07909a62de462e81b5161d134e4ed82330eba2de42af85450ae21f748668c5d0ab208f43188a1b01be12e205ec633017912de3188084865b270c62a4079832a01e217ccc4304834b0c624407980f2090417c832d2712318217ccd8b065a4e24196824100f2310c54880951616318c2ae83c10802316a120c2f9000e4e241208079191e06540039389000e090403c8c910aba2a84200808f19120f0458c44938fba09f63ac90cd04f9110e0188f712385090617c8240888314448ad8cc4848309040cac195000d0f0e59682cb165d090603c8241065a4e2404a8b30865b15bc00e4241800e151c03c824107f20cb41a5840107850cb612083f90a8e4e2419683c38ade05bc324806f0ee10cb61fc855d0a8e15540b783c30c9203041eb832c880307ac2b585a502dd09060f58401069604142b5816f098a16942c0824105c62fa2200d38919b909069c48c28844315742a385710fba43343b881e507ae019c3798517048101e611080791892001c0ca822100f2001c200808f160d100600384010792001c1108079151a312c1f7843f0c9205ba203c2e9176108860038195044110062b6810524e5088611082f9a1ba001a110c22100f2001c0478b1c844301e400383eb020a15ac264864919460f2421f8aa2834303843218b550055067e3ac90cd0b2d066621a8175178901e6003819500f10566053933680f3001c0cc8079012a2c3a03cc199000e31d46c581a1080208cc17c8407020a15ac12e84c502b2155c264860100f2067c3ff867103e618b425b92e70882088217cc1050ad6132432485350a8e0be2200c6a30aaa151c20981eb0ade04142b5825d098a110c1e181590992499430086b7018214d4200871b01b613b4269440f8c62019a119ca970a1a31b20dfca970a220aac63341699e9e05a40a3923e834307ac082856b218a068432485a5037d068608290c50caa043c2b584c5080e0c141c585570466067c0d0862503e60dac37286e1092602ea1b5c1731c56045a0dfc5470a6a06fc3b88c76837f14d4207845f06d62a5c1e481bf087e107c67745a58cb6110c0ed80b9088a49921b5c5350792151c2bb87590ebe1e84413841506d62a3c626850d0596313a1b5c37906d50be63b88a9d18ae0be4638459985d22bca0ccc00721ba0662243c0e10c86455c24184870d063a8c25b861b066211222c0c0e10c8612dc24185808333001c0cc80e10b0f04140994199800e16640cac1050ad6161c0ca8199098a07cc26482b324e116660038095000e16642cd459f85ca2c0a2cdc2e515fd166617283eb05d229ac08290c50c920f2c5dd843f8a8e15743b8868d064606fc21f45978e4a08f22cac6af277910860708643084200aa024d1cb009e01240964593833a)))) (q (q (q (ReplayFast.packedGroup 6 0x2601b8311018602240048ac7006e002402c80bd0d46040418880c30a0e276c2848a6501160c14125826d088a03cc35793ba8117022c55a40f3823a0c141c5824b024602e4118862e817b016418880c30012099405e8007012a044205ec0370622030c28380590ade01bc080800914ca0f2c19685450a1202f42028305071609fc78b80f30eae1f6c40e86f305de2a0c0c480cb8c4a1b940b9925e817b2994045ca51150a06f455540898e12022202cc0370622030c045840d0cc20162045c3110186040401b8507065a00242a280bd158e15c43ed90c90622030c1fd84ab27021aa40c5808b156a0f2c1a08aaa817b296c52f82ef14b1025605f8f6301be089c07f84588113103433084391b821ac405c84d904b605e2004c0370622030c00485090a1a1444044809513b602f42af83ed079611341f081e9196a001c66f8405060a0e2c13f80df0c4a482c1b586e4817b14340808b9c812b022400485110a1a142418880c3017a06d459d86a302d2001c04a8b36817b040428685110a120c440618b9d0d4605a40038b9b012b02fc16b4089801202542b7808913b601ba044c101012a00242888b93006e0c4406180bd166202247088caf26060aac66440898a2214342988763219a08a46688661011102f604a80090a2200dc2848311018602f470886a30196092c136843d1989032e59282ab195502f604a80090a1a144401b81011726063c2988f570ec61924866827701132cbc0be912f0c4a4fea004c0370622030c00481e70abe02240da83ed0a8a0f2c073842513864cd478787dd06de0e0c076818b219a145c11e84a5017a032c7b19365044e168c5ef40cb96524c0c57a40bd8b860ab43b885eb0d0a18a41624089812a00dc18880c30112359c66b40898012157c2a285710fba43343ed90c91386079c04a831101860fec3b884ab270246ec35485eb03160634076808913b63d8c9b282270196306c4ac8cad07aa08d405e806681131aa4188808b219a1d6460d8b25011213c414f912e81971014127833a8013002401b81010622030c6b38ba680b31c2421c902d1b821ac4363835480130254080855d019600245b183ef092e1092004c1011ec6059471983e103d215142ae85710fca1e943ee90cd0622030c2fd868f02420fbc21282ad066a1dc4177836f0d5219245a88405060a0164898833926a20022090c1011725032e04a85450aba15c43ee8759020204840b380ca824315142ae85710fba43343ac810107de1094156823d094a1dc41c185eb0c521a1456787250441025601b83110a0e030a044c5eb219a436c34290cd07ae44bc86d85170f2e170c3148088806f00dc1c3839115722a241798095139d00de1c3856f02020e447b181650296276c1ae8e3307c207a418880c30a8a071465d8405060a0e2c905820b00b20a4c017824f236e15ec01b818b13fa1c6c35481170c4604848ee8c02838b15bc0e2806f13850e460e98387958a0ad41ae8b45036a33521aec10117490cb60bb82fb8612001a17bd0c906410ad6188800b018507161f6855f031e11341bc81c5078e0ad207cc56f00de32bc4e185431995033e1f683f3155102fe14980f9019e02fa16bc0a3026a04dc07f81f2833703fc0cd4059860a0f8c02c833884ff092c350869b041608c405c811d0c5d09b62aa89eb04da12ca138c3ef087d09b626a80b882534e943ee4127825202e417d812684830f4c2a381f4829f0a341ef938a82030c4410980c281f7155408080fb03e6053c017422d85ca2a2a0b3c17515ad032e5b18b9104fe2b5a061c0cb256e004403c80cb174a0f64061816707223a0c87b83ad08062d1467c87bd047d059e0038ba50abe2b140e980e1168a0f0467681670a22456c67241678a8a157c1ec857113861f741388cba818701e400880cb174a059c1c883f70abe074c003854518762d1406185710a1207f4672850b015233b20b3c0790196059c5d241d3a21a001a0b3c1d3187608b456281670a2208be1558ce4845b151c2af85710fba1d6486681cb158a03041e082f7225d074e003910d168906fe09a8133013607ca061c7dd0eb21f6c86483d3039607d406080c28323038409b828f01430284295417b8cfe1a0430d80b8824b0f7c1e587dd0fca074c21540cb845e004412080cb000e03c409286a30aaa05ec0df85090fae05a40c885f305ae14f42d284c3099201f42704191832206d40ba823f158d06461e58545168e29442c5810d8a220432092c0f10abe08b40df832d024a03841dd826d0322121a092c0f10abe0fdc11681bf065a0e54284835d070e02ec00e84a50d1e49fc09282e518590e1e05382e911e50d7619683950a8a2cec5a38aff0a16162c2fd8b370d1e029c05d927e865b09942c58291094a09cc0da923d09c62afa139cb3b0a1a2942078c70901e108b67b29413010a18c411e82e5104a30cc1398a8481e349d432f8569223a134408084c30d5a14bc1aa40cb8a8a0fdc2af80cb166203c40ba882d0ec61f74103857101da08b493a85f306ba335a0bac759219a13c49e2912e81e3032c5988977000e0fdc2af8ccb07820f7455a839506e6081c10280ed01e249d466b931b0df6192435484c70b0230940ba85090a16331431280a7070d05d62af83c107ae15142b8832d02ea1f721b9c3d70835032e2a280070ade05ec7b28ab500de) (ReplayFast.packedGroup 6 0x43243d087dd05ca15d410380690ae6003603284cf0f821cfc3a5800c838b007465041c38792151c1f6855f08623c3c2b8836f03161f743ac925d03e9066e24d8c168313129c57f4161832a00740b08adb170a4f7c5b3818905ca2dda0c4c02d02cf198c263881b0c4a029c95d867d095e04c20b0c195031205849ef8b9e8277101c0084121814e04d2073c0e724ea04841cf8509032a007409d855f0ae21f743ac81670336152c667419b803a323a0b3c121166504ee56b8b8127be2e42090c0e70a1204ec0b39275024106363ee87e5219a1e9403482e50b8e2c9c9818b0c82430fb42af81210a8e10c41b6857082431514090416781ce04ec93a8195046614240b081670ae22da4172832d16f1059e3ee87590a962d9c1778b5682c3065456f413b8a1204ec2af8167003a2be409ec2ef15c904ee0ca801d24ea2e22073c509032a0074073839f172e15c43ed87dd10521d641ce813d02764c6c3248161079e0b7c0608f6d02fb103c25c41618a6e2cba09ec01d1915039e284813d01ce157c0be8509027a039c2a283ed0abe0f142b8806d0fb60dbc1b8837d02d1039e0ca823301ce05843b6836d096105869ef8ba081cf0654073413d8a12065409e855f02c2059e2a3816682c30fb42af801d16362be4591854308aa0f1c1a0844b00da05843ed417d8a8e15c43ee875902f904861f6855f078a01b41be812082cf15c43ee875902cd062600e8b8882fb1d1c16f416995ea166c13d8ae682cf1d1c4f6416180220dbc4308b16827b00745b082ef169d04ee56b854b172104862538ae081cf039c568411187de0f240f287db0fba1f9441487590f4a11bc0fb82cd068e0a6a080c06918a20b9460f40ff85de2b8a06dc59f1625032e07d84c8817707b426b825e803b0c4400e80c28153207441290c90e5a0814045d0c903ce081c29380da803b0024054801c8107078c0ec8509281d00ee1778bfa803b00747b28008806f151c19583ed00760874122401d842600242a280bd010600745b38ad113ce4c4c5b180bb1ace2dbc2ae83ef07ba1bf497c85eb011600dc137408b8aba2b441ee86fd07ae15c403387dd0c5243340458691044100760418aff010630cc0038311001206bc15e8545017a020c17d80cb01d214241f684130abe15bc1ee8373086a142c2ba941503160dbc61e87c50d520d3482d801d183903ce1eb8759219a464c0fa40e987da0f5c2af81e70ae24cd478787dd0eb2145c09d80da819700249898c248107084c00480cb01064c4c56b80e785de2b3a041c0cb0106151407980ff01d2040407340e980120e541e982130fba1d6486681cb09e6022c37a80c102961a3c31880e88203156c98040ff81e60f4c0658083017a15141098d67038627da079c0cb0106151410980f304fa1f743b68bac81e7084c06580bd061227d2065c0830a8a0c4400481af03ce157c2b887db0fba432486680cb07aa17ec37a931316620fb4212857505de0a743cb8687027a0d14181838481d34a6c19e40cb8a8a020c06540cf8abe15c43ee8759219a1c9437a40cb8abe124c2b840838426020c56d80cb010602f41098b9d0012142c02a9313019e00dc97f8b8e806f002498980a702ee2e9c5c982c707ba1bf432480370ba5033e33087090ba62e6a065c213174a020e0418b3b01d2033c04185450a1603cc59b80090a122d1c31283d5072a032c5948e8921961bd2079c507166103a60418b44819f020c20691491689020e05e80cf01d2020a065c27f0195020e0048395010603cc1908cef037a218465a40f985de2fda079c50719950076053833f003a4bea041c31100120e541e9855f03ce14240d7850b07ba0dcc21a805501060fb41908575082a081c03282ef01f200740538bec8107141c6628507072a1894053844f19ae4e0420b80bf0316020c0b081de81d3359c06740138abe10d41b983d303ce0fb41908575082a081c03280f901da2094282872d050a1e5c10f83450025033e05e80f301d200241ca80ff199e33cc067832081ff01542af843506e6142c1888009072a0f4c0f38509035e339466a8cf9014e0fb41908575082a46ec00e806501f1033e0de80cf196d03e61e990db225e1a4414e81dc81e74c4c00440e986120152067c3050af902f608a80068177084c5b64005a70200148dd409589522762045d0db0bf62b42044c2f505e62b8201bc56f01761c6a004c0090622030c03d800700120f7c18880c3051a4ae400483110186001c975856f056a1c6c00483110186001c14680e1006e1c14044403780120c44061800707be0a3407082b70c620ad4005810114d2033c55a8aaf006e0ddc6864037948e29fc1e48e890479002e00483110186002c00386eb081a38fc1ef80e1006e0eec1a9403787be0a3407080bf029e0adc1f2819b005d002e00483df0622030c14682f900120c44061800b0ade1c6c756803680b3069c7d8403786ba0c44061800907be0a3400380e1056e18c401b81b500b2276c045851122b62ce2045c5450115016601b80090622030c1ef828d01c20adc31882b106ba15bc005871b017a15640748095055e016205ec1b50a8a09ac045c1b513862cac1e58066806f002418880c307be03841ae800b0116276c220803681170c44061835d001603e2044c55901d20c6404a80598a4a0a0a01bc5450abe270c2b8834f1649)) (q (ReplayFast.packedGroup 6 0x3662b480e10aaa4fd4056873b0c7a03ec0bc84c90cd6095419883b7277501ae00680bb001a036416c809900d600dc07993df171103ce16c806b173d036600680e100d6456c06c8ba481cf0c4c18a8e2e81c70f3c3ee93d90fc9036e2a3809f0a523c3a06cc64327ea068204cc00d0132030e32193f505b100ae321802b016e03848284099801a030c1ed8b45013203740fc80e3025a057c066c01d0431030e006875d1666030c2cc8b128187003405dc0e124b502de2108238815b155405d406987da02b2032c0d9029d00e60088c46801706bc00540378622030a00ec0cd051d004e1f5844a801b003400992c31875004e003800d072e00dc009851b014e14cc0f08163087a456c250808103e5004e003800d2586003401b801308060e5c28e870d05061a7c0eb401397f602dc00983d30a8e003408a855f03ce00dc0d7801d072e147401c8ca104563f547f48cf907f601a47dc86cd1fca0c7418a8f8703ea07243ab8fab21921e5c8dd828700c902de0068037112a2d12009c0b70025031607d81be816f4b0c006404f809e468204ac3cf0a86056c04f4037806e001a041cfc11ee2078a01bc00d25860034886803680d3151c2af808303c2052c0c587ed0481013e1d38094806f004c05b8069001a065400e807d167e0e5c284850b0b8e2cdc40e80a7006e05c486481e10316065c0c3804f265a2d1c10480ed056502de00e8195001a01a45c28b1d072e0b7464d855f0a12142c64a8ca307f607f204fc55f025215c204ac107254101a6006910d001a4b0c00981c500d201f69ef8cec80d32cfc2af810a806f0e5c0b88523014e4fdc0f0813f035900ce2af8b92802f157400b401b8c4a497a006c00d000d005e1f7806c801b003424883a709f2057c0fd80df0e664b9c2bf809f066500360628037003600340ca80951726005c2aa80690ad2197c261807d006649e408991350e7607bc31c82231ca500ce32f8569098601f42aa80bb1822451c0e68605088e117425a84b30a36086c31c803280d303140ca800d003600dc04a8b93002e03b40ba87632376335a00bc01d084e03b407380db0e12359c00b90c724f202dc0c38068812b031401b801b001a03b408380950abe03cc2aa80fb017602b410381750ec503ce00e80f301e2036a079c0ed003a109c07340699eaa3e640ad806881cf151c0f2801d07f646ec9b8876321921d64866845301ce152c61193d325561bd2073c0f31911036e66893df1921031600d8cd4816f157c644801106e63922056c3fb07ee318a034ca2d018a308a01bc01b001a065456b803713b201a40568b351ace5012056c9d9003a2c6457d83cd01da0fec8dd8763219a15141a485c7099a0f0a034c01b166500de00d8afb001a041c58582e315d1006e056801b00d2157c00680ed07da081c864879f05720cac01b801d141e0df44fc40ad80d2006c2af800d01da0fb417b820680d301a40ca803713ce0bd45a54069832a00dc1779402806f006c00680370abe03b41f682070ec643243cf810700d2085c00e813a806f00dc0734095832a00dc8244089832e0c2a034c547033d00de083800c8037006c01b808913ad00de179809480370034076801d006e157c1f682070ec64324866879f00d202b46b380b70b3610a400d85c7161902de00e80b715f102b62af80ed07da081c3b3882f21921e7c3b190cd03ce007408380ad15f22c1457b83c508e24c6c16183a10a8a0c5437940ad85ca03fa034c00d020e036a01bc19515a2003408380368077198421c80298d5a05ea006c007001a00ec05680f5032a003401480691726335c0ba823f18b903d60148b30815b197c7b681390a3a1c241c4861f26a619ea014c03b24ea003403480ad01ea0f242a38555005203e414889ed018212e431881118b161bd207cc2e5187900a60ca843318ee00441e4855f022a06bc605817506421d8c01440f580d2166c58740ad80d202b2073c19527f902b60ca904880d300ec00681350266026c2c98494807700ec66a400587f6149c002403b807630ea01bc2e515a5004e0ca8ba4801b0034665800d002600749ef8c8a80272cc4006c16101ce01a4006801327be30ca009c01d18250036034800d05ca004c9ef8c6d057a0f241f6855f022a06bc19090c9005315d4032820680274f7c93a80f8801b01a400e800d24ea327405b81bd064200a4641400d85ca0074056850b0792151c2af8115035e004400980f5022215cc006875703ee03041778131014e2f42006c3c9219200dc00641118792151c1f6855f03ce1f6c3ee81112192149c3ac85750332081a009c547002503d600e80cf85de2f62056c3c90a8e033a032c82900ca079c37e86fb0bd602b43cb80f5048a0c043a840ad85120a2c05640b785ca0042034caff0a8a01a41778aec80d304f40348474801b0fb42af8575001a081a034c55f00d215c428581150ae6133c3e0874b027a0f1c1f681af219215d41038065016e0a1c07a9275168d03d60f382450f2e0bfc0c940b780ca045426787c10ffa1cfc1e381af001a03d40b480b7048a193a0b4c82926362c3c1778af50cc21a541518e5f165101a609e83c70fb61f940c687a526c20bbc034836f02d104f600e813c81cf06240e280e727be30da073c1af02c2062407381c3038a072c1778bf48397151c1f6855f022a152c28587570eb2) (ReplayFast.packedGroup 6 0x1924191882d219a171c55a846514aa1004527408f802201e402e806d006e0fe44e089c727be038c29d8297139501b6008806b811e001a02ec0bd00ba00440218413035e4e24022405d80d6004403c80430082151402e806d0802004403c80430a8a01040368029002201e42b5810502de09742628d510c021ffc10683e7168e170466b406d805233440ff8b4080d70044010806b002200a40479413142d01ae0148011011e2912034c5470b8101762a2802913c607fc5184043805200dc563400d8ca2003201bc019000d004e0148cdc802300a40038019002600dc0088b7f14ba15740218ad30a8e11443ac87dd04c215c45bb82ab0911010e0098029006e2dfc2ae800700322974008910d16e610cc23d837f0f461e741308b7701d212242124037802600dc5c28013006e01b4240854500d20174021855d15b603540ba875f0fba209c2b882cb00d501b60098037170a001c034805d00860fe407b406b8a222e6a034c05d008615740098007006e01a40358b8307822b52035c041173901a6886806917062e0428683cb096e019a034d10d0a8a0fe402080ef17210176009800700322992021c01300522e9a009c00700260174035854507f60044036804300d101b60358011008231b2035c019152d01a60088b0f221a037c62e915b078a0dfc6338511002d01760098011000e00640148a9d0a8a0f440208c7100ba2c540a8809f0556122a02ec029002600440038019153a0104638855f221a01a4631837f084a14440748c6a8027001c01b806d002601742a283f70abe01ac02181750fba15c428880e6808715140da83d70abe11440a887570ebe203c04f8827031e14441658cb300863312035c55f0782325c0f880190306157c1e08545036a0f5c1fb856f02a2203c04f818f037201bc65a838d1f1501761eb8545003200dc03580b502ea2a8c41687630f424c6c8dd82790c9203b455a84c70e2a03e440d805c80d7006401b8aa300324f7c55f401380da001c01b806b012a034c0728b1d07a215141fb80eb1662162c086801281d7151438a80f9166e14443b880eb00cd03e638a8d510ba618c428140e58a8a0fdc886808501ee504c31881ab0222322a069c0d3163a010459d40d38a8a0fdc8868085282618c406981ab00ce1bd4286858b1911034e2a2804101ca332a04ac06d000e01ac01b80d31642443404a83cb191d034e1fb80d3168a03de1e88545221a037c042915b0c62019c07285111989034e02083d1012a2cfa035c03701a603dc00c8037149244340358aa081ef00641e88a510a8a006488680850c621bd42c58ab481a7034c00c83d114a202562a2910d010a18c437a858b19a901b6003803700da03c400c8029012a03fc65140f1803200a4563406d800e03c41fb803700da00a45a3854500524434042863101f2328a036c0190052295c00c8029221a01b455d40f1800e00dc07b80f1005203f465480ff87ae1514014845102a21d7c04f88270a220b2c67340fd8abe0f0407dc02919e503de1fb8007006e03c40148b470a8a00a488680850c6203dc07cc0e519ad03de0148ca881e300640148acc80870e3402140958052328c6778265012903a606f915a81af00a40748b1480671c2406b40298052001c184803700663282069c019154d00ce01480070612001c86e80d3006603c42a385c107d606d45be40d381a63352019c033168903c601480d9800e02d600c8ac48067001c0788032815b15141f681c101c900ce00380df015a001c2ac80df003200cc0f48311061215a404280b5096a18c463c91ad047a14b441387a5020100ce00390dd000e037c01980ad8ad2036407880ac8067034c00380190ade01bc2a28033062215c43ee90cd0ab2037c0f48085016a18c412b820081eb271c0208a2c80531c2401440f38286061205ac4b5016a097a077c4b701c9034e984803701a6490c65040e785563252069c0d3000e443407393890e1a2b6c2af8569265e1ddc11b8b2881cf034c003910d035e00dc0a8870d01ce466c8fd82db1f31039e38680d308a21d5c8649243174a14c407b40d3895a003406940298cbe00a488e40918c4a074421e851901de127c03b809122b5036e3ac82de81970f341158381064902ee331802d020e098a056c591015a032a054c02d020e059a051c10301f9026605181d080d700640048011282601aa045c2ef14fd01b6a09822c80d70b945404019801a01ac1ed839708320ebc07082b702d60ac40c88019006e4b32035c00d00d6030c66a404387f643244148043040e4c6c40d84e680d7003405d806b0152026429180a700da117c00680c3022a022c26787c70ed2036c9ef80371941036e22f81af0a2502a6054800d0186038403583ed0132157c06d80e70ad203cc1b9820701da131426481310cd6026c22e40f3801a030c67640e799e60bac9ef815d1951036e04c806b001a030c05480db0a8e0a442c580130aee436c2718cec81b700449ef8c6e81170fb42af80990a8e00340d781150ae6022c1af812505d22f5a054c00d018601ac26e93f50c620fb404c83c90abe151c0f281af225e052440e80a906fa039c8648797040e0b045e4406d87da0f242af854700da0dbc06d40e980224f7c638408b8fba1d642bb87db219215d486683ed0792157c2a380e321b603a4271808a81d30fb42a380e301d1))) (q (q (ReplayFast.packedGroup 6 0x4360028b7a8217001454c4103800a33aa080c00518a503fe0028c8681fb001465840fb800a2b0207cc005199903de0028c3881eb001467140f1800a2d0a077c00519a503ae0028cf481d3001467b40e7800a2b72072c0051719038e0028b8681b700145ca40d9800a2ea206bc005156d03560028c1481a7001455240cf800a3262062c005191902de0028ca4816b001465340b1800a2b0a056c005155902960028aca81470014564409f800a294a04cc005184102560028b6a81230014613408f800a29ea046c00517f102260028bd4810f00145dc4085800a2d6a03ec00517c101e60028be680df0014580406d800a2c7a034c0051801019e0028bf280c700145ff4045800a31ca021c00518bd01060028b48806f001466d4031800a33ea015c00518f500a60028c40803300142348ca480270fbc031400f800a003c66c80c3001e00460028c5f184e0b8c5f3400f800a0e6c64f80050736003c0088013169100461cd8011001e00141cd93df17e60b641778c3480274f7c6784011800a2bc417782e9160200ac588400f800a0e6c67a8005015214740628555016e007c04484d702c6094c28084230d32076c0bd86d10d9a00c45fc400d81c228da005c005182a171c61a40099a9a00160028037001100160038029000a003c0064005801600442ae801307820f5c0038029001a010401580051916304c64b83ef04e20c84324882908c64be41da82950d524eec00c861b0cfa0b9c18d4019817200f430f867c8027001c00c80128083001c002801900162e1455181b5191500a60028ca080270014551400b800a002c58e4011800a00a46514005800e00440098005055602ec0064005800e004c00893df000a0064014856f157e0994228872709fa1d7c03788270e2a05fa009c011000a0364288822f00fa0046002800b0022144459b8005000e004c020800d07a2151405f80190a12002c21e86250596026441384d70f4a44844f581410d3e1a6408e81270da219f438a8639024601a40338b308083002c5a240138032002c139401180da001a002c00d000e004400280410aba004c0f28547079e15c43ed87dd0eb2114416f854b0182010c1fa82fd0ee21e5c324828508c60212021c0191555004e002800700f2001c00c80110082010c2ae83f500260dd400584251661004e00580131499010e2ae800b164a0fbc009c01308490106003800d005201a42a3804308a21d643ee85710ab60d6c0bb40058022001c0208545022a0014022800b13862ca2022c115000a0fec2af80190016003452585450ae21dc49b883d10fb60d0432480ed048a293414292a0800b157c0f3800d057a151c1e7809f0ae2055c0a687db0fba001406d40418022001c00c800b005201042a383cf013e054456340418052295c3368b2a8023001c08a800d057a01042ae801103ca151c1e785710fb61f743ac845105be16342a580c102ae053400280452712021600c8a630aaa05f2022c7dd0eb2114400c831f1569001686480048023001c008804500f34e240058ada80db00640058a50808b003400880450081004602080070032002c2a2801116610106003800d00d2151c020855500da03c2020c069079e151c003800d01e2054404f80a3008101b622887590fba15c4014821502ed01a60058029168d019e005801308e1005e17a8a7e80270dfc2724011878a002c00b837f09fd002e006800701be002c033806c8017004c008800b00d2143464b40698022001c06f910d00261564005875d035605f4008800b002601a401480cf183101b6008800b00261d740cd8069800e443400980110016322a009c01300d2003400380df00cf456c05d4013801a01a4762806900ce004c1e2801106fe06bc2a280410aba0fbc34680170c920afc31293fb1a190106014804080d3004c008806d07de01a407b800680db00a4008801308260dfc03480070ade1c6c03680a509f24d54801406d80ce00a45d64069802601a42ae801106fe0f143468649000e104c0058029035e00342b7871b00da102c081820d092213e4801813f074e0b4404381a880db0044034855d00260bc43d1879d04c2019c5cf404180822e82034c011008203ea033c0110026156400380df0159004e0e98012808b0e342a2855d0ae221843ed4013817a335400880130a2201140488cc4808b00440d78e1080270f4400980670c620214022800d00223354108800b012228ac50881af140212ec0588381011a08ac7858f130dba3c32022c3d10026019c3188011035e021407a4013801a004c169802919ad004e009910d002206bc0224011817a015400c800d0ab2037c08384b5158a198c05d83bf02610036008800d00bb4e24003400d80d200440068401000d0036047806d001a004403c805d00da003406b408f801a00440ca8a9680d3003463a405d98ba2c3c1f78068801b02f40088095011e003402e83f90aba004403c806d000e05bc2008649064620b441788310eb21e743d2845104c20bc4597408f8022023c04ad38900a9023e006805d07f2004403c808f0a8e170466a408f80da0044006805d07f201e44f0816f0c920c8c41887a505e22cca006c0bd011e01b402e855d002201e49c48545001a270404a81750fba0a5c2b8409593824f7c4e5400d811e0034008408f817a01b402e83f9002201e401b808f02de) (ReplayFast.packedGroup 6 0x36c14c83d5006a1bd4182830680170e2c1c7836f017a015400186310062002c06880f100de0d62005c041006a003420a87a1219a4fcc005854905de019a01ac07901ae024406280f902da1a5405f4031805a09442ca80b8805b02f40168054805703c407c805f0189004e00780bd00aa01a40098107080a00c4331912305de00a2009c06905d200aa007c00f008603aa007c013001e03aa009c04d006a023a007c04d282603c405e8055092a446c08e800f1fd616c4134813101863ffc174810b0202099c0118ef9009601cc9df806522c9003e011804d282602f402a84952236104408e839900b20304009805d0c4a1b2436d86df02963444007803a80bb45bc73d82a680b30e6405e8055092a446c1dd8133026e120c02c86db0da21b148b7804b05c2033433e830f03b501660118058806b008c042807d00f200d40344043817a010c02a404d81d602f402a80b7008712540084023817a01540119389008501160268094804701141ca80228087032c109804301de01ac07883d7008a0dbc20a87a10162107c0ba8102808b008c78a821301de0114174808c8047008c05e8055084203aa011c21300ba0042006c00d07da0fac1f480230e524c0c072400d824a0034091409b8ac210ba04ac053026d008e086800d02010086010809503e20d2c0114073810a0ba40864059824e0162036c02b062e040201dc1270981003e0398102800b00141648709223a39440d192ed075a0e8c36486bb254d00160028709018e0cbc04d84d108b900168b68005086e02846c581a7024e0e647d640059b16003c0589243000a049c0d3806c801f1c24961803b001d01b60c1806d1f05037e25e83b88127038c04940b58cfa03aa052c0df014902b677d81111e05021e77280f71dc1018e0438063025204447934087a0fa3c94051908a80c73c8407a9080804f3f340948fca8023021c0084009801200369f780068013001407881250012009c05e8055016e038492d8133008a03b42a68063001a170405a406381e246ec1488763247a05d40374027824a018c056400981ce002407480e1004e0432074c2e90109039e07880050012038409980ed00ca46ec0744005800a039c6b186b3071e13da073c6b3000a001c8a3800e800b358c37c808b01fa03c407380ef000a15342e0803905d2022207ed3c701d5039e01980ea818f174c09084bf02b1028605080fd01ad02962a8856322c6031c09a401781d615440458017014a039c98880df0a2a04d200bc08b0df203ac0738551002e126400040e781ce04b200bc56303d6084c0828017041d04b60968a4081cf04bc20980e6825f1fac07540a594d20d0c52a408b801a0c9c05840178992054c09e8469057616bc0c0400d814a022c5458017001a2b3200bc12f1576005c4e8408b825e022c55d4135896a1cec8ba8136825f0a9405240fd814203f41ba80c4825b29f417a8ab8812703640498bdb06ea2f3a049d1cf012501963b190c91d361e7c2654027860a0f7c1dd828d00ca4144202802705610036321800c814711fc051412988f2028a088c477014503fe23980a281f711b405140f788d6028a07ac4850145039e09f80ea81c70e0c1bf83791799036627a814914e5034e6678ca127be2cca056c0e3022a13ec07340a181fe02b2043c13902220ba404340738a1e028a004c00900a9013e039804e8137026c8cf409f8146028440c84668027035c0528013013d02b6056837101a5033e25181430145032e6c580ea817f208c0aa87890195006638b8018816718ec329867e814703d467287130fd603d2050c12f01423e842428fa2814311fc23c8fa881270dec63f40839d220da41b28081028a0692037c06d013e034c0ad80fa80db04ec067806c80c702dc003405f8a9644040b6404187960f540484021812a0084037402381ee035200cc71501d5000e001871725b9000e084849d00c64a6400c838d0006280c02086c300be008c051405f8106024c7ea4041a1220a0413a8f291ee2412a011d299000600641c68a0308860d8405980930d863f547e091cc8033017c01183ff06de1a2c00186a925321acc9618019006203643e2882d275a010202fc36f01664a6438a812880070e34001404f80be02ba001c04f000602ca024c30f0349000e0a6814f080a1a2c94c91a1074a0ea41d583db06ca0d9c16a854f017e051c0508049025a000c0518ca107023f547c5822b02a201ba001c54f0cee04d40498002825b1c5403140a1833a163c050812c828f04cc0f9814702a7154426f414f880a4b4a0a6c2cf24d105066508151028103fe1bc837f01fd010e0a6804307f200da0a6c3ef07d600aa067c153019d052e12484ea829313d48e78aa08287050c17683bd0bcd04be76f8ee308ee3b9206ed1f307be03740fc8165019a04bc1ef801d13de07e411380772431050e176814308f2118479c41439e6211b484c41419942055459f413f8e2e2ae207bc0f718761c4c0ea806f186605448e4854b0eb61d540a08c2d027e2eda0a0c7130a12161209fc381038d01be581832900dd04f62b1918f04b21322061c043048603f205bc0c301d5006605b8521003100160028e148277001459e4139800a14e2098c0050a8104a600289fa824f00149b44125800a2eaa091c00527990476002913e822b00145334113800a2a1a088c0051819)) (q (ReplayFast.packedGroup 5 0x34a002c00503da0ec41db81eb004200d40d2807f002a0d9201ac3b1076e0d9c00ac6c31bf900460078021103600441db83b114460d8c00240118062003c01a801525c6000400840358062003c011845d24e216a42ce8035023e0182002c00f006248cc01087cf07520edc19b8019000a373200cc019006d00ae015803f0b5606c40dd80fb1f8900fe015804b0b5606cc77880f71dd900ae024802b1f4e03ec7d4402f80a6112469985a100a100ae024804301ea3e92001c031009a00fc067926b0ffe478c040881b005e1f8c04b859d2322080c0208021236a027c0018d190dba00ac2478141002d000e3f180830766000a020c03f009a1f8c020403f809a073c8f380470b0e00fa026d1510062033c93591e31036025c8c880010005010601081a6804f010401380a301ea3f22025cf251e4603dc793402b805200aa008c0110006014c22485a10b3a046426d4049810e3b8a021c0ff01ee3b8a020ceef1dd60444778400382a6000a01ec225000500ee8c780028073162400140378fd6000a01aca3b000500ce2bc800280631454001402f8ac6000a016c713000500ae2c180028053154c00140238aa2000a010c5210005006e23480028027004c03b801a8027000c00084690026445c00d812b24e228ea00ec0a50005006e0018551096a04ac8c74013800615442b18013231e04ac02d82470269004e001856300ee0d440648246802328dc001400f8a3e000a006c53f09de03ca005d1d9000500269868002800b024c06c400381d602f402a800d100a003405e80550842003400580bd00aa000c00780050e1202cc12481791a22037a001c00d017a01541c583f10022029c04e8003001a0e2c1828e95017a015400e802f0012076c08786af061d0026312800d07160c1474a83df004602d431d811706d2182c8da937d0079000e05e8055002202740058003006600341ef802313ca43f491480ed01ba03c4004835701b60aa401b4011801a02f402a838b07e20c1474a80b7001a008c02780af00ea0da435a86af0475003600580030021002e9218109256e02f402a910d2586000c210800b0216023c1718112801703c4001800b001a0084014809909d20352006c0f1001a0b8c01c400d80460b8c115806d0219002e011808500fa01a404d8088800702f402a8003003602ea001c0bd00aa125405e8055015202f402a8003260600ac1e58013001a002c016824f04a21014318802300621bc434781730172012418640318046207441387a5082a21840428383022900ae00580bd00aa000c98184050c6200dc018802b006a0242015c0bd00aa000c03d80d1005500d607c85490046) (q (ReplayFast.packedGroup 3 0xda000c00f0002001c067881b0032008401891c300060014045801714e629dc01686830d020f2c2a480390c6219243d78a58800b00140134007800e01dc038803a800f0084000800f000e004c6c840078046000425a400580c606dc0568efe8003001c00e8031001e001c00584490b4200040028021001200b40198015003e02ac01e8011001e00c40058f6f21aa008400280010892168400a8025003e00a4017800d0056005a00ac00b0052200426d922480130024003400b80a6015c08d4007800e008c005800f0062011497190d52466274c0008005003200840168033002e30ec1509225049a0cf4650814127da) (ReplayFast.packedGroup 1 0x1b00021b7436f800f0062000c8109033022203d480783511e0d000e00086dd0dbe003c810903301ee4062000c0010db2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29494 : (runProg 6 (evenMask 217) (s29494,get4 s29494 0) p29494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h43 h56 h62 h64 h80 h84 h102 h103 h104 h107 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s29494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R (R Z7441 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z722,(R Z4788 u84 84),Z722,Z722⟩,⟨(R u93 Z1582 93),(R Z5411 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2613 113),Z6350,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z129 65),Z4102,Z7691,(R u65 Z129 65)⟩,⟨(R u24 Z1008 24),Z4953,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1835,Z5588,Z1835,Z1835⟩,⟨(R (R Z2891 u88 88) u104 104),Z6554,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4296 u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1261 29),Z5097,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2185,Z5958,Z2185,Z2185⟩,⟨Z3259,(R (R Z6786 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z507,(R Z4538 u56 56),Z507,Z507⟩,⟨Z1427,Z5236,Z1427,Z1427⟩,⟨(R Z2484 u80 80),Z6146,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3546,(R Z7169 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4825,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5449,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2666,Z6392,Z2666,Z2666⟩⟩,⟨⟨Z178,Z4146,(R (R Z7747 u64 64) u104 104),Z178⟩,⟨(R u24 Z1107 24),Z4980,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1866 u104 104),(R (R (R Z5639 u43 43) u56 56) u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u124 Z2987 124),Z6596,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4354 u56 56),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1328,(R Z5123 u56 56),Z1328,Z1328⟩,⟨(R u124 Z2287 124),Z6004,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3321,Z6829,Z3321,Z3321⟩⟩,⟨⟨Z555,Z4656,Z555,Z555⟩,⟨(R (R u29 Z1483 29) u61 61),Z5297,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2508 113),Z6198,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,(R Z7249 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3988 u84 84),Z7495,(R u1 Z43 1)⟩,⟨Z936,(R (R (R Z4890 u43 43) u56 56) u107 107),Z936,Z936⟩,⟨(R u102 Z1751 102),Z5502,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2773,Z6428,Z2773,Z2773⟩⟩,⟨⟨Z247,Z4196,Z247,Z247⟩,⟨(R u24 Z1151 24),Z5037,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2023 103),Z5701,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z3083 124),Z6648,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4426,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z5177,Z1359,Z1359⟩,⟨Z2329,Z6048,Z2329,Z2329⟩,⟨Z3384,(R (R Z6862 u64 64) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z585,Z4733,Z585,Z585⟩,⟨(R u93 Z1499 93),(R Z5329 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),Z6270,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3689,Z7323,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4036 u56 56),(R Z7551 u64 64),(R u1 Z91 1)⟩,⟨Z992,Z4927,Z992,Z992⟩,⟨Z1819,(R Z5538 u56 56),Z1819,Z1819⟩,⟨Z2822,Z6508,Z2822,Z2822⟩⟩,⟨⟨(R u102 Z289 102),(R Z4258 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1200,(R Z5073 u84 84),Z1200,Z1200⟩,⟨Z2151,(R Z5770 u56 56),Z2151,Z2151⟩,⟨(R u124 Z3100 124),Z6755,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z488,(R (R Z4491 u43 43) u107 107),Z488,Z488⟩,⟨Z1406,Z5209,Z1406,Z1406⟩,⟨(R u45 Z2398 45),Z6090,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3460,(R (R Z7053 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z616 u80 80),(R Z4764 u56 56),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5358 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2575,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2575,Z2575⟩,⟨Z3762,(R (R Z7406 u16 16) u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3843,(R (R Z7446 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z750,(R (R Z4795 u56 56) u84 84),Z750,Z750⟩,⟨(R u93 Z1592 93),Z5421,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2617 113),Z6362,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z158,Z4122,(R Z7705 u104 104),Z158⟩,⟨(R u29 Z1050 29),(R Z4962 u56 56),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1840,Z5601,Z1840,Z1840⟩,⟨(R u113 Z2921 113),(R Z6566 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4312 u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1287 93),Z5103,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2242,Z5974,Z2242,Z2242⟩,⟨(R u124 Z3295 124),Z6793,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z511,Z4562,Z511,Z511⟩,⟨Z1442,(R Z5243 u56 56),Z1442,Z1442⟩,⟨(R u49 Z2490 49),Z6156,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3566,(R (R Z7189 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R (R Z7471 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z883,(R (R Z4843 u43 43) u107 107),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5463,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),(R Z6398 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4164,(R Z7753 u64 64),(R Z188 u84 84)⟩,⟨Z1128,Z4991,Z1128,Z1128⟩,⟨(R Z1870 u104 104),(R Z5649 u56 56),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2999,(R Z6608 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u24 Z372 24),Z4374,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1341,(R (R Z5132 u43 43) u107 107),Z1341,Z1341⟩,⟨(R u45 Z2302 45),Z6014,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,(R Z6838 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z562 u107 107),(R (R Z4675 u43 43) u107 107),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u93 Z1487 93),(R Z5303 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),Z6216,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,(R Z7266 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3996,Z7516,(R u65 Z63 65)⟩,⟨Z959,Z4908,Z959,Z959⟩,⟨Z1762,(R Z5517 u56 56),Z1762,Z1762⟩,⟨Z2787,Z6438,Z2787,Z2787⟩⟩,⟨⟨(R Z272 u38 38),Z4206,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1158 24),(R Z5047 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5716,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u124 Z3087 124),Z6676,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z455,(R (R Z4446 u43 43) u107 107),Z455,Z455⟩,⟨Z1368,(R Z5183 u56 56),Z1368,Z1368⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6060,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3417,(R Z6877 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z593,Z4741,Z593,Z593⟩,⟨(R u29 Z1503 29),(R (R Z5336 u56 56) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2531 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3710,(R Z7354 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4058 u84 84),(R Z7566 u64 64),(R u1 Z101 1)⟩,⟨(R u24 Z996 24),(R Z4933 u56 56),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1823,(R Z5547 u56 56),Z1823,Z1823⟩,⟨(R u103 Z2829 103),Z6520,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4266 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1206 24),(R Z5077 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2158,(R Z5785 u56 56),Z2158,Z2158⟩,⟨(R u124 Z3104 124),Z6766,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z495,(R Z4500 u56 56),Z495,Z495⟩,⟨Z1410,(R (R Z5216 u43 43) u107 107),Z1410,Z1410⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6109 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3467,(R (R Z7075 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4770,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5372 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),(R (R Z6325 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3767,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z15 1)⟩,⟨(R Z773 u80 80),Z4802,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1604,Z5432,Z1604,Z1604⟩,⟨(R (R Z2650 u56 56) u60 60),Z6374,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z163,Z4130,(R Z7722 u64 64),Z163⟩,⟨(R u93 Z1077 93),Z4968,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z5607,Z1852,Z1852⟩,⟨(R u62 Z2952 62),Z6574,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u103 Z346 103),Z4322,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1307,Z5110,Z1307,Z1307⟩,⟨Z2260,Z5986,Z2260,Z2260⟩,⟨Z3299,Z6803,Z3299,Z3299⟩⟩,⟨⟨Z524,(R (R Z4568 u43 43) u107 107),Z524,Z524⟩,⟨Z1451,Z5261,Z1451,Z1451⟩,⟨(R u49 Z2495 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3581,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R (R Z7477 u16 16) u80 80),Z35⟩,⟨Z907,Z4858,Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5472,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,Z6412,Z2734,Z2734⟩⟩,⟨⟨(R Z192 u84 84),Z4170,(R Z7781 u64 64),(R Z192 u84 84)⟩,⟨(R Z1142 u88 88),Z5002,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1970 102),Z5658,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u124 Z3030 124),(R Z6620 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4399 u43 43) u107 107),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1349,(R (R Z5142 u43 43) u107 107),Z1349,Z1349⟩,⟨(R u109 Z2316 109),(R Z6026 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,Z6842,Z3351,Z3351⟩⟩,⟨⟨Z567,(R (R (R Z4680 u43 43) u56 56) u107 107),Z567,Z567⟩,⟨(R u93 Z1491 93),(R Z5314 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),Z6238,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3641,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,Z7525,(R u65 Z67 65)⟩,⟨Z980,(R (R Z4915 u43 43) u107 107),Z980,Z980⟩,⟨(R Z1788 u39 39),(R (R Z5526 u43 43) u107 107),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6446 u64 64),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z281,(R (R Z4231 u43 43) u107 107),Z281,Z281⟩,⟨Z1191,Z5058,Z1191,Z1191⟩,⟨(R (R Z2055 u39 39) u56 56),Z5737,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u124 Z3091 124),(R (R Z6716 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z471,Z4452,Z471,Z471⟩,⟨Z1380,(R Z5196 u84 84),Z1380,Z1380⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6070 u104 104),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3430,(R (R Z6939 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z601,Z4750,Z601,Z601⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5342 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2551 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3733,(R Z7382 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4070,(R Z7605 u104 104),(R u65 Z115 65)⟩,⟨(R u24 Z1000 24),(R Z4940 u84 84),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1827,Z5571,Z1827,Z1827⟩,⟨Z2835,(R Z6538 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z317,(R Z4274 u84 84),Z317,Z317⟩,⟨(R u24 Z1213 24),(R Z5083 u84 84),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2171,(R Z5843 u56 56),Z2171,Z2171⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6773,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z499,Z4516,Z499,Z499⟩,⟨Z1414,Z5222,Z1414,Z1414⟩,⟨(R (R Z2458 u16 16) u64 64),Z6118,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3495,Z7085,Z3495,Z3495⟩⟩,⟨⟨Z671,Z4777,Z671,Z671⟩,⟨(R u29 Z1564 29),(R (R (R Z5397 u43 43) u84 84) u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3794,(R (R Z7417 u16 16) u80 80),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4813,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5442,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6384,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z167,Z4138,Z7735,Z167⟩,⟨Z1095,Z4974,Z1095,Z1095⟩,⟨Z1859,Z5633,Z1859,Z1859⟩,⟨(R u124 Z2975 124),Z6584,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4347 u43 43) u107 107),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1321,Z5116,Z1321,Z1321⟩,⟨(R u124 Z2282 124),Z5994,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3310,Z6811,Z3310,Z3310⟩⟩,⟨⟨Z543,(R (R Z4650 u43 43) u107 107),Z543,Z543⟩,⟨(R Z1460 u84 84),Z5270,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u49 Z2504 49),Z6182,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3591,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),(R Z4864 u56 56),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1735 u38 38),(R (R Z5494 u43 43) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u102 Z2763 102),(R Z6420 u104 104),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u65 Z221 65),Z4186,(R (R Z7807 u64 64) u104 104),(R u65 Z221 65)⟩,⟨Z1146,(R Z5008 u56 56),Z1146,Z1146⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R Z5693 u43 43) u107 107),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R u124 Z3079 124),Z6630,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z406,Z4418,Z406,Z406⟩,⟨Z1355,(R Z5153 u56 56),Z1355,Z1355⟩,⟨(R u109 Z2321 109),Z6038,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨Z575,(R Z4694 u56 56),Z575,Z575⟩,⟨(R u93 Z1495 93),(R Z5322 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),Z6258,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3647,Z7314,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4027 u43 43) u107 107),Z7532,(R u65 Z71 65)⟩,⟨(R Z986 u84 84),(R Z4921 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1798 103),Z5532,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2818,Z6500,Z2818,Z2818⟩⟩,⟨⟨Z285,Z4250,Z285,Z285⟩,⟨(R Z1196 u88 88),Z5066,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5743 u56 56),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3095 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z477,Z4469,Z477,Z477⟩,⟨Z1388,(R (R (R Z5202 u43 43) u84 84) u107 107),Z1388,Z1388⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6078,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3452,Z6953,Z3452,Z3452⟩⟩,⟨⟨(R Z612 u80 80),Z4757,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5351 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2555 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3756,(R (R Z7402 u16 16) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4094,(R Z7622 u64 64),(R u65 Z125 65)⟩,⟨Z1004,(R (R (R Z4946 u43 43) u84 84) u107 107),Z1004,Z1004⟩,⟨Z1831,(R Z5577 u56 56),Z1831,Z1831⟩,⟨Z2877,Z6544,Z2877,Z2877⟩⟩,⟨⟨Z329,(R (R (R Z4290 u43 43) u84 84) u107 107),Z329,Z329⟩,⟨(R (R u24 Z1224 24) u56 56),Z5089,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2180,(R (R (R Z5859 u43 43) u56 56) u107 107),Z2180,Z2180⟩,⟨Z3211,(R (R Z6782 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z503,(R (R Z4531 u43 43) u107 107),Z503,Z503⟩,⟨Z1419,(R (R Z5229 u43 43) u107 107),Z1419,Z1419⟩,⟨Z2467,Z6136,Z2467,Z2467⟩,⟨Z3503,Z7093,Z3503,Z3503⟩⟩,⟨⟨(R Z718 u80 80),(R Z4784 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z5403 u43 43) u84 84) u107 107),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3810,(R (R Z7435 u16 16) u80 80),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z4 1)⟩,⟨Z724,(R Z4789 u84 84),Z724,Z724⟩,⟨(R u93 Z1583 93),(R (R Z5414 u56 56) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2614 113),Z6352,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4104,Z7694,(R u65 Z130 65)⟩,⟨Z1009,Z4959,Z1009,Z1009⟩,⟨Z1836,Z5591,Z1836,Z1836⟩,⟨(R (R Z2892 u88 88) u104 104),Z6558,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z334,(R (R Z4298 u56 56) u84 84),Z334,Z334⟩,⟨Z1278,(R Z5098 u56 56),Z1278,Z1278⟩,⟨Z2186,(R (R Z5969 u16 16) u80 80),Z2186,Z2186⟩,⟨Z3260,(R (R Z6787 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z508,Z4550,Z508,Z508⟩,⟨Z1430,Z5240,Z1430,Z1430⟩,⟨(R (R Z2485 u80 80) u104 104),Z6148,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3547,(R (R Z7173 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R (R Z7468 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4828,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5457,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u124 Z2668 124),Z6394,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z180,Z4148,Z7748,Z180⟩,⟨(R u24 Z1108 24),(R (R Z4985 u43 43) u107 107),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1867 u104 104),(R (R Z5642 u43 43) u107 107),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u124 Z2988 124),(R Z6602 u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4366,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1329,Z5126,Z1329,Z1329⟩,⟨(R u124 Z2288 124),Z6006,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3323,Z6830,Z3323,Z3323⟩⟩,⟨⟨Z559,(R Z4659 u56 56),Z559,Z559⟩,⟨(R u93 Z1484 93),(R (R Z5298 u43 43) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),Z6200,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3618,Z7251,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,Z7497,(R u1 Z44 1)⟩,⟨Z941,(R (R Z4893 u43 43) u107 107),Z941,Z941⟩,⟨Z1752,Z5510,Z1752,Z1752⟩,⟨(R u102 Z2776 102),Z6432,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z255,Z4198,Z255,Z255⟩,⟨(R u24 Z1152 24),(R (R Z5042 u43 43) u107 107),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5710,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u124 Z3084 124),Z6656,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4430,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,(R (R Z5178 u43 43) u107 107),Z1360,Z1360⟩,⟨(R u45 Z2330 45),Z6050,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3385,Z6863,Z3385,Z3385⟩⟩,⟨⟨(R Z586 u16 16),Z4734,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1500,(R Z5330 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2527 49),Z6278,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3690,(R Z7331 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4046,Z7553,(R u1 Z92 1)⟩,⟨Z993,Z4930,Z993,Z993⟩,⟨Z1820,Z5541,Z1820,Z1820⟩,⟨(R u103 Z2823 103),Z6510,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z290,(R Z4260 u84 84),Z290,Z290⟩,⟨(R u24 Z1202 24),(R Z5074 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2152,(R (R Z5774 u43 43) u107 107),Z2152,Z2152⟩,⟨(R u124 Z3101 124),(R Z6756 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z489,(R (R Z4492 u43 43) u107 107),Z489,Z489⟩,⟨Z1407,Z5211,Z1407,Z1407⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6094,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3462,Z7054,Z3462,Z3462⟩⟩,⟨⟨(R Z617 u80 80),Z4767,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5363 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3763,(R (R Z7407 u16 16) u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3845,(R (R Z7447 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z767,(R Z4798 u84 84),Z767,Z767⟩,⟨(R u93 Z1593 93),(R (R Z5425 u43 43) u107 107),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2626,Z6364,Z2626,Z2626⟩⟩,⟨⟨Z159,Z4124,(R Z7706 u104 104),Z159⟩,⟨(R u29 Z1051 29),Z4965,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1846,(R (R Z5602 u43 43) u107 107),Z1846,Z1846⟩,⟨(R u113 Z2933 113),(R Z6568 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4314,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),Z5104,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,Z5976,Z2253,Z2253⟩,⟨(R u124 Z3296 124),Z6795,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z512,Z4563,Z512,Z512⟩,⟨(R u124 Z1443 124),(R (R Z5252 u43 43) u107 107),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2491 49),Z6162,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3572,(R (R Z7191 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R (R Z7472 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z894,Z4849,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5466,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),Z6406,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z189,(R (R Z4166 u43 43) u107 107),(R Z7769 u104 104),Z189⟩,⟨Z1138,(R (R Z4996 u43 43) u107 107),Z1138,Z1138⟩,⟨(R u102 Z1967 102),Z5653,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z3023 u43 43) u60 60),(R Z6612 u104 104),(R (R Z3023 u43 43) u60 60),(R (R Z3023 u43 43) u60 60)⟩⟩,⟨⟨Z380,Z4376,Z380,Z380⟩,⟨Z1344,Z5137,Z1344,Z1344⟩,⟨(R (R u45 Z2312 45) u61 61),Z6016,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3331,Z6839,Z3331,Z3331⟩⟩,⟨⟨(R Z563 u107 107),(R (R Z4676 u43 43) u107 107),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u93 Z1488 93),Z5306,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),Z6224,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3635,(R (R Z7293 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3998,(R Z7521 u64 64),(R u65 Z64 65)⟩,⟨Z960,Z4909,Z960,Z960⟩,⟨Z1765,Z5520,Z1765,Z1765⟩,⟨Z2802,Z6440,Z2802,Z2802⟩⟩,⟨⟨Z275,Z4210,Z275,Z275⟩,⟨Z1161,Z5050,Z1161,Z1161⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z5732 u43 43) u107 107),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u124 Z3088 124),Z6680,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z459,(R (R Z4447 u43 43) u107 107),Z459,Z459⟩,⟨Z1369,(R Z5193 u84 84),Z1369,Z1369⟩,⟨(R u45 Z2336 45),Z6062,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3422,(R Z6880 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z595,Z4744,Z595,Z595⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5339 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2532 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3726,Z7356,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4060 u84 84),Z7582,(R u1 Z102 1)⟩,⟨Z997,(R Z4937 u84 84),Z997,Z997⟩,⟨Z1824,Z5550,Z1824,Z1824⟩,⟨(R u103 Z2830 103),Z6524,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z294,(R Z4268 u84 84),Z294,Z294⟩,⟨(R u24 Z1207 24),(R Z5078 u84 84),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2159,(R (R Z5838 u43 43) u107 107),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6769,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z496,Z4510,Z496,Z496⟩,⟨Z1411,Z5217,Z1411,Z1411⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6110 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3488,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4772,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5375 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3769,(R (R Z7412 u16 16) u80 80),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3855,(R (R Z7454 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z4803,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R (R Z5437 u43 43) u107 107),Z1606,Z1606⟩,⟨(R Z2651 u56 56),Z6376,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z164,Z4132,(R Z7731 u64 64),Z164⟩,⟨(R u93 Z1082 93),Z4969,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z5610,Z1853,Z1853⟩,⟨(R u62 Z2964 62),Z6576,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z347,Z4326,Z347,Z347⟩,⟨Z1310,(R Z5111 u56 56),Z1310,Z1310⟩,⟨(R (R Z2266 u43 43) u60 60),Z5988,(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,⟨(R u124 Z3307 124),(R Z6805 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z536 u43 43),Z4572,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u124 Z1452 124),(R (R Z5262 u43 43) u107 107),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2497 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3582,(R (R Z7195 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3927,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z926,Z4861,Z926,Z926⟩,⟨Z1712,(R (R Z5488 u43 43) u107 107),Z1712,Z1712⟩,⟨(R u62 Z2743 62),Z6414,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z193 u84 84),Z4172,(R Z7797 u104 104),(R Z193 u84 84)⟩,⟨(R Z1143 u88 88),Z5005,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R Z5666 u43 43) u107 107),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R u124 Z3032 124),(R Z6622 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4402,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1352,(R Z5144 u56 56),Z1352,Z1352⟩,⟨(R u109 Z2317 109),Z6030,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,(R Z6847 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z568,(R (R Z4690 u43 43) u107 107),Z568,Z568⟩,⟨(R u93 Z1492 93),(R Z5316 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),Z6242,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3642,Z7307,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,Z7527,(R u65 Z68 65)⟩,⟨(R Z983 u84 84),Z4916,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1789 u43 43),Z5527,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2815,Z6494,Z2815,Z2815⟩⟩,⟨⟨(R u102 Z282 102),Z4234,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1192,Z5059,Z1192,Z1192⟩,⟨Z2083,(R (R Z5738 u43 43) u107 107),Z2083,Z2083⟩,⟨(R u124 Z3092 124),(R Z6730 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z472,(R Z4454 u56 56),Z472,Z472⟩,⟨Z1381,(R Z5197 u84 84),Z1381,Z1381⟩,⟨(R u109 Z2359 109),(R Z6072 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3433,(R (R Z6941 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z605,Z4751,Z605,Z605⟩,⟨(R u29 Z1508 29),(R (R (R Z5346 u43 43) u84 84) u107 107),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2552 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3735,(R (R Z7398 u16 16) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4074,(R (R Z7611 u64 64) u104 104),(R u65 Z116 65)⟩,⟨(R u24 Z1001 24),(R Z4941 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1828,(R (R Z5572 u43 43) u107 107),Z1828,Z1828⟩,⟨Z2867,(R Z6540 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z321,(R Z4276 u84 84),Z321,Z321⟩,⟨(R u24 Z1215 24),(R (R Z5084 u56 56) u84 84),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2175,(R Z5849 u56 56),Z2175,Z2175⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6778 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z500,Z4526,Z500,Z500⟩,⟨Z1415,Z5224,Z1415,Z1415⟩,⟨(R (R Z2459 u16 16) u64 64),Z6120,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3496,Z7086,Z3496,Z3496⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4778 u43 43) u107 107),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5398 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3795,(R (R Z7418 u16 16) u80 80),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4815,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z5443,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u124 Z2659 124),Z6386,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z172,Z4140,(R Z7740 u64 64),Z172⟩,⟨(R u24 Z1098 24),(R Z4975 u56 56),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1860,(R Z5634 u56 56),Z1860,Z1860⟩,⟨(R u124 Z2976 124),Z6586,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z357,(R (R Z4348 u43 43) u107 107),Z357,Z357⟩,⟨Z1322,Z5120,Z1322,Z1322⟩,⟨Z2283,Z5996,Z2283,Z2283⟩,⟨(R Z3314 u126 126),Z6812,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z544,(R (R Z4651 u43 43) u107 107),Z544,Z544⟩,⟨(R u29 Z1468 29),(R (R Z5271 u43 43) u107 107),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),Z6184,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3596,(R Z7214 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3982,Z7490,(R u1 Z40 1)⟩,⟨(R Z932 u84 84),Z4867,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,(R (R (R Z5495 u43 43) u56 56) u107 107),Z1736,Z1736⟩,⟨Z2764,Z6422,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z4188,(R (R Z7814 u64 64) u104 104),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),Z5011,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R (R Z5694 u43 43) u56 56) u107 107),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u124 Z3080 124),Z6636,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4419,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R (R Z5172 u43 43) u107 107),Z1356,Z1356⟩,⟨(R u109 Z2323 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,(R Z6855 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z579,(R Z4696 u56 56),Z579,Z579⟩,⟨(R u93 Z1496 93),(R Z5326 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),Z6260,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3649,Z7316,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4030,Z7533,Z88⟩,⟨Z988,Z4922,Z988,Z988⟩,⟨(R u103 Z1810 103),Z5535,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u103 Z2819 103),(R Z6502 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u102 Z286 102),Z4252,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1197 u88 88),(R (R Z5067 u43 43) u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2133 u107 107),Z5746,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u124 Z3096 124),Z6750,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z478,Z4470,Z478,Z478⟩,⟨Z1391,(R Z5203 u84 84),Z1391,Z1391⟩,⟨Z2382,Z6080,Z2382,Z2382⟩,⟨Z3454,(R (R Z7015 u64 64) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z613 u80 80),Z4758,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5352 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2556 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3758,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4097 u43 43) u107 107),(R Z7629 u64 64),(R u65 Z126 65)⟩,⟨Z1005,(R Z4947 u84 84),Z1005,Z1005⟩,⟨Z1832,Z5580,Z1832,Z1832⟩,⟨(R Z2887 u104 104),Z6546,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4291 u43 43) u84 84) u107 107),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R u24 Z1227 24) u56 56),Z5091,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2182,(R Z5865 u56 56),Z2182,Z2182⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6783 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z504,(R (R Z4532 u43 43) u107 107),Z504,Z504⟩,⟨Z1421,Z5230,Z1421,Z1421⟩,⟨Z2473,(R Z6138 u104 104),Z2473,Z2473⟩,⟨Z3505,(R Z7106 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z719 u80 80),(R Z4785 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1569 29),(R (R (R (R Z5404 u43 43) u56 56) u84 84) u107 107),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2604 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3813,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R (R Z7444 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z747 u16 16),(R Z4792 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5418,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),Z6358,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z141,(R Z4106 u56 56),(R Z7696 u64 64),Z141⟩,⟨Z1042,(R (R Z4960 u43 43) u107 107),Z1042,Z1042⟩,⟨Z1837,(R (R Z5592 u43 43) u107 107),Z1837,Z1837⟩,⟨(R u49 Z2895 49),Z6560,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4310 u84 84),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1281 93),Z5101,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R (R Z5970 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3261,(R (R Z6790 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z509,Z4551,Z509,Z509⟩,⟨(R Z1437 u60 60),(R (R Z5241 u43 43) u107 107),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6152,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3555,(R Z7180 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R (R Z7469 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4832 u43 43) u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5458 u43 43) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2671 124),Z6396,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z182,Z4152,Z7749,Z182⟩,⟨(R u24 Z1111 24),Z4986,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1868,(R Z5643 u56 56),Z1868,Z1868⟩,⟨Z2992,(R Z6604 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z366,Z4368,Z366,Z366⟩,⟨Z1333,Z5127,Z1333,Z1333⟩,⟨(R Z2290 u107 107),Z6008,(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3324,(R Z6831 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R Z560 u107 107),Z4670,(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u93 Z1485 93),(R (R (R Z5299 u43 43) u56 56) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R Z6202 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3619,(R Z7257 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,Z7498,(R u1 Z45 1)⟩,⟨Z957,(R Z4900 u56 56),Z957,Z957⟩,⟨(R u102 Z1755 102),(R (R Z5515 u43 43) u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2779 102),Z6434,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z261,Z4200,Z261,Z261⟩,⟨(R u24 Z1154 24),(R (R (R Z5043 u43 43) u56 56) u107 107),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R Z5711 u43 43) u107 107),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u124 Z3085 124),Z6658,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4432,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,(R (R (R Z5179 u43 43) u56 56) u107 107),Z1363,Z1363⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6052,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3388,(R Z6868 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R Z588 u16 16),(R Z4735 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z5334 u43 43) u84 84) u107 107),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3691,Z7344,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4048,Z7555,(R u1 Z99 1)⟩,⟨(R u24 Z994 24),(R (R Z4931 u43 43) u107 107),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1821,Z5544,Z1821,Z1821⟩,⟨(R u103 Z2827 103),Z6512,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4262 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1203 24),(R Z5075 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2156,(R (R (R Z5775 u43 43) u56 56) u107 107),Z2156,Z2156⟩,⟨(R u124 Z3102 124),Z6758,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z491,Z4494,Z491,Z491⟩,⟨Z1408,Z5212,Z1408,Z1408⟩,⟨(R u109 Z2411 109),Z6096,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3463,(R (R Z7068 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4768 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1552 u126 126),(R (R (R Z5367 u43 43) u84 84) u107 107),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2577 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3764,(R (R Z7408 u16 16) u80 80),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R (R Z7450 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z771 u80 80),Z4799,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1594 93),Z5426,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,Z6366,Z2628,Z2628⟩⟩,⟨⟨Z161,(R Z4126 u84 84),(R (R Z7711 u64 64) u104 104),Z161⟩,⟨(R u93 Z1070 93),Z4966,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5603,Z1847,Z1847⟩,⟨Z2942,(R Z6570 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z344 103),Z4316,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),Z5108,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2255,Z5978,Z2255,Z2255⟩,⟨(R u124 Z3297 124),Z6799,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z513,Z4564,Z513,Z513⟩,⟨(R u124 Z1446 124),Z5253,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2492 49),Z6164,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3574,(R (R Z7192 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z904,Z4852,Z904,Z904⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5467 u43 43) u107 107),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2720 113),Z6408,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4167 u43 43) u107 107),(R Z7770 u104 104),(R Z190 u84 84)⟩,⟨Z1139,Z4997,Z1139,Z1139⟩,⟨(R u102 Z1968 102),Z5656,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u124 Z3026 124),(R Z6614 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4378,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1347,Z5138,Z1347,Z1347⟩,⟨(R u109 Z2313 109),Z6020,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R Z6840 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z564 u107 107),(R (R (R Z4678 u43 43) u56 56) u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1489 93),(R Z5309 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3637,(R (R Z7296 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,Z7522,(R u65 Z65 65)⟩,⟨Z962,Z4910,Z962,Z962⟩,⟨(R (R Z1786 u39 39) u43 43),Z5522,(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6442,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z276,Z4226,Z276,Z276⟩,⟨Z1167,(R Z5053 u56 56),Z1167,Z1167⟩,⟨Z2048,Z5733,Z2048,Z2048⟩,⟨(R u124 Z3089 124),Z6696,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z465,(R (R Z4448 u43 43) u107 107),Z465,Z465⟩,⟨Z1370,(R Z5194 u84 84),Z1370,Z1370⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6066,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3424,(R (R Z6932 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z599,(R (R Z4745 u43 43) u107 107),Z599,Z599⟩,⟨(R u29 Z1505 29),(R Z5340 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3729,(R Z7371 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4062,(R Z7587 u64 64),(R u1 Z103 1)⟩,⟨Z998,(R Z4938 u84 84),Z998,Z998⟩,⟨Z1825,(R (R Z5566 u43 43) u107 107),Z1825,Z1825⟩,⟨(R u103 Z2832 103),Z6534,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z300,(R Z4270 u84 84),Z300,Z300⟩,⟨(R u24 Z1209 24),(R Z5081 u84 84),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2164,(R (R (R Z5839 u43 43) u56 56) u107 107),Z2164,Z2164⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6770,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z497,Z4512,Z497,Z497⟩,⟨Z1412,(R Z5218 u56 56),Z1412,Z1412⟩,⟨(R u109 Z2424 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3489,Z7082,Z3489,Z3489⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4773,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R (R (R Z5376 u43 43) u84 84) u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3771,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3857,(R (R Z7455 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z776,(R (R Z4807 u43 43) u107 107),Z776,Z776⟩,⟨(R (R Z1629 u16 16) u64 64),Z5438,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2652 u60 60),Z6378,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z165,Z4134,(R Z7733 u104 104),Z165⟩,⟨(R u93 Z1083 93),Z4972,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R (R Z5611 u43 43) u107 107),Z1854,Z1854⟩,⟨(R u62 Z2965 62),Z6578,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z353,Z4328,Z353,Z353⟩,⟨Z1311,Z5114,Z1311,Z1311⟩,⟨(R u124 Z2280 124),Z5990,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3308 124),Z6807,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z539,(R Z4574 u56 56),Z539,Z539⟩,⟨(R u124 Z1455 124),Z5263,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2500 49),Z6178,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3585,(R (R Z7196 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3974,(R (R Z7481 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z927,(R (R Z4862 u43 43) u107 107),Z927,Z927⟩,⟨(R Z1733 u38 38),Z5489,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u62 Z2752 62),Z6416,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4174 u56 56),(R Z7801 u104 104),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R (R Z5006 u43 43) u107 107),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R Z5687 u43 43) u107 107),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u124 Z3034 124),(R Z6624 u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4404,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1353,Z5147,Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z6034,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,(R Z6848 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z569,(R (R Z4691 u43 43) u107 107),Z569,Z569⟩,⟨(R u93 Z1493 93),(R Z5317 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),Z6244,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3644,Z7309,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,Z7529,(R u65 Z69 65)⟩,⟨(R Z984 u84 84),(R Z4917 u56 56),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1791 u39 39) u43 43),(R Z5528 u56 56),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u103 Z2816 103),Z6496,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4238 u56 56),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1193,Z5060,Z1193,Z1193⟩,⟨(R u109 Z2115 109),(R (R (R Z5739 u43 43) u56 56) u107 107),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3093 124),(R (R Z6733 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z475,(R Z4456 u56 56),Z475,Z475⟩,⟨Z1382,(R Z5198 u84 84),Z1382,Z1382⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6074,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3434,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z606,(R Z4752 u84 84),Z606,Z606⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5347 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2553 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3739,(R (R Z7400 u16 16) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,Z7612,(R u65 Z117 65)⟩,⟨(R u24 Z1002 24),(R Z4942 u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1829,(R (R (R Z5573 u43 43) u56 56) u107 107),Z1829,Z1829⟩,⟨Z2868,Z6541,Z2868,Z2868⟩⟩,⟨⟨(R Z323 u39 39),(R Z4286 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1218 24),(R Z5087 u84 84),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2176,(R (R (R Z5853 u43 43) u56 56) u107 107),Z2176,Z2176⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z6779 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z501,Z4528,Z501,Z501⟩,⟨Z1416,Z5225,Z1416,Z1416⟩,⟨(R (R Z2460 u16 16) u64 64),Z6130,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3498,Z7089,Z3498,Z3498⟩⟩,⟨⟨(R Z694 u16 16),(R Z4780 u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5399 u56 56) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3799,(R (R Z7419 u16 16) u80 80),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4816,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z5444,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2660,Z6388,Z2660,Z2660⟩⟩,⟨⟨Z174,Z4142,(R Z7741 u104 104),Z174⟩,⟨(R u24 Z1099 24),Z4978,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1864,Z5637,Z1864,Z1864⟩,⟨Z2982,Z6588,Z2982,Z2982⟩⟩,⟨⟨(R u24 Z359 24),Z4350,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1323,(R (R Z5121 u43 43) u107 107),Z1323,Z1323⟩,⟨(R u124 Z2284 124),(R Z5998 u104 104),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3317,Z6815,Z3317,Z3317⟩⟩,⟨⟨Z546,(R (R Z4652 u43 43) u107 107),Z546,Z546⟩,⟨(R u29 Z1473 29),(R (R Z5292 u43 43) u107 107),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),Z6192,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,(R Z7240 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3984,Z7491,(R u1 Z41 1)⟩,⟨(R Z933 u84 84),(R (R Z4883 u43 43) u107 107),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u102 Z1749 102),(R (R Z5498 u43 43) u107 107),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u102 Z2770 102),Z6424,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4190 u84 84),(R (R Z7816 u64 64) u104 104),(R u65 Z232 65)⟩,⟨Z1148,(R (R Z5015 u43 43) u107 107),Z1148,Z1148⟩,⟨(R u103 Z2021 103),(R (R Z5697 u43 43) u107 107),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3081 124),Z6640,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4420,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1357,Z5173,Z1357,Z1357⟩,⟨(R u109 Z2324 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,(R Z6856 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z580,Z4706,Z580,Z580⟩,⟨(R u93 Z1497 93),(R Z5327 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R Z6262 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3651,Z7318,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4032,(R Z7538 u64 64),(R u1 Z89 1)⟩,⟨(R u24 Z990 24),Z4923,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1815 u107 107),(R (R Z5536 u43 43) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2820,(R Z6504 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z287,(R Z4254 u84 84),Z287,Z287⟩,⟨(R Z1198 u88 88),Z5068,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,(R Z5749 u56 56),Z2136,Z2136⟩,⟨(R u124 Z3097 124),Z6753,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z483,Z4486,Z483,Z483⟩,⟨Z1394,(R Z5207 u84 84),Z1394,Z1394⟩,⟨(R u45 Z2385 45),Z6086,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3456,(R Z7021 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z614 u80 80),Z4761,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5353 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3759,(R (R Z7404 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4098 u43 43) u107 107),(R Z7689 u104 104),(R u65 Z127 65)⟩,⟨(R u24 Z1006 24),(R (R Z4948 u56 56) u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1833,(R Z5583 u56 56),Z1833,Z1833⟩,⟨(R (R Z2889 u88 88) u104 104),Z6548,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z331,(R (R (R Z4292 u43 43) u84 84) u107 107),Z331,Z331⟩,⟨(R u29 Z1255 29),Z5092,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2183,Z5954,Z2183,Z2183⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6784 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z505,Z4534,Z505,Z505⟩,⟨Z1424,(R Z5231 u56 56),Z1424,Z1424⟩,⟨(R Z2482 u104 104),(R Z6140 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3506,(R (R Z7151 u64 64) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z720 u80 80),(R Z4786 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5407 u43 43) u84 84) u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2605 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3818,(R (R Z7437 u16 16) u80 80),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3842,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u1 Z8 1)⟩,⟨(R Z748 u16 16),(R (R (R Z4793 u43 43) u84 84) u107 107),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z5420,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),Z6360,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z148,Z4118,(R Z7704 u64 64),Z148⟩,⟨(R u29 Z1044 29),Z4961,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z5593,Z1838,Z1838⟩,⟨(R u49 Z2902 49),Z6562,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4311 u84 84),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1286 93),Z5102,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,(R (R Z5972 u16 16) u80 80),Z2188,Z2188⟩,⟨Z3263,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z510,Z4552,Z510,Z510⟩,⟨Z1440,Z5242,Z1440,Z1440⟩,⟨(R (R Z2487 u80 80) u104 104),Z6154,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3559,(R (R Z7188 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R (R Z7470 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4839,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2677 u84 84),(R Z6397 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z185,Z4162,Z7750,Z185⟩,⟨Z1127,(R Z4987 u56 56),Z1127,Z1127⟩,⟨(R Z1869 u104 104),Z5646,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2997 u126 126),(R Z6606 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u24 Z369 24),Z4370,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1335,Z5131,Z1335,Z1335⟩,⟨(R u45 Z2297 45),Z6012,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3326,Z6833,Z3326,Z3326⟩⟩,⟨⟨(R Z561 u107 107),Z4672,(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u93 Z1486 93),(R (R Z5302 u43 43) u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),(R Z6204 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,Z7259,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3994,(R Z7500 u64 64),(R u65 Z62 65)⟩,⟨Z958,(R Z4905 u84 84),Z958,Z958⟩,⟨(R u102 Z1756 102),Z5516,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2782 u126 126),Z6436,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z270 u38 38),Z4202,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1155 24),(R (R Z5046 u43 43) u107 107),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z5713 u56 56),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u124 Z3086 124),Z6660,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4442,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z5182 u43 43) u107 107),Z1364,Z1364⟩,⟨(R u45 Z2333 45),Z6058,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3390,(R Z6873 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z591 u16 16),Z4740,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5335 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2530 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3692,(R Z7345 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4050,(R Z7556 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z995 24),Z4932,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1822,(R (R Z5545 u43 43) u107 107),Z1822,Z1822⟩,⟨Z2828,Z6516,Z2828,Z2828⟩⟩,⟨⟨(R u102 Z292 102),(R Z4264 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1204 24),(R Z5076 u84 84),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2157,(R (R Z5778 u43 43) u107 107),Z2157,Z2157⟩,⟨(R u124 Z3103 124),Z6761,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z492,(R Z4498 u56 56),Z492,Z492⟩,⟨Z1409,Z5215,Z1409,Z1409⟩,⟨(R u109 Z2412 109),Z6106,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3465,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4769,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R Z5368 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2578 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3765,(R (R Z7409 u16 16) u80 80),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3852,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z14 1)⟩,⟨(R Z772 u80 80),Z4800,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1595 93),(R Z5427 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6368,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z162,(R Z4128 u84 84),(R Z7717 u64 64),Z162⟩,⟨(R u93 Z1076 93),Z4967,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z5604 u56 56),Z1848,Z1848⟩,⟨Z2946,(R Z6572 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z345 103),Z4318,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),(R (R Z5109 u43 43) u107 107),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2257,Z5980,Z2257,Z2257⟩,⟨Z3298,Z6800,Z3298,Z3298⟩⟩,⟨⟨Z518,(R (R Z4567 u43 43) u107 107),Z518,Z518⟩,⟨(R u124 Z1449 124),Z5258,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2493 49),Z6170,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3575,(R (R Z7193 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R (R Z7476 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z906,(R (R Z4853 u43 43) u107 107),Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5469 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2731 u101 101),Z6410,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4168 u43 43) u107 107),(R (R Z7775 u64 64) u104 104),(R Z191 u84 84)⟩,⟨Z1140,(R Z4998 u56 56),Z1140,Z1140⟩,⟨(R u102 Z1969 102),(R (R Z5657 u43 43) u107 107),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z3029 124),(R Z6616 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4380,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1348,Z5141,Z1348,Z1348⟩,⟨(R u109 Z2314 109),Z6024,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z6841,Z3339,Z3339⟩⟩,⟨⟨Z565,(R (R (R Z4679 u43 43) u56 56) u107 107),Z565,Z565⟩,⟨(R u93 Z1490 93),(R Z5313 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,(R (R Z7300 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,Z7524,(R u65 Z66 65)⟩,⟨Z979,Z4914,Z979,Z979⟩,⟨(R (R Z1787 u39 39) u43 43),Z5525,(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6445 u64 64),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4230 u43 43) u107 107),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1187,(R Z5057 u84 84),Z1187,Z1187⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R Z5734 u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u124 Z3090 124),Z6704,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z466,Z4450,Z466,Z466⟩,⟨Z1376,(R Z5195 u84 84),Z1376,Z1376⟩,⟨(R u109 Z2356 109),Z6068,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z600,(R Z4747 u56 56),Z600,Z600⟩,⟨(R u29 Z1506 29),(R Z5341 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2550 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3732,(R (R Z7376 u64 64) u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4066,Z7590,(R u1 Z104 1)⟩,⟨Z999,(R Z4939 u84 84),Z999,Z999⟩,⟨Z1826,(R Z5568 u56 56),Z1826,Z1826⟩,⟨(R u103 Z2833 103),Z6536,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z308,(R Z4272 u84 84),Z308,Z308⟩,⟨(R u24 Z1212 24),(R (R (R Z5082 u43 43) u84 84) u107 107),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2166,(R (R Z5842 u43 43) u107 107),Z2166,Z2166⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6771 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z498,Z4514,Z498,Z498⟩,⟨Z1413,Z5221,Z1413,Z1413⟩,⟨Z2435,Z6114,Z2435,Z2435⟩,⟨Z3491,Z7084,Z3491,Z3491⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4774,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z5378 u56 56) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2588 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3793,(R (R Z7416 u16 16) u80 80),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R (R Z7458 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z830,Z4812,Z830,Z830⟩,⟨Z1645,(R Z5439 u56 56),Z1645,Z1645⟩,⟨(R (R Z2653 u56 56) u60 60),Z6380,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z166,Z4136,Z7734,Z166⟩,⟨Z1091,(R (R Z4973 u43 43) u107 107),Z1091,Z1091⟩,⟨Z1858,(R (R Z5632 u43 43) u107 107),Z1858,Z1858⟩,⟨(R Z2970 u60 60),Z6580,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z354,Z4344,Z354,Z354⟩,⟨Z1317,Z5115,Z1317,Z1317⟩,⟨Z2281,Z5992,Z2281,Z2281⟩,⟨(R u124 Z3309 124),Z6809,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z541,Z4588,Z541,Z541⟩,⟨(R u124 Z1458 124),Z5267,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2502 49),Z6180,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3589,(R (R Z7199 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),Z4863,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1734 u38 38),(R Z5490 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6418 u104 104),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4176 u56 56),(R (R Z7802 u64 64) u104 104),(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),Z5007,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z5689 u56 56),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R Z3051 u107 107),(R (R Z6626 u64 64) u104 104),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4406 u56 56),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1354,(R (R Z5151 u43 43) u107 107),Z1354,Z1354⟩,⟨(R u109 Z2320 109),Z6036,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,Z6849,Z3357,Z3357⟩⟩,⟨⟨Z573,(R (R Z4692 u43 43) u107 107),Z573,Z573⟩,⟨(R u93 Z1494 93),(R (R (R Z5321 u43 43) u84 84) u107 107),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),Z6254,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3645,Z7310,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4026 u43 43) u107 107),(R Z7530 u64 64),(R u65 Z70 65)⟩,⟨(R Z985 u84 84),Z4920,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1797 103),Z5531,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2817,Z6498,Z2817,Z2817⟩⟩,⟨⟨Z284,(R Z4240 u56 56),Z284,Z284⟩,⟨(R Z1195 u88 88),Z5062,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5742 u43 43) u107 107),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3094 124),(R Z6747 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z476,Z4466,Z476,Z476⟩,⟨Z1383,(R Z5201 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2362 109),Z6076,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3451,Z6949,Z3451,Z3451⟩⟩,⟨⟨Z611,Z4753,Z611,Z611⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5348 u56 56) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2554 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3741,(R (R Z7401 u16 16) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R Z7617 u64 64),(R u65 Z118 65)⟩,⟨Z1003,(R Z4945 u84 84),Z1003,Z1003⟩,⟨Z1830,(R (R Z5576 u43 43) u107 107),Z1830,Z1830⟩,⟨Z2871,Z6542,Z2871,Z2871⟩⟩,⟨⟨Z328,(R Z4288 u84 84),Z328,Z328⟩,⟨(R (R u24 Z1223 24) u56 56),Z5088,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2177,(R (R Z5856 u43 43) u107 107),Z2177,Z2177⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6780 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z502,(R (R Z4529 u43 43) u107 107),Z502,Z502⟩,⟨Z1418,Z5228,Z1418,Z1418⟩,⟨(R (R Z2461 u16 16) u64 64),Z6134,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3501,Z7092,Z3501,Z3501⟩⟩,⟨⟨(R Z695 u16 16),Z4783,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5402 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3800,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4820 u43 43) u107 107),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5448 u43 43) u107 107),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u124 Z2665 124),Z6390,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z176,Z4144,(R Z7742 u104 104),Z176⟩,⟨Z1105,Z4979,Z1105,Z1105⟩,⟨(R Z1865 u104 104),(R (R Z5638 u43 43) u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u124 Z2986 124),Z6592,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z360,Z4352,Z360,Z360⟩,⟨Z1327,Z5122,Z1327,Z1327⟩,⟨(R u124 Z2285 124),(R Z6000 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3318,(R Z6817 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z550,Z4654,Z550,Z550⟩,⟨(R u29 Z1475 29),(R Z5294 u56 56),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2507 113),Z6194,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,Z7248,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3986 u84 84),Z7494,(R u1 Z42 1)⟩,⟨Z934,(R (R Z4889 u43 43) u107 107),Z934,Z934⟩,⟨(R u102 Z1750 102),(R Z5499 u56 56),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u102 Z2772 102),Z6426,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z244 u101 101),Z4194,(R Z7829 u64 64),(R Z244 u101 101)⟩,⟨(R u24 Z1149 24),(R (R Z5036 u43 43) u107 107),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2022 103),(R Z5698 u56 56),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3082 124),Z6644,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,(R Z5174 u56 56),Z1358,Z1358⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6046,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3382,(R Z6857 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z581,(R Z4718 u56 56),Z581,Z581⟩,⟨(R u93 Z1498 93),(R Z5328 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),(R Z6264 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3656,(R Z7319 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4034 u56 56),Z7546,(R u1 Z90 1)⟩,⟨Z991,Z4926,Z991,Z991⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u103 Z2821 103),Z6506,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4256 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1199 u88 88),(R Z5069 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,(R (R Z5768 u43 43) u107 107),Z2150,Z2150⟩,⟨(R u124 Z3098 124),Z6754,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z486,(R (R Z4490 u43 43) u107 107),Z486,Z486⟩,⟨Z1395,Z5208,Z1395,Z1395⟩,⟨(R u45 Z2386 45),Z6088,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,Z7039,Z3458,Z3458⟩⟩,⟨⟨Z615,(R (R Z4762 u43 43) u107 107),Z615,Z615⟩,⟨(R u93 Z1531 93),(R (R (R Z5357 u43 43) u84 84) u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3761,(R (R Z7405 u16 16) u80 80),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4099 u43 43) u107 107),Z7690,(R u65 Z128 65)⟩,⟨(R u24 Z1007 24),(R Z4951 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1834,Z5587,Z1834,Z1834⟩,⟨(R (R Z2890 u88 88) u104 104),Z6552,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z332,(R Z4294 u84 84),Z332,Z332⟩,⟨(R u29 Z1260 29),(R (R Z5096 u43 43) u107 107),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2184,Z5956,Z2184,Z2184⟩,⟨Z3258,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z506,Z4536,Z506,Z506⟩,⟨Z1425,Z5234,Z1425,Z1425⟩,⟨(R (R Z2483 u80 80) u104 104),Z6142,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3545,(R Z7157 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R Z721 u80 80),(R Z4787 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5408 u56 56) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3820,(R (R Z7438 u16 16) u80 80),Z3820,Z3820⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29494 ok29494)
