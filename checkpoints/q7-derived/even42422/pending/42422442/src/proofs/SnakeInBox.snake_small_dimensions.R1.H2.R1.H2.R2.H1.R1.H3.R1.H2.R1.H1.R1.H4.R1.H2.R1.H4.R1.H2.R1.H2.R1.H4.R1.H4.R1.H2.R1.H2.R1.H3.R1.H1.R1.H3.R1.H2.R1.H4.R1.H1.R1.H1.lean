import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s40675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310323383) (lf 8559964867118130970636) (lf 57349)) (node (lf 15772016811) (lf 900812289282998307) (lf 129756868477016) (lf 15772016811)) (node (lf 57729259987013) (lf 9150395800859894513704) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321425) (lf 9298276023513268551766) (lf 15101321425) (lf 15101321425))) (node (node (lf 4899020805) (lf 3350935) (lf 1062963870799069198) (lf 4899020805)) (node (lf 35737416622125) (lf 105564055650368) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629957) (lf 7896017206044386557996) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781959) (lf 1130511268542185492) (lf 16577781959) (lf 16577781959))) (node (node (lf 116560313360530) (lf 3539277) (lf 134150485868566) (lf 116560313360530)) (node (lf 3691307031) (lf 105564659515436) (lf 3691307031) (lf 3691307031)) (node (lf 9003002018649834406084) (lf 7896026217641687826484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057823949) (lf 1130522267014070342) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1368103) (lf 3506557) (lf 13960085552) (lf 1368103)) (node (lf 16980091053) (lf 139651399532616) (lf 16980091053) (lf 16980091053)) (node (lf 136904298930389) (lf 7896107289032050409536) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986913395) (lf 90169080578056) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335443) (lf 66528306077785) (lf 7969786150348663422988) (lf 1335443)) (node (lf 103915728511141) (lf 1144006672785104936) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 7822284270745919422504) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 1130485978969063432) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3195173) (lf 936845489448812564) (lf 11476770955)) (node (lf 7583703081) (lf 1117002666804314179) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644899552838074382) (lf 7527172396562072010796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905372803303) (lf 1130522263792844822) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5972877333) (lf 3473755) (lf 13959987236) (lf 5972877333)) (node (lf 9076653868811560468630) (lf 11677581358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 9371846808334429126708) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826572574799) (lf 2056400) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 8486322024707362447522) (lf 11677319203) (lf 108864805060676) (lf 8486322024707362447522)) (node (lf 17114325167) (lf 117661971955796) (lf 17114325167) (lf 17114325167)) (node (lf 614427) (lf 8855446067257749012544) (lf 614427) (lf 614427)) (node (lf 66528306044981) (lf 96766150443016) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 10000375941) (lf 1040507) (lf 1044949472155336716) (lf 10000375941)) (node (lf 26941189316623) (lf 95668451000366) (lf 26941189316623) (lf 26941189316623)) (node (lf 7969930299079227113608) (lf 8265060171711282511912) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693605) (lf 9127026696) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 3506479) (lf 1071971070456479764) (lf 918828891447050372)) (node (lf 1080969475564863656) (lf 1008922877850550356) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16309199059) (lf 819750794927980590) (lf 16309199059) (lf 16309199059)) (node (lf 9150666052579048063176) (lf 1130533259983028262) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 122058542596238) (lf 3211625) (lf 8707755006783841157158) (lf 122058542596238)) (node (lf 991273) (lf 131953475846196) (lf 991273) (lf 991273)) (node (lf 8191327264458147414166) (lf 7527136373262611120182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140203773452463) (lf 1130537662861443182) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 26940786647049) (lf 13690830915) (lf 135253084520516) (lf 26940786647049)) (node (lf 46734412161093) (lf 138554572243056) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389402717) (lf 9372026963314640552008) (lf 8389402717) (lf 8389402717)) (node (lf 136905641074869) (lf 8560262102494514708488) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 4764917767) (lf 14093884496544902529118) (lf 90169483231246) (lf 4764917767)) (node (lf 105015240155303) (lf 900819991971561526) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249052438445024641036) (lf 9371954888128416448552) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449944167) (lf 1130500273023090702) (lf 7449944167) (lf 7449944167))) (node (node (lf 149536802701320) (lf 3195205) (lf 96767089967126) (lf 149536802701320)) (node (lf 64324987297813) (lf 98967321215016) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 963865983540903982) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68726792478797) (lf 891820483057057819) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 88255274414894044026257412) (lf 3178869) (lf 936856486444302384) (lf 88255274414894044026257412)) (node (lf 1466539) (lf 112163071557696) (lf 1466539) (lf 1466539)) (node (lf 53332287332425) (lf 9371864823832450269238) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507192107217) (lf 5534689829625983565832) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 128104984289445) (lf 16644333688) (lf 1062968273274765400) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 6715398561528040243240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604047) (lf 1117009263874179150) (lf 8523604047) (lf 8523604047)) (node (lf 69826975260759) (lf 78074720927756) (lf 69826975260759) (lf 69826975260759))))) (node (node (node (node (lf 1106053) (lf 9372063017957968363702) (lf 7969732107153134878732) (lf 1106053)) (node (lf 26941055082509) (lf 918841537642201128) (lf 134155988795496) (lf 26941055082509)) (node (lf 57729259986953) (lf 7379517376979811090472) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101272273) (lf 137998104748044) (lf 15101272273) (lf 15101272273))) (node (node (lf 4899282953) (lf 3514795) (lf 127552879132686) (lf 4899282953)) (node (lf 62125695688745) (lf 1116998271643877440) (lf 62125695688745) (lf 62125695688745)) (node (lf 8117504253868195217548) (lf 7379517379178834346028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 1130531059751780372) (lf 1908841) (lf 1908841))) (node (node (lf 5838659603) (lf 3539279) (lf 8560036937906308562980) (lf 5838659603)) (node (lf 65424633159703) (lf 116559775957036) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 7379562419573154644020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057627309) (lf 1130537660177088582) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 88859811084653856798556166) (lf 3408255) (lf 9002983982254581809200) (lf 88859811084653856798556166)) (node (lf 8523358271) (lf 123158993305676) (lf 8523358271) (lf 8523358271)) (node (lf 1117015867454570708) (lf 918839882334961728) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16443662515) (lf 936839991085285384) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 136905775554793) (lf 936856484028383244) (lf 2483101701)) (node (lf 130304812916909) (lf 864785697394393132) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147913) (lf 9150449844055423057960) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 882780298318929928) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3162407) (lf 7305793440084505690132) (lf 13624500363)) (node (lf 132503030849709) (lf 954875276826345539) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 8855355984270085161004) (lf 132506252353737) (lf 132506252353737)) (node (lf 136904835915945) (lf 1130537656955863062) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 172041) (lf 3408225) (lf 129753378816036) (lf 172041)) (node (lf 4362526761) (lf 131953073193006) (lf 4362526761) (lf 4362526761)) (node (lf 122610110881991) (lf 1135006070466002996) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826438324271) (lf 1130537661385048152) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1384489) (lf 12080930868) (lf 1071971073677705284) (lf 1384489)) (node (lf 12953575601) (lf 138552693194836) (lf 12953575601) (lf 12953575601)) (node (lf 1810635) (lf 7896125307828606435400) (lf 1810635) (lf 1810635)) (node (lf 112434528969722038816768052) (lf 8560172030501967134728) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 13221666949) (lf 2056427) (lf 13959790604) (lf 13221666949)) (node (lf 61026049810471) (lf 1135002774548742190) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 1134999473396236328) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906709733) (lf 1130511268005314572) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301985295) (lf 3359035) (lf 8560262109091584475156) (lf 5301985295)) (node (lf 12148170899) (lf 1080981571400237142) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 9150404811357684154414) (lf 16309182611) (lf 16309182611)) (node (lf 9150666052579047833768) (lf 16845684774) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 319523) (lf 3178861) (lf 1044949473900167206) (lf 319523)) (node (lf 499739) (lf 105565330604086) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 8855301946572114755638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144046262788374702) (lf 16846323828) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 57727112224777) (lf 1597518) (lf 1107999870830952518) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 139654889193596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305045) (lf 1144026463994495052) (lf 15101305045) (lf 15101305045)) (node (lf 134705544077493) (lf 129751499767816) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208302727) (lf 115457101795695841518534718) (lf 91268994875406) (lf 11208302727)) (node (lf 96218744414351) (lf 100060793167926) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 9372062974519473537064) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927751) (lf 1130522263255973902) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 3162439) (lf 108861718052886) (lf 14161191059)) (node (lf 134702322573461) (lf 112161460944936) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 8855401021365870575662) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727060930605) (lf 1130522266879852612) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99517145063557) (lf 3342709) (lf 107763951239216) (lf 99517145063557)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 8855401025763917086774) (lf 8120901717) (lf 8120901717)) (node (lf 132507191877809) (lf 8781316786604770230280) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1044931881915957412) (lf 16912449603) (lf 14497218648) (lf 1044931881915957412)) (node (lf 98531217821732469624815622) (lf 7895990182247599030312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114587351) (lf 8265105231896812109908) (lf 17114587351) (lf 17114587351)) (node (lf 136905775538391) (lf 7231790286609372577804) (lf 136905775538391) (lf 136905775538391))))) (node (node (node (node (lf 1597573) (lf 9372058511608756486326) (lf 7305658327697637818380) (lf 1597573)) (node (lf 90671650296583557193433100) (lf 1080956277062172707) (lf 134156391448686) (lf 90671650296583557193433100)) (node (lf 57730333745161) (lf 8264961092519480180776) (lf 57730333745161) (lf 57730333745161)) (node (lf 942183) (lf 138000520839195) (lf 942183) (lf 942183))) (node (node (lf 109960357789828) (lf 3375377) (lf 936831195797438484) (lf 109960357789828)) (node (lf 35737416605737) (lf 918844288233209928) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898083468) (lf 7527136367765052981292) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642313) (lf 1130538756333289492) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118209782145171) (lf 3408215) (lf 8707655926492527198244) (lf 118209782145171)) (node (lf 135801968418967) (lf 136350985551916) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 8855301945472603127860) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104127393965) (lf 138003206504536) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96218610196615) (lf 131954482479139) (lf 129754184122416) (lf 96218610196615)) (node (lf 12953575607) (lf 139651667968076) (lf 12953575607) (lf 12953575607)) (node (lf 778333) (lf 9150503900445091135552) (lf 778333) (lf 778333)) (node (lf 9224480056519836713138) (lf 91268592222216) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 1121531563521933528) (lf 107761535320076) (lf 4630618117)) (node (lf 130304812884109) (lf 1008900885470511148) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668906181) (lf 7896107275837910876200) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 138002669043720) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167751181) (lf 3326247) (lf 107762072190996) (lf 5167751181)) (node (lf 106114751766697) (lf 1135019269370642508) (lf 106114751766697) (lf 106114751766697)) (node (lf 131956429430988) (lf 9150539918246993887276) (lf 131956429430988) (lf 131956429430988)) (node (lf 132506789388457) (lf 1130537657895387172) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1261056275651919880) (lf 3514795) (lf 936845490656772134) (lf 1261056275651919880)) (node (lf 991287) (lf 100067638165556) (lf 991287) (lf 991287)) (node (lf 135804250415255) (lf 9150548929844295155764) (lf 135804250415255) (lf 135804250415255)) (node (lf 110621361578709332567834670) (lf 16846094424) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 57727112241189) (lf 12214362166) (lf 8707836088069808390212) (lf 57727112241189)) (node (lf 581699) (lf 136353804124246) (lf 581699) (lf 581699)) (node (lf 2056415) (lf 8265096218100487585864) (lf 2056415) (lf 2056415)) (node (lf 136905641320629) (lf 8560181037701221892104) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1006706695) (lf 14020088513050675216444) (lf 118756651761676) (lf 1006706695)) (node (lf 91276186993368266130636814) (lf 900827139937992756) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 8855392010868080934952) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 1130533258238197772) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739465) (lf 3350935) (lf 118757188632596) (lf 1006739465)) (node (lf 16308920467) (lf 1117024657037197347) (lf 16308920467) (lf 16308920467)) (node (lf 46734814781461) (lf 7896071250339426730030) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906726091) (lf 1130522265537675312) (lf 15906726091) (lf 15906726091))) (node (node (lf 1466531) (lf 3309933) (lf 8781623047872106397734) (lf 1466531)) (node (lf 94905178124558540946620442) (lf 116560447045686) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66526426882133) (lf 7896107283534492270646) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129856946281) (lf 7305541231908302716936) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7046766601) (lf 14362001475) (lf 118760544075846) (lf 7046766601)) (node (lf 112713432342661) (lf 7084324435803647606824) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353237) (lf 8855401037858544992332) (lf 16980353237) (lf 16980353237)) (node (lf 9150688575524852891828) (lf 5534662810227242549260) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 13355835527) (lf 1148555359906676926) (lf 7969786151448175050766) (lf 13355835527)) (node (lf 131404458745999) (lf 1116992774085738550) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 7895990184446622285868) (lf 112713566560397) (lf 112713566560397)) (node (lf 6912794663) (lf 1130537656418992142) (lf 6912794663) (lf 6912794663))) (node (node (lf 945853788350218387) (lf 3342663) (lf 1071971070590697494) (lf 945853788350218387)) (node (lf 846776247694688404) (lf 123156577386536) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134705007239381) (lf 9298239972726016966702) (lf 134705007239381) (lf 134705007239381)) (node (lf 110016382146554406048989228) (lf 1130534361507938372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 125906229502117) (lf 3449251) (lf 8707755012281399296048) (lf 125906229502117)) (node (lf 4094074925) (lf 112163608428616) (lf 4094074925) (lf 4094074925)) (node (lf 103972048137830297584173128) (lf 9150593966940080570422) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 132506789224625) (lf 6493929528659879837704) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1044931881915941000) (lf 17047249022) (lf 15570960488) (lf 1044931881915941000)) (node (lf 127008023044231) (lf 9297942731852075089960) (lf 127008023044231) (lf 127008023044231)) (node (lf 1585320401457348696) (lf 9298239993616737894484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204444672183) (lf 8559955859918876213260) (lf 140204444672183) (lf 140204444672183))))) (node (node (node (node (lf 1597575) (lf 8121147509) (lf 91268860657676) (lf 1597575)) (node (lf 97318390292621) (lf 1134999476013858856) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125765) (lf 9371765736944066543656) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990885) (lf 2056219) (lf 1990885) (lf 1990885))) (node (node (lf 109962438189188) (lf 3522833) (lf 6493992585651732906004) (lf 109962438189188)) (node (lf 62126769446957) (lf 1080973869248479267) (lf 62126769446957) (lf 62126769446957)) (node (lf 12322920488879339946054) (lf 8265006130714777223212) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 108807456308923179341512744) (lf 1130500273559961622) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118209782145159) (lf 3211609) (lf 107763145932836) (lf 118209782145159)) (node (lf 1107989974220161190) (lf 100067235512366) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 65426780905495) (lf 7896107282434980642868) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298240007368015970476) (lf 138005085552756) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 127004935774343) (lf 13087604776) (lf 936857587298123844) (lf 127004935774343)) (node (lf 12819292335) (lf 16107044942) (lf 12819292335) (lf 12819292335)) (node (lf 778323) (lf 8855392024062220468288) (lf 778323) (lf 778323)) (node (lf 68727329415253) (lf 7969786148149640167432) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 9463472261) (lf 136905708339416) (lf 8707754992490189996044) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 1135014320024813612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013001) (lf 9298059825442386935848) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 1130533257969762312) (lf 7047258181) (lf 7047258181))) (node (node (lf 94567463469188) (lf 3506477) (lf 108861583835156) (lf 94567463469188)) (node (lf 864788446912544936) (lf 138551552344142) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5839167571) (lf 9150666019036560490540) (lf 5839167571) (lf 5839167571)) (node (lf 136905372803273) (lf 1130512369261789222) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1564823) (lf 3228003) (lf 96768163708966) (lf 1564823)) (node (lf 434217) (lf 12080234548) (lf 434217) (lf 434217)) (node (lf 135804653068487) (lf 9150593965840568942644) (lf 135804653068487) (lf 135804653068487)) (node (lf 140203907735783) (lf 16846225512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2751782921) (lf 13087801408) (lf 9003074065242245660740) (lf 2751782921)) (node (lf 1630403) (lf 136354475212896) (lf 1630403) (lf 1630403)) (node (lf 1126021967398977738) (lf 8855401035659521736776) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 139104933028053) (lf 1044949471886901256) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1543626759) (lf 1139548161054703804) (lf 936830095883141134) (lf 1543626759)) (node (lf 91277957943850287122137102) (lf 1116999922052169780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 8855401018067335692328) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 16845471756) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225005487863463944) (lf 3506497) (lf 90170020102166) (lf 1225005487863463944)) (node (lf 7852171315) (lf 1144050653250650179) (lf 7852171315) (lf 7852171315)) (node (lf 51132995510293) (lf 7822320302841473335342) (lf 51132995510293) (lf 51132995510293)) (node (lf 15772246187) (lf 1098975073886666779) (lf 15772246187) (lf 15772246187))) (node (node (lf 88253503491431971867082756) (lf 3375473) (lf 130853024677926) (lf 88253503491431971867082756)) (node (lf 2056381) (lf 136351656640566) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 9371846809433940754486) (lf 6510288983) (lf 6510288983)) (node (lf 1657386792662171696) (lf 6493893499862860808200) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 97318121824393) (lf 15033983072) (lf 130855172161606) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 7895981175048344272936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338127) (lf 9372026965513663807564) (lf 6510338127) (lf 6510338127)) (node (lf 69827109511283) (lf 7305550241306580729868) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 7305658333200028598407) (lf 3195139) (lf 107761669537806) (lf 7305658333200028598407)) (node (lf 8781505959783715651726) (lf 1144014371850010678) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 7379508371979579588652) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257831) (lf 1130493676355878932) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 3375437) (lf 118757322850326) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 139649252048936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 7084369478396991160372) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104127639757) (lf 16845930564) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 8412526040113757855906) (lf 3391869) (lf 1044949474571255856) (lf 8412526040113757855906)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509769) (lf 9298276005921082507318) (lf 123709622509769) (lf 123709622509769)) (node (lf 1085498367919390896) (lf 82472499068936) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11745468587) (lf 878297596123529256) (lf 15973613678) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 7379508369780556333096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 193520556818520) (lf 9372081013107238862932) (lf 193520556818520) (lf 193520556818520)) (node (lf 140204310421719) (lf 6051207673089068548108) (lf 140204310421719) (lf 140204310421719)))))) (node (node (node (node (node (lf 286725) (lf 140204310192311) (lf 9076473701182937939980) (lf 286725)) (node (lf 15771984011) (lf 900812295390167080) (lf 130856380121176) (lf 15771984011)) (node (lf 40136939708425) (lf 9297969753449839362088) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709890961617) (lf 9298276037806919712880) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 335881) (lf 3416479) (lf 13959806990) (lf 335881)) (node (lf 3288719405) (lf 107215269249088) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 8264952087519248678956) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781927) (lf 1130512368053829652) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087049461892) (lf 3359055) (lf 135249997512726) (lf 954862087049461892)) (node (lf 7986405415) (lf 109962706092076) (lf 7986405415) (lf 7986405415)) (node (lf 8117540287063797563540) (lf 8855256909476329340980) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057823917) (lf 1130531063107223622) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30239724216359) (lf 3539325) (lf 8560262124484747264048) (lf 30239724216359)) (node (lf 1135012671898681516) (lf 13690847308) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 136903762026697) (lf 8855337980866691924032) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986896979) (lf 6494001586253917896712) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1597587) (lf 8121131113) (lf 9002803818478277361676) (lf 1597587)) (node (lf 97318390243469) (lf 1144021519011135528) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 7896071247040891846696) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892547) (lf 1130494775062216712) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3260709) (lf 7969786154746709934100) (lf 13624254603)) (node (lf 7583834161) (lf 1117002671837872200) (lf 7583834161) (lf 7583834161)) (node (lf 123709085556937) (lf 7896107278036934131756) (lf 123709085556937) (lf 123709085556937)) (node (lf 132506789404873) (lf 1130531059885998102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 188425) (lf 3490139) (lf 8707836070477622345764) (lf 188425)) (node (lf 4362526773) (lf 116559910174766) (lf 4362526773) (lf 4362526773)) (node (lf 103367511432038939215052822) (lf 7822338320538517733428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826572574767) (lf 1130531064315183192) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8486285992611741450374) (lf 11678277678) (lf 972891881875374148) (lf 8486285992611741450374)) (node (lf 2089151) (lf 123159530176596) (lf 2089151) (lf 2089151)) (node (lf 104576584825608356753915930) (lf 9150666030031676768320) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528305913909) (lf 7305793433487435923464) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11074117765) (lf 2072827) (lf 1062963870664851468) (lf 11074117765)) (node (lf 61026184060967) (lf 107214061289518) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560226109437932765320) (lf 954855485617061928) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564549) (lf 16845438984) (lf 7852564549) (lf 7852564549))) (node (node (lf 112161729912964) (lf 3522863) (lf 1098992668220751892) (lf 112161729912964)) (node (lf 1466419) (lf 1117009268907638868) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 7896026214343152943150) (lf 14295916691) (lf 14295916691)) (node (lf 9150666052579048063144) (lf 1130534359494672422) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1843393) (lf 3228009) (lf 8781541983078813581350) (lf 1843393)) (node (lf 516157) (lf 136351522422836) (lf 516157) (lf 516157)) (node (lf 9076798002144061571222) (lf 864791189248278582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144046262788374758) (lf 1130538762373087342) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 57727649128485) (lf 13691805772) (lf 972891882009591878) (lf 57727649128485)) (node (lf 97926681115943860034904130) (lf 139654083887216) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241820749) (lf 963882476215320652) (lf 6241820749) (lf 6241820749)) (node (lf 139104664461525) (lf 8781623031379431981064) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4765048839) (lf 14093884496544902529086) (lf 7231871352502177021966) (lf 4765048839)) (node (lf 97318524477583) (lf 900819985864613942) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124496039062568972) (lf 9150666016837537234984) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986815079) (lf 1130511268139532302) (lf 7986815079) (lf 7986815079))) (node (node (lf 3422724115) (lf 3260741) (lf 936856484699471894) (lf 3422724115)) (node (lf 93091568025196665124454420) (lf 100066832859176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974708232082422267924) (lf 1116988373153202222) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 59930564993069) (lf 1130512371275055172) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99517413531813) (lf 3195253) (lf 7969876242132420296752) (lf 99517413531813)) (node (lf 2056371) (lf 12885540928) (lf 2056371) (lf 2056371)) (node (lf 66526963769429) (lf 954863182198456374) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507192107185) (lf 6493920521460625080328) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 128104447385737) (lf 16643981379) (lf 1071975472529522776) (lf 128104447385737)) (node (lf 1630279) (lf 7084333443002902364200) (lf 1630279) (lf 1630279)) (node (lf 15101321431) (lf 1144030862041055310) (lf 15101321431) (lf 15101321431)) (node (lf 69826975031351) (lf 6051198665889813790732) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1138821) (lf 9372063017957968232630) (lf 8707601870102859120652) (lf 1138821)) (node (lf 59926672416805) (lf 107213658636328) (lf 135255500439656) (lf 59926672416805)) (node (lf 57730333745221) (lf 7527091329569755938856) (lf 57730333745221) (lf 57730333745221)) (node (lf 1013431976714764496) (lf 137998641618964) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110512261111943) (lf 3547567) (lf 130851414065166) (lf 110512261111943)) (node (lf 4362477615) (lf 1135012670153392192) (lf 4362477615) (lf 4362477615)) (node (lf 8707800064226900869260) (lf 7527091331768779194412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454227529) (lf 1130533258775068692) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5838921751) (lf 3391829) (lf 91270471270436) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 117659287601196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834291348) (lf 7527136372163099492404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104127590605) (lf 1130538759688732742) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88859811120682653817520134) (lf 3441023) (lf 9076770958549554233392) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 131955086458956) (lf 4228309039) (lf 4228309039)) (node (lf 1117012018962530504) (lf 7896125303430559924288) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 16577880275) (lf 7969741112153366380552) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630585349) (lf 136905775554777) (lf 7969876222341210996748) (lf 4630585349)) (node (lf 103915460010125) (lf 900827139401121836) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311039013061) (lf 7527172394363048755240) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 1130511267736879112) (lf 1925283) (lf 1925283))) (node (node (lf 909820592747806859) (lf 3211559) (lf 936856484565254164) (lf 909820592747806859)) (node (lf 106114751783081) (lf 963882476215304259) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080987069898653896) (lf 9150503889449974857772) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 128108608430249) (lf 1130538756467507222) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5972860937) (lf 3440993) (lf 130852890460196) (lf 5972860937)) (node (lf 532535) (lf 136351119769646) (lf 532535) (lf 532535)) (node (lf 122610110881943) (lf 8855392017465150701620) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826438291535) (lf 1130538760896692312) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 26940786663461) (lf 12080144436) (lf 1098992671441977412) (lf 26940786663461)) (node (lf 12953559217) (lf 139652204838996) (lf 12953559217) (lf 12953559217)) (node (lf 2056413) (lf 963880277192065096) (lf 2056413) (lf 2056413)) (node (lf 112434676557187076642734132) (lf 107761266884616) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 13221798021) (lf 2072701) (lf 8560262104693537964044) (lf 13221798021)) (node (lf 34637770711055) (lf 1144009973803499566) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 1144006672785195048) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 1130512367516958732) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 3391803) (lf 8707836061681529323540) (lf 11745222795)) (node (lf 16308936883) (lf 1117010363385823267) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 9371765740242601426990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150666052578913616040) (lf 1130511270421233712) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1351843) (lf 3195245) (lf 1062963872409681958) (lf 1351843)) (node (lf 1007677) (lf 109963377180726) (lf 1007677) (lf 1007677)) (node (lf 1777753) (lf 9150449851752004452406) (lf 1777753) (lf 1777753)) (node (lf 1144046262788341934) (lf 16846340214) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288670217) (lf 14227767363) (lf 13960265798) (lf 3288670217)) (node (lf 97926681115943859833552900) (lf 6420241649148895789096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305037) (lf 7896161338824648720460) (lf 15101305037) (lf 15101305037)) (node (lf 9298276040563618513108) (lf 130851011411976) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13355786375) (lf 1148555360443678942) (lf 7231916388498450808846) (lf 13355786375)) (node (lf 131403384971407) (lf 963870381587324982) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 6641611587432091074604) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449927719) (lf 1130531059349127182) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3211591) (lf 972891878788366358) (lf 12013723795)) (node (lf 103915996881045) (lf 11274928168) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 9150548926545760272430) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722466349) (lf 1044942873944719428) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 125906229469349) (lf 3252619) (lf 936857585955946544) (lf 125906229469349)) (node (lf 4362575925) (lf 136352327729216) (lf 4362575925) (lf 4362575925)) (node (lf 6510288969) (lf 9150548930943806783542) (lf 6510288969) (lf 6510288969)) (node (lf 132507057856721) (lf 9076464691784659927048) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8560081976655523119240) (lf 16913031292) (lf 1062977069367787624) (lf 8560081976655523119240)) (node (lf 98531217821735768159698950) (lf 8264925063722461151272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1827031) (lf 9150548947436481200212) (lf 1827031) (lf 1827031)) (node (lf 136905775538359) (lf 7305577262904345001996) (lf 136905775538359) (lf 136905775538359))))) (node (node (node (node (lf 1138823) (lf 2039929) (lf 936839991353720844) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 1080971124227833896) (lf 135256305746036) (lf 90673421238059478307651620)) (node (lf 12101460469257547055112) (lf 8855256902879259574312) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 106994141370981130044981282) (lf 16846028827) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812293645844612) (lf 3408145) (lf 7969669061156398088212) (lf 900812293645844612)) (node (lf 3288703017) (lf 109964249645128) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556295) (lf 864785691690139692) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528037642281) (lf 9932333076) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12282159239) (lf 3424599) (lf 96768029491236) (lf 12282159239)) (node (lf 105015642742935) (lf 138550008840236) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 9150449850652492824628) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298240007368016167116) (lf 138004280246376) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 127005338443943) (lf 11274616867) (lf 130853695766576) (lf 127005338443943)) (node (lf 12953575599) (lf 14227767374) (lf 12953575599) (lf 12953575599)) (node (lf 761939) (lf 954868679756595264) (lf 761939) (lf 761939)) (node (lf 2007157) (lf 7231916385199915925512) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483200005) (lf 136905708437736) (lf 936857583540027404) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 1008913530458210348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502109321) (lf 8265042157312772997160) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 972852292208517128) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3375405) (lf 936857584076898324) (lf 9887797121270128132100)) (node (lf 132503030833321) (lf 1144026468625399884) (lf 132503030833321) (lf 132503030833321)) (node (lf 131956429430984) (lf 8855401020266358947884) (lf 131956429430984) (lf 131956429430984)) (node (lf 136904835899593) (lf 16845668388) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 221203) (lf 3539297) (lf 7969786164642314584102) (lf 221203)) (node (lf 4362510377) (lf 105565196386356) (lf 4362510377) (lf 4362510377)) (node (lf 135804116164807) (lf 9298122882434240004148) (lf 135804116164807) (lf 135804116164807)) (node (lf 110620845065368920025317422) (lf 1130533264412213352) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288670247) (lf 13087719478) (lf 9002983993249698086980) (lf 3288670247)) (node (lf 614467) (lf 138552827412566) (lf 614467) (lf 614467)) (node (lf 1728715) (lf 8855392028460266979400) (lf 1728715) (lf 1728715)) (node (lf 139104664576181) (lf 9002902895471056437256) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1543577607) (lf 14020088513050138345532) (lf 127552744914956) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 954870335466537012) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 9150539916047970631720) (lf 15772246155) (lf 15772246155)) (node (lf 15906676933) (lf 1130534357749841932) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288457229) (lf 3375425) (lf 127553281785876) (lf 3288457229)) (node (lf 8929043885775664726162) (lf 1117024662070427760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 8855301942174068244526) (lf 64327403610181) (lf 64327403610181)) (node (lf 15906726059) (lf 1130531061630828592) (lf 15906726059) (lf 15906726059))) (node (node (lf 1351717) (lf 3342701) (lf 118758396592166) (lf 1351717)) (node (lf 1564861) (lf 117659958689846) (lf 1564861) (lf 1564861)) (node (lf 5973401685) (lf 8855337975369133785142) (lf 5973401685) (lf 5973401685)) (node (lf 62129856946225) (lf 936825697433911304) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 97318121824421) (lf 14362894422) (lf 127556637229126) (lf 97318121824421)) (node (lf 125908377215173) (lf 7379472340983537303592) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353229) (lf 9150548943038434689100) (lf 16980353229) (lf 16980353229)) (node (lf 9298262528114529304756) (lf 6051171644292049518604) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11208417415) (lf 9408965512754617893054) (lf 8781442890692871716878) (lf 11208417415)) (node (lf 7010555477762724118670) (lf 1116992771199623222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 8855220876281263800364) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040927463) (lf 1130538755930636302) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3375433) (lf 1098992668354969622) (lf 1220629)) (node (lf 1098981675319574692) (lf 131952670539816) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 121510599237781) (lf 9298276001523035996206) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104396091627) (lf 1130537660042870852) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 125905692565637) (lf 3187075) (lf 9002902917461288992816) (lf 125905692565637)) (node (lf 8389107765) (lf 13422411848) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509781) (lf 9150666024534118629430) (lf 123709622509781) (lf 123709622509781)) (node (lf 1085498367919587536) (lf 7305586267904576503816) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1400875) (lf 774711505823563816) (lf 1071986467645800556) (lf 1400875)) (node (lf 1035945575462789314) (lf 9371729708147047514152) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1585320401457348696) (lf 9372026969911710318676) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775440087) (lf 8707529812508821061644) (lf 136905775440087) (lf 136905775440087))))) (node (node (node (node (lf 1204363) (lf 66528440295513) (lf 7231916387398939181068) (lf 1204363)) (node (lf 130304007577771) (lf 1135014319756378152) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 7379562412976084877352) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876163) (lf 1130480481410842632) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3424537) (lf 936839991890591764) (lf 1138699)) (node (lf 7583703085) (lf 1080973874818842696) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423038629232654) (lf 8855301941074556616748) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 108807751456828358694338600) (lf 1130511268676403222) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 963870385950048390) (lf 3359067) (lf 8707755005684329529380) (lf 963870385950048390)) (node (lf 1107989974220161174) (lf 105564793733166) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038939215151174) (lf 8855337974269622157364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298226494919463764140) (lf 138005219770486) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100617059360903) (lf 11544059948) (lf 7969885260326791331908) (lf 100617059360903)) (node (lf 1564855) (lf 16643981390) (lf 1564855) (lf 1564855)) (node (lf 778315) (lf 9150539929242110165056) (lf 778315) (lf 778315)) (node (lf 68727329415221) (lf 8560081958509419560968) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 10000343173) (lf 136905574121688) (lf 9076689873965052117004) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 819750800632234030) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 9371846801737359360040) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 1130534357481406472) (lf 7047258149) (lf 7047258149))) (node (node (lf 112159649513604) (lf 3359023) (lf 972891878654148628) (lf 112159649513604)) (node (lf 1080961229026328744) (lf 139646433083459) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 7718215763) (lf 9372026947921477763116) (lf 7718215763) (lf 7718215763)) (node (lf 136905372803241) (lf 138002669289510) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1826967) (lf 3309923) (lf 7305793449980110340134) (lf 1826967)) (node (lf 991285) (lf 116560312827956) (lf 991285) (lf 991285)) (node (lf 135804653068439) (lf 9298239976024551850036) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507192058031) (lf 1130534364192292972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7046766631) (lf 13422362691) (lf 129755526299716) (lf 7046766631)) (node (lf 1663171) (lf 138553498501216) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 9150548940839411433544) (lf 1810525) (lf 1810525)) (node (lf 139104933028021) (lf 1062963870396416008) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 2617368583) (lf 1139548161054572732) (lf 8559955861018387841038) (lf 2617368583)) (node (lf 97318524510375) (lf 1144021519816441908) (lf 97318524510375) (lf 97318524510375)) (node (lf 59929625468997) (lf 9150548923247225389096) (lf 59929625468997) (lf 59929625468997)) (node (lf 15369543845) (lf 1130484879860072462) (lf 15369543845) (lf 15369543845))) (node (node (lf 149534520999944) (lf 3522881) (lf 7305658333195195957270) (lf 149534520999944)) (node (lf 3557072917) (lf 1144052856904466556) (lf 3557072917) (lf 3557072917)) (node (lf 64327135043605) (lf 7896107279136445759534) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224444023324234301610) (lf 1130537658700693552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88255274414894044227608610) (lf 3408241) (lf 134151559610406) (lf 88255274414894044227608610)) (node (lf 1564851) (lf 138550679928886) (lf 1564851) (lf 1564851)) (node (lf 66526426882121) (lf 918834384776822838) (lf 66526426882121) (lf 66526426882121)) (node (lf 1657386792662138928) (lf 936826796945555464) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 128104984289447) (lf 16107462768) (lf 134153707094086) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 8264916056523206393896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523620447) (lf 9298276018015710412876) (lf 8523620447) (lf 8523620447)) (node (lf 69827109511255) (lf 936826797213990924) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1122313) (lf 3219847) (lf 936857583674245134) (lf 1122313)) (node (lf 8781505959783715618958) (lf 1144021519950659638) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960662733) (lf 7527082324569524437036) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577847527) (lf 1130494775867523092) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 3391821) (lf 127553416003606) (lf 117110136283269)) (node (lf 1098981675319459988) (lf 95669054717996) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007206597) (lf 7379517383576880857140) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104127639725) (lf 114362497417243) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 8412490009117514285188) (lf 3416479) (lf 1062963873080770608) (lf 8412490009117514285188)) (node (lf 16980123837) (lf 131954818023496) (lf 16980123837) (lf 16980123837)) (node (lf 136904298930391) (lf 9372062982216054931510) (lf 136904298930391) (lf 136904298930391)) (node (lf 1085498367650955440) (lf 6493992579054663139336) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11611234443) (lf 819747502097350696) (lf 16376266868) (lf 11611234443)) (node (lf 1035945575395639430) (lf 810740297138339880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 193520556802136) (lf 9150593984532266614870) (lf 193520556802136) (lf 193520556802136)) (node (lf 140204310421687) (lf 7305586270103599759372) (lf 140204310421687) (lf 140204310421687)))))) (node (node (node (node (node (lf 548871) (lf 135805189939383) (lf 82472767504396) (lf 548871)) (node (lf 8633859947400709554314) (lf 900812289283219496) (lf 134154915053656) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 9371756729744811786280) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101305049) (lf 9372081028500401651824) (lf 15101305049) (lf 15101305049))) (node (node (lf 598025) (lf 3449251) (lf 8781623034677966864398) (lf 598025)) (node (lf 62125695688749) (lf 963877535526600768) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 9150395803058917769260) (lf 130305886822541) (lf 130305886822541)) (node (lf 15503777959) (lf 138002669142036) (lf 15503777959) (lf 15503777959))) (node (node (lf 116560313360516) (lf 3408207) (lf 6494001601647080685604) (lf 116560313360516)) (node (lf 7986405399) (lf 112161729380396) (lf 7986405399) (lf 7986405399)) (node (lf 9003002018649834406036) (lf 9150404814656219037748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104396091597) (lf 1130533262130511942) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 88858040197222780681601030) (lf 3359103) (lf 8707836077074692112432) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 116561923440716) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930377) (lf 9150485886046581620800) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577896691) (lf 7231871349203642138632) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 7158066364012550996100) (lf 8121131097) (lf 96766418878476) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 783720904101576748) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906183) (lf 8265006128515753967656) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892515) (lf 792708304429342728) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3309861) (lf 8707655917696434176020) (lf 11476787339)) (node (lf 97318524526761) (lf 1144024269602144328) (lf 97318524526761) (lf 97318524526761)) (node (lf 132505178579145) (lf 9298059827641410191404) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789404841) (lf 1130533258909286422) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5972877321) (lf 3318163) (lf 118758262374436) (lf 5972877321)) (node (lf 3691421737) (lf 117659421818926) (lf 3691421737) (lf 3691421737)) (node (lf 119311441748167) (lf 8265060178308352278580) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856700463) (lf 1130533263338471512) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 8486322021408760414342) (lf 11677491246) (lf 1044949475913433156) (lf 8486322021408760414342)) (node (lf 1581121) (lf 131955623329876) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 9298239982621621616704) (lf 1827037) (lf 1827037)) (node (lf 68727329169461) (lf 936856483759947784) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221601413) (lf 2089211) (lf 1071971069919608844) (lf 13221601413)) (node (lf 61026184060943) (lf 1080959579020197934) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 1008898681950814248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564517) (lf 1130484879725854732) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3391797) (lf 1107999867475509268) (lf 1171471)) (node (lf 3691421747) (lf 1144030866671910996) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 8264961095818015064110) (lf 16309215443) (lf 16309215443)) (node (lf 8855486620552901755048) (lf 1130537658029604902) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1835200) (lf 3309929) (lf 9002902911963730853926) (lf 1835200)) (node (lf 499763) (lf 138550545711156) (lf 499763) (lf 499763)) (node (lf 9076770979996205891734) (lf 7822284278442500816950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372026984762366017710) (lf 16846274670) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2751766537) (lf 1335374) (lf 1044949476047650886) (lf 2751766537)) (node (lf 97926090784102505085681668) (lf 138555109113976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369941) (lf 1080976068271784012) (lf 8389369941) (lf 8389369941)) (node (lf 139104664461493) (lf 118756383326216) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9597689991) (lf 14093884496544902398014) (lf 7969741115451901263886) (lf 9597689991)) (node (lf 131403519221927) (lf 900827140072210486) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285601153036) (lf 9298239969427482083368) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7047274567) (lf 1130512367651176462) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 3293509) (lf 107762206408726) (lf 10134659219)) (node (lf 99517816152213) (lf 105564391079976) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 1135002771931119662) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727060930661) (lf 138002669535300) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95119098552453) (lf 3277173) (lf 8560172052492199690288) (lf 95119098552453)) (node (lf 2056363) (lf 116561118134336) (lf 2056363) (lf 2056363)) (node (lf 6510288981) (lf 1008906378532208694) (lf 6510288981) (lf 6510288981)) (node (lf 132507192074449) (lf 936830095480487944) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 128104984289417) (lf 16644595832) (lf 1098997070293794904) (lf 128104984289417)) (node (lf 47834058006599) (lf 7379481348182792060968) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114603743) (lf 1135039055815114830) (lf 17114603743) (lf 17114603743)) (node (lf 113038991888536552793096246) (lf 6124985642184786214924) (lf 113038991888536552793096246) (lf 113038991888536552793096246))))) (node (node (node (node (lf 1204357) (lf 9150697582724241866934) (lf 90169349013516) (lf 1204357)) (node (lf 59926672416781) (lf 1008898686447255592) (lf 134156257230956) (lf 59926672416781)) (node (lf 48933166948361) (lf 7822239234749645635624) (lf 48933166948361) (lf 48933166948361)) (node (lf 843877) (lf 137998775836694) (lf 843877) (lf 843877))) (node (node (lf 110512261111941) (lf 3383707) (lf 134149948997646) (lf 110512261111941)) (node (lf 62126769446959) (lf 1144019869408149568) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 7896026213243641315372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500738633) (lf 1130534358286712852) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12282159251) (lf 3424597) (lf 7969786163542802956324) (lf 12282159251)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 7822284277342989189172) (lf 1761367) (lf 1761367)) (node (lf 139104127590573) (lf 13288128539) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88859811120685952352403462) (lf 3473791) (lf 118759067680816) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 136353133035596) (lf 8523341879) (lf 8523341879)) (node (lf 1117015867454570696) (lf 8265060184905422045248) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577880243) (lf 8560036922513145774088) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409392645) (lf 136905775456473) (lf 8560172032700990390284) (lf 1409392645)) (node (lf 130304812884133) (lf 918841537910636588) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 900812289685913640) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 891787497707888648) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3260711) (lf 7969876226739257507860) (lf 1155085)) (node (lf 132503030849705) (lf 1080976073842098252) (lf 132503030849705) (lf 132503030849705)) (node (lf 123159329734856) (lf 9298077842039919706156) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905372803301) (lf 16845553686) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 729109) (lf 3473761) (lf 134151425392676) (lf 729109)) (node (lf 8120705079) (lf 138550143057966) (lf 8120705079) (lf 8120705079)) (node (lf 135804250415303) (lf 9298113875234985246772) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826438094895) (lf 14496235547) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2751782949) (lf 13087703092) (lf 13960249412) (lf 2751782949)) (node (lf 106115624304816) (lf 123159664394326) (lf 106115624304816) (lf 106115624304816)) (node (lf 1827027) (lf 1080973869248528456) (lf 1827027) (lf 1827027)) (node (lf 139104933028083) (lf 936857583271591944) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 7231862348606289805445) (lf 14020088513050675347548) (lf 8707836057283482812428) (lf 7231862348606289805445)) (node (lf 61027123585063) (lf 1144021519413788718) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302231115) (lf 7896161319033439420456) (lf 5302231115) (lf 5302231115)) (node (lf 15638241477) (lf 1130522263121756172) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3440955) (lf 8781623037976501747732) (lf 11745222791)) (node (lf 12282388627) (lf 1117010363385823299) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7379562416274619760686) (lf 1744981) (lf 1744981)) (node (lf 7449976939) (lf 1130512369932877872) (lf 7449976939) (lf 7449976939))) (node (node (lf 1368227) (lf 3244397) (lf 1071971071664439334) (lf 1368227)) (node (lf 516139) (lf 112162400469046) (lf 516139) (lf 516139)) (node (lf 53332287348821) (lf 9298023804341949300790) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144045712696983726) (lf 5460866824533992112136) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7046832169) (lf 14228676692) (lf 8560262136579375169606) (lf 7046832169)) (node (lf 117111747322053) (lf 6641602578033813061672) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980386013) (lf 9150539935839179931724) (lf 16980386013) (lf 16980386013)) (node (lf 9298276040563618513076) (lf 134149546344456) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 10134610055) (lf 1148555360443678910) (lf 7305703364793423233038) (lf 10134610055)) (node (lf 105015105872015) (lf 963877534855512118) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082829) (lf 7084333445201925619756) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798663) (lf 1130533258372415502) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 3260743) (lf 1044949472826425366) (lf 14161207443)) (node (lf 134702859460773) (lf 116559507521576) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 9371909855430677545006) (lf 134704470319301) (lf 134704470319301)) (node (lf 59930162339885) (lf 1130531062973005892) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 125905424130181) (lf 3277175) (lf 7969885249331675054128) (lf 125905424130181)) (node (lf 4362575917) (lf 138551351017536) (lf 4362575917) (lf 4362575917)) (node (lf 8120967257) (lf 9298122883533751631926) (lf 8120967257) (lf 8120967257)) (node (lf 132507057856689) (lf 81372987424776) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1044928033423917192) (lf 17046986878) (lf 1071984268622545000) (lf 1044928033423917192)) (node (lf 127008023060679) (lf 8855220874082240544808) (lf 127008023060679) (lf 127008023060679)) (node (lf 2089183) (lf 9150593983432754987092) (lf 2089183) (lf 2089183)) (node (lf 140204444672231) (lf 936830095748923404) (lf 140204444672231) (lf 140204444672231))))) (node (node (node (node (lf 1204359) (lf 66528440393833) (lf 7969741114352389636108) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 1116985077504344104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101532535098123534344) (lf 9150404808059149271080) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1892581) (lf 138003205521435) (lf 1892581) (lf 1892581))) (node (node (lf 900812293645844612) (lf 3457297) (lf 9076473705580984451092) (lf 900812293645844612)) (node (lf 62125695672361) (lf 954873085252239432) (lf 62125695672361) (lf 62125695672361)) (node (lf 43435743043599) (lf 7822284272944942678060) (lf 43435743043599) (lf 43435743043599)) (node (lf 108807751488355205487820872) (lf 16845537300) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14429642887) (lf 3490135) (lf 7969876235535350530084) (lf 14429642887)) (node (lf 135801968320663) (lf 139649520484396) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 7527172400960118521908) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298240007368016167084) (lf 138004548681836) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100616656707719) (lf 11275624488) (lf 134152230699056) (lf 100616656707719)) (node (lf 1581247) (lf 14362001486) (lf 1581247) (lf 1581247)) (node (lf 761931) (lf 1080969471202017344) (lf 761931) (lf 761931)) (node (lf 68727597867123) (lf 7305703361494888349704) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 4630683653) (lf 136905708437720) (lf 7969885229540465754124) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 1080958479508570156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 8855337967672552390696) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 1130522262853320712) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835723) (lf 3391789) (lf 7969885233938512265236) (lf 112711552835723)) (node (lf 132504104607917) (lf 131954482479182) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653896) (lf 9150548925446248644652) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 136904835899561) (lf 1130500274633703462) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 221195) (lf 3162467) (lf 8560081975002093977638) (lf 221195)) (node (lf 532533) (lf 109963242962996) (lf 532533) (lf 532533)) (node (lf 118211661586583) (lf 9371909858729212428340) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203907735787) (lf 1130534363923857512) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26940786663433) (lf 12886237248) (lf 118760409858116) (lf 26940786663433)) (node (lf 680003) (lf 139652339056726) (lf 680003) (lf 680003)) (node (lf 2056403) (lf 9150539933640156676168) (lf 2056403) (lf 2056403)) (node (lf 134706483601589) (lf 108860778528776) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2617319431) (lf 114852565098911132447113276) (lf 129751768203276) (lf 2617319431)) (node (lf 91277957880799342247591950) (lf 963877534721294388) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1053954476615417994) (lf 9298113868637915480104) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676901) (lf 1130537656284774412) (lf 15906676901) (lf 15906676901))) (node (node (lf 3288457225) (lf 3408193) (lf 130851816718356) (lf 3288457225)) (node (lf 1482805) (lf 1135039060579942512) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 9150449847353957941294) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943819) (lf 1130533260654116912) (lf 16040943819) (lf 16040943819))) (node (node (lf 29140078370853) (lf 3162479) (lf 127554489745446) (lf 29140078370853)) (node (lf 1548467) (lf 123157516910646) (lf 1548467) (lf 1548467)) (node (lf 53332287348809) (lf 9150485880549023481910) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129856913457) (lf 7969624018563054534664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 92919941079177) (lf 15033720928) (lf 9003074066341757288518) (lf 92919941079177)) (node (lf 125908377247941) (lf 7527046293573482151976) (lf 125908377247941) (lf 125908377247941)) (node (lf 1135030266232471756) (lf 9371909871923351961676) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9298276040562678857908) (lf 6124958620587021942796) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 96766553096206) (lf 13355901063)) (node (lf 8781505959783715651750) (lf 1116999922186387510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 9150368781461153497132) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577798375) (lf 16845488142) (lf 16577798375) (lf 16577798375))) (node (node (lf 5704425491) (lf 3408201) (lf 1107999867609726998) (lf 5704425491)) (node (lf 1098981675319574676) (lf 136350717116456) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134704738771141) (lf 9372062977818008420398) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057873101) (lf 1130538759554515012) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 125906229436549) (lf 3219847) (lf 108863462883376) (lf 125906229436549)) (node (lf 8389107757) (lf 116561655005256) (lf 8389107757) (lf 8389107757)) (node (lf 119311441764553) (lf 9298239977124063477814) (lf 119311441764553) (lf 119311441764553)) (node (lf 1085498367919587504) (lf 936831194992132104) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3154485291) (lf 878296496611885096) (lf 15839395948) (lf 3154485291)) (node (lf 963880284776317062) (lf 6715425583125804515368) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1585320401457348696) (lf 9298276022413756923988) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775440055) (lf 8781316788803793485836) (lf 136905775440055) (lf 136905775440055))))) (node (node (node (node (lf 1335435) (lf 8121147497) (lf 7305703363693911605260) (lf 1335435)) (node (lf 130303739125925) (lf 1144006672784883747) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 7527136365566029725736) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876131) (lf 1130481580922486792) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3522841) (lf 8707610881700160389140) (lf 1006739467)) (node (lf 4362477609) (lf 1117002666804314147) (lf 4362477609) (lf 4362477609)) (node (lf 12322920488879339945998) (lf 9150449846254446313516) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 108807751488355205487591464) (lf 1130512368188047382) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1543675913) (lf 3391835) (lf 9002902910864219226148) (lf 1543675913)) (node (lf 1107986125593821334) (lf 109962840309806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103366625961301253300994070) (lf 9150485879449511854132) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298240007367613317292) (lf 1703963) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 127005875364007) (lf 11543273516) (lf 8560181070686570725444) (lf 127005875364007)) (node (lf 17114325175) (lf 16912449614) (lf 17114325175) (lf 17114325175)) (node (lf 778267) (lf 8855401031261475225664) (lf 778267) (lf 778267)) (node (lf 68727597867093) (lf 8707655911099364409352) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11074084997) (lf 2056315) (lf 108861046964236) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 864786796906020910) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906121) (lf 7822338313941447966760) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852630117) (lf 1130537656016338952) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891447050372) (lf 3408175) (lf 1044949472692207636) (lf 918828891447050372)) (node (lf 1080969475564880044) (lf 139651063988302) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7718232147) (lf 7084369475098456277038) (lf 7718232147) (lf 7718232147)) (node (lf 132506789159081) (lf 1130522264866586662) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1564815) (lf 3342691) (lf 936856485773213734) (lf 1564815)) (node (lf 532521) (lf 117659824472116) (lf 532521) (lf 532521)) (node (lf 135804116066455) (lf 9298276004821570879540) (lf 135804116066455) (lf 135804116066455)) (node (lf 140203907735727) (lf 1130537662727225452) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 57727112241161) (lf 13423370312) (lf 130855037943876) (lf 57727112241161)) (node (lf 1728707) (lf 139653010145376) (lf 1728707) (lf 1728707)) (node (lf 6510321749) (lf 9150593976835685220424) (lf 6510321749) (lf 6510321749)) (node (lf 136905641205973) (lf 1071971069651173384) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4764852231) (lf 1139548160517701820) (lf 81373390077966) (lf 4764852231)) (node (lf 97318524510351) (lf 864791194952532022) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 8855446054063609479208) (lf 59928551661581) (lf 59928551661581)) (node (lf 9003074085041038983332) (lf 1130485979371716622) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 149536802717708) (lf 3547567) (lf 91269531746326) (lf 149536802717708)) (node (lf 7852171301) (lf 94569274638376) (lf 7852171301) (lf 7852171301)) (node (lf 102762974726248130400632900) (lf 8855337970971087274030) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941613) (lf 1130538758212337712) (lf 1941613) (lf 1941613))) (node (node (lf 88255274378863047984037892) (lf 3457393) (lf 135251071254566) (lf 88255274378863047984037892)) (node (lf 1564843) (lf 139650191573046) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 7896125297933001785398) (lf 5973401673) (lf 5973401673)) (node (lf 1657386792527921200) (lf 7969633025762309292040) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 128104447402121) (lf 16107044931) (lf 135253218738246) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 8855211866882985787432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376054863) (lf 9372062994310682837068) (lf 6376054863) (lf 6376054863)) (node (lf 69827109511223) (lf 7969633027961332547596) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 73735) (lf 3293443) (lf 108861181181966) (lf 73735)) (node (lf 8781505959233624260750) (lf 900825489529700416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301325) (lf 810742496161595436) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911047) (lf 792714901499109396) (lf 16040911047) (lf 16040911047))) (node (node (lf 98966046916740) (lf 3457357) (lf 129752439291926) (lf 98966046916740)) (node (lf 1499191) (lf 98967589650476) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 7527091336166825705524) (lf 121510330671253) (lf 121510330671253)) (node (lf 130307900154029) (lf 138002669551686) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 8412526037914533249156) (lf 3441021) (lf 1071971072335527984) (lf 8412526037914533249156)) (node (lf 12685058221) (lf 136352864600136) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043081) (lf 9372080996614564446262) (lf 136903762043081) (lf 136903762043081)) (node (lf 1085497268139327664) (lf 7969732104954111623176) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15772000427) (lf 864783498371137576) (lf 16510484598) (lf 15772000427)) (node (lf 1646665) (lf 7822230227550390878248) (lf 1646665) (lf 1646665)) (node (lf 123710025179345) (lf 9150666042126304673878) (lf 123710025179345) (lf 123710025179345)) (node (lf 135805995245751) (lf 936831195260567564) (lf 135805995245751) (lf 135805995245751)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9372063017957968363734) (lf 6125057699778824273932) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 900827139132686376) (lf 135254426697816) (lf 1417261)) (node (lf 48933166964745) (lf 7084369471799921393704) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101305041) (lf 9372081032898448162936) (lf 15101305041) (lf 15101305041))) (node (node (lf 4899282953) (lf 3482023) (lf 118756785979406) (lf 4899282953)) (node (lf 3288719401) (lf 1080969474624847936) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 7084369473998944649260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870068535266164902) (lf 1130522263658627092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1237015) (lf 3457359) (lf 7969741127546529169444) (lf 1237015)) (node (lf 65424633258023) (lf 11543363628) (lf 65424633258023) (lf 65424633258023)) (node (lf 9002984002601856041108) (lf 9297978767246163886132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104396091565) (lf 1130534361642156102) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88859811120685952419553314) (lf 3383707) (lf 8781623053369664536624) (lf 88859811120685952419553314)) (node (lf 4362592303) (lf 117661435084876) (lf 4362592303) (lf 4362592303)) (node (lf 1008925627905638600) (lf 9371846814931498893376) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16443662547) (lf 7305658325498614562824) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1089541) (lf 8121032793) (lf 7305793435686459179020) (lf 1089541)) (node (lf 103915728511117) (lf 878297596391964716) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502125705) (lf 8855301938875533361192) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990891) (lf 1130500272620437512) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3326245) (lf 96766955749396) (lf 13624270987)) (node (lf 106114751783085) (lf 112163272900684) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 8265060173910305767468) (lf 132506252353741) (lf 132506252353741)) (node (lf 136904835915977) (lf 1130534358420930582) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 729111) (lf 3375457) (lf 127554355527716) (lf 729111)) (node (lf 450613) (lf 123156980039726) (lf 450613) (lf 450613)) (node (lf 119311441748119) (lf 8855355988668131672116) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826438324303) (lf 1130534362850115672) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 8486322024707295297670) (lf 13087653934) (lf 1062963874422947908) (lf 8486322024707295297670)) (node (lf 1441187619047702576) (lf 136353669906516) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810643) (lf 7822338331533634011208) (lf 1810643) (lf 1810643)) (node (lf 112434676557187077582258228) (lf 7969876220142187741192) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 11074183301) (lf 2056435) (lf 1098992667683880972) (lf 11074183301)) (node (lf 25841409253391) (lf 1080971124630487086) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 1116985074618318888) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 1130485979237498892) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301723143) (lf 3424567) (lf 13959856148) (lf 5301723143)) (node (lf 12282405043) (lf 1080981565829988387) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 8855256906177794457646) (lf 14430134419) (lf 14430134419)) (node (lf 9150634525732254580904) (lf 1130538757541249062) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 303139) (lf 3342697) (lf 108862791794726) (lf 303139)) (node (lf 499755) (lf 139650057355316) (lf 499755) (lf 499755)) (node (lf 9076798002144061472918) (lf 8265006136212335362102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1080995317913796782) (lf 1130538762775740532) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7046766629) (lf 639043) (lf 1062963874557165638) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 139654620758136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369933) (lf 1117004865827618892) (lf 8389369933) (lf 8389369933)) (node (lf 139104664330421) (lf 127552476479496) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10134560903) (lf 14093884496544365527102) (lf 8707610878401625505806) (lf 10134560903)) (node (lf 131403519221903) (lf 918834384642531382) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124504285601103884) (lf 9372026945722454507560) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7047274535) (lf 138002669092878) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 3342661) (lf 936857584211116054) (lf 12013707411)) (node (lf 134702322573477) (lf 109962437656616) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 8855392014166615818286) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727060930637) (lf 972885277557686299) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 125905692598437) (lf 3309941) (lf 8707746005082144538672) (lf 125905692598437)) (node (lf 1126004373065187498) (lf 117660629778496) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 5973385289) (lf 1080963973643878454) (lf 5973385289) (lf 5973385289)) (node (lf 132507192074417) (lf 7969660047360073564168) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 792726454291169416) (lf 16912769148) (lf 1108004269548552280) (lf 792726454291169416)) (node (lf 98531217785703672605851654) (lf 783718699374067752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843423) (lf 1144052852273938510) (lf 1843423) (lf 1843423)) (node (lf 140204444672243) (lf 6493920523659648335884) (lf 140204444672243) (lf 140204444672243))))) (node (node (node (node (lf 1335429) (lf 9372063017957162926262) (lf 7231871351402665394188) (lf 1335429)) (node (lf 59926403915789) (lf 1008913530189774888) (lf 135255768875116) (lf 59926403915789)) (node (lf 57729259970569) (lf 7896026211044618059816) (lf 57729259970569) (lf 57729259970569)) (node (lf 942181) (lf 137999849668635) (lf 942181) (lf 942181))) (node (node (lf 92368171745412) (lf 3178765) (lf 6493929535256949604372) (lf 92368171745412)) (node (lf 7583703087) (lf 918844280247222339) (lf 7583703087) (lf 7583703087)) (node (lf 8707854107422429315212) (lf 7379562415175108132908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 57731139051561) (lf 1130537656821645332) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14429642899) (lf 3359063) (lf 8560081973902582349860) (lf 14429642899)) (node (lf 135801968418983) (lf 131952938975276) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 8265006135112823734324) (lf 65426915254343) (lf 65426915254343)) (node (lf 130307497500845) (lf 16845946950) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100617059377319) (lf 3506559) (lf 9076843016143592292400) (lf 100617059377319)) (node (lf 8523341871) (lf 138552156323916) (lf 8523341871) (lf 8523341871)) (node (lf 1117015867454554312) (lf 8855355995265201438784) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16309182643) (lf 9002758780282980319240) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483134469) (lf 136905641238745) (lf 8707745985290935238668) (lf 2483134469)) (node (lf 130303739076749) (lf 107213927071788) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 7822320299542938452008) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 1130512367248523272) (lf 1990819) (lf 1990819))) (node (node (lf 5167489035) (lf 3309863) (lf 8560172037099036901396) (lf 5167489035)) (node (lf 132504104607919) (lf 1117004865827602499) (lf 132504104607919) (lf 132504104607919)) (node (lf 131955422757064) (lf 9371864818334892130348) (lf 131955422757064) (lf 131955422757064)) (node (lf 132506789388489) (lf 792723697592205339) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 729097) (lf 3490145) (lf 7231916401692590342182) (lf 729097)) (node (lf 450601) (lf 139649654702126) (lf 450601) (lf 450601)) (node (lf 119311441649815) (lf 8855401024664405458996) (lf 119311441649815) (lf 119311441649815)) (node (lf 110621361578709332567834702) (lf 14496522328) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 22542605918217) (lf 12215148598) (lf 8560262135479863541828) (lf 22542605918217)) (node (lf 565315) (lf 131955757547606) (lf 565315) (lf 565315)) (node (lf 1827019) (lf 1144024264971239496) (lf 1827019) (lf 1827019)) (node (lf 136905641320661) (lf 7969885227341442498568) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1105927) (lf 14020088513050675347516) (lf 9076770938758344933388) (lf 1105927)) (node (lf 61026049777679) (lf 819754099167117364) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 8265096200508301541416) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 1130531059214909452) (lf 15638241445) (lf 15638241445))) (node (node (lf 95667109314694) (lf 3473723) (lf 9002983966861419020308) (lf 95667109314694)) (node (lf 16308953267) (lf 1117015860944044067) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 7822284274044454305838) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040960235) (lf 138002669371440) (lf 16040960235) (lf 16040960235))) (node (node (lf 1400995) (lf 3260781) (lf 13960003622) (lf 1400995)) (node (lf 516123) (lf 12214452278) (lf 516123) (lf 516123)) (node (lf 48934106603593) (lf 900819986267308086) (lf 48934106603593) (lf 48934106603593)) (node (lf 1974385) (lf 7231754255613330292744) (lf 1974385) (lf 1974385))) (node (node (lf 57727649128457) (lf 14362001443) (lf 8707836089169320017990) (lf 57727649128457)) (node (lf 125907840344261) (lf 6715389554328785485864) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 9371900864724097204300) (lf 14832804045) (lf 14832804045)) (node (lf 9298276040563618382004) (lf 5460875833932270125068) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 11208351879) (lf 1148555360443547838) (lf 936845489046159374) (lf 11208351879)) (node (lf 131403384938639) (lf 1080963977066709046) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 7822203208151649861676) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798631) (lf 1130534357884059662) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161436819) (lf 3293511) (lf 1062963871335940118) (lf 14161436819)) (node (lf 134702322458773) (lf 117659019165736) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 9150666020136072118318) (lf 117112149942421) (lf 117112149942421)) (node (lf 68726792233005) (lf 1130533261996294212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99517413499013) (lf 3342711) (lf 8560181059691454447664) (lf 99517413499013)) (node (lf 8389140541) (lf 139650862661696) (lf 8389140541) (lf 8389140541)) (node (lf 8120901705) (lf 9371909859828724056118) (lf 8120901705) (lf 8120901705)) (node (lf 132507057660081) (lf 6124994647185017716744) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1044931881915957384) (lf 17046683715) (lf 1099005866386817128) (lf 1044931881915957384)) (node (lf 118210990497927) (lf 9150368779262130241576) (lf 118210990497927) (lf 118210990497927)) (node (lf 1843297) (lf 9150666041026793046100) (lf 1843297) (lf 1843297)) (node (lf 140204444672215) (lf 7969660049559096819724) (lf 140204444672215) (lf 140204444672215))))) (node (node (node (node (lf 1335431) (lf 66528440393817) (lf 8707610877302113878028) (lf 1335431)) (node (lf 97318390292645) (lf 1116999921246863400) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 9297978760649094119464) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925349) (lf 138005084799003) (lf 1925349) (lf 1925349))) (node (node (lf 109962438189190) (lf 3490065) (lf 82473304375316) (lf 109962438189190)) (node (lf 4362477613) (lf 963880284506996808) (lf 4362477613) (lf 4362477613)) (node (lf 61028197523471) (lf 7896071249239915102252) (lf 61028197523471) (lf 61028197523471)) (node (lf 108807751488355205487820840) (lf 1130494776001740822) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14429905047) (lf 3539287) (lf 8707745998485074772004) (lf 14429905047)) (node (lf 855784546461073558) (lf 98967723868206) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 65426781003799) (lf 7822320306140008218676) (lf 65426781003799) (lf 65426781003799)) (node (lf 8855504637150434525356) (lf 138004682899566) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 127005875314855) (lf 11274838056) (lf 135251742343216) (lf 127005875314855)) (node (lf 17114341567) (lf 15033172046) (lf 17114341567) (lf 17114341567)) (node (lf 761883) (lf 1116998268757852224) (lf 761883) (lf 761883)) (node (lf 66528306159669) (lf 936845488643506184) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 4630814725) (lf 1121531563521933528) (lf 8560181039900245147660) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 1080971124496269356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668971721) (lf 9150485872852442087464) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 1130531058946473992) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 3457325) (lf 8560181044298291658772) (lf 112711552835717)) (node (lf 132504104607913) (lf 136347495546947) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728595) (lf 8855446056262632734764) (lf 1728595) (lf 1728595)) (node (lf 128108474212521) (lf 1130511269750145062) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1237135) (lf 3195235) (lf 8707655927592038826022) (lf 1237135)) (node (lf 8120705077) (lf 112162266251316) (lf 8120705077) (lf 8120705077)) (node (lf 135804116164759) (lf 8855446060660679245876) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192090799) (lf 1130538761970434152) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 57727649128487) (lf 12885450816) (lf 127556503011396) (lf 57727649128487)) (node (lf 1614019) (lf 131956428636256) (lf 1614019) (lf 1614019)) (node (lf 2056395) (lf 9371900862525073948744) (lf 2056395) (lf 2056395)) (node (lf 139104933028069) (lf 972891877848842248) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4764803079) (lf 1139548161054703836) (lf 134149814779916) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 1116991674574110772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 8265105207707556298792) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 9395462156) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288440841) (lf 3473729) (lf 134150351650836) (lf 3288440841)) (node (lf 3557187621) (lf 1144046259834699888) (lf 3557187621) (lf 3557187621)) (node (lf 64327403610133) (lf 900815588220796974) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040943787) (lf 1130534360165761072) (lf 16040943787) (lf 16040943787))) (node (node (lf 24741763391493) (lf 3285391) (lf 129753513033766) (lf 24741763391493)) (node (lf 1548459) (lf 131953610063926) (lf 1548459) (lf 1548459)) (node (lf 66526963769431) (lf 9298059833138968330294) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129722695729) (lf 76974940848136) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 128104447402149) (lf 15033172035) (lf 129755660517446) (lf 128104447402149)) (node (lf 117111747289221) (lf 7822194198753371848744) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338135) (lf 9150666036628746534988) (lf 6510338135) (lf 6510338135)) (node (lf 2023543) (lf 7231763265011608305676) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 936856484162600974) (lf 13356032135)) (node (lf 8781442908838841073806) (lf 1135007172595253302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 7084360466799689891884) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257863) (lf 1130485979774369812) (lf 15638257863) (lf 15638257863))) (node (node (lf 5704687637) (lf 3457353) (lf 13959872534) (lf 5704687637)) (node (lf 1098977826827436180) (lf 138549740404776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307415701) (lf 9372080992216517935150) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057873069) (lf 13153894427) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6641602578041397330052) (lf 3375485) (lf 972891880533196848) (lf 6641602578041397330052)) (node (lf 12953559221) (lf 117661166649416) (lf 12953559221) (lf 12953559221)) (node (lf 136903762043093) (lf 9372026953419035902006) (lf 136903762043093) (lf 136903762043093)) (node (lf 8892402629997261095088) (lf 7969669054559328321544) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3154468875) (lf 783718705078321192) (lf 1108016364176457838) (lf 3154468875)) (node (lf 1035937878814244998) (lf 7084360464600666636328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 193520556818524) (lf 9372062998708729348180) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775308983) (lf 81373255860236) (lf 136905775308983) (lf 136905775308983))))) (node (node (node (node (lf 1597579) (lf 8121147481) (lf 936845488911941644) (lf 1597579)) (node (lf 130303739125901) (lf 1144006675268616232) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013063) (lf 864783492666884136) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925351) (lf 1130484879457419272) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3178789) (lf 91269397528596) (lf 9597722763)) (node (lf 62126769446953) (lf 1117002669690388552) (lf 62126769446953) (lf 62126769446953)) (node (lf 12322920488879339913230) (lf 9298023798844391161900) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 108807751488355205353373736) (lf 138002669158422) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 188437) (lf 3440987) (lf 108862657576996) (lf 188437)) (node (lf 1107989974220062870) (lf 112161863598126) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215151126) (lf 9298059832039456702516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1957999) (lf 1704059) (lf 1957999) (lf 1957999))) (node (node (lf 6715398561535624495238) (lf 13087637548) (lf 8707755023276515573828) (lf 6715398561535624495238)) (node (lf 1564847) (lf 17046683726) (lf 1564847) (lf 1564847)) (node (lf 680011) (lf 9298122889031309770816) (lf 680011) (lf 680011)) (node (lf 68727597867061) (lf 9002803816279254106120) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 13221568645) (lf 1024123) (lf 972891878117277708) (lf 13221568645)) (node (lf 1433647) (lf 900827139535339566) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 7896125290236420390952) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693637) (lf 1130538755527983112) (lf 7315693637) (lf 7315693637))) (node (node (lf 112161729912970) (lf 3457327) (lf 1062963871201722388) (lf 112161729912970)) (node (lf 1080969475564880040) (lf 963886881576763476) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430150867) (lf 7379517380278345973806) (lf 14430150867) (lf 14430150867)) (node (lf 136904835670185) (lf 1130531060959739942) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1826959) (lf 3178857) (lf 107763280150566) (lf 1826959)) (node (lf 991297) (lf 123157382692916) (lf 991297) (lf 991297)) (node (lf 9076798002144061571270) (lf 7379562420672666271798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140203773485231) (lf 16846258284) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288670245) (lf 13691543628) (lf 134153572876356) (lf 3288670245)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 9150666034429723279432) (lf 6510321741) (lf 6510321741)) (node (lf 136905641205941) (lf 13959757832) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 2617434119) (lf 9335178535360133824700) (lf 82472901722126) (lf 2617434119)) (node (lf 131403519221931) (lf 878307492667850806) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249124504285601153092) (lf 9150593959243499175976) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1892455) (lf 1130494775464869902) (lf 1892455) (lf 1892455))) (node (node (lf 149536802717704) (lf 3178821) (lf 7969786155846221561878) (lf 149536802717704)) (node (lf 7852171285) (lf 95668786282536) (lf 7852171285) (lf 7852171285)) (node (lf 102762089264516544363790356) (lf 9371846805035894243374) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727060930667) (lf 16845766704) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 88255274414891845003001860) (lf 3482023) (lf 7305793455477668479024) (lf 88255274414891845003001860)) (node (lf 2056383) (lf 109964048269376) (lf 2056383) (lf 2056383)) (node (lf 8120901719) (lf 9150503894947532996662) (lf 8120901719) (lf 8120901719)) (node (lf 132507192107241) (lf 78074452492296) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 97318121808009) (lf 16107724912) (lf 1044953874765250648) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 6641611585233067819048) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523604055) (lf 1080980466318344270) (lf 8523604055) (lf 8523604055)) (node (lf 66528440148023) (lf 8707502790911056789516) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 73733) (lf 3318163) (lf 972891878251495438) (lf 73733)) (node (lf 1450033) (lf 918841539252813888) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 7822230229749414133804) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911015) (lf 1130500273425743892) (lf 16040911015) (lf 16040911015))) (node (node (lf 116558232961156) (lf 3490125) (lf 130851950936086) (lf 116558232961156)) (node (lf 7986405427) (lf 100067101294636) (lf 7986405427) (lf 7986405427)) (node (lf 134704470204565) (lf 7822239241346715402292) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104396091621) (lf 972886377069330459) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 8412526040113556504708) (lf 3473789) (lf 1098992670099800112) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 138551887888456) (lf 16980091061) (lf 16980091061)) (node (lf 123709622493385) (lf 900825483825446976) (lf 123709622493385) (lf 123709622493385)) (node (lf 1990771) (lf 9002749773083725561864) (lf 1990771) (lf 1990771))) (node (node (lf 11745452171) (lf 878307491728326696) (lf 127557845188696) (lf 11745452171)) (node (lf 48933166964805) (lf 8855247895680004816936) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321433) (lf 9372026971011221946454) (lf 15101321433) (lf 15101321433)) (node (lf 140204310323415) (lf 7969669056758351577100) (lf 140204310323415) (lf 140204310323415)))))))
set_option maxRecDepth 524288 in
private def p40675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e7e0a483030376062c9a1869c8c5f18bc310826300de068a9cec66700be062a1f9c3b907e54e6e21e8096a73301c41fb42fb82d203ec17bc2fb06aa0bda941c07725054e5e29683f2a72b16ac2d2839d10dd4e4e3f892e4a7230d0419e8d128fab039407e47cf8f4a1e7c5d3471d8faa18643e747198e3a185c38c538f8946172c248538d907e171c05893010dde08549c5c97f116f257c45b53898cca1a6a9c3c1f504ad4e1632d817ea7070c540f4538189de16e29bfc29b11194df604f80b8a6f71e143e653798dd64dde058904292030e6418b44639132118c46e8900a46f095c4209236a6eb02c45c453738ca649b20aec147005e083c0ae537181ca040a9b7c6cf0e35203e04f80bc9017202c310880ea6db05340d3c683034d4dae06781fb013e08ea9b4c3b70b92172c1f053678dce47d29b2c5eb0a7d231e4b888c6a6c7202440383150a814d8604f80baa6bf13043c8518f91d6258e4ba8962a317462c8c7535d829e07ec012535b8606062a9acc0170c614d5e338935587620f9a9a9c3b100c60fa29a8c8a312cb255c4b2534f858e0d9a9a6c04901fd4d2e0a6867f0c614d26076852709954d1e34c934583124d0e3a5893ea68307e4139533f85b63a3a99ec79d17f94cee26e933992fa24364b8890ca44f20fc9135337876e10cc99ac03f07bd4cce31888470f1616e2998c6730d854cbe198833f1a7d25e60a3927b02c1220e4bc8883125217d2996c36f109d4cae2e0884ca6530ebc1e35327805e00dc7f4532592e623a2991c30318114c860a3815c909f20fc427531f80ce024298ec6730d814c664239318a6371d1c0fc8366a6331e1c2dc531785b618ec019815ea62b18e4205869aa6271f1c42d531181ca03fa987c44d0b7e1182061c5ed074621c205fc0bf0016030a986d2fd0be94c2e2e783cd09114c2642285e9100621ba983c6b9094a1df2982c397108a1f9c43752d7870e4b5a981c8410fb62182980c3750dde214a97fc5f725fb0e9c497893111b1217642283970bca21bc33d837b0b9a2174367810488cf179497c446388c6165423352fb8b8e1b9c91352f9908a0e5c43852f78ba6217297ac72123f10416421885b10ba1e14328863082030abc3ba40998202003408240978132002404b487b80920f6a43cc00710f621e2979c6d508a90fee03a83faa5e321143f3886f0b5a1e42977c5f710ce4bb69118926913725c444d43fb877214f434083faa31f460c40f918ea317209c40e918aa5d70e8443952e98c9a0f62973c7550cc21a7295dc3b925754b961ce886ca5c71da43a444fb8ee2108436444ed89da13ec2dc52e1829a19e40ed81a2a56f001400092b6a5bf0b3c1b352dd8b9e123296dc7c1106d4b661638318a5af0dbc1d352d586fe0e040bf52d392e624fa968cb8d01622c42967c0e5023521ce422887287eb0ee41fa52cd897e16e2965c65309020f824b3d2c70d3525564b9895490ff21fc4b352c99cde16e2963c8a112814b1632d804b07b94b0e49288e4914325d445052c18f0a20321fac52f083e0fd295fc421257b19dc95752bb8a5e107c1fc52b981ce0d9a453c0e5008e0bbc08148819102229a130c26104b60d9a95bc6390d3649c41e452b581622c3a959c3b907e94ac694e8444a55f0ee41fb52a787724a9a956c165004948d632a8716909b20fc4264907a46a241a955c6cf0e8549ce40d866324e54aa642281a70cfe1a0c43952a78d0a0fda952c68303494a8e0a681a6a54307e415282789207240c4c38926a53f173c281529d87720fea94dd27f0bed4a661dc868507f54a5e0a68685034d4a562e584a309114a4e1bc83aca5231b743ac528f897e14224b5c987120525364b5894ca51b1e143e5528b8b961222944c5cd06fe4a1e421885ca50b25d447052838d0a0692940c927121f261c4874887910e241a45ac97b116949fe9128928922b24c448a4885910a244a93ec2ab075949ee4728925114949e62e9848ea4ef0de4929491991c225d448c52758d7e20e2436c84510d949ce00280010c720f1c34d927191c225d44a0522f83ea1ba4917526f8f3e0dcc428526d8d9e1c524c2c9850eb149ae33d8742a4d307e413a52678cea1b02932c1f90e1e059c11a46cb8c2a2022364c6c90c2a1b2a931c6210c4e1d0a930c6150c2e1d0a92fc67b10114976390925724b71d6c4c2c985130e256292cc0fb07ae142a4aec88712b9495e42085e10e42218292ac14f02a20d9a929c1f90471486e420872124354946454897311bd493e22885b8a49b0d5c13a524b90860e04388885e912f1a4c3ad48899112225a924c16306fa08ca462c97b1189491e1dd83bd0b7149162a884b909c1490e25c851ea48302dc0b7823aa47f0b1c91d523d86de2dfa91dc1f906fa0d9a910d22511a9223641f83750dd21d644ac895b111a220c481897910a6164491052398cae0f7a46dc89f0e9725cc45447498e92187c3a5488b9116236a461c88b118524d642085e110cd21de43b89350c2548de9188866a46b257c4c6523384ae48c64c688bf92be22fa917c759245b095c4ac88bb930e22ea915c4bf0a0948a60b481eca44f1d64429895b244b25ec4bc5223930e2612910c5950939487e1be8234a43b184c49f89731269486e1c485e110ce48661d39217930a261c46952158bb217da2fdc44f090d17e62fd85910bf1) (ReplayFast.packedGroup 6 0x119a49dc5df260524e62e7925890ab20fc42a415b828e056a0b0c14702c105660a3815882bf051c0af43c3875e0f0a1e2c3af07890f2e1d783ca831b05240c64185829206121f4c3b107d106260a48188830f05240c348639082218a434c84110d12196420886490c321044304931854a4992497c83f24dd214641f885087d70ec41f54853907e214a433c84110cd237620593ac913b237444e489991ba2262467c931119d2496498892e91ff24c447f487d924a21f2477c92511dd23f64af88fc91ef257c47b489592be2252466c97b119921d64bd887491f725ec47d491b930e246a491c95712d9001e4b980068c2724f430949219276184a48fc9390c25168e48f85a2923b24842d1491b9236168a467c9230b45233648e85a286a323341a848cb919e0d4243ac8cb06a1001e43a800690fb21f400354758c4e1c52a39c67d07e5505602e9414a8e3019ca0353d380c64f4a18fc3b9063d4fb620393eca7330ee49cc538582964e129afc84726bd0576320815ca6930ef49a4535780c64d5a993c033264d4bce1dd92f2a5ef210c97b5317838e4c5a43dc3b710f50fd603a83f4a5ab052c96a52cb876e4b2a974c3b725d14aee03a92ba8f23211c3c84205829e0812435c84510d521be422886e90e3211443841a3829a068a0d0c14d034111561dd845482ff052c0bf417d829605f20bcc14b02f105ee0a5817a833f05340cf43db876e0f6a1f0c3b707c11b6e42486da90b7210c42d48599086216242bc84310ad0fe61dc83f885a7054416944cb877a132a0bbc14b02ed217e421885e87bb0edc1ee43d9876e0f62952c073254950a63409428a7f301bc9fc5309873a4c22061c84501854a5e03b9296a58b0edc962524b8ba6492aa37c47907b951b61b0835d063151ae25f853ea8d3076404954678e9e1d0a1e4c40b0791511e3c288108317199c0a49447031508f6034814d03b2098c0d14237846e0d5c11e5465883a4abaa31c7510d29518601f841d0129517e03592aea75b00d49d6545d81fa006c05c4975836e25d2a2dc06b28b319f49575457884e0ee4296831ea8a71b3c389544f80d2513a969c03f087d22a633288a925a64e229fac65327e950b615f923b05814ffe033808ea47f0e6491f48d181ca514a458c8d111614f7e0e6942c91d306ec9ff48a982920ec445488e903164f7c1f454558a1a046aa29c3150235514601d931ea89f07640475345836e05249738243268951360328090a897023c9a3c00b019d25d60a482430eaa4d1a470d3430d31136608d800d011d134633d86cf0c610f9e1db8785275e1cfc40843c9806a4c5493893ac878f00d41d888ab116225d446888e111e20f1c1e483e907ce136426885dd089a244e2d189130a3d51260dd881d26b6511e9a1869aa54b053418a92a4a58320ac9605445860a14646a853978d024e5aa21c929121725ec48553ad875e18e49d65435876250d2a20d3190b7203b4265538189fa4e02a1fc149049e0622a1ec3af079150ee0a4818aa7ff052433393fea8730dfc1b353cf8292505412793ce834f01cc0a68315034d50de2e4860aa86b14441f453b582924ed2a19c4f70b1525c628d85a31227244c4b8891ea86318e433087550d3150be36885b8a53301dc94c542d8eae1a62299c5390a6550ae458861311a224f2275c4eb0b7150a61dc80750a7a0fe2a13c5cf0a0924de0dc80550cde206449b52ef8bb64bba4a5c9751295509601f8094a847083431f845d27f550861fe8090a83f00ec04a53d18c9a4f424b4c8b10f5223444b4541d807e02429e8c4f727a123264c388c906a1506e3c28806a83306a404b54178c921b3c3af8716a82b19a424b9354a827136c5fe541186024f4aa07c03b01210fde1dc867708520fda941c14d250524de9ad87810fca24dc458450b8fee0c72283c5070b4e142a9fec06327f90f7e1db83dea81b00ec047540b8c2e1d1aa04c5b30b5e14faa03c039011d501632586c6a8070d5c1395401807202429ffc30103154fd61db804527e94ff69e593c126b705249ad53fb8d9a1bc29fcc26325c14fde1d88309274e4f4c9e0d3c111dd4fd624283dc8907120c23885b88a6714cc2dc53f3847e033a9f8c04101754fbe3f38630a7db015c9e5496f88361b1249bc8d112dd23964ba89370c2506960a681a490ff21fc47253eb8cee106c32686c6a7d3027c06753e78082028410c80b8a7cb052402a935b8cde4d6a9f1c3af00560f229f0c6cf0e8d4f7e28693dd85fa046a9edc75f25554f461db93d0a7b34ecc38953d784020d9a9eac02b26694f4602493d0a7a70524338818aa7a310c41ef53cf91de4f040c453cd80824c429e5c3b10cda143c1f44947928e22c29e4c0090032195c27a83dea78f05240648188a78b089c10c8366a7874a1447553c1924a22ba9dfc5af090d4ef631a869aa77719ec408852b8c4e1d32293c52b0a4e16e29dcc69b26aa4ede992893ea76b090c0c453b38c4e1f2a99ac3af0c86134c1e445478772107499a45458a8a16b42a352a780ee4a9a9d8c4bf0a854ebe3c286570c614eb626a83c8a757195c27a9336a4730edc91c53a980824d829cec3092739251e46889470d2d4e9e336851907d14e960338094863f1a0403583f8863b0c741ad831ea747192c41786c6901f00e44075317828e4c5a9d0c7cb05961c729cec1492739)) (q (ReplayFast.packedGroup 6 0x57ee3dd885aabf30e244c2c7210bc22612afbc90d09c157d6083851eabe7066c48055f18e061bdc31855c98bbe5722af7c38910c957b6396908aab971784ae555eb86e61e9442855b3922a147a4adc9850eb2166cad9895aabd31c8c97d55b5870256d2af3c16305e157963918866abc70b1c17a55e18b5e1232aefc65307bd233e4678980832b065418b55dda442214aaedc5b3091957662e6885aabaf563c22f55b58b9a56d2aeac65707b9574e33f81a0aba3239447555cfa446219aae6c1af2269572e3908866ab931f6c43255c78d260a843ae55c58dba214aae1c16305e557064ae875aab7f12fc2a055bd8f260bd2addc44d093956e60378024ab6f1c8c4c255b58e0e4a1a4c2c98510cd56ce47d8464a96b19eca5a55b18cf6201aad7c68107e556b62f0844d2b4d56ae3968866ab53489449755a790ce241c24e55a586c208d2ad1c4bf0a0156861ae8234ab3f17143ce8850ab3b1bbc5e0559ba58a40ba274c4e90b7156661f28522ab2f1f8c43255958fba2192ac9d2610ce61b12461c8c31211245648a898eab231a04a2f558f91fe2602ac6c65902f1562e22a85b8ab1325fc47e8464ab0f07f4389558589f21c7286dc18f04e53dce32781789edf01d4959405380a63dcc03180611edd3dce0298f8700be3dca029c05300aa015c86d55838c9e560601e817aaa6706fca9954878852521a4b7c64d12dd55fe01b954924f64cd2abec0e9004955ee3388188a8731f443e582c7287153b603794ec9197095c45f88caaaf30e8c43755778bca21baabac07128b155ce3b286c4a94f136ca5343c785fa0f1ca1d5571893a55be443891caadb196c2158986a75f01bc9d7556b8cce209c98a48b3919222cc10a5569808605ea294c65b0a51559e297929caacb0d9cab1c78905a5543632d804b2a195586023865905de05f2488c9110a35529620c94a4aabf196c02583e0aabb028c979555b8dae0812aacc6270c2e1f42294c04b07bd149629485250b71555e23485b8aaab105c4c355538c9a10b44c3548b8092522a4c3c045130d554623288fd1239543e0eb950eaa6f1934a9b53b58cd64ed2aa7c0410171552616e9548aa9b01d495e554b8c8e4ca2a9dc6772a755526322815eaa8f0b6c5fc55458ee210b43625543889e1b6aaa0c6770d8954fe163831aaa230ff4a88553d8ee20b02a9dc421273154e6039950eaa6f106c1ee55358d0a068a9a3d347012154ce0178209264154c601a82db02bd54be02f8301287554b62979488aa5724342d152c7806e10040af92c7271154a6a7d8940aa4f0b1c1cc831aaa4b18549575523807a0252a90c61502f5547e1be9252aa3b193c0bd551b836e528c9a1931491cf00dc323951905b6239c440815eaa331354a1e5517807a4ffa478c8f107d1545601e8090aa2700f411b55118c8e4c8493d943caa1f19e4327950d834a068c0be923f02f5542e32d817caa130d7411c550783b2025aa82c439012d540e01f842f0125540632d817aa9ff088c0bd43f780d60fda0bbc03d02ed53f603592bca9f722840af54f9807a023aa7bc2070581303e18e8301181d53d62118090a9e7099c06754f184ce4fa2248c667037a0622245c48b0b5212429eec74b27e64f4c00d93dca7e719c4031874b27e60622a77c7090eed53b613794eb8cfe4a8a9d7c26f275d13ce1cd831a89d713cc275543580c250d2960c683258153a63d68630a5830c5496054e78f024cd43f2892311c5539625c94e0843f01a4a0640a1843e1b4c05054e387220eb2a70c5f5119a24a2a6fc2c705e1537634181a2a9b70b3c9af54d9840218c2a6bc37705e55356328883aa9a7250434a54d189fe0f829dcc6650c724ee2a67c61f0e25533636b80a181420812a65d2710d2953260d98956a98f06cc9fe53df8cf64f7aa62c7c10a01530e2808102a983498499854bf80d6023aa5ec767266152ee325867510521b0aa5cc5e70c1552de1ce8366a96b498c40854b38b9a215aa58c67d253923a602f88e8a95f172c24354ad8c72209c0c554ab81f203c2a54c63710461a6aa53c6432879529627b83dea94709040c454a1807e527e32683dca93b0b1c179549b83ca025aa4cc03f00d60242a24c3012891525e0ee949580d2024aa49c6751052506a9e1d3c307d152462d98488a91f076403493ce8d3f18e4980469d8532486a306c69f0c1a1a72a46c93f0d29522e27f9238a91301ac959538d903a4e32a43c06b274d521616880f0a9072034403839b290317b40a0547f88a202aaa3ec36106410f1694283c4a8f720bc2845479a8de18e401a8941250a50f2a3bc05b0482199c0c4546f8c721a62a2ec67d07f151269ab9441a7824f4aa12c83b0f0a20e2a11c8f126ad504631b88230d3d4fde35a882d105e1e4431853dfa4c6201a98ed261263923c647888b1031144269ef910f036644229efc1bb039a44129e7c265275f19fc0d153ad8d0a0fe29d3c67707f14e7e9239440a6c71a0c9b1522f850a48ba1f3c67b07cd4e36333939ea5f720fc97d5345808251724bac66712e94c4e31a93dea607199c9a253018cce5122954c669279d49ce2189424a4df0dd49c65265881649ca92cc14d2551261e1db946e91a301cc4684937860624da4bdc753284525ce1db93ae92db018c9fb495f87624e9a4abc063282124f641f930090bb210c989446790ba) (q (ReplayFast.packedGroup 6 0xb2c1b35767876e0ee421f57658c3218544065763ae360be2bb0c36724aa5d7e0fe8630aebb01cc92c575b888e10fc01f93feaeb34ffca405757927e4c94a0a5755808a0f82ba9c01b02355d463c58630ae9f112421f806b25395d36034819eae970194a40574989624602ba3c3cd090d5d1646d815aae8702941025741aaf25a94061573f82de08dab9ec5ed10d55cee3a08630ae730a2c96b57378ff618c2b9ac0c901bd5cce05895feae231bbcb88573181620372b97c1fd2a854bae2f692eaae5b1cfcaa1572b8fe255e2b94c71f0185260e1b7960124de260c1a6972791160e9ab92c39b06cd53fe02194feae47032412b56e786fa058c15996e705f15c862d98486ac271b9cb09571f83f2487a32ec3cf0cb95c763189713033a0c62b8dc36104755c66172823aae2f1e644725715846e08ec0fc82beae271fac3fa8630ae2302c410a570f91fe22e2279c2c709e55c360b181f0ae170df415481712e1307e411a570781621bb2b82c7370e7618c2a8dc6672a354bbe42092eeaaaf174caab524d87264932b6dc4012db5532e20894caa78319c49e052c78c8e4b1aa9cc1d72a7152b620594aca77310049dc55e5871e5792b75c5d72dd5518e3309462ad971914b65569f80ae5a7ab26c5e12c99592e2e9964aaad706ecab555c386fa570aaa2c64d2a89546601a9518a947016ca515701854a5c02acbc38d2b2d5ba61bf96e8adaf01acb6b554b806e552ab56c1db2d5955ee031957aabd71714af5496f8cee25bab81c40d27a9529e01a94a6ac070dd4b0152c18a624b02a52c049294951de0db9476a72f0ee49cb495f80c2257a073c2e901cd534632b94d0aa03012ca80523386f648caac1c1e32b05528621a94a0a75b01dc9d6538580964e12268c39725f2134443755579086555ab80c3a10e82064c93456ff8b7e17dab7ed2c527ea08cab7dc18f1201565e2ef9596adf317941ce886eadef172c253860a8dc71bac37156f5a1e204948f156f38bb617d2b78d6f10c62211c165923aade3064c39d9268addf1cf406148c99c9a16e2183d22310ce218c2ce830711914936157924d07595bb62fa92eda5da2192b75c54d2485436e1cc90daaaf317b4abc56e98f762162b73c36106aa058c11a55b984ea09e404f95b8ab4b0df4ad282f2adcb0df40b195a52b855b8e1b7959eabbf01249c095deadc31c4497b56df87421cf443653ef8fda4fbab6ec3a30bda030c437873927dd52061d19480a8d301a4a34448188de12042dc56db8cca00ac31c96db271215a42af93c328795b6e0158941127e4a14992943d2db3154cb4247318d9a1cc2073c0e72ac5124602a8490a99718e49ea882129955b5e211969ca9a30124a6854638c6a518ab6ac43529f95b4e03481dd24e55b4601b8647287952b60dd94acad9f019c96753c1a86a4f04a9756cd8cfa1d0a9ecc65127b15b2e170815ead9315f441c56c780124aba470c8e103111fbe3a187ef2b5d5b16180818aad8711dc389542380c6508a954c06325515b0601b864726415afe38480baa6b300649ac5681885a5a02a11c671284554c63239530ad7b115cb5dc63926515ae620b9680ad6f105cb5956b5a536214ab59c47725895aae02196aaad63012cb5156af8ec619fc13293e0ad5b1db433c9696ad571954117817aad531db43248716ad4f1db43249540ad4b19ec3a356a3844a5852b50c03b01fd5a7e2019354ad3b00e4049569b807202eaa9ac0772a695a660d9830117c15a5e32486c49487125c521567b8ca600fc217967aad2b503417a5693883a55d2b48c7ad0f215a3e0eb86c2ad1b1eb442d565d808e5972b45c6730e855a26313871a92eb018c4ba568780921f52b42c05707d15a0e367934aad03194cb3d567f8d9e21c2b3ec653085659ee23b83dcacf31ee442d4a4f8606293ab3bc61f0e3559d633c86c6ace71d94257495192a24b0c994567180aa4ed2b37c679034559b6296831aacd708244cf485d8ba20dfc42e550d8d0a01dca8646f58dea1c043185669877a0ee42a056678ca6194428056658bd61fdc08b8542acc7212436a85b8acc303ec3e08506acbf043c08a8024acbb0bbcb1d565b83fe09e2b2cc5bf2bfd595e37f86f30c6159563d987c50c61594e2ed9595243b4bb42fa46ed8526020c07046e38dda1b8c90e564d83ea0324b2656518c4218543e8564f8892110433b929cac9b0a0c1c7872d246d592e382848eab2b0e34aca56498bf2037444cc8991265591e35183ed087d59162d985af0a8559061569640ac8746947dc8403238959060c78276919f20fc467521da43a1a62b1fc6d108a958f625c855309c158ee32c817eac730e84b1bc7ef04f717a4437427784f60d7413b493d8b7e220c49e5635831e0c72b17c73d2c5d233e4678852ac671f6cafe56318bca58be1d08870ac5b262c432562b8e5a095ab14d21710c948ce2e6928690d31cb49198868ac4f1a0c0d056258b8224bab11c1f5050649bab10c4c701e1587e0589054ac3b0dec943561b80de067ab0cd429275a0c62afbd5f712f9585e2f492f8ac2b19540bd48c384ae230c24e56138b8e214ab08c0e92c1f1e2c26541798caa05e2b06c7f110dd582e232859b0be158263918862ac0f16f42b185f0ab2b176caca560583ea0a1410a56038dde171c42a56018b8e24f2affc44d08c957f625c85510a3d) (ReplayFast.packedGroup 6 0x2eec5db86e906ea07d41418bbd071e1c8c1ca825304ae22f445f9225131a580c42942538e4620fc1ba81f505060314c08922304a65fa45aa984b1759604637489590eb1094e1c788bb04a55f2e1bb97cb308e0adc57898532e566042be4d7c91619615608b9818af932c9cbe48bbcb0a72d541ca8377075a0adcc06585191222e5ac27c389074d60962bb922aaf4b0194047562b8bd60502b04c5dd12d6243c24e859f0a3d4de635c883a90c7218c0a25221a4420e9a65bc7792f4a1dca448c38f019258aa431c1a106ee224442187b30f8a218c1cb80c32af217b492a867b13b22c34268965525ee1cd405f8b8909624de45db486391221eec0d08395161a2c9c5de8bb9050607d41c78cb7309e60945db8257117e2634b0497e910c62d545d687d72fbf0b1cbef584f872a0ddc1d682b706822bc265bd7b7164d22460d08b27112232dc5dd8b0d176e5edc5cb8725111961362e7848691230ddc1ca97cb108a49542f68b270f260684c2392f92af209fc15b871f0e6a1da439c876312e62eec5868b9715e207d4064808327162e2424580ad299a03641b38891058e22ec5aa838b04ad5f2e5938bbd03425f2ab01c59110cd4e2e1ba960327165c42c25c5eb022e0502c24c681101109460c08250996f0a3c1418cb6b08f0e5c1d658458d761df2c21c1c722696106328864b0ee560fe2da85ab0a0560f62f692469acb19cc6b2583b81920372bf8c683106557360fc82a50469256e147838f0e46256a887d40700725fc2882c05528753dee7bd910f2b9a3e6a7bdcf7b037a072488255a78bc2569a4a1c94d128560e6032806904e560de1b082e704695ee64219579018617b433d97b8b06b0ac4bf955a1ab420eb2b04c38b2c1160ce7d09139035e444a7bdcf7b03623e0ac18c2a7075960be31186290e8560b6008802301fd60aea06803b002a03fac14c6790d85609e009819eb04b2edc3918b26b047171442641a1828a0e540d05821898a1fa43d8978cb03f4a94b9e41a183420512c0ec43b012d606e2008facb0330b1c18b41a1834260061539800ae97019cba5581782423db2be2d7c51f415afeb5f8232b01325dc9119596834305140d0980186fa0eb299cd33910995ede0648b96a46342240e68e36a113389c0e88ed29acb19d44394c4586c208ca5f5cf39038e3aca506cf3903a2390a0d0d801141a31140d082c7141a60045f5980906fa422408992e11ac94226163837d06361a0c0d18015001201bc0a085b10bd60d9c10b979105e21e1407f87c1100d35960418fc71c86071c1b382171f013046341806f03452fae5f5818104fe30446308c45aaf2030c95293af290130461c79231188906865069801034219e4b0d974d030209fcbdb8c1121120cbc6b250899ebe07448444c1197d630446308c45071648c2c0ac6751011602e26585b8941b6004c058a0d30272bc4c08c34117715f5ebed81bb03723f1a507c38f2b91283616383172fae0c641be97a9060e283450789d92e25283e92a80831c8528365078a0d2e25603e411875a85cb0b941b3580d865e2bc20f9c1f304ad602ec05832f16a9602ec008af0afaf0df403397d7011d5f6e7c881c5221548c6bed92312b5560261be944f2faf05bcbeb544b80ca512ac03d0f9300b048c7e25803858e1fc418c580185620512bffc06702355ff603993ceaff70e4c1d657f980ce5fde032814089b3019c26c57f580d20692bf9c39507595fc600980baafdf07c40f4936d80d24db2a75c06929d55fb601d82f6832b044c0ca57eb874a0512bf4c5df2bc95f9e1cf923aae171c0cb8557e5812e3e82921c55324855f8e0838140afb71cb4bed57e18fee5f7e08b831a9bdb15bc2b38deca91b21dca4657dd8012067abedc0c904b15f0e1638307247e211cbe157d98ebe07a2bebc03b05e15f5619e832b18215f4e9a887a8a4b317b41d19258afa30d8417c57cf86de2142be6c80310e55f2e58697c9ac9a2e5abe3c7072dd15f1681280d120e958263ee9608af870b1c91f839910925c72be0d28304ed5efe070815300f607c2bdec67b10215c6e1be971b05e15eee0b182b3046d59fe17b82f50caa0d6cb3f8716adbb030c39a96dcabeb1f5cafa57b9a48e0412bcbc3a10e8209d4341973ca4b34964bcb973caf6f0e8cbdac5ed2ba64964b9e57b38e0a4bdab91c1f52e4556ae2f095aaaf631afc41d57af8b4e16cc24757ad8d761dd2bd5c1512f0957862d295e0af5321240fe8366860f0df40b887bf05e5094e1838252af4f1ba40fa8212af4b1aec15c484f8f26213abd1c2c924755e3e066978eab1f5804ac79732af4351c40a0579f894a1c243b954ef894a53babcec16f26c15e6e03981a2af330f34245484f8dba213ab99c5c70dde5cca92cc1a724b201bca40540b8c2a502abcbd4ed24b25e560398140af270d841ab94d8af230d841ab82f2af1f032c012578d85961e42bc5c2f305ea011c0bd578985961ec49785787891e10ac246578585920092ae0d5c111ad5e0e1be923b24aa0b2c31857218b9e0f34b908500af030d9cbbd85b8ae6f2004b9b577fae9e002401f929d088d5df613a977504f15dee227845104095de60ff827ca9b34954a6c8366aeef010ca8e4d659aca0324662577580de0692bb9c08301bd260e14b8982aee307cc11d576f82c607aabb6c76301855dae35c877aaed3)))) (q (q (ReplayFast.packedGroup 6 0x95c46188bd0b3a21d2c62c5cf0b7211c428458c386f20ac4c2358c1808203f2c5fc78f098e0b4ac5ec2cf063162ee152818f073249a2c5cc4c90f21511e41c9447107562de841918101aa3efabf0d7e103cd62ce151921ab1633efc863811d21ed614642382d106cd612e00d800d01755f3600d80baaee302b4bb84ba381ee2e8abe5c3732c25250e4a186f0acf3052c0a681e8842308440a24af18ba259e2108caf104225f261589293872a4a4abdfc70510ad5ede1bd94e2ac970edc1dd985f2c953abe2e98eaea4fb1294444c6bd0ef90b660f482d903dd08460a28889072608441bd927d15e15cc63c28808aab70decc4d54e98dba58729bac39324f93b661bd885a9d5f1c2c73ec7b710ad38961ce97cc8f43174c97b885b0df21c2ca7447978f2e1e843094bbd8cee18c25ddc7b910ad2ede00480ce911322240a24b97818a2c9e1cd984a91132c3410897c911120decc2382b715e122260a98b3f164e0dc41ca82112f920dec1d6827f10864954c2e937503ea2edc5c48b97042a22e444497b72e612ee615b83ac972f1b7437592f7171123161bd97f290ab1afc0f74597a1b60d84b7d421184220512171c2670579094e135955a84232eec1088153167e0cec5dc4213855651b2108d8b12e562bc45868375107e0e540a997bf164e2cfc1298bbd050607d415b838f075a0d540ca821304220b7c09482db30a222f443a8ed91d5e389416cc03d2c75084635d8213071e07d41418153167e0dd441f82110f261e9441d8ba30b062de40429851117a3e8443a940f1cf908461c786bb03ea0a0c0a98b3f06ea20fcc2888bd118222d4462922510ea222410882e30b2e083c42a421383ea0a0c0a98b3f06ea0b5c16c938b1712614445e88c1116a222410986dd260e2de4be58b96af7f0e54c5b4211850607d4bdf8210a8db063ca3698b32c6962de15583ad06aa0d5cc5ad6fb316704dc86d58b1b1520c9c5aa583187220de4c1858af861a09cac56c71f127562ae327817c84b30b3c3d7935e84ab09641a68254b153054c59f58a7894a0f3436e848aaf331294bcc58a58f7a1ebc5ed57758cf25dd2c51c7bd107562863b380c2b13f00ec07e589d871a572aa85c04b2a15626e15797fab12f192c3e65895801a005404758618f7a18c2c06c01d001e02eabbcc3bd076e1402b9dc04300820bc23d5c7210bc21f6c91188608f4f1eac30787a6aa9f0e24ae54bdb8e7e5cea518c63b02bd054e0a981448343002407f4153b01a28c40d081532ef20e4c1bf8843058e0d9c0ff93d724aa625c155826104ba2174aa798190632612cc30813b021a6264c4a86210c2a1fd433a8681099616245ed84452a0201241784bdb97b6626c2e99375096240fac4dc8432c3a16e438b846b20fe40fc0688fb6b1334c44c40589786fe5feac4ac37f00225954c49c2f5008e0bcaaa7d54f2ad1623e2589048b0d3004c00480bcb0c360ac6de585f803e004405c581386fe1f1c2e8885eafab00e4a34577982a60e4c518837f055e0eb292ec7dd24b95a5604280de9bdb0f5c07d929e9b7b620401e82f09b630ff4aa54bdb9bda36c42b48dbc946328c45dd4a338c4619ecbbc8024946305140a997d507320b1cc3481a106ee0abc15593d72be6623cc098153058e0e649eb81a114622edc37489d513b26184c3c96951f9128c6163839927ae28cc5188bdb30be61e4bc582f305ea193ca068a0d1f8e0984c48c1bb1f21623ec42922eafab60340a24d4787da111a612cc252faa351a612c32f2faa3092c06cb5530d2054c155980cb11b193c32582f6b117189c30f880cb11315d425f9887879a4a7aaf9c1132be56216328871482eb05d417b57f18d425fc2c41c14f029a09d2439c5e910e56206178977b02f561fe32a8714b0fb064c13b587b8e3e2182c3cc2c70f7e1ec4b8e53d790924f5ac3bc269120161d625f857530e7173c1e68500b0e3044c0868024b0df61940398272b0d361a40a2586d872661ae1bb83acac8304dcb20586986ee5fec0a9430b83020c2abb4c8472ed1619e020804305ed619613c82730cfe0692c31c37f2bf54b362e792cca6eb4dd4586555b814a556ac30c08315e1617e0418bdaa0df3e5c83780d1203d37a62b48de8b0bb174c97b86f92f715f8e06297e2b0b71e5443b5859ae960242c2bc7850d961f2ac29c9150a35604626385b8afd30db41d357e18d7e0242be5c0852e695e9e3c980f32c795e061cd97e0aad35decab482f0ac1b0e74b06577b85e2196417a446388c60382b92c13b273d5b2603a811aacff0e3c064872d0bc21134461419587360652a0bc2c72e4949bea80848ea45f0bcc32a978a90d31784434495b86ea567a45bc1e903e201a495148b3aef60d9a431c6b92d91054e0a281a102a60dfc431885d10b2216c2d285d32f9622cc1cb92f92cfe0eb4a0b86cf05761c5c0b582f3058e0b2492c96a103d922ce0a9886306fe216c2e98b892f962edc2dd88590dba2c9c5de81a1161a02c44ad455f842a22cc45c85a111fe11920a9c145177606845868375164e07d4141886306ee5f2c5db86e904a621141cb85ed24de2e2491782c72e560bcc17a83671772054cbbd97a7116e25fc429959f0b762e8cbc084eb097e2eb42af80c32402580e32a926ca45f2c9c0d097cb04a62c9c5aa838b161a2eec5db80c30e3e5edc9174253961a) (q (ReplayFast.packedGroup 6 0x140425f8aef0aaa2b9acdac457236a481493d91b50f4a449422b803702be2294961954b336266ce04b8fc4b363100ccd7c12323a250a487c527ba24a481401b9549188349ec1e54c3d987a310461a99af18b9310662086e724021b9c9069129237655fc1ff91d72852049c87e4c4198563104cd7c56b335712d48f459a5a402134c8dd55a38ac246d261fd12905ba483261ecc3d186a30ac3739201237644a4abf920c987b025ccd280851f8a159c2ae8c3d2b4630facd2d9a50782159c8da59a5b34a46d4cd686e7095e469acd2d9a5081a66ac37399ad98a215742e48501097e3162cd5c097095e3eeacd2c0973349568e2e495a2b3534d443d359a78d6a20a4324999f15ed66960428fc4b347172c9df860ab343447c1ff9118b33f0dec42c599da09a1824821522b8b9215cc91558e390a21f5cc7156f3ade65bb4494922510325f3accdc5630f3a171c41f84b90bae581c49389291216489426e8851109a0d2422c891ab3330dbc14c86e92bba5fa2ccbc721242a66563ac999392ba24b2cc8c7051775663e2b685f8b31b0decbd9598b874a649acbbc67707e51f0e38587c310bd155e2eb85570be957deaf587a52bed59be037966eb24b0e3cb7658b9b24a103c204915eadb7015cb6d470d87021c32b96c2012e5956ae1c795aaad9700ccb65577985a262e2454c06311514f7603693dcab73620cadc48cf86de233aa73c81729cd303e0838c0ea7ef1aa49fb56b58b825ad2b0cc0752c31070e0e181ab2291573e3fb853eaafb176cae785f4a30f14bccbb51518f825de4b3094c52afa141a842c56b0aca30ba832d15120ca42141219070a2a345448c39132b3130dd44285987803603facc2c5c113d5660e3408810b3033e5c0d79130a39b19348e6597f939a27ac3ce89e4b2fb195c1f0597b89ea0bd2cbcd06f01aa034c7a9597780ea0fe2cbac013001202e2cb8c6850c6141fe83f91769ebb65c47ae80d71fb95d562429754839307240d791488407080c36d5925a2ca100c8b75757aeae518a89ad13507b541fec92907eb2c3466c7d399611f813e6e7cd8f9308023e52ca2d9450a1165ce30a83f8b2e3034c06a8f54b2df16cc2d48504a5db4bb42fb55cfab9e249acb6c35b06a60bca97fc5db07124bfa074c0e901fd65ae0d581c11f11658e0a59962af3b0df411a979d047165a622183b7079e18c2cb3d55f088548c61c492eea11348c4844595980de6562cb2c00d059203e4c4054ab898652aacaec40f234548c60e592309f1b4224cae49f993fe0a2c4fc4f839f1a3e0a8e6c04507bd46be2ed85f6a337466c8d784032399658e0a78234b2c310047d7519b8812103c8cd595d9d9a389c769995d1d95613e1b7984eb2bf195438d595d80ae4ee2cadd95b16020a2c57d595b852e0a0c58d5959ac365374a9f5957a58a0f6443d865705ed65567cb81b922614ece32893b30e35654e325864f05e5654631c8974b29f19341ef594d8aca2eaaca5d27f10a165262df85bd170944d60259134b28f1f745a958378b7a2bb24fec37d306d27ce4f9829713f95bb62ed96ec9f1b07340e581b31f19602e164980aad131864b44580b86c60b2cc055939829664e2ca2d2c505ed650e1ee800f0c6152ae16494aab283170457b593f8c3a18ac38d55818caa5602b3bc6152ced64f6b9d80ba89e317042df8b8e89d313c4274576186fa5d82c9dc5c10b7a2ea2c9cc14d03cd64de8e191df08123edac9ac65307b15d56329975485f30d6c1a982f8b2670e743fd98bc99431174650593186da0dbc589592f86a60bc2c96c06b2a4552de42282c7296d64ae2b6856b186d5d8e32b87caa26b0df402280492ec53e0ec95913503a23e0ac95c1b903763e6ac94c56d0aca15ac6da59278bde0512c91c06d00de6062668c28319a12f2e5e59922af0b4954bc28366b24b03547db5923b2460a1c1418bd0b24731b41498be2a2a309141209150a30f093c8c359218c4218543e5522186de4884be7510da042083c886591f836e55eac8ec56d0aca366a851cf990252428a86fd0df1f320474851591b924a17e2c8cc5590ada15946f54bcb852e0a2c14e8bcab22f15ac209c085082564562eb851aaea7004cba959138c5a188c40658618f5e61825ddc5d117756426c848140852b055414a9112b2231e4c42d50738e4a41ca687c1551a1d49b6324926cb21f49eca9847cd8cb21f32846d087104a4232c86c65502fd642e3548838b21363ec1b3590787465cacb1b811ab20b631cc7c58fb862263eac81c2db218d640601c9360976f002c5db417d82fa005430c82d2b1ff17a44385751a48e5d442dc470d8e1a63f63db8858b0bb211492a985cb1f703acc7cc78d05a563de32887d2b1eb06c47dc58a98bd64ec2108c211315163ceac6817910b1084619c8210b1e30dec57858ef849e44e2c76c2cd2df563ae1b792fab1d30dbc42958e7898a16e2c72c7e9098a14fac71c793106161a6c349400a6671a0499958e18ffa1522c6fc03d263d58f607b963cb1bb10e4a0758db8c2a195445b58d98c4214aac6bd63b03d963560ee8838b1a74894b0956e187025b82b46c3812d1963461c08366b19f059c11b57b98b9e123cbdc848cb19b059c0f458cb8caa1c4ac64c0a708a921d61d1884524aa21d494358c78036005406757b9879a12ca45ec2a7252521d637d97b88b3b) (ReplayFast.packedGroup 6 0x66843d3803b292e06b4cdb47a78c9a623428383331a59158635994fc82af44948da9205006e0b740ab429f92f266ec2068f811f9a00dc19981578f4e4d440b0415587860a7c14a86b50d5a193c103856118fe0b0419283c30d6a1934324864f0d6618cc414882d102605548c2916722220ffc0d68f9d22e244dccdf948682ab055c0aa86eb041e320c471917f10fe4582641c1c51f263e7c43fc3cb10fe1e9a471cc990796320c471918912ca1e9a64cd01b035a00e4a4b912e99070ffc1e588e312ca1e9c8b996d7204531fe14f82c1222531ee03592be98bb446489684d3224915861e1829f052a1ad432686ad105220b4a7b918d232a134c8b444ab864a0f0c14a86b50c9a1924356864f0d6620a441696e917761c3475788570b9a12ac14f8c5d18f615841998d2507821bac8d3953d22cd15862b099aa98f70a7c1998d230dd647d4a9e919098bb31741998c7e98bb31741998c7a98bb0f0419995a3190512ae2558c77192a32646488561078246cc16e911489572d9462e86eb1a160554255912098bb31741e08d0b1b1a05542b0912298bb46c488b85611a1d0c9614a86b316be0c941e186b50c9a19243598829105a33ec61c8bbb0e1a3abc6178bd318ba30aa67dc82d10521acc324864d0d6a0f0c192833319f65ba419e8c3899f7347c5dd870d1d5e345c63c8d1518bb1bac906432587860a5435a86490d5a193c3598829105a31741928d111a322fe41948cfa9a33344441688290d66193c35686490d6a0a541e18c5d064a0ccc1918c089a230f0c41688290d66193c35686490d6a0a5462e83250fae1fdc3f88d191a220ccc61d4d118fae20a4359864f0c921ad41e1882d0d5a0a5462e83250fee1fc468c8d11066630c2688c82d10521acc32786ad0c921ad414a83c318ba0c943eb8d109a3334845fc8d19053e2ffa688cbff053e2b9a192cd09064a1fc46c38d7f24c21c8489582dd24210c9660d8d09064a34fa62ecc5d1a2234fc1978c1a9a23306c3fb82c71b020c1c1798c8f187a1ba490091d72252144495290fc98bb3174195833d0fae30243fb87f118622ffc61d4c5d84fe0a6414f95a517a52ffe1c485df2c52613a1e1c2950d6a1ab435983c3186a0cf46c143c397fe20b441486b30c9e1ab432686b5052a0f0c8da8c5d1a220cf46ab854f1b39344641688290c9e1ab432686b5052a1acc5ff83c3236a31743fb8d110ace355a688c3291b3131766138c5d18b21fdc1958c1298bb153c2aa99ad18b90f0e327882917fe0bdc359864d0d6a0f0c6888da107fe1034269911d1f663dfccea81ad0fee4a0c7c7511da83e01a40359145035a44726d0cd1117fe20b4414864f0d5a1ad414a86751b420b1c179835932da44940df942d2319368689299bb035a5fd48a94d11878620b435985671a22346ecd88fc49a231ad43568295184e20a43278bff32da0bdc359803b0656346c6cc43c38d6a19343568829105a0f0c1ff840d1a2220b441486b30c9e1ab432686b5052a2ffc6ab83291b3220a4359864f0d6a2ffc17b87f7058e0bcc61e864d0c9e672c7da8c6580d2507a1e1c82d10521acc32786ad0c92193435a829518ca0f0c5ff8d570c660cac6cc82c7060e0cf45ee92010dde49ea6ccc33d1825355ecb68c271b325984044832f1a921fdc6ce855d1f8a346e04a806700d26062688d9ad0ad631725ffc6ad0d6a0a5468d8d11067a2ffa69bc5cf091d346e19c8d1a9a570b7488c4d278c9a193c892911933421034a438f809a371ad43568295066a309a632d6e917761c3475788570b9a31946d08d8f1a22326c6c18c271b320f040aa8561222931966328c350666346a632caf3066634dc69595a31a560f046934c3d86a60d54a1493ad062d0f0e14a86b50d5a369419e8c64852b1924356864f1052667c61e83c3052a0ce41978d3b29ae35d214ac82d10521acc32786490d6a30f41e18295010e355ccd959b7a28e0ffc89f4d578d66193c32686b5187a20a432483c3336e0a52652c4b323d10a56ccf8d572b42673465282951a3d355e1d5999f06720cbc68f949d1aad66e622e820f18f50f0e41688290d66193c32686b5187a0f0c04b8db3b37625e42698fcd038a44b21e1c3c3187a1934356864f0d6620a441699d11b6525e64bc8faa9b6766eccdc8db2b3ab6754cebc1ad1f016756bed8fab275a0ffc7da59b9b37266d46dc855933a7050c10859b98fee12fc28085c90b9e084425a99b90ad647a2cdcc32f1aa536ce6d980873371535e16394d6b34b16b4305520db34a4832ce8c6b5339f1acc04b59cd86ee65b41d6511183960714888515b806e06b4ce6915b114a134c96183cab39b05840d682dd22b5672ecd081ad228d67262ed92ecb37b173c2805157806e134c16e99c492f3071488c43c3b37a30f435a864d0c9e1acc319882922ae025ccdb86e90dce020c7d58f811f9a00dc26983c3067225e2ce3d121235a47ecce1803709a667164bc83cab387448416e91faa2af30f435a86490c9e1accce15129a25206b48ab59c3b386025c7e459c3838a44a2ce0d3ad337f1fdc94159bd987a1ad432786b3105a025ccddd125038a3f1261ec1431879068600a81a0b37366d47e255a186f25682cdbc097336b04bc7d583ff334f049c7da94291ef130f641688290d66193c35686490c9a1ad4cd38c3d0c6666d410890850b9e))) (q (ReplayFast.packedGroup 6 0x1da43b08765017e31ec829840900f603546418b03052e082c1418c990c123d747e996db258a3f5a64cc4a904de050c6664c8380f63f7ccce93af2db6566c0f84c7f880e18248254c7b83a2414a62ec6092041310637396b497fb18e42009388979b19cc33f81ea944b199c34d497980c214641f549658b9e524428448e18cce23824a9c361315d253e1c485c12de5228e39192ee90ff1c243bc47ef86ea1ba4b5a43258d920c9433a86c48cd30dfc2e695fa8c230e5c437453b805618fca1e45398c8e671227ec4392d3912ae0d693c088eb0df491d97a90e8d0f0e41683fd09560f0c23a84fd03ba454ccdb9429024e437227ec3c307fa20b4cda8d1b236913be43f894f1f6911d6416882909560f0c23a84ef07fa66d4093812d21ca514485844ef905a20a425586bb078611d40d483fd081a0ffc27794290efe3ed48ed81e30c86134c33480372a92229496183cb08ae12ba277c82d105212ac1e1847507fa13f427781e3336913f6416882909560f0c23a83ff081a476c8fd8c7b1f9913be416882909560f0c23a83ff09de049c87444ef902620b441484ab078611d42698643081a06a4277803705ba5524093889f114643dc7bc874b12ca54ec0f287a920be438430894a289df0ff433a945f1f0111d61fe91b5240a47a468d81a903c60794892918d006e552444f874b08ea50a48e88671294604dc8434475aa92227c3a590f912ae0c0402f91d1030a54ec120897887870f0c1fe882d08ea254c01f91e9024e4c7c87b4475905a0f0c1fe942921ee5b54093980487870edc25586bb07fa055433a955309de54ec23a83c306be0d644238365109239d43f7863132863d140a5814d08ee08ec7598ec904fa3cfc107824f14490f0e1fe84ef078613bc1fe86752d8d11d6aa9882d20a20ff42779429024e40121e1c4fd02aa20a433a83df07ba11d42349381078513f629c95ae89df554c25581a907fa0554414882d0a7613bc01f81e303ca59ec27e9057207a4034812905520320b74322820b02b6227c3a58957263e401227ec4ef0956079401f83fd105a2f348c6812709f92f3698f809100ca034c4bcd087024e417a27ed31f21c113be416815507fa254402483df07ba13bc27e846912f23f1472181270b7204ec7bc4979825e048c79890f9027616e22b0c2fd27a514ee1fe81dd12a201241ef83dd09de13f423485611f8a390c09385b90a763de22b0c12f02463cc487c85b90a7714ec46844ab905a12ac2b08049007e25424a9cfbf23d2101c8e5495192a23f140968f6c92a304bc09490d08f4f5f6c0dc99d68ac312ac004867507fa20b42b092af0eff1e9c8e545618956055433a83fd0d8a20a4416876b0ee21dfc01d8039007a141c17b82370ac267043348953037e25e22b0c4ab0efe00e40aa867507fa1b143b8876b007a08dc414803b05ee20b4283800912a219a42b0895312f325e44bdc2db05ba435a4bccbfd179a082c9064953a31a45d41ff916892a319d4957477f8cea0ff42558009105a21fc3bf92af129f468420691d08eff055433a86c50eca1dc47da953b1f963e847af824528523de4ad792a70fee3e4413b96988957204c416867510520554255877f07fa253ccd78fc4929f0ff40aa8813105a19d441484ab0efe04bccd34881824e3de23bfc3fd0d8a1d3c43f83b707be0f74266845712a2101c7e68fbf2aa65a04aa287651eae3f247d08fcb041a18f436686f1129e254c4b288812a663e040a598ab02f60b541be87a904721dfcbaf495190fe3f148f495532a8a238e82880d7231921fe43f8fc5080646d243fc3ff080e3eaa3d3d1e907c60582334d9a1224915860d681bf336e44ca2a7c1ad227112ae1fe8096878760941f9433384465402194c2232eed0a7e3389352852b1174018895112f505868d683ff2395055635a99cf005f1934416802f236a20b40178fc5105a1acc19299b1005f00bc19283c30c9a192432786331052204c0aa812f02c23f347c0803709a60b74cd4954882c319340978faa82ab05547e4840d2375055609786e90dce3e047e68fab09a65b0401b8c40805f0c9435a864d0c9e1acc33a882d005e25e4cdd840d07fe67547c087f7035a5f6c7da8077034900be41688290c9219340aa802f236a0ebc1e186b50c9e18cc33a9125240a48040a381bf035a00dc16e86e70dbe1ba48c6915302c2523cbfa889f114a480c3fb92c3290e0f2c8e8879902af19a443b402f82aa0f0c35a864d0c9e1acc31988290cea055c3748295237e446469581bf035a45a489f93f92faa523c95297f520f240c48de90e50fee0164017948702c2468444f8511092e19a499283ea852b05541e181570dd21b9c19286b50c9a193c3598633105219d441683ff338e0a543fb97f53396456c885942900d65b5ca9d945918ba403483090d900be44ac0188301049e19ac1e5925103190a561ff8633290e349c8ab91da82af0c9435a864d0c92193c33a91bb22520ffc03481a523ae1fdca434155b3a205542558325052a193c41699bb065e15746cf87f71a99055641688290d66193c3268325095605546d9856118ba0ccc19481ad02ae00eca4b99b722a5055e192864d105220b4c468d070fee34cc2a791b5240a136c8684155905a20a4327864d064a05543198813053e20b441486b3064a12ac0aa88130ac21934327863302ae) (q (ReplayFast.packedGroup 6 0x211c42280011a9a51dca1d82fd1a9e36043408d838a7a20426c0d32503521d2c9da943b05fa51dc2db88470b6216ac42285b51b02204433d81372591360628683e9026e39926a7c1a91a4a1d2c9ad81371ce5353600081a903aa077c6928d2b1a9a36046a78d2790920d941af88450cf6349c3a64d819a0e360a6a7c1d51d7234949928ec727963af4c6f84391d7535360ea81a903be34946958d1112824a1401e835f06c6353418c8ec7103a355c6c08e7b1a9e3adc20e8f6f0a5e04b475e4d4f8792353c75e4d8180ce5b3c1f680909aaf0d8c1af81d51a9a0c641dc803d1092211c2d585b5029634843188eb70cb205ac76294a71cf65b3c072852f298535366a69428800306a40ea81df1a4a34ac6888941250a1d2c42485b70b6216ac0a580011aae36041dc868128ae4ccc69086591b0e3af475b93351d89361ea3b81371cd2398c99a8e709b0306a40ea81df1a4a34ac3a58d87026e36026c3c1d51d7201746c1c1371cbd355e0d481d503be3494695874b1aae04dc6c08eb900ba397a6c0d47700c639926bfcebb00c63bf26abc1371aae06a40ea81df1a4a34ac3a5803d1afe51dc1818e729aff3aec211931e9aaf0d8c1af81d5063206a40ef8d251a561d2c4248365108a04dc1398d571afe51dc1218d331cdd35fe42488451cbe09146998ec29aaf06a40c38cbf1a9b108c75d4d338cfa1d32695c74b06be0d8c75a866711d23a646958941250a34cc18c8edd06064d6c9e9818700b63b347308d4d1a9f109ca964d4d9dba20744228ed11a9a3b2c20e96931ab23b5c3968d4e9a9b000401e83c9256e4cd473f84cd1db60bbc9b84d338e9623a474c93251a663b34a1484231d9d34ce4748e99108a55ec9e9829f047e0bf428693bb1dae4aa4696c1371cc134ae4748e990cce211469694a91dba3b6c6958ed128ae20ac2988ecd0ac2202a692c1df03aa078c0d4884311be24fc6928ed31d6a199ca548edb0cb234b476e8d2b1da24eac4158ecb251a18e4266943d09f200d473f4d2b8cce55ac4138ecb277a34ac76a4d2d8cce207434d93bd0c723b547658d2bacf63b3a693c13704e534960f181a903aa077c49f8d111e71348e33d874c9a432124423814b076e196c3184d1b847e1d32688c03d109216dc42385b10b56052c68883b91a2e196c99986310cbe19f498994a91a36209c40e8f2b27563d1a68dd2e71e765ae478b4d17877221242db88470b6216ac0a58d17266618c432f867d1a363bc477a881d25cd346e31c94310d3620747a14d199e7650c47774d178caa196468b86671d823b143ab94109a2f4c4ca548f3c9a2300f442488451a22345c68f8d1b047e348475b8d1928de19eca334d219e1e647c45788ef053e143477c8063108a18e4a378bfd26021d3c40993df1e95346e68d8d1f8cca199c75c4d1b9092211468d867b0e8a1d3ca378ef89a373d2c422881d0c1a1d3c3a44d199d723adc763881d17f9345e01e8849108e052c1db865b0c62197c33d8d1726263b04b3d8eba9a2f345c9898d1927fa3c14b3d8efc9a33483cb3d8f1a9a2f4c4ca548d1508664eac1ee8f3d08ee3c62688c36506be09d46888eb91e0e19ac97394312952209c7718f0927563c02688cf450cca4b9c3aa94310d3218cc31a86371df2204c3aa8d1100c6090c9da88af11de0a7c28688271a2a10cc9d583dd19ba3c64253858c9a2b3c94b3d8f109a233b1441393ab1d79343e12194229a0f4c943a594771d86505475c4cfb9e063bb42018e36999b18e431b8ef298ff14a4251955e8c0719c40d594a311b65b022fec4a70eca02fc8298603094e02fc2fe8f5698bb06dc03188e08bfb129c05f8c5d0ec212a43a7945b199a17f4032941d18fe341c81c9017205e19940db863919f5341e05f8c7f0c6a40f480c8665036e33ee34c893f036e01949f9800b012131fe032941d18fd17f666684a928b6129c05f8c5d0ec217f467d4c7f98fe10042028d0698ff409c2058c7e8bfb516c81e8401080a17f4683c609205517f601f83dd07b6185c2e48e5920a217f4a0e84e70b72004c22a4cfb894e02fc254874f1a0e18ec6888cfb1a1e3f7a688d0171a1f082c5814d07894e12a43a78d07202e3f7c8058cfb258a18e48174d078e9e18d468390111fb233ee02d8cfa9a0f18d4254874f0cca341c7ea8fd3036e00f434c893f264a182498f8fdd286a3f42683c6350e9e017480c8cfb836e09044704ccd8952516c25380bf18ba1d8463d8ccd201a02fc581820b20a9333666684052079333630490509907082c8044c7f8c1240d263dc069007a07540494c5d8ed24092301c4a7017e1da48128c5d094e02fc3b2876109521d3c3018c7b18fe182405f8c83039e015ccce90150c6a23841418b029907073c02b96db16060a0c6419017201e082c96290069907238431a905498ff129c3b280bf20a531ee2048c7e8c07129c05f8765095231ec641867d28b20fcc00980090bc64bcc67d8e4f0c06412c2068ccd2059180e301852499f7103c2088cfb0c0615cc1ed8e490a4933ee2f1902b1c9a33361ed83dd2702326632b922a990740dc3048411206931ee62e84a7017e1d943b084a90e9e035463d90392aea3f7a63dc0d518f655d47f04c7ba02240dc0db80550c6a2384141828b0286323a62ec4a7017e12a4953903d094e1da405f8c7b025e317263dc4a9094e) (ReplayFast.packedGroup 6 0x353642388450822103c77a8ee9049314b44084053928e07841b1835f062e00040d482491a42014c67d89691a9a10242078ee29a9b00044bc8e2e80a7014c42388451a9a353c71b8e231c7e38ac18088090c72204c0c54d4f8246353642388451d463aac74e8e9b1a3e2044404850d10260fa49db8bfc849300041248e231a57048c74b42498002092433d8e3f1a2b048c75542498002014c4a381e106c60d7c18b868704920c047564cc7825e04a475084f71ced092632f81e1000206a42d885b5287622bc47782490a1a15046638e9d024638ba663c00107d20ff44bc84091d4633ec08f852909ee3a224bcc3fd000238dc7108401023e38ac70f84f70a5109260d4865f28761d2c49f861503c200044248843108a202c4098f0f1d5a092415282ad0e2a048c71b8e3b1c72093631a87510d2d0926422880b102606a432f943b0e9624fc0f0827f00023ab4124874f049a048c71b8bfd080a1a5c7158a6d1c6218d4025967d1c71093600081a90c1a048c71b4249908a09241fe9449049a331c66588698e423d12126c84510d235dc392824c90d31cb412642499a2a0924126c1231c750926422824f0492093443489791ab121a639188691acd34564bc8cbe94db3c8c2048e3492f33ce42048e42928f0d8c1af8317000206a42d885b5029607bc327894714da197c35486a50d5619cc33b85491e96014c1b2835f04ea0d8c18b8d2512f2344468a94451d2d3456422830312da35646a98d150e463a9a692c36506be09d44228ecd1d723c1c18182431a2925e61b2835f04ea21144bc8e971d860c1428c8d151ade1c8c6b44979908a4d6c18188af11de25e47538d1504863a6268accc919861f6c66549798606211428c89791ad635bc6b4811f103e1c8474693d11e4d34467878a979df2100c7214a6d82960d8c1af8317000207bc32789471092211c2d885b51a4218c41dc85491a22345441786bf152e34946958f0f14da100c74d8ef30a3224da536ce21060614645364d2b9c7e3c2c2018ef49a4b388c75c84031d6d34561b1835f062e3b242d885b5077215244228f4b060629ec53687db14e934461dc836306be0c5c0d48969152e1afc2d885b5077215246888e971d723af4763850f060a29b2688c3b912d216c42da85491a223aac75093fd1d393446422830114f629b453a87db1c7e04947954a978b6216d41dc854906c60d7c18b884514ca2a5c55287e31d8e0c04755496992d238d478084031dd125a64b48e2b080e3b8a4b4c3ff081a38ba4a3c849108e16c4422867510222024318882d2cd100060d481d503be00041fe8d2b1a2225a4ac88946998b016ca8d49479a4a0d8c1af831707fa00f41b288470b6221142da8d1f0a82353c40588110cb60f74409867b04ea251c7668eb91d3a3c1c78083010eaa090c6638cc31dfa129c2aa8cc4928f101475e8ed11e4e34546b687550c6a251a692c3fd28ae355c690852909ee34946cc8e9c9a4b515c6ab84f72756353469288231d1e047c7544d258cf6349473f811f1d31349668f8d810e9624fc6924d819ada3a5c08f8e7a9adb018c4ab8e99276a3a9a6abcf0f08023be2699c4f90f953496699869692d33444695800107fa077c0ea81e3035216c42da8d251a3e15246ab89691b0235b478783fd08023a6c75b88e90602146440e8609115a047c2c389231d021f9427c87811de535b678584011de925a62d885b50a9214a49d584cd09ee25a4755811f1d2125a61ac836305ea0d7c18b8d1f12d23a5c75c8e7b1d8a0c1428c82df1a0125a640e83031ada3aa473b8e9d0c6e0b7c3c0896927a535b640e88e9115a248c6b685191b33047c7414d6d8606210c08f8d6d1a021f943cd8e8e9aaf16c42da85491a3e0d8c1af831707fa353c6ab8f010a523ae474e8f0b104e0c04289811f1ad63a0c27f88369b1b196ca524d87903a3d2a6c1c52f1edd360677e84011dc9355e2028ebd1da23cac68a8063103a4d6c31a8757128d353e6a78401080a3ba26a7cf0108163b8a6a6c6350c6e333478c967b1e7934ce3aa8f449a57078c79c4d25800201ac1fe95149a3721244228d329a2300041fe98de8003078c0008d111a363c0a688c00103c606a4692874b03aa3afc0ef8ed31a223a8c992884500c619c4abd93d3053e4ed4a51823f05fa353c28693bb1e69346e00081e3035234943a581d51d7e077c7698d111d46211c4228d1b1cd6090402d94a3030a4d6c32f82fd1b063cda68dc1e303aa077c0008ed3035234943a58ebf1a2204dc7514d119092211402f952f06024ed432f81851a363cd2000cd25264a1d2c0ef81d503520d7c1b18d2b00020c5c688866728ee3534a9788470b6221142da8e5d00ca355c7558d811d3a15040318811276a19ec7534d818d023a7c21193989aaf3a842d885b50fae0c0c9fe8543030e3a7412194b11d4d3536a3b86671a9a39746ab8eab06064f4c0c38e9d0486109caba8ea69aaf2114a2b8e9d00c655ec14f93b5047e14349dd8ea69a9b199ca974d1183aa0d8c1af8001062e06a40ef8d251a564c9401e8847108a3a5c6888d1f1d7250d4030895f1d7a0fa4763850d102219ec6838e5f00ca3aec21c80909a2300040ea8e97007a34440358427012134460938ebc800306a40ea81df1a4a34ac6888941250a000432f86671aae347a000c1a903aa077c6928d2b0e96))))) (q (q (q (ReplayFast.packedGroup 6 0x100c2d585b51a3e20a441686bf0a022a5479884d31e91347e77c84030352211c42288071012143429882fd1ab2340ea20829e977b14c440344859092211c1dc8bbc878f25b424280010d1207bc0298107035220f41e38d030762199402b84091a3e00ac31c96db17fa4ee44a0893f128a04a4942874b264a4f8c99483e9099a170c25c844d0bba21f42d188cd110a24a428f85f327ca3af473d8ebb0c12011c0728153020521f609981351c1e052443e4d1f8812015c3328eb71a3e3bd46bd8d6f0c1935ee20480570cca211449f874b264a0624a1d83e9047e0bf428693bb1de24aa409b8e629a3f4f949a18d7a9a070f1c24280010d1207bc02981a90296340c75b8ee300aa347c9f2874b127e35ec2088ee507ea3ba268ac76f1a2935ee333938d1adf4ef43a78d151ddd347e7718847108a3bd466f853d0d0250a4319881107fa0bf40c54d03878e014c0d48639081e340c6b78d7b250a250434d8a251a3e0fec7634d7b8352014c1e38d031ade103c6c08d7b1b1a3b14a538e7a9b1b103c31c8847108a01540c582fd025235cc74185313305360631c840f27c613340298047262135be207863906be0d8c3eb866306321a6c4a0893f250a1d2c9f28eb91d8a01d4b8194a71d7a39ec29792ce9a07103c31c81a9108e210c32c8d6f0cc61a6c4a0893f250a1d2c9f193e5099a1f4c1778d029adf19642078639109216dc42385b10b56210c0a58d6f077218c4999865f0d36250494293e31af6133417787d29adf103c31c884710863ae47858a2512824a149f1812f099a35bc78043c7890a014c0d48847108621140a58813103a208c7a486590f961f3426682ef307e13fc1e38cdf081e4f8c46f874b1af614c4405880705fa197c34091051d7135ee0948e9099bf21242db85b10b563bd477183b9266513fe31c8ef8878f014c242881310463d2442388430f9a0bbc32c87cb1a06102402b983f103a209c0d486651026041c41e88451b0e3be474a8e190a620f1c405448592da337c27f84850e53209c4118f28890b1ca44b68cdf09fe014c6b980e5035235642428d770c6e04bc7944d77881204bc45480d100da39a227fcd7309fe35da242c1a900021a240f7872912da337c6b98d5900a60394204804b0b6e16c42d585b5090a04bc45488c90026088c05c44859a42210c31a86371caa3cf411184852ced35de32d884710861f4c1778d73825e04a47434cdf99be3b22681c1291cf5337e4b687291a42196c02988471086340c33d853119be13d46b7c82b0f95337e690865f035235bc66f8409255235cca54893f27ba04a472d4d7382523a3a6b7c40901ca13dc294842b1e2e3c6495486371046399c6b6c06d1151340e394896d07c63484000868903de1a1c7a5840900ae2114980938d0c6a18dc3a78d150e923cf4152965d198d25b60008e428e53348432f865b076e000434481ef035221242db85b106be16ac4228363029625b47118e2f02924ccc33e83191c7e38ec40e83031aae340c71a87291ada34546bb8e39049a24fc3a581870e5a359a6b6c00105665974664c12d1c3d1ca671f86890352211471e88370c6e1e046b98a731af61a5c156894119921ca44724d0380020d641b18d8d0832387c29484f51c7a0bd416f93850566340a4b6cf0f00021a240f7896d0cb60edc42485b70b6216ac0a593331d923d2c02a8085271935660978ebc9a5704bc7804cdd89ea3c224b6cd21077e1d3c68a8cdd1d723c1402a86350ea23c1c33d8f0b26020ff4208852912da13dc0948e8299bb348432d83b7109216dc2d885ab02964ccc33e8cdd1e861d449074cdd9a4219f41df8cdd1e763b0c31a8055260210444b68d8d19bf04a47464cdd8ea204bc7928d8d198f04a4745497999be1c8466e4947908a60ba307c45d2651014e4a381e100a6183c6a9894700a6183c4bc8d2b198e345440e86630c1e06a49f2874b127e09346b44cc7903a183c0d4874f1ab218341fe840f1df214a40918cc69ad73aec75b8eb92d6e3b026acc93f0e964f94695497980a6251c30781a912f2048c75387691d3d25e64bc8d151ab218d46b4c1231d49356640e86630d2e24fc3a58d6927ca35647614d699a56353e02a930092f32074331874f1a2a353c7608e971d8618d46ac869b127e4c944af89789ab310244bcc9791d71353e3a78d15103a198c02a935b0e9624fc0918ea71d4a4ef420489791d39345642488431a9d25e642488452d9925b67808ee91e4e19f4690460f83c200040d48e371c46388440e8d150c1e355c71d867d1c5e25b44bc84051c69183e0d4939d0e9624fc456892300be0c0c40e866700024e3434b83fd0c1e18e431b87e51c5638f4289852909ea38d26abc84910861d3c3a88e391a9f0894c3f4d1583524e743a5893f0cce00044248847108a052c6908e2b0c722ff434b8e2f0e9e0ee431886551c721d443a18e3a80a7251c0f0836306be0c5c00081a9108e21140298d151c6e388c7108e3f0cce23a4340874b1a422044404893f1c5614b440993151c6934566958d4d0d0234526a6c0550772212442388450296348431886330cb235346a98d57102214b46a74d579d563d1c41196c49a9f199c02a88470b6221142da85431012204cb62869b1d363aa47508d4f1281354e0918ea29a9f4a14b814d4d908e21146a68f371dda2044206852d1e45) (q (ReplayFast.packedGroup 6 0x2b3c71183fd0cbe0004a8081d71c6e0d941ac88452d6e261c4b682391292252c6ab874b128206ec002943b0d2e1f74510491f82960634715865b159e388c0a48d210cfa38ec2d883b90b5621242db93331c7e197c00083fd0a5238c4b5b896d1c722534366891f0f0238f4ab084f51c3e04b471a496d9a4219f471d92c508ae0004a8082070cb6075c71b836506b25adc4c382391c72355c9fd418d877221241b285b7108e16c41af85ab108a0d8c0a583af049218e4207896d159e4ccc318865f0cfa28fc027807500e201ac1f88e21064209f470e8e231c7e38ec184824f0292330c6608ccb031a1c9c3f0942a947f092420783fd1c860004a91496d8492102c20783fd0002184cc968e308c27196432a86150c720ebc1af836327325494027807500ee01ac7108e231c6a38e471e8e1d0cce064c71d86cd049e184c71f831702d5184e0a487810612184c458818c88cb000404a42499e72075e0a5864f0909064e42488450cfa28fc0b6c7690e8505ae42388450d020922029d2832cda4eb2000c05302d60ff4953816b0326014c0eb80011c5e3c0c208840f1dfa3c042328ee282d7064c787814b00a62b3c0b5816d0cb219543428d6f1a5625b40e981d7035216ac2da8d251da63b6c76a8ecf1aa635ec6c64d53909221143a787510e863b5a692c14b00a62b3c0b5816d0cb2195403b86851ade34ac4b681d7035221244228d251aa636146cc4d538352014c0eb896d02962b3c32a86591a5635bc342807702da05ac6928d529b3336340918ea89b1b208c3068941250a29eca538123099a026473b4d259b1a3c4c78c8f151a4a208c3ab8e850c1a49c4a534d8d8b5616d46bdd2bb0a0235ea6c2c74f0eae1d546c0c7431e7535ee9b88d729adf34ac4b6819300a63b8c7728d2d8d0a048c0978e9b25763ba2695c96d0326014c0a5865b159e3bf42328d2a9a4b16ac2da80e52ace530a567c849108e0ee4cb8422f9092210cc3f8713045e115c70d80312d7524de2988776832700040c98e4288cb014c0e9835906c610ac23248d1914e14a2232c4650a51229e27b997a88cb13d427b82f5126d064e0c9805303ae3ce20c9c05303a606a442488470cca102423283b70cb634849a586830326361c3e6c84910864ef4306874f03324b9c78b96c31e75066642488431daa5b0c767419380a6119469086830332065c0c98849108e196c1db934b0812074c49f93250f9a3b7476b895f282a34b474c47cd8812199449f93252d0a143409781290246035c06a87cd114e3a84ab68e9e914f5d4c08d80cf01ca396a3e6ce45259e391a232c4650812199402b8053035220f4453802b2db61f3470b8f290252048c75488d1102620747a385311add1f3602981a90f9a0bbc54ed6db005610243328057107a04a40918e871c1639dc9608e91103a23465fe93b9128224fc942932514f65aecb4285c30972138422685dd2a551f3632c884710861f343e98813099a2ff49388a7a914f1194779812f0252048c7748e811d3613e44534777908e2114341831510211196204866500ae014c0e981a908ca52a449f93252d0a4d542868849108a04a40918e811d36234403980e5023604dca3681971cc61d3424b8ef088cb06a40298d7b0812199402b81d303ae00acb6d8a7b2d76529c2678d81127e4c94b42935508ca11342ee85c3099a014c0e981d7107a048c3bb8e111da239fc7678e991236011c0728609124e040c2f981528eef048c26680d70eee382c70693cd1c111dde22685dd0b861e4c41e85a3110a490c3eb883288cb10243328057264a4d5422696850bba14342e184cd0c6e0ec441e882302461ddc2d18885153a490c3c08464953b3b446928ece88cb035c06a84648eef38546928e1288cb113448d88cd11f2249c48284650be656ec36e87570e3e1b3443b8ad1159e2a7425487769adf211c4228d6e9b031994a544d7b881219949428941295135be34188069a4b18242c44d1f908e2114c244d0f8802529a296c6810a5a201a66ec82126292a8e77988211dd129ee31c840f27c529d67679477276a29d249bc937270929d678b8efd2aea399a49bc04b06ca0d6449b4a658c6a18dc79e8f192d6e3c22526ce61127e4c9432d83b70cce0154a1d88490b6e16c42d5814b026e3a649ce810b1dba5a149998ecc948f4c9432d8e6f1ca655b4aaa809f1e4e3c1c9f9943500da3a9a355cebf00aa3b4c79a93b5115e035c72788ef0cd6196cab695551e463c0ca1a86ab1d4528fe424836506be211433e957504e61d3249bd56d2cfa08e2355cebf1da60d941af82751e6a4aa4735806d01ae4fa472743c7908e211440388090a1a0bf46814053878e3ce44b6800106b20d7c1b181e100a61aa433a86ab0ce60c6449b83ad265e35541958d84928f1f6c7a5493786c60d7c18c814b0c9e12142d885b51a2214a44a38eb91e163494286853f126e33724a3c40700960d941ac83631e623c849e884f52d02554c17a82392709014e0a5864f090a07844b680531092211c69086311e1e0d7c1b18ef90806347c18c8947147e1afc53283031d9128fe1b1835f063206a44228ec9060629ec53a87db1a05251e0d4836506be211476e8ec7147e2a8c35e894704ea3d0c1218d0f149a1c845234aa395460cc45324a3f9d8e3b741b2835f0d761afc4a382751e86090c51f4d1f9df2) (ReplayFast.packedGroup 6 0x257ca0a8ea5026e39b2001c18d078e196424386330cda0ec400280010d9a000c7768ef30d2a1e044a0893f11ca4c940a48a991422257ca0a8eb708723a6c731979b04c64222001c6cd031a0f1c32c84870c6619b41d8800500061f5c41988431b7e2b4470185751bde3ce47a487992919121e79c88151e91000e32c8633078e063400280011e721b3433683b1108a1a5449f932512aa257ca0a800310ee1e047548e7100da121c3f08dc10e62319c21c823f1c7a068c0de8ec4890f36e4b4284391c79000e336869512824a140018ad115325aec2c2845709610f1e33687d7031a0f8c1d880050b6216d47918ee90a7e18e41e386550cb23c9479487510d9a1e0440a86951282239441b8ad0878f18e40028001109216dc42385b10b56210c42285b5029618c41948f252d56345438988c91da2115c018875526522b5c56492850fb6534a194c7510d9a264456b8ac90fb61f84a46418d890e10dc453864f07c6000442488470b620d7c42283630b6a052c19483c70fae14fc3ec8a3f031a24847948819039631a462d8a170fc618c460a867906312486243843706520f1c45387d90c9e28fc0c685b107c616d43eb853f0002143c40f81cb18b506362da85ab0a0216c41f187d70a7e3b2c768818d1db51f662d883e30b6a1f5c29f864f0002212442385ab02961ae4353863126b2007c00898ab22a21f647658ed10a1e2afc26a84d31cfe558476d47d986b20d7c3ec43c78652121c21b88a70c9e0004424884702960f1c35c86a7124218c23ecc3ad0fb124861ac835f075a1f64412c12f1da11f660e58a13054627fa1e3c329090e10dc45380050fb20f8c42385b1108a16d47658ef50cea4d8c1e38eb68fb3121c21b85b50b56193c51f85010652229c1f18005000221241b2884706b216c41af884502963d2c33a93630c621b0c3b28275075a20943ec8ec51db60f1e0da83c6904b3b4475e81b513f11f66269882515850ca62438437114e193c1d880010b56210c2da8d150ee2252499886c33052197c33a8a21147e140453286cd065224843ec8ef51e8e3cac76384d32e0605246f78df130b6237a490c63f0c7a3bca3ecc6cd0b620f8c2da86750a7e197c4228f310762143c9f68dfd1bfe2b1c47787d9124129962da85ab0a0216c41f1853f1e7a3bbc792818d241d0ca624384370b6a16ac3278a3f0a02229c68a80010ee24cc436186751442197cc14832907621b345328ef31dd23adc77a863d02924fb43c095d094cb3cc4327877100021b0c32f8a651e9129b60dc93e494cb210c42284d32e06237c992969f0e42373c3738df8947f000442388432ac260fc3e54a21800a00047788f271e763d0c015863f27da23ac94293352a3225b67a095611d19252619487711a2a121c21b88a70c9e000442488470b56052c353863126b2007c00898ab22a225b45108949147e29940418a0894cb210c3738083143528fe42488451b0128860008843108a2acc56d8ac50dce3bbc79284d509a6282e74595611e7925b60418a1292d3117446449498e4225224a6cef91e624f547a449498106282a243c8a71292121c3b88329095d247e61d8c350e462f92243c0010c9e121c002884906ca211c1af814b0106281c3188edf0cf209d448f8ec89293000432784871e89250e4a187250e5a37024a1cdaf0e4636b248fc24317c9229e000981d1c85063626988170a1e37aa002c3fd031a00149628948890f19ccab94329890e00042db85ab1a2a0ca42474005831a00141fe88a70a523442243c0010b6e16ac24496ab090d229e0c680051a22250c45380012ac2063400283fd1a424f4433a894d08f2247c41a86c8929b25a477e4943914e193c1fe800112861b243638673123e5aacbbb8223129a554c3bc49699c62101c788494d831a25260028d10923f00042db85ab123e5404244876b091d250e453818d000a00042d585b51286542ca3d896892870d641b187c105e9247e1b285b706b216ac384848d0ee208e2453c91f031a00141fe800106b20d8c67d8e371e06542c2948407114e29b248fc005031a0ff4000835906c6250c7178405080238d448f8e2a928700141fe800106b20d8c207840908223b8c780891f91a2542a347c68d258906361fe8001012d00161fe818d000a0004c96468d800216dc2d596b1066612320c6c249031a0ff4208868d0a5a07440cc452d8a5a20742d883b9029616ac42485b70cb64ccc7a5452d9026211c4228ee9103a14b477a419987720f8c00088490b6e16c42d5814b1df2540432d950b1a424b142948207159e4ccc16a865f0cfa115c266868f03323c5c7938f4309ea3d043c087a912c21d2c9ce83f51d4d0666690865f0cb6000448f8697049a1d3c3aa81992d623cfa48fc055258a115c0009501040e250449f894b0e96247c378c6cd0ea21bc248fc3e30002247c78a96b114e9247e2d883b9029616ac42485b70cb64cccb5b920f1e4a4e741fa8ea48d1f35ac76186cd0ea2250c126468d831a0ee41f183fd109216dc2d885ab029618cc34786350d1a2b3c9998d6b1df200041af83632a1614a453287c109ea0c64795868b86063052002c18d03ae0ff40008e371c565404a8592c50a52001434786350c6e1a2c3468e391c7a1c243e08c62800b38c448f818d1c56348433e8e3b0b620ee40a585ab109216dc32d93331c7e))) (q (ReplayFast.packedGroup 6 0x3b0c7a1939d1d4e0fd479388dd266a25b2088c941250a18e400280010cc21d540888c35083e108c0b98655043e08bc22b802b265105ce0008f251c722374a658a0a82231d543308941250a18e41dc8005000221241b285b7108e0d642d885ab1086052c0888681266657c432c817104723cf4b6b8e3929964f8c79284cd083e2322088c93f0e961b841dc800106ca211c1ac85b106be16d40a595350d0a4a0c03b8acf2be205cc953929d047256e420f81110a851b861b2835f04ea00140008ec9048612445f284231c85183e424884332bd13563708876890f01a404743c7909219cc4228742847b19fc3a6421f9092210cc65400380063c820c6c0310c1d025635c97668007001400080030a96087c04a8665031a55841e38813047a5b6c98a83c9127e387c992803d0cca135211ec18d00060004ab08e81047a048474d423d831a000c00095611d02545c0958e2a831b0254332821f0006152c0c683e3000a33342438aa30d3624fc99294351d3621f411e96d91c5521f62a585b50b5614040028001132230ba26ad43527fe39da243c095043e000cb6d8665000a121c2698e3d104e08f498a8ea9127e4c94a1a4487812a000c2a585b50b56140410f818d0002152c413883b18a5087e0c6821f1e710f1e32c8a3e865338e40e78ed4843f0634001854b07c6087c2228005000216dc2d581d10376073441390891c56388c3ec8d1506521964ab094ff307e387c2478e1b09aa11746d343299c56152c1f184450b5616d42808e3d09a6049c6da8e21254a20da10fc003031a087c093823d1d45087e10f81270005087e10f803d00024ffc0dd8e96847b00f400093fe843f01a401e8001011d000e002800100060ca404a83c71dd23cac411821f03a206ec0e68e351d7a3b443418d15291e08f47928f272eae39a210fc8231c2a18dc332883d2952250449f92850e964c9468789131d0e38d4243821f1d79121e03188e903160a7c75082fd0a1a5b3a1e3c0950652000c00283c7087221f472186370cca52a44a0893f128a4a1499284871e9521f61e38439031a283227fc4931235121e77c8057076220f409189130056383449b887c878f02540c683c7037628344b48ec8878f025419488231c323be430486370cca1e4c0018005000220f4421884506c61a6c61c8c3b1866250449f85c1324a5bb4942932517ca0e341e389131812011c72195f301210ca604a84ff00060014000883d13fe250449f92850e964c9479889211c2e3bcc4a489131c7a121c754895706523b12489c66500564f8c09196852d3e4ca425c85dd089a170c489492180060014000814b0cb255844af89211dea3a045038439025238aa503d3250e9621244238845140e30ec31886830cf63adc77893570e5a55ea490c0012ac219640028847108628443e584cd287a29ec01a8920942320ac7a54695800216dc2d885ab0b6a345434a49ff9e6219940028001108e210c7a486592ac2257c34d88130f96133477c8e95006a50f446f874b0252390c2438ead12ae0ca4764495f800600040e881bb12be0004ab089691c7e387c960811f1c4125a60008328929307440dd8e3d12923b124afd5051c452486a828e1e80c301849e148c9987230bc3d28bf88d2b3c94a7f89688007000c3a7866d031a0f8c00280011df22484791881d0c72232434a8ebd127e4c944af8ea113fe28440e88c7b1c692846791881d0fae20e461b49ff80022646a8b84449243025477c8003132218e43a7866d000a207446481d10d2a24fc992895f1242390a09acc3b09523182099c133026a001a4c8c0050cda1d3ca37893f264a257c31c88c91322505475689f9826e39d2490c001090e24824c8c0011e8a3ab47648769090e4ebc76f8e4301aa39d24a4c43918f524861948e969193018c98047d99c7234547134487807a10e49d24003800606340028849108a3ce47a28ef90c72121c79f87d911923b7c3ab87490e8608fc33f8c5d1d9123262438f3f108a498431c800500022324a7f8e5908ba5aec46f9285264a25044af93891d5a24844a497fd1d9125260de93ff1c8524864248847002200f49a58e43037a3b22464c001004e00c40bd84fd84463962243c639000a00044248843108a5aac32a8d150e26396476f845700624ca446f874b01a639d49d787491d9208fcc8f4003812a000c3aa8751114e3b7a001c18d012a3cc4002800100061f646df8c6308722832001c18d0fae000c41943c79e923be46878e948007204c1f1818d0006185404a8f310fae1c7c343866d000a000442488430f26558477c8e950c7200d434a8941127e4a14992932912be115c756871300e63cfc22e8e5909fa283454e8e42865300f421c9494812b063479c4003831a2124423814b078e000c3189359090e3ce433683b1000a21143ec80950c6a0ca23ecc7d71b0d02560009561031a0f8c04a87d911923454663409580220252464c0011241121e000814b108e2124318801126b219b40c683e30762001442284871e72333419488c9012a248671c8d150fb123264228005076219b40c68487199a2324194c75106522b4c2be8a9a919300041f1818d090e01ec3ec88a79a2a3cfa3ecc8452112284c51187550e423e3204ac4390129000e0c6865500063cfc3a88f388007063432c84870caa18cc336800500063ccc34a893f264a) (q (ReplayFast.packedGroup 6 0x66633e867f0cf63bf46bf81991e3505b61fa80571e22000c690881f104e3c6c33a8f1280af0ccc0b6800100ae55841fa842a88b31fcc29f442b9ae63322199c001000610bc04b41cf904e3ce20b6c3f51e61015e1fa800300ae14a4217842d08560004001950100ae557c23c836506b211dc11c827f0a52129422b8417085a10bc63f83f5040e348432d83b7000a212442385b10b6a073c71e8e351c5e1f64411816d0376388c9a586831c7620dc29f8e3f1aae143c6fe416d9c7a18dc4118e350cbe16c42da94a902da250433d894b0de238ea0e7c00300ae557c23c83f5025e393409180d11d4204dc734416d906e14fc6298c5b0a9a317a02bc00302da105c216842f06b20004a85836305ea03e41fa8d21000a073c33d868300ae0ccc22c872908b638f471a8e2f1c76388c31b812703764aa47108d6d1c39116e0e88683025e048c7948f011d7a393475086371aed11661fa842a80af000c69081cf0d0619ec0b6842d085e001484480570d5638da02bc00302da10bc21690891a42073c341867b082e0fd432f865b000a116402b87cd2952209c7944057927e1d2c02b8eb91e0e59c47664057927e4c943a58003000a015c76b8eb5282a293202bc0031a42197c002893f00ae1d2c1fa8d0708b63b0c06b8a4688b74ed46ac44599c7a38bc7138e3b1c46208c0319302839f000c0b68417085a10bc000950b07ea16c42da92db0a7e10ac0e784592112316c1948e3f1c6a143c717445984fe0fd400080032a1605b421692db079a105c21784cd039e0ca42d883f50b6a14fc0018d210cbe0004a8582d510861f6471e8e3f1c6a38bc31a87810762143c3d48dd31596380426a896082db00041fa809702da10ac000809707ea0014721812f1e520744411883b186d05b6000800306b25404b5983650cb6261c11c809707ea348400281d70ee20d8c1af86750cf20c64422845b02da1164604891f06560a9c60d445b8b6216d429f8e231c7e38bc71a83030a1e354222cc67903723562215cf23025e38da1fac0010006542c1ac83631e4210ac4684249ad623b3a117cc1d0656302a10fc3ed0a7d073e40e88271e5506663c093cb231e1ea20c6c435012d05ce2878c5882db19cc10f41358ada253a088c03d297d014e11f8d1a800705cc1248f2100a6000c78781cf1c85014e0b981351e42044431a816d083e064c20f8689000a00041af836303a2066495d8053062e3a9c7618c09060a35320b6c1351e4206340b6821f825e3c9a0ccc6850d023b0c6a78f4282db2124422867d02d9063609a8f21000206343338663025e3af47958123254a3a820c6c68900f642240888635000a063494289410d324ef43ab8d530d02462a0c6c3b9000a2124423814b025e3c9c33e86310cb2253209acf21022218d4344800500021b343308135043e08bc0c68ecb1c4e42241d783f502463a644128845083e14bc61d8a01285230c447287e11db906367908135045e087c33081110ea218d400280011086390c1fa928508b2116c2a5841f03a230e40cc802b031a5aec37784fd17a50666296819888b7044431a8003000a052c0e88699127e1d2c22d8ef30cb22b3c66f8a6d1d6d116e002802b2d7604bc79486590d2911667908111043e390c1fa800508b21e4c942894c88b33c840888135045e198410f8e4307ea4a143668635000a0004421854b083e208c0e881991872280450297170a750fd633087510c6a00144a081d10d3108be10f811100063b8c7668e2f005619843a88635000a0744a378941250a0634b5d8e4b08ae088c05f421f8006073c78741359e4205cc09a81cf807a01ac2118464826b3c840b9866102221d4431a8005026a38ac0e78699127e1d2c10f8d2d1d6d087e1218490826b04d4002827f0d124224a18893f12aa25049428f2102e6198408887510d9a1c7c000836506be16ac2da853b28f208bc70f87332ac20fd4398821f083e14021fac27f0dba1dd46284135800a09fc3449089286224fc4aa8941250a3c840b9866102221d44366800106ca0d7c09a822f0e621ccc10f841f1c6a23742698e1f2ac238f2117c23f048654d47114135800a50c449f895512824a141d78f2102e6198408887510d9a18d40018001107a211401596bb08b2116c06a822f143a319c398872f10ee04d411f82430bb2126c25d95351c1e55ba117c001000a3c840b9822f083e0ca60978f30845f09fc1b2835f185a087e38f872d254e09d45f2417380063c3a088c0031e1e00040eb81111e665aac68a8e4f1da6035c0b98e3682230ee442488470296044433e86310caa3cfa0c9d2a7032504464538110836f4cd49388cdc8223052c08881b7159e19549538423065106de00081b71d6a06f40b987d8836f00040db81cf1c4605ce211992c8223087c0888edf000205cc79d96ab2b02394c06b8e3a82e7001400086610eaa50c44a09285045e05cc01580311c725b5c7284173845e0014000817302f6185432c8f3d266a3c9420f92bb1ad2184a0b9c005000200f40b9841f15cd08be00280012c2a183c01396bc843f000c002800106ca0d7c0a58eef1de23b2c32a8acf19be3adc13a881d04864c0c5f28055084638aa088c0050296044476f8d190caa2b3c68b41119dbe24fc3a58941250a0ee40028001109216dc2d885ab0296044479d96ab0caa394c56793330062) (ReplayFast.packedGroup 6 0x294451789f5144e020c14380c91eb129463118019034626641498f7b0eca41ba526c5ed147e186c00c8011324e0ad497c817b279e1d9c04797d7133128fe2f78a3f056e0512523c9270bf128fec93861b0032004400f984706f20ddc0bf8a3f148e033c528972b1499294635e957927065202526c9490bde28fc984858c948f1cf40c7924c947f611c1bb80110c360de40bf8357072e188c51f86bb116e58bc39e813f04f128fe00c862310da1cf4951984706ee186c1bc801102fe006400881e903ce288e35e8090944317042df8ab090db0e5c97c886d0bd2644a50ec0c92b75285e1bd83ac94270e5c1bc82b5075928462df89c2941b2114c1e4a0b87021c1c42c4a07891e1dbc2444a058fae54fa500c5d10e0e58724ffc7072e1126460bd82f6930f0ddcaf1496d8ba6618a4b1c7bb06fe0bd23d2c5d10a111dfe8d6845d20911cce4e189eb133e229cb0045d5858e13561c8831688f71ae43be42918e6611ec4f589cd32fe0a443d2858512c60512148c36906a6152c2dd89eb139a65fc4de87a509aa258c4d6858713b226e41be9637133e27c42ed83892dda4c34ccc87d70522277c4cc84cf8d7620ca23dc023002203fc39983b708f642c430289eb139a65fc4ec87a5135a0bd4163811f0efe439223dc023002203fc2a585bb13d62734cbf883f09b6133c74986050baa25b44ec857d13a6175c2fa89271252246c912847b094a431a23dc3b9217218a43118019003e277c0eb899f1392124c24a90c721aa417423e847b29e6494c3a3496d877242e400c8011137a100c0488f6c8e67491c1db8ef900020d641b1802300221ccc26684db1d2a0bcc081494787125bb2399c73300020d641b1896d130e00041ac836305e626444a3857513fe29424a3c84514b62964311862d100e251c52a499180020b74759498780023acc4c38583132227fc16e8a5093ff0ee478783b7003200440488a96932300041ac836305e5261e000835906c625b64b682f314a525b60008eb30046004416a82e102063a52399c3b71df20004759803707723c3c3118019077a13bc29685011e624cd426988df152a2b04992856d0ab22b0c55f829f0e663b24bd881a492d31da4061496386ee26b24afc929244a57aa4a5c39d30051cc60648fdc8a5b252429687311296257a4b0c08f0881257e39889558b9a52e24a7c5cd10d31794305473190d2277c39885e50c16172c314861b0e2627ac9b389c28e632114398494d854e49da434c9df09de21a431486230e8627c497a89c890d318a431187430c3621a438984a315362a4c55287211e8a1cc2434c7310c52188c3a1894d09462a6c5498869154925364a78aa7156a253455c494f8c52188c3a189df10d22b6c559894d8dce3cfa4a5c8430e61252627789bc928b251455686ef146d251637386e9145924de2f1854092430e4c9a0491fa2de102c8af49138b9a178c30548db8416180a347c5191ffd13be34784ee91a310048b148c984124132453d91b130121f68cd8407082210348ce483d8bd216e2412c3ff080a3ea23f0c377308d14e601b853889df0edc1dc84ee8fb3102c7d8473187760ef439847a987220eb4bdb837713d657ac4d6477f9366008c00c811b027258dc4f8838d0bb616ec3d4854b0aee15f43bf957d0bea27344de89eb0e3e249c49485d3244623ec4e189c9065e0f04226989d2b56266422f89df134e1b743e6c6bb055a1dd23d4c9b3071a176c0118019023616ec2d283b9077a14fc3eb92ec8eff26cc0118019023604e4b1b89f1071a176c09b85bb0022152c2bb957d0bea4c444e6871f124e24a49119225139257ac197989d2b5626b44cc89df134e0ab49508279133e0d841ab95bd33111d560eb899e8e670ee41de95ce89ab14ec39984d507723cc41ff8f0e8e670ee41dd83b7077a1dfc398c6070c0216e2397c8db2a911ca62018fbe8de3103cc0d46e187fe3eb2355c37d02c65f449244695858e0df4af3468f87fa1a3600c8011012118de154951e8c270ddcc4d460f851a4b5a29dc6090bfe181479092468a5b0ee400c8011076e12a4220843f0d7a023a26ac52d0c0e1352296c3b7235913f642285e5248d13561db8ef90c02491a25dc4db0795124633d876327c111960d6957e88b710ec3b886c88857185430f871687eb0c0c1218186866703dc5764249b1723e6a0ebc3750dd217044294199807e48e20b9c5032baa14120b6c5e50965015e01b943c800b173476c4003aa1a00062da85b1108e2124000800500060edca80865b1a420fd402b8f1102da066426685292abe1a3476781d71e260734124868526961a0c77e8f1729de3c6c29f875502e509261248547025e38c2124cebb039a3bf46bf93fd26063c6c33d8f1683af015c0018199099a557c3468ecf07ea3c44690800503ae19d433c8efd1e36531c75d419980ae0fd478880031a4216c41af83630b6a066478981d70cea19e429f8319024e04b474f812f1d0a5b3c718419980ae0fd47888001033255840968e848333015c0b683f51e22000c690865f0002542c16a80051e3218dc0cc8f17066652a4a3181cd04923c52199c057000a000c69080012a160b541fa8f1102da3c6431b81991e2e0d641b182f50d12250449f8963264a1ea43c08f1b0d021a0c77e8ebb1afe049c0dd818b12ea0a7c74f82fd1d9e1434b6784470d1d)))) (q (q (ReplayFast.packedGroup 6 0xef40ee801e877b03040f083b7234e0ef48908647035205848f983b9238e02f48a5806309fa07948bd8243276a22ac45095332086203c8408277148513f61db80c103c2469c1dc91c7052a007a1dec0c103c20ee48e383b7234e02f414a9583003f3eec201801e83c302f4314861b2d52231438d41af837e448205ec2950c52186c00c8011017a1c5c50482b70126294c4de40bd81820a541dc83b7238e469c8f58401003f2a445158011003e02f49bb40c1852a058436e80c10ee629443aa40c18dba05840608779118a13f2060c6dd052a188c30d81af0d8a07840609120835f1b7414a86230c360adc36381af333e20bc4a441af8022186c15b817b2242006414a8093035e0ef23aaca2b15221bac54d42958c52186c1dc8011076e007c1fe89610e2e286c2218755224205ec0ea81df017a2a145168975234a410414a9178945b0584822917d041a28b24bac6350022007c05e83b90ea22ab451b80b12066407c4ba9012950b05841dc83b7238e47cc8d391eb229665448bd47558c52186c4b08754945b05841db91a90022007c516845d017a411250dc96114360edc1dc84412b064484314861b0eab1c5c060c011076e007c8fa80c10efe1d548244a1b8c52186c4b087170c460064008801f087a02f450d837b333e20bc3619375019e28e68248fbf01a2420a50dc6290c361c5c27e91f492c30ee400c8011076e258450d844292c30044314861b0d7a05ec89089612d52004400f80c1209259ac8c049618022186c35e817b22420ff40b083b90032007c3bc82af25c2033c4b0843d239647e48a79083035e4aa24b0c019077200441db89609437286c50442958c7e0a520d7c2af25c23efc0d7914e94370adc0474a0982c21dea4fac44d13730e3c39680c92b4d1e9644188528eab083c516473386ca1e92316d12132d6660229dc5c5097203dcafb452d800208ca1deca0914361bbc4fa416182c20a664ec853b0a59058638f862d1472284491889b90eaa0ef451c85db0c5a0a6438f8a1125de17dc1a1838d124e24a4911922510c22a0caad83b9239619b41db91ad003e004405d904900622844314861b0e361ccc8fa81610ab2539c3bf885115612a0e1bc989a94ff0adcbf94a5f9a660bc2394d1ad0e52472a528c68d14a528e614c8a2713e1274e2ec8abc877b0a6451389f10bb621041de862d14221c7c91892ef0bee29fc1a7838d124e24a452f922312d62184541844d093a126446680c50a2a2c9c54243bd877a0a643b483772fe51ea61bb94e2877b0a6451389f10f52279438f862d14224bbc2ed85f7124e488c430893b0fae0e341dc83bd1366274c2f581170a912886105900c935b176c43047a9853218b4513871f0f52284491889f08f531ea44d6854b13d618b451082990eca289c38f89f10bb64bbc2fb8343124e24a4911922531c621824d6c62d0f520a643b48a270e3e26b2506c38d25dd26b651089f113721ccc9778379071a538c4d947a985321da44d689b92f6e0c9c4d947558532289c31486230e9918b614c8a510c5a0a6451389f10bb61c7c1dd83b713d6170497785f706860e241c7838d125226e44d389b3244a0abc42986dd309a1ea44e6462d85320ee41db8765094a26f43468563810a3eac54c8fb4812b152c2b1809513c913a627488231032482a274d213103a482214cc4e9157e60bc316854b0e3e2ae44ec85f91252489450682990ba627ac3aa89de853326e44cf89df14720a645594a9988023f1a4a2c6290c362a6438b44e989d22afcc17862d0c52186c4a28ab524662a7438b4ab5956a60bc4ec80230c5a2afc274894506f60e5c314861b30ba55e438b982d0b1214c425890ef023e42fa561c5d90be52ad6c17862d157e13a44a286dd06f64bdcc2f83b7147228b4258877e9473277c37589c2928b152c55a89d90046296c4e685f913ca24a491289eb0f3a66244cf44fd928a2b5451c86eb156113a6561982f108a18b427484fc953b18b43048a9c89fb2afcc17862d0a9618a430d871530be2b1439989d90b9213f2562c3bb076e34da561c5ed305d2b06158970c957f60bc31686290c46004400f8747157e5b8405d8ac10a76051255fc9c90c52188c3a3862d157e27acc1783a113be18b42a5871f004617042ec89e50be224a4496922512ba24bc4d68ac3300226e2561c5c10546603cbe74ac183f20e84314861b06f20a9c11c8a170e252afe29d89d8957314ec3164ab58c0a2832559d9950bf12a9e14d87588f4b000411a44e987760edc1de84eb09d21e92551c3432c2518b629689d9154660bc0118a0d13ca14b44ec861b0c5a174c2e789cd0f9665fc2b19204954714b42588aa2954b00041b28359054e08d2551d82f0a5a276401189e50a5a27642b691e892430a9c4904a9d8c52186c1dd83b730be12242458a998ba61c52478c67100c623c2011c3a3141a16ecc93972b0bda4be4b1b80230032641c30887d70282031438f89d31366175c2ac810b0be6249cb0489c8952b04a48494a938546037a53ac36f2619299625891e894b716f44e64a5387720edc5299643080229662048fa494ab20b4abc4a5387720edc8cc86f123892946b70964a949b0e049434a3f874658da517d5a91251289e51f8a4d324e17b400c8011003e4be4b7780cf29024ffc5138379308d289e00f8019019e186c008817b30be) (q (ReplayFast.packedGroup 6 0x1a148c3466f80023acc16a82db1d2a00ec27c937089574eac77c80011d663b7c0df8365108e0d64421866f1d2a00ec27c84ab05aa1f4c081865101ca3cfc11a8ead04160c1419a8c86895700042558eb28cdf00047598edf037e0b6c255d2c707eb4a9c78743c39e96000475983251dbe06fc1ac835f06c63b240f483190606507c74a82f105b62fd20c3cf391b0e3d2c0008eb3064a3b7c0df835f06c6061c76481e906321a2a0c3cf391e96198c6c383251dbe4a9c787805f9e420004759863b037e017c45089410d2e2ff43ab8ef92cf63cfa02fc0011d664c5ca078e9480a7014c76492a70022053479880011d660c9476f81bf06b20d7c1d6884906ca211c2d888450b6a3c3c02f8187078614fc34192a526c60c5431881dd102620ec32886571e723cfc11a8ef904164b1c6448323191d0f0e7988f0f00be061c0008eb3064a3b7c0df87771e96207c2878dbb31aa30c20c3cf31024e3ab202fc011029a2124423840507fe3ce477c86790c9a18c2029cf3100023acc1928edf037e014c756805f1e1e532425588ab1142255a02fc0111d5a017c180835f06c6060418b8849108e061c68f868107ea0f0c0aa8a610c610fd60c08f3100023acc76f81bf10923ce40f4883b295a27ec4b98ef8830f3ab40c08f3100023acc76f81bf0b6216d47a585430a264e9c0f48c0e80a7060479880011d660c9476f81bf06b20d7c1d6836300a622b4491818728523d2c18c881f0cde0c0c1fa81e9107230521fac01100023acc0df8849108e4e9c33b850d0fca1e047a4864b0c6229c452e89fb0d760a8c5374187864a3b7c7988053115e23bc45588a100023acc0df8f0f07ea061c7a28957282a27e24abc0011d6610141ff8f211e723be4aa9967b1cb2057479f469b8002211c4228be1197e5fbc1e1981487eb060479885b106be0d8c2da83190a7e5b3c0968e94830f0604693405380023acc0df80531e1e19c4a5189f880a7000475981bf28523d2c337830307ea061c0298f44864b0c9404b81e51e721a6c4ab8f310816507477c49578d36025c0f28f392a0e3b2419280011d660d7c1b1940f1d2a4c5c44f874b11d23ab498f800d007e3be42008f0f28ae14bc18c811a8d37025c0f28f392a0e3b2434d832500023acc1ac8363002a002403580671e1e3ab4200840512ae3be479888ab2792228417993171d2a13dc081469b9e42000475983650b6e0d642d58363035226645f581ad1d2a0bc476482db2faa01a4b568e592a063cfc11d848f33723be2192cf2100023acc19281a917d606b476497d500d25ab4a818974864b0004759835906c60c9476481d928d200ec74a82f12a8d0c9679081810d363ce40f28771133e0c947a5469b80023acc31d8667134e3cc4413869b128224fc450874b262e23a474a94511d59269e33380011d6618ec4238359108621141b189a71d2a0bc498b889f11421d2c4a088e9295228947568f491026361c298937b0c2a201a4d3c5b106be00eca07931f2fed267e1af83630fae0c6499149998352000475981c5035a390c6328ec892eb3be479f80011d660d942db83590b56396411d848f041e32824b0c4bf0ae614024a4c011047208d404f92ac90e70e5c439494586c20d5c178402f8d9219d401786c49147228c19d83351851228e5fb833f180121b61998ae0901f203c62785591899203e2b2855318ad1eae00886552d0513fe3ed95ee8533177c42084b90b7a17c44939223121e2194430851b069e13fa008c01105311d5635c88368e534a6c428468d8712176c2e08a74802317bc00881448c471fdcb1a43bd8bca21aa148c39d10e105863d589268023058400880238bda4be2008c9f10022008c1de96e10522188a011c02313be1a343948723134d1ca6011814302c212c48fc468d80220a4615382908c530a3c1c795b68c47050c4ec998513e20eec4d3461b85425dca27ec3912a7d13be2ed95e4877b008c4ef43bb871e228a1dcd07531de464a1dbc393054e49a214ac2b52fe50a46008837929c60584311839303f24dd4bbe40238022007e15a92928023050c4ec802306f60044513998d1422267c4f889c30bb602c400f89e50ada594c2fb89b3125a2254376899901270adca71401f933e008c008998d138602c40a189d9144e27c42ed8a1106f663c453f89cd1332159437688990be500460a189d90046004400f98f114b500460b08011018627c2008c14313b200444cf89df0536008cc2f83bb076e12c44e485d3091e1b74ccb40238286276404989eb133e277c0eb87ef1302176c49289f1331e008c4f2409382862764513985f00220eec1db89f10bb6267c4f585c106ea17dc49492250126580442886dd13861e4c252848f158a26f42d2829109dd007e0a189d90b820eec1db985f1422267c4f589df13ca663c93c837b053615b449686dd15662574ae3899913921c8439289f1134e007c0f0c2ab29c503060e881c71f0102f688481bf035a610a04ac6b91071007e0b0886c8023007c008814313b20eec1db985f0912122c98580c10b76174c36e8a27017a273404a85f51252024e912809313d503061dd83b70912251424540bd8bb6274a049c85306ea267a00fc9bd0d1a0ee41db8728803317042fb4011852a0ee400c8011076e03040f091c7234e02f4049801e817b0edc06081e1234e0ee48e380bd052a) (ReplayFast.packedGroup 6 0x276636880a308a90046008976093a70044bd549cd80225e124e4c01130c1270e00898708f4300443d049bd802261e24d9c01117b5269e00898a4933f0044bc7499980225e0a4bcc01129b125d6008979292cf0044b6e495780225f0a4a1c0112e6d23be00896f091c300449f748af80225a0a456c0112be121b6008971c903f0044b82481980225c4a268c01109a11e96008965e8eef0044b2b46f580221bd234dc0112ca91a2e00893f68cdf00449ae466380224d2a233c01108cd041600881048c6300443184025802200920abc3b102ad12ae36086c70ee2079a1fad2af0c3e11521e1d2bf001254da194c06b28c90c9631d8967262d074e0e9950c862b17042ed96ed0bea0d0cca5430386622f82180c5c10bb61e920f8c04126f9076e2e295f6839f00fc1ed41bf800206fc75882df1cf106fe16e933e830f19e40ee97f482d7019ca0040e5849e016c470406d8cfe09bc3a6405f80020d941ac823327ea1cca02bc94312f2335a029c03f263d00a60298e4300da04640b58f3900ae00a47879429030d00a60008eb30c7607140148409271204bc4a08f311142017a02bc0011d6605ac79c863b00da046402b80531c8607147a58663037e4a9c78784092712048c094893f1d5a3a5499280e528aa5a120dfc16b1e9606fc4198f3900023acc0298e43038a3b240f68a6d133e22ac20788a11df24c5ca458e94837f05ac79c806d0232014c72180011d6606fc0ed8f0f060205340e78acf25064a5c798865103e2099415684111e7e3d143a88dbe860304640008eb31c86071476481ed0d15076e31d81c5005210249c48d55064e54a20e7c14d037e05ac79c806d0232014c7218685159e461c32b8ead1df20c142078d54837f05ac79c806d0232000475980531c8607141ac83631e920bcc16e8d1d1a0a30042048411060a07b47878f310eee3ab20b5c0531c860ca4036816b1e9620b4337416b802201b402b80011d66014c72181c5005221241b185b502d620bc7a49549113e1d2c5368ec9029a19e49fb81a482d70044255806d0232014c0008849108e0d641b188ad05e634746828a5706060c147648ead0cf2461c3188f0f0c9a2a5a08cc813023219bc7a58819103e3d244568f308233204c000884706b2210c42283631e72073c4118d871e623d2440498570c2a0f0a036c06d07ea0044036814d00a60004759884906ca211c1ac836302323ce433c863102d6192c326864932a6076c7a48a971e7e3b7c11a82dd041631e208cc0531c8604640c3405f80be057a08cc0011d6618ec0298e43081201b40e28029062a361c9c4812f025225047988e95114255240af8f4905aa13e404c406d85fa000475980531c860714014835f108a0d8c7648319062e50a478793d311562284aa4812f1e923cc402f853102be524c31d8f3880af000475980531c860714014835f108a0d8c02b82fd00da06fc7648317023201d478793d311562284aa4812f1e923cc4a49805f14623ce20dfc5b106be01bcbca416b80023acc0298e43038a0d641b1864b0c9a654c7a48a9705ba2fe2036c35f06c60c64039831a80af014c721805700e6061a02bc011009e005c42485b70b6216ac76480571e9601b4787807502d6347c9998ead1e62055441d865706023ce4a568ef880db015c7a58ec900023acc0298e43038a21244228671037e22bcabd952f047e3ab40368e75049e348c7a241bf9d9219c402b8f4b00023acc0298e43038a00a44238845258604bc79881bf1e92552444f874b2af654bc756806d0a6239d4408824f0cf63d120dfc843108a20acc2b93c90cde133477c8a7b1e71015e764804f00023acc0298e43038a00a4424884526b622ac45788a111de55247a481bf00da01d473a8f0f00ae4aa44cf8f451e4207b43b2968a837f014c721818782463ab202bce4327da2a5c9e48f3080a7000475983650b620d7c1b185b5064a3b7c0df805300ca01a403580671cea09cc7648f0f1d5a0c5c12083010d363d2c2a485191985014e0008eb3064a3b7c0df835906be16ac1b185b500a6015c255818712ae20b4417831905e65b4c0ee941f1d2a1424436495780a6015c255818700023acc1928edf037e0d642d5884306c616d44568f4905e6255cb6981dd283e300c60085092679255e423835f108a0d8c18c83170cea2ef2456c001108e0d644218363115912ae0008eb3108e210c16a82dd1e9220bcc4b418780ae014c0008eb3064a3b7c0df835906be0eb4423884306c6061c25588ad8c96297cc4b44ab8cde3d2c000835906c63d2417984ab03ba3b2440c83031a0919be4238845302912ae5fa8bf7065a30020c3c05700a6000475983251dbe06fc1ac85ab06c616d44178f4905e6061ca0f92731d2a3be42849412830f00444168f4b10920d8c2da81dd27ee293c764405780a6061c02f805687874dec27c82f080bf0004759884305aa0b7416d8f491d2a20acac240579e72014c0c394571e1e19940008eb30c760c9476f81bf10860f0c02f93ab1df200dc200815f114a2284961894100ae4ca434c9313099a115c3a793d91e7d017e79c8053030e515c7878665064a3b7c7a4882300bd0f0e79c8053030e515c7878665064a3b7c409805e830f3ce402980011d660c9476f81bf06b20d7c1d683631e96361c0c3883327563be41e184ab063619bc9638f0f0eef))) (q (ReplayFast.packedGroup 6 0x1df24e9c16f13a5335e06680cb004a270cc764ccd8d760ab4189c1ef007a07a2186c313061a0d9a665c14b004a07fc33795210345332603b8c78864b071c192424d92820932663c7eb059e0c6a660c5d10f722eec37f86f310b620c41aa86a126be18c265fc155314532862f396f6991f0aa49294ad38afe2b4a644c00d0012046a316c5cf0c591f4e42387d2843b000410e41d38002074a27fc5db09fd12ee01a84ba904b101c412495386b6254a126c66104992fae0008bea98f70004a9c4c798002543a543c5c9150d319e3af926c98cb00ec9ff49e58ae62792630c39125b125862e489608fab01043ea445b83ca116a3e1c5d30f8525d61ae897493b311cc4ec473386b21cca62fc6fd2e5d3176211945a98b7000475948efae1623ba519c683146521b61cc886c937b0e644de4c0f8302303a62bd935226930ce32498da983b0dd4b884875870221d24bac36512e929162f48a5f10dd28a62f489ff86f60e5c082c10525f127de1cb963692130e1c2c88595093a230c48483472e4d008601089ff145227da121c27f0486422c120915882a3053c0a88845072e0d9a514c9a3183a0a3c4ed4a23929626d24fbc9ff136a28a413f814b029a003c00b828b053a27dc51181e694530a2c5148a44985f210cc6849ff804218ac312814d13fe0edc6178845183a1d0a4ffc9ff1369280e0428fbe93ff00841d2814b12960e044ff8a0293e70e841b3402184fe00844f94a41948a29043908a4a985f0e4c61946298bb618a2514c2a3051e28f24f9c27f120227ca4f0c9e1185e05124f9c9f3053a0a4c5144c4f8b9a182a4f0c14313c226d2626c4cb2b15278662789e09407003c00e827f189a280c61880ba989f19a45de4c4d829e052c13f8c4d14060e041194c4d829e052c1bd8233004130be4218c2e987305341bc83a91d92495261ac39b30a9302e254877c95931784af749c584761dbc1194415810a10524dfc82b05ed252e4a589e0935f1794b7b49a98bca58ba4a5c9e7029a26fc4ed82a3138a2754564893311160cacc2789af066a27b44a589a8938b279c4df89db05460dbc0a68bbd138a486c4f6894b065626ba564c5c1181526fe4f389bf0d760cf44ca49bf874a0514007801715a2023c0488ac9134659e4159899b03ea09fc2c2883b0f26179c9c596f7137d302e90a89c48aaf49fc2ab4bfd8ada594a54fcfc521f204748684a898ba65efa543c5e30ae6182a4f8c56513e129f6253877c94bb21141d19254946b42647f3820f214924065fe9679004205340a78151146a2a1c5448a7d0d7a0cc452e8a9f21b604dc4804a9f8042302a543ca3517fa64e4b3c81a9004205340a5832b067e2a7c35e843d086a10a421d8a0322d644c49e98d03115644848bb9161250a154cb684a35b272003c00b9420944314c42c64a03946a2a1c14d8a288a9f05340a5854f222500861ca802084871c7c1dc8245048641a2316c4a52e8d00860108359075900860a7815100420dec1b34249885e10e4283402193360084124814b0c5a2884812862d8296083c10691128493003c00e80b880434954124862d132a0084c9c462d8526266a010c00f002e023cb3c862d04920ddc0a58021224208244cd40218352003c00e80b90c56187400b80210296024407e83fd0d7a10f421a8715205e402c82688e71fe518b600780172cf210ec04842498c56189430e800f002e464438a993f0c5a1dac23b84a5255e02440a6814b03d63dec1248a028c5b464461a9939029a052c3168994986b30d40078017011d30d6315861d0e2a003c00b8a23944659e2619c14f02a20de41b34c318e220e04cb14c2f872a0dec92a4c1d86f2003c0a7814b003a0ad4b5f9962946b0a5c1518a3498172a1c51e828f0c56189400b801d019e1d1c54080c920e530064f386e913352ef60a18bbc97fb0534007801702965f84b3c4bdb89525daa26ac14d02a213525dec9a9066a26d256dc6bf106d2b5e2e485810c152b56251860a95a712a43054ad1829a052cbeb81ed13292b3e19389a91597003c010815102960bcc17887c101fd27fe15489fe95930ab435e9678958f0d4c18b49e1867e2782562c6f3158a21c42d285af250e0d5c36d4ac586a60d7494385a90db5293e4a192e48fff1ffc5274abf831e4b6255ed06f32f23d6c06b8fda957302c458a448f896212cc216848e956b09e445782729563037c44c85f68dc321f4c9b86e1155b20947d14a9d8c6227ec339843e953709e4c41899e9533004c00480ba952f1774548c3e5093d2a160948123212d29ee93f960694eb192c9464a719132037a536c5590be90416082886e94c3175c4f84a5f8ffe1fe43184a5baffe003498f4a5786de57741d34a538bb616f444195ea8f5707e413992530f5608ca282c5052d0e1402528c41b106d293e2f4886a948717342f1860b17761ee491589612b7e0124b5c4a3786fe216a518c5e50b9a21bc0828870843b08741168366945b216c2d2886f24aa2382515c22906f60b02513c61f058e188430a886c944b0e04b46870d250e1bec31841058cf64a1c367810494371fc4b7c4a1180661a64a3c894101ee53ea504c071256527ee367867d0c6127e6245938522411d562c2875493e316f42fa49eb8d761dea3e9c36310860d6400082f10fa527962f1946a85db010c11582ed2c75277e40694b7100d) (q (ReplayFast.packedGroup 6 0x25542f389e30af616044dd841313d2168c1d189d111e6271a2d1c955137602144e5883f075e0ed41d883b30b8a27444f785df08c6168c486888509be047c28e441392aa26ec2f397b31d5e0d4c47789d113de271c2ef8412932f472ca448fbe89bb244422f85e709ba5bdc55744dd8bce117c4aa96f7151e265c55584dd0ace2aa425f96650656299a26ec45f12aa2a3c04284dc933b290c3dc8504932f117c2f396f712aa2a3c042855d09bb0ebc1d884dc922327741958d1312222adc55d8a1b14d124462f3895512222a845398ad9073623cc9848acc9223179c4aa89ef074628fc50d8a6b14c623ce2ee8413876a0ec41d9855d082623cc4b5890f09365f8c28e48f587e64acc30a800907b911861ee896088bf118422f885d066a26aa26ecfc5236a52648e84463875e0ec478684dd1ded118622f8d0712aa118423189bb0aba274425f8d0e89bb5264720446392aa118c19f8aa088c715bc4f144619a2a117c4f485e70b92260c683845712aa0ebc1d891b523a2182c96283c329324a9cbeb8997133a0acc0f5445f9222341c231845712aa0ebc1da83b3139627742e189bb010a104c47a88fb1216117c23084dd09be1b74058879301e603dc4ce89ab2dce315c04b8fa6922325544e58567137516462c889109a2b118c4ee4413875e0ec42094d0792aa0ebc1d88609137646b48e5808529323efa231c955075e341c2e689bb0546021468989ef10ea267437580b108c5344e1c48907138d30e61d089b292ab255425489dd138e25542518c3915a6344c4e089ef0b9a255425183af076221d44ce80bf016240f420b90309a27255425189c11872341e4f4836f0b8e3452569c389120d25565698d0712aa27a2683c5851a0d33061da83b10bbe1f6cc2995c895a733042a585850afe30e44e58ad313c5335e16397809983335c6604907ab96241c62d4cc1998230e44e58d130bc6182c2d38d0facca343a68ac3af07661b9caeb96129a272744688c55323d1343e19589b0998330e468789e3150e33044e54d0f8bce278ca1b8c3913a2272c2a88ad29a0f30e419f89e299af1724a5c4cc18ad22b4a647c79310a61b74b904c5b8bc20ec41d98721093130e60a189b698631c84ad34c01b2ea593a1d5c2a307552b562e58ad4977b2704c3989ca95a70ebc1da879d0b8a4cecb714ad18f2661d2567c5eb2b7d13961bb934e89c7138c2c984e495972c9ca414a9d92020502545c5f911321bb2540cfc70372455253cc1f906aa0b3411a8c8f0086009253bca450b2a26e2537c379177116461d983b51199146e2c985910fb6146a52fc6f90381260635c84a50891076e2b295eb03b626042cc892513e12976193832b1a25217e2e6885e949f0104be680fe94970a9486d4a4987220aacb7d9635031e0d843eb987b04e929161c7872d25dd29062df91ae94770db497f4a3383ea0a0cb3f4a31850607d4b99970f183904161cb837b0ba60412514c1ff0155289e0968f62944b06b40dc8f7c944707148834a1f83f209f246cc8d9124a176c00c43ab8dce0eaa50cd25b2b95285659a80f716e90b8617097d302bd27fe0ef94f88f43194436881c0801f003c3d049fb801e335a4f6c00f19810416007810493cf003c4ff49e1801e28a24edc00f148927560078a4e9393003c4fd49c3801e297a4dec00f153926d60078a249367003c51849a7801e289a4a4c00f129112160078484933f003ccb4499b801e5d424cac00f139125ce00789c292cf003c5194957801e26f24a5c00f1365250e00789a69203003c4cf48ef801e259a470c00f12ad22b6007894290db003c477481f801e238240cc00f11591e96007886c8eef003c40f4745801e2062268c00f09a11bd600787a48d37003c3bb468b801e1bd2318c00f0d3518ae007868a87cf003c1f3454f801e25ca233c00f08cd07060078630804b003c012414b83823e42010c1b51f01003e010814b001e153a0a7c12102563dc20a5c14b001e2654949890082970514007814b029e265448089e7070208cc618980c8c4b178c94e461d871e48da26ac1ad22a90eae2e38a56857b3d5c1078fc8801f252c007401d8bc615ecb7b400f803a003c15789b4801f276c00e839f13c218ac30e800f07560a9c92a871518023cfa0c1c5db0fdd003ec93800e82a317040a6c6e9244d0466c839480802f1e7c896400f84222784511801d0c4a1874007801707560aac047899b0d862b4200ec4d533a6007426a82b107560ea41d289d502a20af461c87450b8204645258a1f030629e208cc14d001e005c0a589ed24aa023c56781190f4e28524f6ca3b077629ba0a8c9ed02a11d1615e801d13c22a2c5248a77056230e40c18a1882a305141d58150857b13541d58a5d057913564f68144857b18ac31289d50e8a00741d483ab09aa30e409b9255057a3d141278a40947b04dc18b49ed93c2279e0a18a2293ab00744a582b51369268e2e48ad293372b2c5de42bd9cea495200ec94b003a26d40a189d4803b0af400e89a2857b27844f3401d829a00741d483ab02a249544f6899b1d92316c2ed81ad132a1fbc15b89da803b252c00b801d057a033c5408a3d0192030c3b49082929727844a54a8d8b82485251eca8d150218ac3128017003a28f43a680cf019257b267dc39f185d059e0b395cc8f430dec3d04cdf8ba6217a66ec77b0d9e) (ReplayFast.packedGroup 6 0x11ee254847a983b0a0c0fa8c1c9a1f0e7c384837d03f20aa4b8586372ed21ccc05b87772f462a6a434c5cb094616144344aa3810a038247cc6e70b8e57fc47c88fd244625fc55195ca909f1ae43aa884f0ee5341e21f86812e9d336e3048fc499a318248da4cc18e4a03249bf4981879a160c4c04c8f866a34ba550c3351a6928ee39588610cda1262441c297147506f60a28bad176606f444188bd2dde2ebc5ca85d90fde2c2a0a8c37502a1220e0de8bb311062a82554c5d90fdd2a865508acd054e07e41bc85c1072a2ed45ca8baf167a176c390921506e63104b5a8a0d124e2e1c36e8b532446494c5529257016a02dc1b387d712e60b34554831c95432a845854883837a2ecc1578c8f176a176cc368882991f2ed42e085db0bee24a49128613167a0dcc42986dd055e323c38f87750d762912647cb3d0bb617dc4939223141a21845a987d70426291619c8aee8dc31cecba741bd976629140de86e1191d328e225849c991f17045d88a8f0ecf49fccc746e1837a1b843b34c5b879a1634cb74767964a2ec45d7998f125224b4912889512ba075c5858b95051e1c94064875b112e037c3448aef00f62b02370c1bd0dc22ec419d8b3c8dc355e42f692f90e7206f41ca837713be271c1b083772af224442f692f90e6a211412994cd040a520400580a90fc20adc3b187670ed26204bac989925ba13ac9c084450dc236a466d8dab1462328a4efd76913bd2ef654680c9124e22ec12a41bd81862ef40de8bae97d35ea4c8498c705a506f638f8b25051e2e542ec8a8d01921fbc493892d161622ec44a895d3186095406f875b037a2bba5dec3952e562ef45f44c57887261625f4cb53064e2cf25dec37717722d4c1978aee948b29145d948838b822ec4547856d11052a3e5478bb095b30dcc6204ad387762c92550caa10bb62ed2522c5c1164a2ed45228b94959b0a9cc364abb81c2091406d4ab7856a61aa557cc8f10a12aae14b8cd09553066c0124aa18fde2eba547c92f167929ee2b685c113c529e653c8c7105262fa253cc283050e2f62539c81914f129ae39695ac94c71fb41de4a51870226ca521c6bb0cd2063c0f482d9199a52cc37f817e93df5c6c178870f274127a61c4828d243257924f3c5812ded27460fc98bb21b61c7c06295ba81d703ac4e849e3910624ba4eeca7b2b3d275e07582a71242254c4e8c0730235272e33d884327c25a9423a96e9058e622a4e3c2b5308d2706390923091b32364c2749bb856a538a4dcc36f051a4bea488c681122126de32b83d893631f04c3a49ab8d5e1df24d2c6ff333d25c63e0898692234a741fd80712901241e4ca88330d5a09640e047f18fe258342d6886b272a4e4c39c87350d3639f40e0486b859e5a42432c84330c65ba41bf87bb0b4e169437f86f3145a207c1ad879110d61ce434d47ff977615dc4f686ff0de616463f987e9038114760ff89728a370f5c07e44638e6a2b12209d73d097e17b42319480875f104c1d789d68937242452b43b38bd61bd40a043af875e15b42ac89e313a20ecc51f89ee8767271c1d7855913a215b44f1854b0aca272c25f966513620e342f585db0ad626ec20983b31372241c4d289dd0a36249c911896b10ca219c24d87d70e3e031429f8145055e49d4be0451b875e15944e5855913a212fc2b689e30ad626ec2a58a8d148227a43dc8bbc89bf1ce43ff44a1938617a425f83a30dea5cf40a08463b15215242ba9574876b176449e43b18746200cbef43af938e104c4eb83af0b8227a42df89c1076a0ec44db998d13ba128462d43b18826275c1d785c113d216f44e585bf13820ed456989dd0e0a6644c0989e3066e26aa1d7c3af0762137c7868ef71e5a10644dd808508c5137e20989d7076a176c4b843b5876a27ba250c9030bf10ed620989d70bf2249c4b583b5290203144e3849b87620ecc2ec849a876b0ed44e883b12af214c429e91d0876b128426f85d70a3a041c08589cb13620e6c53589b70a3627a441f85c11222278cb9589ef076a1f5ca9f89e706e626aa1dac5d7076a0ec4c8a8591110a0d3cb1649e78b8217d42e0883f075e0ed41d883b3124e24a4496891b244a23dc428879313ce645c4dd49e7875e0ec42c18eff14a23b9a488c51b13d217042eb83b5076217d42ab89271356243c52184fc8a371744c7889e30a3627bc2f689e68a370ec4488851b110a24ac5314a6b88265faa2abc5c10aae24ba28ec4df07620ed42eb851d110a24ac2fc4a698ba2279a531c5c114c5299e2f6810494c727a4c78998f13c5137e20989d68943104c4eb84a10bbe13342868413075e0ec42de8a6314ce3b9c7708587084e137c7144a678942298c2de85df099a143420983b114d2161c77f8a6709be38ca534c4a114c616f42ef83b114d2137e2fa83af076a0ec44938929121e242c28e811d09bd29a65348eff086638b2534c419083a38ca533c06b32e6151a531c5bd0bbe25c642083b507665382250c413076a0ec41d989d713de175c4b88a610fae249cb9e896b121e1c7c28e81072902031425089c694871f5cc8a4971876a0ec4c8a928114c12446488834f198116461da83b10b21255615387a8922321041da83b10766177c3ed89708827050c20989b691e7113c0e045a39aca1b02209c33f082513763e3924a88bf1eb43bb441388be270426e854b1222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36b68f8875123e936ae0f182369b53431c0948fbe9b4f3f146d0c0d120a1323664680b5004927ce42281f913e536763fc88451b3a0b4cbd489c29b3f34d487c4d9d8c2a186430b82d326353666220843f0d7e31926c6c5452e7a55d4a404d7b8daa6322682cd0514ba35ec6a54d87ad4a21c26c2c2a3051633ba682ca5d1a0936060b182b3243d341619f83351a0935fe9d78d6e9af70cec67c4d7787461bdc38189da985330a41988c0694bb0cc452e4d7386c25c626b7c2c7064135b638786fd038132366468024950307e41528232911f223c5404d6ba302034c8244d69af5e15026b2c4892bbe12326acca710bf1355e3ce84e09aab1764add4d53a10647e48e592a9229d354640c823a9a9f431c08f90f694b3025c02640578e92015c8fc42e580020b92378d6430de229648cc4d4d8d4e1acc0e04d378ad615946db4d35823e434254ec39f153934ce262854283b703dc0ed4d318bf22264070450b84c6142a697d1e921ee04947df4d2d87ea16e2692d91b131d347eb318c5e996b12fc4ca8591191f0f54cde4c8d8cde51fa640c7231b8931c609190f6984704748634c05859a0c5a5fdc01b098e562a5efd0f702463efa5cac56d0aca37da5b3c56d0aca3782532c06b29e9272e0fc82a9046523166028bdf14ee2fea439d5d32c4e21ca44bc5c10bb21c942f89993112d21d611982370c92561a0a5c14b22151b9603f86e503e60ad446246e580fe07cc1bd89cb054e538c372887500fe5b845ca49cb8bde21d403f96e116cd21d603f85ef0dca21d42e88a430b125b842f78a648dcb01fc0f9839514ae272c2f7807f2dc233a40f986e518e20a9cba449cbae5607cc1cb807f06f6210c68e85ed2af2030c9828d2513961b5c5f44bd98fae084a5cacce917622d4c5fe8bb496cf33a43724aab81ee4342081c0150012040a52bc2b1142d290ec8c8de91bf526e63bb877883e701fc0a281f31486295cbd9837f13722d9a52bc4a70b9a179c30595b50e0a215cbd9835310863abccc885850f5a20bc3be87730eee0ae452b997505da50049f481ed0282198c227939e94af1234245844f0a524eac33181ec948701fc0a281f314ae56d46118bd9155609fc5b38297067e32d43348a4319020c8c6464a57828a07cc5b3807f2b6a02fc52b87952091295e03f95b50b9a2e5403f837f250e1dbc52b4b95866a2cf2550d0472052136c7f6493589460f342bf844083e724d40f98b66926b2d9c03f81450cd2323c03f814516ce24d43348d1f172a2a8249ac14500fe24d45b34b958546486c5ca4935943619a449a4af187022bc2695c8952e0d348666891ac958b03ac139473d8e7a2b14b1785a52dbe1fb43f38d211a4f1a6c73e4c7998f209da692c70d103d348640f92ea9a3f0dac59e4d1d8e1a030cabc87e71295085605886eb0429345e39293869a031e2c676c0ed099533a62df8b8699c364642c4918c996701ecbb74c978bb2032439295ba98470a741498c9697b32f6414b8c22975b1a0c4084aab95562eb262cccb317b20a6c62c4cb385420a4c6594cc3997e207a638cbaf05422bba5d9d27f24292eb6638828b192d2b4e30c9474959316e43c784ca951f11acc0546298dce18a252bc0bf0f2a4092517ca2f242928c62e085f724fe5802465cbb1328e2ed22d0c5a11195273e15998cc891f123c246488f83a26242372cbaf0dca2ed2427cdd51ba61f746ae4795970e02c458546e595a62eb203fc07f176507de251857f2e4101fe0de89cf00fe345c2f381f7161628c446988d511ae488c9128895176a0e243ca86e5111e1f5c0f9871f094e0a5c1b789e7109e2e845bb85c5010a295c0708fbf2302083c04b81df224128c614b984f1769273e03f8d1f1a2d26e619f83351a6124d619a832b1a01223e5da893517291e565d78bb52a9e2e52372cbb515922e521d7c84725bd07de4dc81f280ff01fc68b81f306560cd45a988e1167907ce19f8bb080ff345c03f8b2503ee030c38f828b070e5ce446988bb172a5c8c585407f875e345c0de807f164a07cc0fbd73911a6488c0fb46df800e227a0fbcbb52b562e520f9c28b070e5ce446988d511ae22ec91288950bce2e54064969516ee21a44d181f30b8a2e8203fc3af1a2e06f41b7807f19d23384151921b19da330c68e407f840e01fa059c8ad2af101fe145838708ae0dbc5ca89cf175e486c06487250c1e2ed4484922711a6235c91086df0dca22ec44a895d04aa095c06f80dd0eb607dc042807f0cce02cc5bb888f10d221dc3ca8bb09373286c1958b52875f06f468b8a31137104ce1d781328f2f0ebc3cb46e3875e1b8a003c3af000d23961d788e490ef0ebc43b4879875e21e2518ca8f170e2c945858a311729347e5c389831615347619f8cea9987286c1958cc2981707ec4b94a8f981634745928b870516171cb9c88d311aa22ec91281f3172a27d45da41f3874655e4061871f0e722e5454780c906fa07cc4ef4c0b970e347459285c705165ce452b88d70dba22545ca9735010602145778b770d760acc60549b99372345a68ec3871649345606487251a2926e61b789b9175e2c945c38bb5054657a24dcc0c30e3e2ebc59289b9170d345e68b8b669a3765d4a004d198b0a4de24ddc3791375345e0a181bc986356ec61889050686634a68ac6e7051e4bec3ac8347068648b2689c39f0281) (ReplayFast.packedGroup 6 0xccc539845b08ca44820cfd4f913de31a2037c057324e0ad471781ad2dc2021c2f58395001a067c5db8be7026e226411293f92a6a4ebcb0d862f00de30445f596170cde068c2a286150aea50e4c9d84e91449089644787a709f610b421b8225044635a244cc0c5179a585c623856d0bf224a49128df3118a65642ea8898979b09fc38f92e304f621144378617089e4b346298af3251a17e46ac892d12ba2bd43ad8123104644021dcc13718e1067e1ca85eb056a5b841bc8b2702820454646819f016e28e41dc96171132223c3d384fb086e000410b816f17992266ca08c470662306460983bb17c10ee6971827b17da07f437e8df080af649c15a83a90bde12cc0438e2f0d9247c40d69927012e3efc44c91e90bd6163c25f85cf1a3e09ecb0b808500ad090e12183b897e71c2493e4bef924e488c92b4bed90de367443848e7811a0f4422148e3b25247a2222c8e31f890c0e2b68bc6847736bc2a241adb24e0de4bf9823b324e0ea41588303012e512c15a85ef096217ac59381412e9a019c63293ff29f200fc89083fd229e431c8d68445035a239c21391e88607649c15a85ef09620c0c5f3c13717bd0c0e18186890476649c1d498ff0bde0ad425882b104fe021c2f58b27028204540cf90831f7e47e48a7824f03722fb45f38be117e649745f743038476649c1d485ef056a12c404382b10bd6030c5938141022a067c841888f23f2453c623824f060535ce0608fc68477649c1bc97f30476649c717944b072a17ac5db98c706f217bc15a8749096209ec984886f0d9e5ea46ce813726c235ccc584e2faf92649a439c6b10381070e0e1887287d719c41f5423b847638b6949992693b70e5c4ed452ba4be19ec2954e2b8ada15946e64873a26206c48bc453d87220eba11dce2b324e0ad4158808706f217bc3a484b1108a17a41cb930910de21cc13d84910c2e1b54a5e990905620de40a08367022a14c429e823b044651c410d8447325647a211dc0ab13a608ea715d927056a0d740fe827b8e925a9413d4a738f4e4e6c1994465a29e47a48fd84652359066e0cd8a7306cd24c60fc893103221ddcc288c8c9bb715b46ed4295854e07e41bc82949c5309bc18e4e23825a3d92539c2cf033a29ca710c19b124120f6422883c98a715b42b28c529c3f0fb433a85449c3b16949df4c69a81a53e417b4c47988e31a453b8bee986f30dc57a4e0b814e58fa365c6190d95380659397dd076537ceb128af6839b07340e88f96986f0cc419d8bf4913307442088827186d036e2fc889901b510562b584149b5f13144044d9982c625149244503897e140c6cc80909aa7354c5954503807e00ec2814d9980ce01acadf4d6b8206503a6a9cb2d125e2c5a673c7fd038132fe0d38540979b6424700853e944b2cac5df83bb178d280e0f58bcd2545021ec9388bd010d0a564a68daf0469021ec938379052a021c2be992713ee0de4bf982b10bde12cc04b8a0300ad021ec938379010e5fca006c01b001a631c1d941b5836a65523c4c7891075288e6b590829153169c2d284588f1310fc21484468ea3382c5128a2289ab1fcc0aa86c4885300fccbe433389aa06ec0e3910a843744840e381ad2291021e0439927072a17ac15a82b113ee0de42f78749043612fc65f86a70ea212c4199944b085210d40a0853f1b3252ec2834751b0ea317c4ca43338bde387210dd927056a27dc3a4808707fa0e542f582b10436512c0a0811529f20ccc970842908764484222d14f035a354a199c21b324e0e5415885eb2896050408a94f928e260acc4a82b513ee1d2404383fd102617bc41c94250fee1fcc9b6853d088a12c462f8d6d03825c6c3198749066644a43a887890aca454c0dd91fe8f13377c6f98a7719cd0cce462833321a6427c45490b8888b4ffc29e92d28437649c15a89f70e92021c1ca85eb06f217bc22286b31c3e317c6a68591108e639441a83ef08364afc3c48367278a086c2454e1f8bde649c15a8e1d89623efc09791e8888b17ac41c883b284a1fcc70e8d6d18be07042a78659088a0fbc29e936b028138762f584b10892111c32b83e10a7a2edc0a0475189aa06ec3a8915889ab13548934087b24e0ac404b83950bd60ad44fb8379010e12fc65f802f315237feaa6853e997f12fcb3285eb107220ec3f98cbf132a1f0442481fd1bfe631cc8440878bde12cc04b8fbf23d2015c04390849c37214c70cc3731681289e851812f144d385e30a94ce9c2b3e640938f709c2755042a24e1186c207ecc9e4e0f95325002706c065268d035e3bd8cdd0e990356be280d51ebe035c7f040d5af8a03540698f569c1728947c5411da1763edc08e90ea9c13164441c41b5a29e06d47df4e018b6a62fc1b34dff8b2263e4bd449cf8d62273a6fec41108163e926fdc4bf0aee53126f7cd451a820f0469f49638f7637bc4b14df9887e00fc2234c798bd258ba31bc2a903f20df431b82352f3a1dd454c816f18f137de3bd87790d4220626f8c37d248137bec4993109bd71efc356883a9bd303e4c434c8f8f92323a6f0c2a305160a745f64d639bc63784aca8d629b9f0a2c5944dc5974a57945914dc1979213bc5964dbf8f3a48826ddd2172e7136e6b108a9c9b6f12fc2bb96649b6b16f45b24cb58aee62a42bb87f3196936364018d8c99f707e467d4db3abd62dfa6d7c04326c1)) (q (ReplayFast.packedGroup 6 0x1be0cf99270bde01bc25882b5034627dc6ec87491b921c948fc41a3b24e067c0378c6d056a2e0c2ec85f7124e24b445d896b112a257406481a305062e445c5872526124e1c1c58b4c834703242ec85eb0bde015c6548cad195632bc14787252d2a1d6c9848a690ada356424f8b710d121a4c92c807b07c62f540d181ec98db067c037805717062c146608b8a856b0e3c15a92ee80df067cc93859b00de27dc5c849db8bb21d761ba89dc80df649c0cf859b0bd6015c3ae85d901924854496889513b60a0c558969517222dc403d808325f201bc98492590d5e2ba415b81ee93b732ac6579309112f0cc4645475d9b92371c98483311ab5166e0cf8a7717050a261448896856b1cb4640424fb1e26522122cdc717fa356a0cfc19f0b7e649c122824f056a02c42cd8cf105361bac3ae8cf313ee33dcccb8ce48ebb663c49488fb2cb233922cdc5bf0b350ad6127805715f5093e122819f324e31b415a824e8bd3015c58a424fb24e067c122875d2c4631b402b8719017e093c2b68bc4849f02c414196230bf2592449680c512ba2f245e085e9072e520459389db0dd65d7412790168ebb015c589875d18e315b4588475d8bf224a4496922512ba2c44587828f0dce1d74411932a98db015c2df83bb161e588c5e047318bf224a49129601165909160cf824500ae2c8457d958f16590916122819f0e62649c15ac9f700ae2c54b118bc8848b16fc1c792ef324e290453b8057072a02fc63889a5018a09141278b27204a406415b82b498d32c4c5848a5315f930765898a6ba44a2c44b128afc93df16fc588965315fd1cc602b9927017e17ac60e873125f24c2438f925913de31b463449ef8bf247a48a9892718fa25a44b585d9089a27bc24e4731983a015c05f873114d631b60648c528e63015c2fc8731018a31b4638473180ae31f42fc8927244656ac55c873098fb26948284c1d8bd6649c1ca80570a9617e4493896b183a4be4437871f0a6252040628d5518e130762a585f900ae067c60e8c6d925a2254493922318d931c64968895134a03741418b06983b24a445a8b07183a2e72636d5ab179a2c52634cc5314d61764b7f92f918cb249c38f8c6494d7314c535830298cb25ac6aa4c538ada2e6a61bcad9162d1bbeb008b9b2c4a31f2376cbc506762d122a7c54f08a905d63e480fb02e909ee2df8d52833f649c62986ed186e152c13d86ef31e234dc632838f0b7e67243eb8c6900ae0dec1ca8bb9210a025c0cf4c698f7620d20cfc39506f663cc3d388392cde067a61bc27b0dde015c2f780bf186e2ae42569048986f1bbc2f78c3700ae02fc2fc8927244656ac25689a5209130de37785ef00ae12b461b4c658ad6159466c4c37817e30dc8244c5384f6015c3bf4c4b81f203ec0124c47997e14fa5f9c6a30ef52e562b28de28ddf649c376857d31e2204c13d85bf00ae02fc3bf86b90dde02645ca85db0bee249c494892d244625ac47d889517e62c8461b8afb089a4c3c82890531fee5c1c51d83c897e716fc2be838f33921f5c04a4b95817e2ae4ca690508ddb015c13d992706f616fc05f877f17e62e542ed85f7124e24b49118895188e30dc57d86ed16562b7caca82b729c62c62623c5bf0bb617dc4968895124e488c02b80bf2b5626945838283204a038415b808315d52e5655c8b2f06f65fcc13f82b70ee21dbc829961d0ba22e54698964903a203246254bf3a0922ae45f98c3781622bea5f9c5bf0bb617dc49392232b5626960588b068eff02fc2df85ef0e9212c48fc90490efe176c2fb89a516421c84594477f8efe2cba4d2c927244616fcad583bb17311dfe3bf80b119751dfe39286d98e462e7a2a7c6d906cd10a65cc8b290e5a2f0a13dd9270bd229a44fb85ef00ae2f9c1cb800d017e17a443787f925f219ec984837b108609ec39a8c1100de1a6cc7c89a506ce153cba194810a624144900845d236909ee2f4839710de4be433d8a6926120dec421827b09624f8436b91e9333e47d41b3853101ce1dfc21498b0826b2e3c5c88135171929ae1c78a6a842b0a6c10a489990062262530c2b317e5135626a86c885d7045c6c642e585d60b92272c54d14c10e461c884e48d3b0db434e453b8aa614ea372c0570dc921ae3f5886a98331074a4c4abf80ca501a525c1f9149529d64148a74934f0e6455f46438732269a25dc6430975284631c8a10937b1b3c4de42998a9a0a62436c2ad10d92a6e1cf8a9a836f102c0db4c1188c60dfc41886310b4e216437f869b13865e325f6c36f171d20c61bf863110b51bbe3dd98212dd220c43f9869a8b3728c4b0086ef0b3656225f5cb6d16de176c5808a3116c12f9e2b2856d174d0a061c382812fd12f360588283307529ce0529923019d28961bf87c510b127be120918c93b71bac1428758918b0cfc65548999132334c14d8c6c91330a3c1418c9a88a760843df81c08407114c101480385460a2c14b8c72833707e40cd417d82fa6192317c5e91c4a200c7144413822e200c20944e98cee14fa232c395156d10b6bfc8c68856b586c0cf41c383864482112c03f07c106b62f598e4834712c4cb3419f964e609c7004087a58a5bf411a4057b24e22f402b406f8e6a276a02bce2d00de015c1fe99271c5e06b4b70808706f217ac1ca944b164e0504ba6811528e231949ff94f931120f440cf871d186e) (q (ReplayFast.packedGroup 6 0x2a2cc5a8af68cdf0abca7183690c2616fc2ed85ef14620c0463486dd0be21c7c39d873710c21f5c48345f1855e32b228ac2af0bb615642df85f5124e488c1ca851506ee17c45898bc501622a2c49d8af70e3e590452445f1858e57cc2df85db0bea249c9118a3116221f6cccd893b062a2c2438f87932bc6624c07c89012cb6009228ac5db0ab216fc2fa8929183a24f437642958ab20a542df85db0bea249c91195ab173a588c58342958bb62bec49e8b2c842f29042ed85590b7e17c449392232b2e25ac4948217003e0a54337851516ad19be15397b6852b290400f85db0ab216fc2f889272446565c3148a41003e085c2ed85590b7e17c4493896b244624a414a83bb09322c8214ac5db0ab217c4493922306f20e545948a0f324a2efc3eb98f114ae2bcc19c8b41058e27b210bca410bb615642df85f1124e488cacb801f042e19bc5ad85db0b7e17c449392232b2e25ac4948b570dce2b3414a466f8b7e18a65ab83bb1631085ec188216852b48942ed85bf1c36126456c8b388473255415381f906f20e54552894d052a08d41b38a993096292c02194f913ae03f425898b0842f290400f85db0ab216fc2f88927244618a410b82391b822f0210bc92b11360de41ca82c7060e5ea43a2871309e6041c089810d0cde0ac410b80f30262020c56f83bb15e5085e163830706f20bd44b882f10fa6085ca0b466f8e66505c708973f0cdd08e62ed85bf047230dc59442398bb615642f8892d112a24a4912892724460de41ca838f077664944338b411c32386c3eb853b10a21b746e2879306722bcc53c82b104722dec0568085157529e62c18ada8c53176c2ac85bf0be2249c9118a790776283c3148e0294f30de4595983514f118a63148a0f177d29fe3c995c314f30d0456f4239847208dc1b081fb02ca25cc18d4a41872a01bc2f786e5017e1e5482484b1148224b444a86e500fe0dec53f8cfd01c22fac53c4cfd81062bba466c7bb060e624c3a289732a7d14565a784999082113439092572b96126428a834f119932aeacb8b192b562d3a63ccb5b14622bfa4f6c96309e5225e5dd89ed0dfe1bcc3a247ff90720c6c18c86bb0d425e6a15ac335056912b604182931ab101be0379926876b4ae407e42b5865633f20cfd22503ad01be15a89f7076a2e4415a806f076a067c2ed824f0bee249c9118057160a1fbc5c78b830a1662745a6419f833e0ed45c542b580de0ed40cf84ad1716015c2f782b509624c243ff829b171a0d0457482ab23011ffe44b8caa895b01bc1da85db171a663c4939223068256545748cf71699067e0cf806f076a31e45c882af0ffe015c65d83930bb617dc4949225160a2d34506871f095a285c5c744ad8ffe17bc1ba88530dba12b20cfc06f18f2067c15ac3b51721067e03782af076a0ad41bd819f329234dc3d4809319b32cdc19c8ae8856b176c03782af076a13c415a87a91a6d0ad666c8929244a2e3415a8b8e9a6f2e345fe8b4c99b317dc2fc85c11bb5142e59381170a165eda256c775095a1de21dac3b500de58e466c4d2b81a61d62317cb27026e18ba66cc5ef2fd617bc1da8cd90962015c05f8d2b018a41240588c658b7e2c04583921518ca008a695c05719b217bc25883b50bd60514a408cbf14d2347eabc853117ce47a265fc0bf0bde12c438c8cf1197d33661da8c7900dd188e1958afe876b662c1da44b5822e188a1daccd9076a17bc68f81450162015c05f806f0bde0dec69b98f126ea412425a857d20a21594ca68a41125a34ac5764d378162015c05f8d37178e2f0c2b6829b15162be415590249a6f02c42df8a41124e24a4496922311f62254b838d370dd60a6cb2c80dd018a2c9c5cd8bfd169d34de2ed8bbf15e62ff467b8b569a3f33642f7814506f601bc9ba80571086166c56e8cf3065e2bfa67bc117149133ce5938117072209a42ea4cf181622f5482a4cd9876a17bc02b80bf19b23396058988e99b3015c05f85ef0e3212c465fd1f520924ad43738b12876b01bc1cf83b50bde05145f5c2af142d17a65fe8ae2876b015c1da85bf00de2fac30985e9197e24a45fd85f6997f4894b008b4513df0c9c5ad45e980de27bc2f48613055e015c2df85ef0bb617dc494922515fe2c4c57e8a0d06e61c7c42986dd195b1de408084ad8d7212b24f7c05713de2fee2ec85db173d27be2df89ef14622f145ad8bfd179127be58a8c7113dd0ed665683b4833f210c2f585d1033e58743798bfa995b17bc0a2837b00de0abca7143b58bde051403782af1976045c02b8cad178e15b41da4cad8b7e176c2fb8927125224b49118cad112a28c4b838a4915ed32eea7183552f0132be1a08adc995b0abc02b87a9183932a61958b58991b0ab439d987c991750346de4c8181622bfa5f9c73b17e531f60c7947d21b5066e000819a9147228c19c939091ff2f0c56c8b46850b1c941428150917323fc45c960498db604401248ff8b7e249447f960a876b2f245cf83b5162921862ed921d10c1284681a8fef20124054825902b0ce210040d88a1097ab1bacace49e1813243422cdcadd06722bf20cfc37b108617ac1ca84bf10ba1744943885b0b721bcc22a80a701522c9cab2406f833e01bc58f424f849e13c2037c59b324e067c03785bb09e227845c847ff89e21ffcca448a7914e075a15ad625166d068e3eb811709f9) (ReplayFast.packedGroup 6 0x1fc5c78011069224a491289272446176c5c584ef03ae17c411c8b0511c22c7a11cd22500222e2c0eb806f0bde2c1458f82390dba2cdc1b996b48be323fc5828acd163d13ce1c488d931d21d4cabe4295ab2e042c14a42bd8ada278a09ac011057a04d4278994910ba133e19a8b36826b0af4008806f026a2e1c5c88559128e1f6c3f18b8d169a0cd459b8281af8e133a09acbed170e04d45c88b8f0ab20d244a383010d1a24a449987e30dba09fc912888b067a0cd45a6885115d22cdc3c984bd2dca2c7c1408b04857b004415e84f132922d84c78885d120d0af64aa801100de17bc15e85f12f8e13cc5b045f196c20e541bd8bb919b10af642c895500220af45b083491252489449392230ab20e541bb8613156e2e445c78b1f160a565cc929989169a1f5c3c982c709fa3184419989318f60bca15ec859069224a49128927244625542ac80110bde2d845c88b8f166e565c5298373169a2e14180885113761b743c98b05057a1f5cc9289ad163e1c7c2f842bd817e20d441985830d763dcc5b88097010a0af47c04955802221644838b610692249c911801117222e34acb8a0f169a2c7c15787a8927b0b940ff8024920f2e3419d8b3691ff2e345c78557166d21660378011170d21366ef8d670e63042c92146ef921e5baa2dfc0c30e6a5bbcabc83a3108a1e143c68a0b06ce0814ba186ee8a2b350c1f28d3e89e70e541bd8bb931e21eecb74986330d648bc3b6876f0b4a0b241658833107610b434d85870d02110caaf934d05ed133e1bf87bb2dd20b1c37f86f3245e1d1426744d18e8a20ca183c37d07360b1caf1989305e65ea418382e50e8a13ca258c97315390d262eb8a6c803f0df4a0b4011b316649c00f85ed00de00441a484d114d20dec05f85bf0bde12c48248f1f1e3a1e5405889a50bae1564584844d29c912c606184b10ec263f447744d180fe175c2ac8cbf2dde16fc2f9892d112a24a4912892712d6030c38f84d12c021cc45e68b9c89a32c1c50e8afa86970a6c64e4349b24e007c2f680110692156403785ef017e0d2c534858923d2414425880b1134a3194b7780c915f50d2e00f85ed00220d241d1806f06961344b7792f90e721cd4abc871f0a2a0ddc3f0c9df0e8f094c10286efaea65202268c011197d0d2e2df801f0bda00441a485590bae17cc494884500de0d2c37784d107221b5c386825f0f511c36b5287470cfe3182377c71f0ab217b442285ef2dde1cd4abc88ad0a2a0ddc3f08391058e5dec4b4820523d202a427585888a2b16fc2ac85d70be624a4912892712d61bbc50e8d5289a31c6405f8515146229aa1a5c0c3003d0d2603785ef00fe1e5453480bf323209ee2c490508023649c3728559003e17b42f78379002255e413d870d260a23bc26884b110b220ac8f4427b8bda29a4372855900de17bc2c491e9142612c2008c8bd002105be1bc816e802317bc4aa84b10b7e1b942ac85d70be6249c4b5801f0bda0e8c00898c32e561844bda80c323d21fb48a78a5527c247c48fa81bb15e61b9c5f88c97189100462df86e50ab2175c2f98929244a24f422688ff06960d24a7084b900222ca413d8b2d16561b9c198884d16321e4c4b840118b7e1b942ac85d70be6249c4b589290746211464b8a1d177e241c5d2871f06625cf45ab88010ff60b1c4b887c9002105be0b794de91ff16fc37285590bae17cc4949225124e25ac47f8c9717822efc48388510f2625c41988b5692e30de40b7949c927b0de42df86e50ab2175c2f98929244a21145ce8b9b127a2e643738341066221345758b4f0f26058cbc8941692ab0de44e3801e927b2e745cd962516711bbe3778b9c920f48945e08b412c4a2efa37dc37d108a1eecb74870d0df628b20b7c163108a0df4a0b81fb073a0b1cbd4817102de22b44b9973d1afe520247fcb2d18822ca2466c58921a122e633d89de8fa70b1c0b182f12f4e570a296c37d03f214b4bf3477f858e0e6c61781fb06fa5ea446646ed82c62a02279cc0b09e51b8e15289d08cdf505c36992352f2114764b996fa897b0ab40c78ccd13f6436c28e8596803f007cc93421787360b1c183837d2f521d14a9f810d0226041c96c81a9010604c407995e305e21f043e9816f1996505a00fc21700de007c55c84bd0cde0ddc5da8b150ab22a2c57c93750efd19be037801f097a2ae45e18bb5168e2c542eb855915b20dc43758a8b179222e457c837b26ea2cba25ecab9072a12f2314c08315f112f65da8b150bae15645188a8b179212f457c401f8b7e1b942eb85590be6249c4b5801f0c522b345e18b2f192e2e7a314c3950c522be452b88ff179118a619c8b4689335f241a08af8852b1f8cad94217852a29042df85db0ab217d449392232b2e085c1ca849919022bfc5458ae3097a18a42cdc2ab142d12f61bd8bb8893302fc2f784bd19ca16fc2ed85590bea249c4b59223093224a225ec5bf0bb615642fa892d112a24a447d892712d6488c1bd88410126166c05897071cae412482889932a0a3d5c0428ae7086e2bac829844d1476596448d84bd0dc5166e1bd80930cde2c442cd82c72dd21eec917466f86f6024c6574295948216fc2ed85590bea249c9119597125225ac10b80bf18f20a5438c8515146212665878499160d14566788b12852b290410b8295055e156428a94e306aa0d5c3378b130162)))) (q (q (ReplayFast.packedGroup 6 0x442e99863178e66345e1998f125a257444a892712d622ec147856d06fe2e7c3a480c90e4a1d74b4a8245093a356412a8ab30eb602b45c08af9089601ec0c086dd0d125e1cbe489c703da597466f43bbb31e24b444a892712d622ec2868057162a0d041478b9f17f60324392849f2d2a345c12a838b1a0509460cf81a30022174cc31998d14ee314c53b84ee83472dbc008819f12da2174c8e81a303e60e3c53b8d971b261f6c2de96ec8347217402b991d14ee0e3c2ed8d971926364c0fa82830b7a581cc928bfd124e1f5c6a188bb07360b1c5938117018a0944190419f833e068c53b8b6283472dbc0cfc19f034613f453b8cd700220ddc1ca83bb177218a65a7832f15d50eee27785650ad60eec4d88b72877764ec1dd8ba489fb068c53b807f0ab2068c1c7801110260ddc1ca82390c5211945dc8a3b173a2d3c2e096ed06921f5c49492d909fa4894bcd99890f265fc2314c07f0ab213be27785f883470ddc1ca81a300ae2c545e482830b822e7c2ec8cc101922f0c5588bb90c511d760649648834701fc2ac85d706ee0e545e485c10692249c496896b112a2e7c064824515f22ee45e1828f0e4a4dfc54880df177a2c545c0807b03020ac442a419f833e1d7402b81a28ebb1d7403f41a3834656ac4c789250bf2593463841a398a62e745cd85c117fa64940d18b4e8ebb15643ae8d252b551d761c7875d069217045ce475d924e488cae48b9a89df249c911849989de2e620cfc011033e2e7c24c80570e1201fc2ac80c9048a2be4bdd80ad01b601ec0428ac10d7a2e0224cc5d900222f1c24c856d17922c5406482830b822a341ba8d592c9224a404280ad244a2e04c53885289332c545e38bc90eba2eaa0cfcbc717862f2424c85d7331e1b94494819f162912665e38bc317921fbc24c8b14916716dc4594a698fbe35f2250c3d707aa1282531c72b2af103b6a5580f901da509a3e3c5d30f8d21966ea87df1ac11f1e3e39813097e1204947402390ca008a52bcde70e4a381252ac1fb28fd29062c18aae94772c4c5888b15160e1704396957d0ad615642b28b03161626c45844a318b822d12516d6e1002128962f7885d0b1264648f44a17847235e2481cbc9151a2e7a0a8c72502a1239658a959715fd09663f5825890032b0c4818a968df70e8c37d47fb86562d6a395c8010ff61a2c50747278e4e1cac47249f9a24205e44fc4a0f89164b741ea88f2941727b47db4a0584ca607a4f6cdfd0b7d278e7dc9937080a3eb24ebc04907b92746bbf997c938f271c096812f1ed1271e86681291f85053e86f814f211e04947b149c18cf6070226fc2c7130e624c98880ff0baa13f400a94dc88c7002407e402388c60dfc06184df0e72008a4d9c6d50cc526961aa8ac693270b1cca986c3305219d4630455b8ab656624b1c7c730e92556100926a928f114401249338f5a4bc2483c39918f923fe1ad836105962ad226fc4df18211876147861c91b31774ab8488b8b8e1b9c3ce93392489222625c8d5690b30dfc4d947bb8d5a1dda3bfd233000a1eb434d86a10de61bfc33482b705b2198c34189eb0c12642a398c6ad0ddb1c0c3be46d38fd60b1c3d8978d2bc6624c074466f915a5be2322c4a9111118c63d9869a89ff13fc1f945f18e72298a2dfd1a523be10347dc44ff941213fa2c9d96110fa2ab227fc67d254e09da279c4490cee1102278c37d0dd9133e35681c0804755e42df880c80230e74278813510ba008c00899492af21f5c267885889e3649c0088b8f002204d4011839d0bde01bc0de8b4d06ee0e5c2eb832f15d2630c5dc8b050fde2e2a267c5d70692249c4878b4d0e622e121cec01100462cdc1938b4c856b0ad468542e18c8a0b82122c083050e3562011c13500220914b95839d00462e3419f8b6088c7118c06195790e721fec456869b1449008e422837f282e008cabc86d7100222b43188a250caa5e421cec245026a5cac2f68011099e04d4008806f0bde29a4715858901324344127cb3701ee2e12122d92709e204d41ce8845002201bc03f8559069224a448592252e5609141bb82c7282e093c5c78b8d03ae2c144b8816f2f5207ec3c980f3248a2e1407d87c912e622b427e424f86ee2e2cb77809314262e0c58f8ae9160a03242564245826a5cac037801111fe01fa09ac0111722091409a801100de07cc5a682398ab2176c1c687e3052a164cb764135849e13cc2ac82450472210c09a8011073613fc1bf82c7282e17c45b0994912c628144a344ff8022133e2678b6089e7091411c8135002213cc337885d32920d244939223171a1f6c27f92571b1119be5b08b8d066e2cda279cd8f067e375a127c245026a00440378dd11b1633a44e08dc2848b01bc0088135047213cc3378245049e0d2449392232b2e2d32122c06f002204d411c84f30cde15642ed8b8b048a164c14a8b4c848b00441a489272446565c6af87db24ae0912337cdd11aba0e346748bfd1ba663c46e585652afa1c846e144f390b208e409a837b108600445c584f3049e0d24493922309de1b4c3bf87bb0cde5ba2369cb1f26ea3362279c011171615645c687db0bf2249c91184f28be3604c3e386d305e6087491a44f3a4ae2e0a11cc4f100de004409a807f069224a42ac8239171e48945c584f316c108e6037801100fe0d2449392232b2e2d34008813500de) (q (ReplayFast.packedGroup 6 0xaea277d83709bf2be42f48af489bb0f341ce930b0916113c56998850e2a259430a864901f603e44cf89732ffd11961e884f2873b07fca3f437f897e37b218ac6190c2a2042169ca951eed0aee5cd8b4f16ce594a158c7010ef90a66c4482e930e90a26aa181c084a31de43bd86a10d15085e34585fa837b4a5c62341838ada2ec2094c5bd16450386cc6801081270dfcbd9407d80fa2c5cc93809300fa04a409a80e112da0ddc0b786e50ab217e4494892b1216226c2ac8b2f165a08e42e08b19042e0c1c56f87c10fa62c8a0b7cb2f16522bec0c18b2c82530044c93809300fa03842f6960d0252630c14441298bde03844fb85ed020a0942070c16f026a05bc09481bd01c206f42fc8b2b0dca0a6426e86e505a62cb214cc92912160ddc5978b23047216f458c83410fa62b7a0dec56d0ab233aa070c129165606f4070885d165906f65978b23164a1f6c14c8b20825304a442e812910860e545978b2b164616f45fe8b19072229cc593416f802217b42f78105025206f42eb855905620e742e08349124e24a4487890b06ee0e54595816f16460cc418a8b1882df12e444482bb01e605bc58c439d8bda04145964315858e25c4bd487c90e1a2752158c5ef04a306f42ac82508253015c094825181c22cb2094c56d1655038659488a715f5024e070807d324e2c5c2f7801104a20ddc01185ed25f21ce4abc83a30252277c50985ed25f21cd404987468253015c0948b2d16562c8457d89db1645094647784650e021652070c07d324e2c5c09a998d165a17bccc682b1037a038412882d38ab22cbc59582390fb62c6418a82c714fd09462e08349125a23dc49492250ab20ddc1ca8afb165e2cac1288375331208e41808b190dba0b1c459862d16422c741f2882308290ac6cc680e1072a17ac1588b2c84a32bec5978b2b16460dd412842b180ae0ddc2e08bfb15f62cbc59583750ada2ff44ee830116322c8c36e82c70b9e12fc45985b90c5a00a2070c5ef331a0ac40de839530d609fc1bb8bb908ca2cb42e08349125a22544949225124e488c2ac837715f62cbc56f8375331232ac04183010f260b1c26f80e10dba22cc17985cf015a49ba158c39506ee2ee466b828995be0cbc58c4285810a5a5410680da848b17ac96640df8f1e0b4a03ec24500fa13bcc93839d09fa1b9400896e1050a24b44ae8895124e22ec1448d3b1a7a34a4147834101921c9406f82550eb60ac460142898dca2d0c2ac8b39168203243928289051e2b8406f82550eb60ac6158807b03021a240f744fd86f217b4b0693050c2217b41d18445908a5d040fe8be8873b13bc1228a13324d0a165188348848b004403e84ef0bda649c082824515fa2d045a282851671091627780110bda01f42f99927020a17bc97c87350e3e55e43eb84fd037a0e742ac80b3168a2ce438085c1242a032449382450eba2b8408382b729020bec5db8e0d0b1a4df422244fda5f21c7c9848b430ada13f2314cb4515fa1fbc5a045f380fa13bc2f685ef147e030cb95871f028a0e762f7839d020a06f42ac84fd95fa2ce41028b3089df01f45a38a77167113ae3ce8b3a893f07bc189931e8923662457e4177817a05dc7c1447d83d20c4cc8644758afa38221dccf79023e3db2164cbbf17362c441428bc4831716cc0c542bb82161f7c28f419f86ea229cacf8ba482332bfc4538b5680fb067cc93811900ae01f41bb8a1309f9062e2e78c5b0a110546064849c823304640084129aaf2030c39a89c30e0219ec1bb85ed07460eb44b482c8823355e42f6810500fa2114061811903165a9436a988b259a21141bb80c300fa062c38f97f304fe04a415d815106622c4215dcbe7114e2e740a88205871613ba08cc2bb0127030c39a8377108a0b1c04983910f52094ca66820512d25204531811885770ddc15d97f285f712944d542bb86ee01f4abc80c30e6a0bec33d85ed020a09fc2488969056e0b2415d42fb8cf60e8c3f042c9908a4b343fc89c308a2283c3e4986701710aeec9d86290bb2032455883b92105062e38686d7072104a65878283177e0cc40a841198016626203ec011018617b4308811908ca5a9436a86170fda0e8c422847506ee60d4c3584912dd21c7cb06925913ee17bc0de85590bae09fc03e87c12f7210b405694ff05ee13ac3a899410be624b444a983b15d501f62f781bd30160d846f882c901fe15643eb881300fa47a4863882b025210b47df407db2760d24496895d124e0aec3ac875b0c6a1a2445d83611be20b2407f85590bde12cc23e83fd2e360b9c216888f0c52068c064875d00fa0954085818a8577243c2ac85d7109a1d7424f810b1825046600885ef13ee17b430880c3074661ac24896e904fe1f5cb068377108a1654b5282bb0dae1b541b382c910aa1f04bdc82fb32ea4df408c485581861c7c2f781bd32762154085815090ab15641a48927121e5bac5c9875d819258222cac3a330d6030c4fb85ed0c2224443f6930506ee2ee44778deb0e6a25a4c5087bf085a267c2c39965141e65d4a78811889fb0e8c06195792d4a19ec0fe89de89df0a0c0fa85d901924e1c46188c10b2a2494561449f8106068a0a8cb5b16ae2d3c0a88afe893356ac24c43bb8fb62d62128c5db13b9067ecc5819e834703245388ac2833f068c0cf80110ba66634c318251178e2f0c1dd8bb50bae) (ReplayFast.packedGroup 6 0x2d6a015c5ef05aa01f401580d1055e05120bac4a517e61a2c17d89b880df080413c4059a1d614648e1402b8022067c2f78175028a034416a807d00b2097406680cb005614341cf83770ab23cc403789cd21f203ec69a41758bde051416a807d073e034402c825d06ee5da415582a7033e217413380c304c600ac09b94ab0baa240407d81751a9e143440585ef0b1a10dc20f827b0d0e1b74144419f80b200ac286813f0bde1624c8c8f3101a20b5403e825d018a0e7c0a28377054e0aac1b3819f0ba64bdc5478a2480b30164008425f911e54743d3405981a200ac28682d500fa0e7c2f78059018655e412f874113be0ddc0a2405985aa01f42f78059022713cc0a2405981a200ac16a807d073e17bc08981410b5e16c402c814501f30b1c1bb82610ba9016613f82d500fa17bc0a282a700b221742ac82bb015a03e469842bb8bde5ee436e827b8ab217e449389292446489413d85c110a60d0c1ba8b112b922c5213dc5590bf224b44ae892724462f24acb8a17182e571c6ba40598a1a202c2f78589323209ec87c9087240e0aec94c91e900b2454c259841709f646d434f91fe82270dfc1e28113058e034401582d500fa0e7c2f7814506ee0a9c4c9855919160e74ab493e705ca0e4417984f91e610e76163885d073a25cc07d94df000209841d943c58056143426c97531912034416a807d0bde051415380b90ab20f146d39086878b00ac28685ef028a0ddc06882d500fa0a9c1bf9965023601ccb648c892ea602e426c885d0b1a137421b83b3911e01821bfc02b0a1a0b5403e85ef0b1264641bf81131e6248fc16390870bde05141bb8c8b31323f14b9d8da086ff00ac28699190bde162406882d500fa0c96ba98c89210e051426c82a71f8a02e46d040798322022c03c42bb8bde0ff4652429f89e6649a13dc50d0bde1624c8c821fa1f2474428c920681a30344c9340f981060182068c37705aa5fec03e406f86ee27341c88c8880c32bdc5798aeb15522b72028c361158900aec93802b05aa184c03e402b8bde1b94015806f00fe02fc3ca885d148609ea015c6e5324e0ddc16a807d0bde00ac03f8a670ba6217442d961d09e6290c2c487c50f6631646708051018a04dc13190f90baa454c6ac880b0372303a028c07f0df2070432f85ef10ba16245219087144a115c23b847f236a414401880d11f8a025c21d842307fa47fc8e896bb00ba4f0a015c6e5324e0b5403e80610056014406580cd043e03e4279809705aa01f47df8137295643dc48080fb18450a6625f85cf107a113c250421f85aa01f4062829880a300ac2f58457324e0ddc16a807d073e17bcb15829f043e13cc01480970d924b347df91f12106114402883b3004e0dfc1eb8a210a5e158c8d691fd239618e4994866d27850a7e59382d500fa0e7cb159927005601842798d1f0bde2f9c14f858f23d10a7e3728be732760ff40cf85f91e3a3c7c8f482bb0a5e14c42ec91cb23fa017424b84950cda47e4a7083e924c64984a60878311da1f2c8f8892323f620545e38a0d0fc900ae03099270dca0b5403e85ef0056031406580cd096603e414cc4f3033f2f9c0cf85f9125a225430d84ad161d03e62ba988906fe03e20cfcbe70bf224a49128af715ea067c56e402b80c2649c1bb82d500fa17bc279802b0966087e25f839f2c56043c08a85eb0aea0a64c3a837f191e4f5c3da81c112ce087a015c39f2c56045459385ef064a0f14b0b95790e7e12cc1fd89c3254a0ff431983cf08ae2f9c8e89153236a0a7c47592852a964ca4892802b29f23f121e2cbe7210e17e41e2843923fe1b2421091d10576530424b9202887307440e38fc529f24492192cb270a6255e419243c5b276137a192d93b09be0d041978b58847711441d9421b98aa31445548bd680c3649c1bb85eb0dca0b5403e85d300c208ec06580cd064a216cb0e84f30f8a1ecc37c81c1026e086c4718e1f07da111c6fc97a48437649c372806104760b5403e85d306ee216c09b87c52c3a1be43d981c109e617ac06580cd064a17bc2c783ed043610c421e94bb0a9216cc24481f13161086e2f582d500fa08ec06580cd064a210c67982d500fa13cc2e9837710b6299c421839f075a098c12e836705ce086c27743259086312c3e340f981f2009211dc5d314ce210c1bb82d500fa0e7c2f7885d10b658743e286f910620c9411d88e2864b197c16a807d09e60e7cb15811506ee0fb4192975b298260a413e836119161194c4c432585aa01f4279839f2c560454293853108e611bc192843d14710c961fe8443305653e489091fd23e2431c40e8324847758ac2e988430bd6149c2c784510f8e03ec1d9406185aa01f4c93884319e6174c53383770bd6115c1cf85ef00c208ec25983fd12c6216cb0e87c50f661be4235847708fe07042dc839d0cbe0fb425b83b3004e2f9c79785f9236a421c79691d10576017424a83e90bb2538447585bd078908ee16a807d073e0184b1599271086174c1bb852708d64bda030c5ef05aa01f4259896307fa0334c93884319e6174c53385eb08ae10e45f3961d0df211dc23f8137106246d482890f90476197c1f6803123fe474403096ba8477387c95f823b0a8110e62f782d500fa12cc4b1884319e6299c1bb839f086e10e427984ef09fb0eb4131888e89e70ddc9ba42bb924e488c6b18b9f0b7a))) (q (ReplayFast.packedGroup 6 0x13cc1e68b7c8a8301f427d972b13dd13ee19d8bc489e70a3c392983b02a21d64056844b0dba5ebc2dc44cf86f20b1224ad7b9091f1c9465144458ece5892162c5ed0889081607082052dde5cac061871f13ee01fc2678a1300fa150424a420581c25bbc03e80c30e3e081403f86e526120cec5888b9b178a2cac5ac837105890816b77807d01861c7c00882050e12123c0e68b9b178a2cac1a480c9073a249c2798ba712d62df427d8150891f15642ab848f165a2ea45ce85f90192249c4b58151152e112c3168b7e840b5bbc03e85590022030c39a871f2af215540e68b1117362f145958283019208141ce964903462d645d380ad16fa129439545558ab2155c2478b2d17522e7458980c9040a0a0c5ad8d592c9222b404280ad0e025e645bf4095894a02520d1c0850ad6068a27cc4a11195025635c8583079a341c04a42b7856e5eb21c5d90532110b1641f82c5071613e22a4c73f1286330c41a45418ab213f45758add040a2b8a27ec559050e020c1978b5b169e17040d144cfadde5cac92c88ef0d5a17b498280c30e6a55e433d82b7186622dc0f78313099e315c41c883b0cb2207a27dc44b0c5913e606481f5050616842ce44f38aaa2002277c2a924d10ac635882b087a70f4cba744cf8ef21df439a84ce89cb03dc5b244df86ae5df226ec9112af1128612f8bc70fbe2d7224ac3271631123e2eb89f10b7a1e8ca21963c82a317640a84177835205da242c5dd0ab511b62e28888852b177c14a42fb8e020bea232c5df2c6510e62a589ec885b56d43bf40ef85aa01f206fc0ef01bd107e05a8a5482fb0d840be43d792624a821e3c5c51b7d0b863908a18806700cc17043c5b2762e9c59d8ba9145e2e4a1ddc9771b650ee66408b4c87670ecc886820d19050ece89188c923090eb601a81470dbe54c21cec95f09c90e468f591a508ba41021bfcb5b2bd62d421bbcb1517861fbc5e4432586d662ca174d0f523ce14448e442e7a17e082c85042e596b663c45a442bb8e46187214fc38707122cba13dcb472b2e2cc2132c72110c109861498af884bf1f8c1dd414d86ea053212ed22503af2d6c0eb8b5684b7353441b41c5974a1fbc5d440c19ae60714060912680c313d4030423bacee1dca0e6c5c11789072e0e6917903963ee210fc68b12ea550a10dc4c31bd1067e2fd874281f711b4239877281f325d434587772a8503b637395fe80570b5403e802b159a649a068c58330e500ae01582d501f201f2030d50109ee0bda023d9610b2621f441287d8805700442f7814501a2086c015804705aa01f42f783770556659407d890101da5204502975904be0182076c2d500fa00ac02385ef01f603b43e080d105560ddccb2821f0436067a076c7c1073e17ac2bb89b101da00a4480823b259903ee3e083d7127203ecc3385830966259210fc377073e0b1caf9898705e6624c49e421b90ba011a0dcc1f91b021bdc4364047808e00420d2d1e921ee14448e541138b4e576a023c2d500fa011c07cc613324d011e16a807d0bde044c023802b12da00ac51f807f0bae55e416a807d073e5e24061894b02aa1efc3eb85ed0bde64ec0a28acd06ee0eb42ac842d04ce09942fa9481111e249c08386ef0435011e16a807d0bde044c01585ef05aa01f41cf8047058e23840a28377075a4f5c4ab827b05e6000407c413f905e0bda09dd20b23a6146487d4119852e2f72023c2d500fa0a7c02340eb84ee09cc339897480e72a141dc404785aa01f42f78047159a0512023c02b12da0b5403e839f0bde05141bb83ad01d6011c09f813704c609740308073085a1e9c172813b106a04642c384371a9d04ee4168950823317bc41a857d072101ce01582d500fa0e7c3df8829105e01cc2a2807f0ab2087a039c377090a0fdc1b382e70f4d011e07585ef028a0ddc015896d05aa01f41cf8047028258ac2d2807f0ab217e44948073023204ec1b0827d04c2069400481a12a3a0bda09dd9532f1504663398c672b2652d43a18835086e10c42fd40738f260462023c0eb0bde05141bb802b05aa01f41cf825b008e09ec1b0827d04c201cc0d2404782760b5403e839f085a03ac2f7814506ee0eb4015896d18ce0b5403e8265047e564c93083fd05763224c3383d10a1a15f42458421008e06e215dd3111321011e2b289510436011c3d341b99f8a454c8e881b911e1096e07582d500fa0e7c2f7814506ee0eb4015896d105e096c15d807f0ab20c9215dc39f022a0aec13e826103490aee41788290f621efc1b0820112ea6264b9d98850cee5024454848e84b700ac41787b10f7e0b5403e839f06ee25b43398c67078e564c4bc82e912a251c421d84350915086e10d8c4281d70b5403e839f0bde05141bb83ad005625b407580cd04c6018419989ff09f903ae16a807d073e03acb15802b12da067e0cf807e81d717bc0a2837700560b5403e839f01d620ec4198531254a3224c4c836105965ef413e40eb85aa01f41cf85ef028a0ddc1d6802b06fe4a9412d883905763224075989885771efc2f782bb0afa0ba404b8391896636a21bfc02b12da0dfc03394f9066601821bfc02b12da0eca15dd3d706ce11d4014427bb1266262130c6a72b2619e413e416982d25fb208cc26104720462130d22532762f24cc48b148233156408c419f8ab2046411c8bc91786229c58a41198232) (q (ReplayFast.packedGroup 6 0x488caca8867177e1c845cd42c5801a2d5c57f8b5916a60a6c1a084f315c5097ec78825f01c20c9c5ab8b4f17de17e212dd8f10dca280412f85f9124e488cacb89ad16ae1c845a741e1b24e03840c5992731e20dec0df85db0ba2210c006825b058a07845878baf164e045c2fc80c5124e12b49118a4915e507862fc892d112a076c1a0861b172e2ec20edc5f9124e25ac91185db001a078425f85eb164e045c2dc80c51492112c0ed8aea83c300340f08aee858b63c4162833b177d0b16c78800d0bf2249c91182c51736495c3eb8213059b0ce457a42c58bf2249c911837b001a1f6c1a0925703c22baa12dc00d033600420edc721093906fe0c580ef058a63c419d8bc68337210c38882bc8317066cc9d81db0bb617d4494922503160c9c1bf418b83b6176c0cd800d066a062c372807f037e2d945d48b0914f607145d382af197506fe0cd818b00fe076c0068a5306760ce45e284b515ed062e0cd993b03b60cd404c85db0bea24a49128011001a096c5b28ba906e60cec1808851174e1b743c981bf057a2c240e284bd0672062a15ec39903f20de44a68367016e02d416689011c42009212dd93b0bb617d4493890f2446003452984b916da0ce40c58a492bea084a0edc19b01de2eac0ed8bc88337649c1bd819b001a0ce49ba832715c5066e2f797eb04b6066c00682df0b7a36d45d085f9124e488c28582bc85bf096c0cd85db001a17d44939223324e0af4bdb82ab0a16291215ec0990bb6003415e8ba1174e0d0467b8aec857b176c00680f706720af419d8cf715e90af62f788cc856f0a8c97e425bb24e004428696e106f602642e98843001a096cbdb800f2c3a0aac42d87f5033a0c74b92847308d6640c4fc425b8a1a17bc2c48aab06762e9a0cdd98b03360936077832716b9066e0778b6f001a0e6407783390b362be20c5caed073a2bda0b0c09702c105be3169799268a062a0b0c08305263e820a8d5c5260d04a67e2948923a101f604282df026100660fc8399075e1ddc15481f907320ebc277819d0336206411a400d82c204a4126839501de04d400c807d05aa2c8459685c103b60dcc5468b231252173c91288510f2605445928577001a12fcc12851b337905460b0816f003204a4596807d0b820dcc5908a8d12524894428879b0f26214c31e892d11ee076c59189a101de2cbc40981350a1a156404a8b1d07ca1054344883306721f5c0a8886082df00640948b2d0b8201f41b98b21151a24a491288510f26249c91181db164603bc5978161026a17bc3a48b2902de1c8492b989d18be1f5c58c94db04b612cc8fc425b8b06096a0b0c019056e2cac094801900fa0af45964129849a03bc09a801901c2174c15b81612dc263c4b0e81290dba2c845948afb0536665a0b0c019165605843728019049a038415b8b2101de04d42e9856d16522bec390829b29d22aca0b0c019049a038415b8b210ab22ca459581610bf10ade00c80ef165d093603e833500322c6a0a8c7270499006603e82d501de054409a8a77076a0e5400c80e1056e152c2ac85650ad601fc0068397172612fc5b99887313e260215bc3b50032054453b838f00fa03841cb8b9d0b820dcc180957d0dba1c7c15b833915d50e5e5ce82bd173500661da815114ee176c22289f10bf215b45c9848f31e200641cb448f94ee2e6a222c927244612621dac15114ee0ed403e43c5866a2d940ed8b6c876b0cd45b1439794ee2e720a8c07d02a2212c0ed8373076a0e541cb86e500fe0f142e0884b01de04d44818b9f162a24a449680c90506489444a969510a22b445c043c581de2eaa1cbc37303b6170442580ef026a155c1a48bc717562e7c494892d072e03249128895078a2c5414196951702129452043c581de29bc4dd84fd15f10ed603e82c5866a03bc5b7415181de04d4c9382c501de2f24c93815101de210cc788397076a0c0c2fc43b581de04d4493896b17862fec5cf8bb5019217ac24792cc872f03bc09a85ef0bae15645e18b9f0bf20a3c0648725124e5924559896b015a1b7424a4151b24e03bc09a8151058b66345e4415181de2f2403e992701de0b140a89215172a17e20a8c0ef124e24a44b583970b3e2f0c5cf872502a10e5e1bd80ef026a174c16482c512162eacca6991109c10b2607b8baa857b17042ed82bc858b03bc2de8baa840b03bc5cf41d786fa058cb808d6d2b99068e19f8b42820b0e8cb9583811a3a55e43f382c481df649c08288bd01dd0416164802b020a08140d181d715fa2aa459c41d780562d020d1c02b168904162f681a3020a00420d1c0ef040a068c4fb972b00fe22f42ac85f91252489419381d715fd068e00880ef0bda0b541cb884503460de437281f913e615642fc8929244a13ec2e0837303b6214442983c50f261b744a680b7016a111406f83b53189111616684b083470814267807f261215540d184450a8217645cd4555978a0cc45ad44f3855617bc8c0918d0aea12ca267c5d7099e13ec2ab84f28a831114279c7ef1621133e5e08557177d03be07782c994ce0042077c20500fa150407786e500fe27dc22282c91655068e2228bbe81df01f42a081db0b82004407782050ab2155c1a48927125a25ac44a895d03465cac27988a7072e17b4b958611260a0c9c2678afe89e70c9c5ab41a38bda21145df8b2b174e2e6c2e7828f0346) (ReplayFast.packedGroup 6 0x2ec3bb82cf0a3902ee38198ce8087292c021822b054a063cc8081e68087292c04f82a503f2060c00c8235008602ea00cc7030031060e15298bb1496063c0fc809f1532612c9b0969b12920594a29864903d505f64ba827882df211c42481c082c3049487041538b9a26d20a8c3a12aed04d6327968e82030d4ca8440fd8c9e078c36240df81be0d2c6d140f9941610e4cae85be81df1714ccc40e1808e5f5c60d40df85460a5c65c4095b012214203ec00d02a5015e2a8846c80571c8c3968de480230844006c02b0019003e0fc837d0a5a274c119400d8022176c03e8057001a649c157800f01de2bf409a80e114622d141ba8095167a17dc494892d244a225447b8b390922214c3c986dd01be2d0c65d930716622cd4506856b050a1c7c24b81010d12105206fc37510a603bc09a800f12b62ff42b68b3b166261d45938b35018a0a1204ac00f00fa2bf4c93805701c22d141ba80ef026a004400682af0ab208e41808b310dba025425e930702c22b8204ac00f324e015c0708b4500fa28c41a48929244a12443c980ef026a00340088b39124e243c9118afd06ea156418086dd04722cc428685db055e17bc5a1895b0fb62cec0b78b350b1a13fc04283e5090a3ebc0838a49012d01f6c9380571506003202bc0110bb6649c02b85c11096003c00680ef168218a437281350bee156411c892d1662225404a405780ae003c5a2807d31e22d0c2b6800f00ae01f4c788b4306f62d042e8884301de2d1c2ed800d0bf2249c911959516620d0457082ab1492063c09b8277315a076a03ec00f00ae03bc599807d034604d42b585590f722cd4c3a8b3c80fb03bc0078b4716660e245a081e106da28b457e405780ae170442580110bb6003c00680ef16762d0431486e50bee1534493892d2446225413d807d166604d404ac25f12420edc062871f0c3621845ec8ae080fb0a8c3464057801e2cec5a285650022176c0078b3b0b7a2d042fb89272446003403e805715fa220c5998b3904ca62743eb8b310426142c5708341168501f6077800f026a174c00885db167616f45a085f7124e488c0068b3d04f6649c0cd8afd05362ce4a7499968023003c0778b46801f004406f85db012a003c03e854b01fa17041b985590dca01fc0be80f9005215942b58b750b9e12fc5b98a8d125248942f58851259a1e4c2278505196903e62a5800d094a15940a883cd30ea591c3de87af01f226520a8c3730b8200345c98a8d12520f1491282af02a105f62b2817d030615ac58187ef16f5060e2e098750f261ca20bec1c5161103f62a5800d0ab215942b586e500fe2ea45bf8b13079a61d43de87af173a03f45e084a50eee591c10f899481fb12fc34e9665064e0b9206fc00f00fa0044077994d179215642b585c106e601fc5c098750f26652c48140db8e422d8a04ac00f00fa152c5f380df0ab2176c372801118e20dc42b681cd178a15ac3f78b7d177e12941cb8bb3155d003ec938095001a0dec9ba807d31e2003c2b2832706723032007c00d06f64dd4c78854b0bde5edc28582a7101e63cc008800f0c42187c3fa819d10721e9c6a6949a812b01f404a856d01b5037e0778302812b0254c93837b108601f42a58be70ba200443e18183097e045c2f585b92762113c4028ce6812b156403ec2010bb6062c0df8095001a649c4f785c106e60c042fa86dd12524894428879300fa1b9403f8011097e173c06f8577304a66f42829385009203f400d80b9067205f41c696ed0fae62a20becaff15c60aac1d940df8bb627bc2e085f51252489449780db864e2d6203ec18b037e025410089ef0b820dcc2ed85f5125248944288793125e24ac44d892d11ee2254493922306021b740069927072603bc286959716b204d42e780db11ca09741579307169e2d2c27f807d050a0f9408380c5322e45d40a083bf041a16b428493452079036e07781350dba00341c981f906f22a941b380df169e036c0688b4a81b703bc09a86dd001a253405b80ad03f20de415382350726021455183e501b610540628757124205f41eb8b568403093404ac1bf03160af4100809504c10806c93818b037e081415b83730602096c00682af05560b1204ad927056e0af41b9818b037e0814180825b0b82176c2fa8929244a143407781350b9e21443c98927121e488c0068201058a025427f809706722bac573808507ca3ed2162c33915ba229c57942018bb600341cc818f042629243eb810731f626b428f871f096e09d428282010b0618ac24f425b8dba096a15ec2b70b82062c0df9927040a176c2fa8927244600341628a49057a045c03f42c5856e17040c581bf324e08142ed85f51252489449782cc857b143415b85c1031606fcc9382050bb617d44949225125e0dcc18086dd124e096c58888a7177e03bc09a800d10a21e4c495889b244617bc524810700fa05bc5be425b81de04d412d800c856f062c0df9927040a0adc00682bd097a084c5e087d70bf2249c911925717390af619c8af6856f06fc27d425f83f20de429e819d1ada096a102c0ef17920dcc1028bc704be09866db807e84bf03bc5e485c1026a00342eb83491252489442986dd04b62c541bb82af260e2e0425e808504c25f9212dcaa50579081653d85d90409078615b85f8837f062c0df81e1324e63c412d825f01c20b14523838d0bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x64484897530236179c037899b2ef105de02294b30dfe1bcc2e6885b06a60d543b186692b6a11f433f88af12661d32073cb4b021607ca022c5810b0a0a641bb95b50cd217343db87ad01ce20aca3981770ec60264943835506a60bb4191804503b24cdc18c818394b6060a022c6f1270a48e41ec81ed008a26cc246432381ce05dc3b183a485db17343b1928706a60d5491995b505da4e149d5923907b2011424686d50cc60c64beb81ed18122fe41918c1a85db17343b19287246656d41dd85fb0916198c17682b932ea50040f643bb942a0264ada83a7890a02fc7f643a5a46656d415c438588ba42aa0bbc29906ee16143d687b728e6039c2c095b50cd233743be81c10cc61c14c9a847d0be205dc1968be5187630ac5e98a3318590cb604b86f08533004430487610022129cada84a90bfa12142e6928706a62eec14c87b707b248cc07387650ed20cb4a39957528b2178c03a8140865b656c256891f08290a663b081c5b33e52cc0a240e78f6e117a04ac09516fe07140738b7d0cd20a62175c581112d039e0e2814301cd0a660a1843881cf0cfc5af4095812a2d7c0a181c4812b02541968b8101ce0e149848b4a81cf0cb45c0809501ce2c7451f83a516f9039e1968b81038a0254425923d135258e45bd8b7d05460eac1d383c716e223545ba9225012a07142b985e305d62d2c25f85cb13522dec1d088450b72114414c8961253e1e4c073932d06461ba459a923b16050e9604a838705160f1c5ba832d1702104c267432d89e602541d28b1d065a0cf457343a58a0e2dca196c4b509c102562848b7109fa13ec5c0802916e627d458e81f9012a2df419b832d166a007c5a5409589f62e042848b7116e627d458e84fd0a0a2dec2e381c50bce2ddc1d28ad7012a0cd459a43a58a0a2dec27d8b810a122dc45b989f5163a0e7c22685c709fa2ddc2ef83a516ea12e41dd8439012b07e41cf8029109648f41be801f2e165da45a58777012a13bc31b8793175a1dac41943bb855200a4425883f1e3a1cc424f891b0c42189c1dd8999166914262828b7b09fa13ec5c083a516e6141c58e8d0f087310e459a45079b7656aa282c4fb1702212c91e850489fb13ec5c0884b247a13f45bd8505b1662dca27ec1c509f62e045bb812913062dc4253829717fe1f6c5be83890bbe5fa4469922310ce1c7c46a9225109648f41d285e713ce2dd42e288530dba32dc3bc87730f9a526c57380831f7d13ee0e284e1143613ce1958b4a89c30cfc5be44cf874a4cba037c4550daa01ba25bc3dd19320f6a258c08f012e01ac21f44ad87c610541ff840522c908161988204820b1bec08244a580e252c224fc7310eee37da24ec13704bd126622a852483b702a41b341bf86fe06fc0ed438b87160d9a24ac973180a0092248c36130ed123e3ed8a6883572f143d18ba8829709cc4aa82768043052cc1981ab004106fe05881be890b0dfc5b844738d9e59dc3a64461888a1182236c66b287d11ae5a487dd16dd11961bf8b6088971394599444592c201249154439866a2d7a1dfc3bf215242dc20590b4877f0efc86483ff215d0efe20283be886b36b48fc4415a30623448b643d7a1c2463409090a6878b5004a8943bf880242b21dbc6a510e50ed633086650cce450a1cec1692451060e13081832156047c87141838802060c08f90e6872f0dfc12743958d76025a0bcc17914b10dfe05881288297052c89c43798e16297a1bbc5e30af6313a1b9c33d0682368a1a4c70f06910d2e36a848c86930f3c9c741c9a2420724c7a8f888627278cc9b8411080e4712181c42729110bc61788c2886030cf41a0832f1a9508be117833d065e3502178c33f067a0cac60a42e5906a00bc41d42df99c61c8467a42d38cd215ec2e684bf133907f62f2835d03f207f46c39576859f2d0407b8ba4859b12fc3dc8c4f2aae2582162c5cd146d0af6a9d9481056f50a403a94592e7903ae0ee80ea85571f6c232891524ad0a9e2c284a3189d073609b8278825304a40e68143066a2c02094c12905560cfc5804129856e2c2c0e68b11054e179c5838129160a129cb7b8585160602141f2899682530adc58581cd16220a9c2f38129134616142548d11161104a658381cd16220adc5858b030aba02141f282bd1612160409442bd856e2c2c0e68b030aba115c57e84cd0782655c69042b796220aac5808afd19ae188a153c1cd05562c041538b1515fa19a4c988b0f31662c1a155c14303990a9e0e6814316020a9c19f8b10854f07345808a1b0c450a16abc87e7018619ec69388ee83a33fc40e88f4c84f7050c00842659fe604b48264261a1da047c85e425f85a604bc0968f6084bb451c86e851922b9067e955819e84b72ae45c8424d960a1ba45c74239961e2f545c5423586c60004178423393760512116c64d0ca61df2115ce172d2d087e1aa8c44842710d401f83de801b00345d14211801a3092106c00d0ae108160068b54840300346b841e1801a34e20edc00d194d07360068b0c838b00345bc41bf801a2e220d1c00d167d062e2bf850682cb01d403384428177111c0c584428087292c4fd98bb00860a9405d8165046e063ca2986490625066e8558183a17a100485940bb854a010c0fc98bb031e0e6405d8777075e060c11697d88307292c0658182831715fcaaf4183854a010c11b81653176) (q (ReplayFast.packedGroup 6 0xf9642c807c878f19a403e405192a601421e0c16f13350efe0b7899887770cf41d4c33506562fd21c2d0bf070a3fb21d3d48932ee03e21d2c64d13ad0e3e00a846286ef07cc233807e86e74ec425f8dfe86e3570496b43378ace0252196c1f32c3a01fa194c7e91a650bc66e78b6885c31bacb0f41d38a9e16e2042c085012901de34982a105c1012e34280770c49000e196804b254e105c20c80030d0a0ca40e98cc905e234bc83f812d025e3d949e687d5079a5c3405f42f185e20cb6953841708321a1419481d3157a0c8e09b8d2e85e34a9c20c80030d0a0ca419182f109390c8e04f93f103e20f340b180988643080caba877a86370a74150828719a50c4e2d985330a6a0c8217fc201247e228a08ec11d05fe04840958f74860b478409690be85ff42ec84881251ec903e607c844901290bae1b982ea85e3047c09381231ecd0bb65a0833b066a368a175cc27067e318a164c2c9168d0b9600092c50a5211a496642d987ca025200cc1f90e0600640658ab485af08b41f042af89b25e940a042858e020a14345429997e64a72144c39f026e61ba142c16f31cd0a06ba98c89017109f6333919c83c307840a1827d067e081213ecca916d508161988b4884030c0417841e180fa0814100832703c10226044809484cb111c189809484bf01d4a5842338b72029c0a0420388861bc404a4047808e02520fac3c10129074629185990a41073625c88d8837f64840bf419bb09663020c8c3371681060e3848a7c82ff060c904817f2425060e0c188151042481a0c1d20b102e47fa0bfc81b240905e63758aa681cf16043e082e481cb169ccd2404587e6188430f804481c30dfc5c2404d86fe4142022d2b300260054626400d82f2039c008827b01ca0034304804c801b003400885cd008a1dac35086bb0ee24a1c1a984de809b05e4073827b01ca1cf400680110cd2026425395b5017e12a42e68045284a20ec41c87b707b205fc94387cd06aa025cac6804d0c0203842c882030dea36e2070c0972b5e2eb402384f301c105fe0bc80e7002212a441d8839284a19a404c95b50ede1a6c34182d9012e2542073c0110f7216045dd876b107503960088179095256d433480990c12039435d80970305039607381790e9e003400886690c12179c25484a72b6a17340228839284a20ec3f987b70d3607041ec92870eea0d5c15c86db035216cc0de80e503da05fc0048bb7255e0732072c1a9013202fcac88e0d03be06441df84851fd23fd47f88fe51f9e099431f80e48323026405f8397025a2842073c179001a004433486090b9a0a142f384a92b6a039c04b8e0d0d7620e4a12883b175a0b643b7928706a6296c0a040e782f200340088669013218242e68285094e56d405f84a9008a060c41c9425062a56bc5d683d9008e039c50a848504be074409b81cc83071aec3b88bcb144d05e600885cd2972060c0bc800d002216042c2804503221aec3b986dd06ee10b44f582ad2b6a19a42e68285037e066c5a58327065634220dfc1bf066a13920dfcb3106562cca0cdc1f3010a02fc04c827f03364eb40fa882b037e08cc52d8c8931ad08ce11981df04fa2cc41dc82d71fc509f608582ff212908ce7b58f4d1ec20c141dc41f5a72e20ca0c8c0110cd2050c0c84183808a1c140c1877282f300442c08585008a0f64c9a9841296505de19c832f19f1003600682eb0b9a05dc37f86f30e8a1c1c3828281008a179c1cd8099017e07d435c876b0d421aecb5492e90c161a6c0bc882f2ef262f4663885b2f360d5c54d41f5801a05dc382870705020bac1cd81430dfe1bcc3a286dd0fe220cc3d6869b032212f40cb831908fa0b0c13f81bf825206fc58d8b6116ca2ccc5b781f5071e0dfc2e183711082157a0dfc129066a0a7c1b68b1716762d1c59b81f50b8621041bf855e8323064419e819586722cca0c8cae1066a2b92006c1770e0e1c14140814531e200320bbc1772b6a08ca0bbc04502ee66340c18773094e05120bbc17703464a1a0bbc195032207143db817706aa0d4c1bd81c10e8a1e9418c8197057106560ca81a38b9a00420cad61d028a011494383570db616bc1a983552c3a080c30b81a30ee605dc5dd82810e9e12a41ec81bf055a18243ff87f7187a07cc0d480bf013206540678141034e07340ef827d142a15741cb8a1084fb0efc04a41cd813202fc4e38047142a12147f28fcf25523faa0dfc3570db616bc30482b906ae0d4c1aa8839037e098c51e41bf84fa4a940a041a3832205dc02286ad0ee21a8435d81c103460ae40a289750b9a52cc36d882f0b5e182a0d1c6ad0d4206440e08177008a5874ccf82af075216a441788290ffe0d8436d41918f5a21ac2d3885682ef5edc0bb814483071a84356804515125ecc3d68357051105de02287750b9a52cc943882f10520d541a98357063607343ff400d801a026405f81bf1fed01160228010801b00340d1406f93a25d3a022c2990b9a52e4022875f105e52ca022c5810b0a0a641bb95b50cd20114544809928e601bc50a83a680df01bc2c08585008a2a24a59993505320cb2037c0450b02161454494b3326a1d8c37986ff0cd2026414c837709a205dc27f806f03061bc2037c585008a52cc3b1829906ee05dc37f87770e761bcc26885cd10b60d4c2c08a890cd2026400295b510862854073847d29da) (ReplayFast.packedGroup 6 0x47648de88db2255005e062864f04fe1ac435b84b30c92192c35a820b05360a5c254827701ce498442f83a1093a09ccbc88b4126ea005c6d24485818a185435b81810c9e09fc0f3945f0d6212bc22b84b30c9a192432586330352121414d84a904ee49841d082732f2230fc5a044a9840e050c44c449d8536081c13f80df19de039c9ba44858482121430491cf2362180c8914485890a46e41ff91d4890b12148cf91172af60b74ba2448587fe134c88d82dd0a710fae03183ea88f711ec8d18fa5080e466223dc47b012a100c8e1447b9f5a0ffc7db4145828a45b20b3c0e702cd0ef61de815128150f564628c9087a71f6c43243a98ef61294101438b93ae4e041b8c615049a004c957436d8542486a197d1ad1f7e103c8f8432387f64a6418c43218c2a1acc1e9431b990a217465841ab83562d12179cfc923ae100c8dd42ebaabe106c0f641db83b616e2174d6512745093630b83d508a908e611c81290dd60932165c48510dd0a861b68128853b469c0fa8b3a852747a48d680951f7d06fe95e81bf255d0a36146837084a3148c1288407081247fa145cfbf0806472a0ebc1f906fa5da40eb428988d24e02128cfb52396474c304841123a108be1c1838a84231614b7b4195884e1094beb41459f32100c8b14119880e0ffc7c940e786a6500a066d0e10a2245d2065c2b3017d021e31c8031089100662548010801f032c149812901960a74043800f04fe08bc00c923f0329032e572829702520a8c043800f04fe032c470923f00320baa065c33515c100661cd8359108e006439940878a160a741458ade801f021c108814509520c6c08c81f904fe003c2f380e6801f021c108814509520c6c08c84a304fe0ea406680cb001e2afc9b080410c122542117cae505422da2108c211010e09fc165828904a2023ca03800b007e0804117944b05d2046400783a885d3161435c86e117b5016617480590a26143c873425185960194117c08704fe08042c2822f04a20c6c0fc85408513021c13f857905120bcc5e5825104010bce144808704fe114c100428982320c6c0fc82cb312a09fc54396a10512353a165c51d010e08042c28322850f0b6c86142518d722f6c68c88390e62337424e422f810e09fc5e58453023107c65b281f516c106cea9d876504ed039e1cf986f0281021e11780870402084404b827f010a039c2bd81f3050e129c28e8a0903e2153c0c181b3065e5dd428a8f8683e3025c108822f050e129c28e820101ce0ea413f8bcb05e6094416585ff03e1094612887bb08f507c625381f10b66113c19086a10d5a20b43c881c0864316dc2d984a70642120453e41f18b9613440f842f3905e1ec423d41f185ee0bcc0f883591ac90a1e18d82010422039c2bd81f3010a021c04b827f0a4213fc16c86091f59039e042822f010e0ea404b80e7050e308419b8fc4850f0a841438293065e321c6a48d0f1979039e1d4822f0402084404b8ca101cd08be0438ae5045e021c150832f0a0a3522117c22f010a021c10083a90422025c2c099570a5a30840fa86091f4914b610082110af607cc1d4858132ae0214043809703660cbc6f78f85250614547d14505810a08bc10882010752021c04b8deb0aaa0f642968505065e3082296c3370a5915566f587c108c215460f984391f89153e1088201010e301c253801d03e6042c04b851d010a04dc7bc4087853a0a2c14b82a304020ea4108809704fe02141958bcf17c2304c0fc837d0a9e182425386071f8a021c21c833703e637ec282454f810a025c7df43a982ee0a741d4417782ee301c1938bf688f70c843bd822d0eed114e00689a90b0a2f6c35c8d1917e611ec39b9447284a114c4ca98f68a9b0e7c2f397a08a8309fc1cf82890282179c108453d9f560ffc7da45379f8e102c7d5452d83ea3e9a292cf4f1ea20ffc7aa45239f8a3f1c2028fb48a43307c1508d948a3f147c825903707fe40b228fc51f2056100481a451f880a102c81342df85be33ba28ec27f316d146e318807c852319bc39a82908a172b941438b1a807300e401e821e85070a0c14b828b18dd0a0e64a8283199d0a3e6c28cd5051e368a284cb69051e2c6a18dcde10635046608c829d05420a4c64d411982320a6c1518bd0823304646134505981a0a746a241618a0a55340b08fa08a0b45d42038fa089fb051c33584150d9a22ac458879729f513ee035940689e700fc1ee861528bd13963a5893f07f91386072893687bf00241ef449f8952127a258c4b101f1137e4a894d101f11346a8094af2d564a2a267c0851ebd12f611980ce895b161456a449f8af2244a1bac375025112763c289c0892b110c19b8d9a890b22e4438446d97062e641d58b9c88cf1b9cae34463a176424428890b288bf144c7fd41738b9205ca18dc45f06360a3c5f1445f8636309a1fec3fd0d3111261fe943c841b0ff410643e987fa0fa2223c3fd26a910361fe860c812b103404a440f881e0252205c40b012902060408094888715bc04a44398aba0252204c4090129101e2038094880b101404a440388060252200c40101290ffe1ff80948823104404a442d8d220252210c39b0929105e154849e859b15cc166405186b60142015c02b14ad03b62e380ec882b016c23642bd88420af209ac67902690b1629b8d00846b0d6411a42138c9a084a03ec2c500f9))) (q (ReplayFast.packedGroup 6 0x46922e6c5cd0b9e174620591d28b9f10041ff91fe8b9b46842c185cb880a46da2e4d051104e414a2e0c3ff238916fe2d18405081646622dec275179505ce29c8173001634b22d8c505249d13a62ac8145077613a22d6c6512519169e32581551069168e8d191c30802477a04fd9212809004604f801083ef07dc008428f851e0042145c28b002105b60b680108b434a24008418983120042015c02b0021076e0ed8010895b12b4008454d8a9a0042270c4e100210a46148801084230844008449f893e00422cfc937002105ce0b980108b3b336c008445388a60042025c04b0021007600e80108b374a2c0084599a95e00422cad5d90021164e56a80108307060c008437786ee0042072c0e5002111162228010896f12dc008446188c200422c7cad700210b4e1698010854f0a9c0084349869200420fec1fd00210b3616680108b1b313c008418b8316004205dc0bb0021054e0a9801082a3054400845898c8a00422c3c5f10021161652880108b07334400845819a3200422bfc869002115f661c80108af7268c0084579aaee00422bbd631002115d64d780108ae71d54008457193ca00422b7c961002115b64a780108ad717f40084567b3460042002c0050021159663f80108ac75bdc0084561ab6a00422afd369002115769c780108ab74a5400845598bc600422abc573002115562c080108a9f15fc00845418af6004229ec579002114e62e480108a6f1614008452d8bca0042290c5e70021129e25380108947128c008451d8c16004228ac6070021144e30280108a17180400845058b9600421e5c3cb002113fe2ff80108697004433f85cb115e0d2c0e044fd950e0042273c0110b9619cc0cf44d19c0e1f8c6bc412bb00e04bc4404125953e0494c0b8f78824b04ac0929096899f01aca5842f385e6004225dc60900210fe601b9510808f4ac41fc804684a3094400844b3926a0042068c7c101a1051636480170d8104660a284b30232457a259c145023202547ca44758afa535423a44a98fd662f224ec6b10dd9124632980f8890b54047bd445d810a3d4a053c6bf087d027e053809f2529116e02d93c6882b47bc8d5840b23c9100e90291db080a48221e5c3bd078a334420791fe878b104404a91b6877b14dc7e2424d90f60f74126938087771b2400b926685e7182410142f18342503a176c5a3002e1b2216fc3a307c90a3e00694b30eea192c0ee9674851756d400692d08313019c0c4426b8c76056a0f3c5df07124864af7414383ce46d40a18fc4848701c41014241840607b44cf955e83b717242bf84f709ce13d4ca241d383b6074a11fc8450bda16e20b0c1611f3105de1dd8176841711a40249381329d06262e48091191215cc281416d8ce61b24362959302aa0ef20b3d1a723d610048e3415786762cca040c45d041e0f5200bc0170c9a1adc008808103ba4a9c06fc28b2359020600b86b10d6e1ad40d4864f2242193432586150c6646b48a799c3006e057c44f874b01020ef4061940b047e55ec8e5945f272e0a4a040c74b0c9647ec32491f50c9e44840a386150c664c748fc866b0d9a105443b90830f024e648fe91cb0ac21b2a02ad16922ea0ffc8c6402b83ce059a00bc64d0d621adc00b802b0966015495381e702d901567c8913f012a0152015c6b10d6e12cc00b864d0c2a0774a2f802b00ab18248a9402ba27e0ffc8a340178c2a1adc10593990d6a1ac406f931d0966192432594b3002e052425784570c9e193431981a900aa02040c482f31f963eac7c08fb50d9a00dcaa4889f114a1d2c0ab92c3005655ea0c4c45b222601948ba916905ba0ffc01b815f231a2294c6e92c30976429a040d19503ca3f3202ac07b01020bcc02a91bf0806476a02ac0550c66062488c91a12a92227c3a5935b27a6470417e86ca831301540a4840323b2447c33586cd2a92227c452874b10ee4b0c0c4802b87961e64015420b8d6a1adc35880df263a005c0d4820b099e193c326864b010a3f2c7e68fab1f02105401b872e84174c74324864b0c9e1934319845b2226060413b9075232245a48ca8243232600dc27e82de832300dc1e540df857a1ac435b80df0c9a06440f3c53d080e02548d04191896605b6304816799b633440a1c40323a1037e06f86b10d6e12cc0a180170c2e1854a2f97410d6e193430486b508b6059c02d81810c9e19243258633035208fc1d082732f22444cba598592802503c013816d113e1d2c52e818482db4c840af82db1469059e838906b07fe41b206fc6b10d6e12cc304818102da005c327813d10e2502c133826b03ce60e4a07813707ad005e0c086b10d6e12cc327864b0d6a005c0c881430d621adc25986490c96193c13f81e70d6a182406f820b211a059ca0540df84fe0194a0782f730b20f1406f833b067e0bb414d8c768323060413f81e7263a0644259827f0c12082c032940f05ee04dc09e8e0d04ea1244682420b84fe423413b828e8323050c259401783021ac435b84b30d6a031400b816702860a3a0b3c27f0c921ac435a816701ce4dd406f4017830209042428017018a185435b864f04fe079ca2f86b109661934324864b2966082c930940b02ce039c1d0827326ea5e440c882a3193e31dc3cf912d237e180c8ed41918322326a105c241018a09fc0c0864f0c9a192413b820b18e65684178420b8ea6) (q (ReplayFast.packedGroup 6 0x9c11680190196138400e80a50ab20ca420b840f07de16ec35c800d08a601ec05f827f04f60ab44ff940d073e58ac06282670ee61b7411580d90422224c0e3922515ee0dd442942119fc640240908ff88197084435c80270032029414e8d07062a003406582a90b02511c1f3823a81971ae401380191a0e2fccbbf80ca853b1ae4143c027107108d611a82870d1e40d2143c50f08bd08d6801904f0a2240ea108c521042108b605286b9004e006409b822d191214842b1858f046a15cccbe806f191a12c211ac315046a341a116c6b9004e0064207886307f637e4132843f0abe4ffc156822c84c32edc06542359912032e2af8488814b009c00c8489004e1ae441c8581003214e428287890d02137c06b80a50196443a052c0270d7220e400c85390a0a1e241fd868101ae09ec2c0806f0b4a16ac052962b06ba0d4c26f806b13fe509411a8d51057108d601386b91072006429c85050f120fec34080d704f60acc115903f024e3ff2115c46506560ee2052c27b004e006435c87890b0220e41fd84df00d627fc20e800d10261d3ca2598c727d2033c09e81a905665a84052822f05aa0984890840d264e18eca94416986de2f120b3c8390fea01ba09fc13f23a1056e01f95d482b304fc8e885d1234104fe2e7813e813f009c1748093013d04fe2e591b482070074a68858081fb0cfc5cd40f78a361682058c0270b1902be25d91f0808b14840a0403384424cdc1ec4027897600cc2a08537008a65dc08180df008a009c08185370a82019c52d809728020e6c0ee80170d52166c25488f28067040c02280af0a6e025c4168555016235ac0f181a904f615040f99977105e204c019811f2166146486240b1808a02bc29b809703c61554178813e815f150429b804532ee040c06f4045820614dc2a08555008a080c6c198b103424aca022c541060614dc08183d8804f144c05785370a82009c2aa8521008902be25d8027016215040578303024638c2058c0270a6e360a057c5370a82009c08184db060612ec1ef40278a6e040c25d80df0976009c29b855505e2353a01cc4bb2395009e28984bb020614dc2a08555102604dc09c82e7012e4c7c7078a5b05e206a4013803d2242059c057882f105a0774a4d86bb06320d5401c815b050e165407e80f7053a093a057c22b049e0b6c057904120524b1c81940af828e02bc0588b3b02b203d40fa889f20ee466402e800682cf14dc2a082e714b64c7c01e855505e2025c09c85130976040c1e3813f02d226fc11a92d90d2a5c943d881d9032e1e840b3984504710b9e25d84d1020712ec17385370aaa13d40818221266e00fca268097263e185430b8653045a0ab43b994810e99040e29b85550a52165c9d5810332da14dc01f944d09fe4c7c0a0410389ea165c29b803f263e4eac2aa93370ca614dc01f944d0a5212ec890948124c210d40488b41020625ea2cbc4f509760b9c29b822089ef0fd455e44f58aaa4f4410984bb1b5113b633993da85cf15042aa853705cd136e2a0853732ed00ce879909121c6448487a878109b600ca07bc2cf01ee1ba409440f7968a03dc5d444d18a6e037a25bc5130b71123e7118fb688c7155c07c84a30aae0ef21f8c44f08a207041f8802488c31c843928b2e881f156429e851c881335b42b3419f8a0a19f40cf43f58582287c15f43d9a35a0f648f8406184f601821efcf7521da103c871406187be155c2a799770a9e12ec030809701bd0f7e25d80610a9e025c2aa85570406228c100839b058e4eb4b0c981880c309ec25d855511461554030820083b714b4165406180c213dc27a82c705ea153c04b835303b608868f891cb08123efa0edc5570a9e4eb49cb8f6f1add01862aa806103b6228a030c55509ea0f7c27b806107e60884a8595e304010fce17b88a280c3155403043df8aaa153c364864d0d8e19cc43f806180c2228a1ecc40123950e9624784d08417082c1d241558a821564194844f2c8a05540e0438b91ea15641c584b70016002495783f50c2a0f64276846087170e2c43d42e7a5660fcc30a83de82b7025c0ee81e3035242cc82c909b2142448433894a3115622840698fed02b642ac30182071a35056ea008067012e078c8908e850352528410993f508e242fc17382450c82174c0ad846327560a1a18ec27b03e508f62cb8d230b2e08f418e414b8732052a2ecc4bf01d112368f48fbf080e472a0a7c48d089e1d0a08ec1a10239046608c954d029d03f642d80fc8baf475c8dd83ff24010f1625d83ca877b0ef41e291ff081e46d22ead42f0e2d08ae2ea90bc81fb385c38c822b01fa079443a45d5a1661004855459f83d20802277c9cb06a613ba1eac4db23450dc61d983d4856b11ec13d85bf03e60ad4048806709c10ad6072847b0a06168c04b859f26ca0dc415a43d5846e0f5215ac03b0ab2078c890851d034629d408b8169050e0ad21b8d3650b3e11ec01d85030ab2168c04b81e32242175428e81a314ea045c0b4828719fe0cac686417387b623d401484bf0ab214e42dc837107ba275c004817287b74ba41ec81cf07b61854b6382648bab07d419b91a28a07156429c85028b7f10e416c91c28b4716fc2d145d380fe5b8468d45a78a0a1226290851c85bb141424485af0a390a1e16e828689ab1b2426a85a71c25170605c80bf014616622dfc5bf0b82) (ReplayFast.packedGroup 6 0x129c07182370ed603d2071d2c503c604fa026c019094e383c02f84bb04f60134ac192c50a3e016c074813e809b017c25d827b094e0064071804d0eca1d842b5846501d2383c3a783b3012e06a419a91ff23a2449413586650c7622844a0833f0d2d013613d84bb00be038c00c8097094e383c07480ff0ed61aec026837081ff00643ba80f5acf604fa074c019094e025c21c81f3013602a407486bb0b9903a619b84431bea32c424a89831b99038e00c84a71c1e145407480e3026e4c7c01f805b0a3e1dac07a901d20420ffc80d405b894e016a07ac00d1c1e4a1c2d0828f01ce03d407f8439066e07cc04d828281ff0ecc8328c7481eb110c1d99065067631aa074c00d094e00643b0856b0516110c1bf837081c700642538e0f01c61dacb3d851f00b7016c14540e3801a4a1c2d0828f134a341202fc515097609ec29084a700324a9c02f8e0f07ee517ca44809b2b22299462e86210c2a187c005803d00761dd422a80e30b7214d407a835306ba0e6c4e29677001a03a442d40f58032522429084a714ca002ca2f861f08aa383c01e83f718ba1dd407185b90a6a00ec30a86212b22026c95381411c1a13bc13a967706c20d5c006885b062603a63e882d507ae0034253801901d241448a990f9240e0c241dc40e988860cdc24a82970635038e253884306b20d944e2967680bf0064953827b094e038c96283c3071607ac1af836500be064c2de8e2681c7145425d827b0a42129c00c80f52ce61dac15e80e3257e5534a9d99770cee004c0048a9902822c9c080835d06be03a429984550c4e202435d8bcb1c2903a61b996450a8603a436d84c502320edc5e540f580320f12071c019254e1dc40d940b38716148a054c1cf0137155c281408181f205cc132407b897e13a423140738352025c01381a90796009c26a806faa9a050a011c0270acd007eb3b9689100d001e00380c30ebe5db41d19579003e09ec296857b108a006401183fb058a63ec03782fb0dfe194c3818383020610fa037c52d0af655e401182c507f65bbc0d3801f000e030c3af87352eda0e8c42280190522270cba98c8900de341c101807b055e1c2423e4023800e030c3af87390e6a5db41d19579003e09ec296857b2dde211400c8141176e008c0e089c30f1601bc68383a90a265d2c25e402381861d7cbb683a32af25bbc29688450dfe194c381838304a60d9c117830f261211f4a2583a8803f001c296857b014a006400f853d018655e4bb6802309ba1d7c2d6807305220bec329865504060bdc061873500765a84074801b00f501ce040852d000e0294011957901861d7c39c801f0a7a1374bb696ef108a0064bb2880d00e61e2c28285b9090216c44ec82032e96033c51140818a5a001c052957901861ce439a801f0a7a0e8c384837d10320b2c3c581fb00f501ce29682912d1259dc9b7880d2e7901be24083e0803f14b400c851d000e15ec00f80c31aee1ce43af80d8803f15d400c856d000e59dc296857b014a1474072827b2dde030cbb6875f26de036432a9309037a167a003c0070a5a1abc14886bd014a09ec100400780de14f4296857b2dde2114abc83a3000e050428998c7176e03fcb078233019e0194039400782ce00643be827b0ee61cd405280070566007c1a480b30401007e00c877d000e0acc296857b2af20b14037853d04f61dcc39a8845014a01ecba981fb003e228a03dc52d108a115425b4007826e001a02ed2d100b70cfc232400780321df413d96ef0572001c045820c800f14b42bd9579058a01bc1d18513047e00643be827b2dde0ae40d481a7020e1f5c3b9853d09ba059c1bb854b0e721cd442280a50e9e084422a800b01365d4c054931105fa0a44c9983110c6609041b3807b086627fc8908369000e016c833906301023f5202dd32720f64f4c33888ab0e96228449f815f07fa0b6c82d4007a64e0864003805d00b64f4c45588a1070a4c5c1c8405ba64e44f407183f90892643c02d40e38252016c07a83ac80b73f94107909c800f051c0e88917110a227409882db02be227c45292c3000e44ec8a080812021001e3a5805b030a001c099943b048e092c07a80e30cce11247758350843308640af889f114a1d2c9618db1227a016c9e9827d2875086619d83351b21084603781670aba10cc106c167003228e20b3c06f0a7a00643be827b0ee614b42bd96ef108a059c15c9975017e55e426e94f111ce520405c82c50b61059e00c877d0432089c111856100de14f43b987390e6a14b42bd8845014a55e41d193c503b61e3438e9909038253c432e8a98824b2d3c1958b628207144c0e9406f84f601bc98480a50402006413d852d0ee65bbc037930901ca06f4abc8735138615d405289cf02060cc41958b6a820702fc5ac83b90b9101be00c877d0a5a1474abc85750ee61ce42bd80a500de5dfcba784dd0abe557c1329765289e5d2c210801b01fe0bdc13d810302430cfc19a8b428207055c5b540a58032009c35c80a50a5a15d451f85870b1e01bc2c040d9aefe4b2cba740a58b02009c00c80a50a42163c2b180e52cca1ae40b340cb8a42163a052c6b9004e006411680cb014a03e40818124814b032c00e80a50032009c2ac822d0652105c05f84e107de1ae406c820d04f60ab4a06822b2002412c0908ff0841b006422980a4838f083448c844881b3)))) (q (q (ReplayFast.packedGroup 6 0x8400196970cf200bc23b8072805f00bc2a285710286473409b813909ed003e03081a90042027c017804b0006003c05e8142801f012c03081a90042027c13d808901ce0b04007816081cf012c00180610352008404f802f0a8a09ec3648073005e15c423c85652e2a0df408b8176813f012c0108003013d030621c81f2813f02242914061809600840018061013d02f62b89365239a044a04fc01909190186025804c80b3128c05e404b8042000c02582f3097609ec03083cf009600840d48059013e0304a8094ff2f3e0d2c44740c180960084060409f879e00840d481750ef6060c3be8bcb115e121202cc061004e0162030c04b0042000c110404b84f606a409a804b00c2027c073802702964f441f9414b826a06a402580030042006406f40e78352009c0a586c9004e039a0a5c1a900c200840018019009614a406f404b803210c40254135804e06a436480e784f6016604184a300420c040d488a300b20afc1608e31247d01660da81cb1f2e04d40d7402183520084290944b04f6039c0a0839b00b2009c100405983520162073c1a9016a008404b93ff07a251c42ae827b01ce1c2415c8bcb2301039e0d480b50042512ca38827b057e288a05bc1f3331a01fa011c0270045012e05286a30d5e064a010c1a9016a141404b840f0352008404b80b50a420e7c025827b0a9a050403384d927fe53e41e8848b0b3616dc05b80e70d16067419940e783520b040fc8229061a0cca05bc43d05b9012e29081a9012e012c0d4802100ca53e4131833280b3013404b4021804202dc01f81a9000602d404b8487011e5e9421983cf04ee019c3bb894b00b202f6282840e80b309dc0f9805902965ef2010c0b7007e06a401080b5012e121cbd283cf124205ec0e140b784f606a405a80b709162afc2a640b78352008405b80e700ca53e405e40e7816e09dc07381a9004202f4ac096ab073e1eaa05bd419000606a405a8021087e009c05b88a300d25034a7c82f7128a194455a88ff325d02de0d480b500d2501c2cd940d29f250640018021087e0184013826904da02dc2db82f70ca250e410040b78352009c4514021816a063401040b58946025a010c0b5004202dc13b81870cf20e640be40b7957e166c2d7804b012d02d604b86491c3a012e21e859280431ddc4a584e68007008400184190099000e010804b000602d40ca855b0b5e164a05ac4a30a0a103c94c404b835213ec01080b5000602dc00180210b26012c3d340b5816a0084251850507ee106c212815e832714140e082170d85057e2078c00816b008425180b502be19dc212840882bf06a427d80b50006008425180f9016f14f40d340b58352057c00180210836141425180b7016a10641e784710326069e94c97d6832715646a383ef02de31b20b3c5210b71000e0d480210006128c28286770836193c0e0844f0bf65aac2cd411186de2d6a001c0210006109c29e9299111d000e0d48111094606a407c8003079e0f447c194ff2d4657842c940218042059c95381a9325a223a0b3c021254e06a404b97d6804701842c5402182ce06a4cbb86770ab2008c32780210032051400c807280471b1c0a386c48043059c95e8009002a65dc0d480212d4e166401183f10c9609ec2b781a107e500861fb92a70041059e0d4819332ee15640b341938352057c0c981a70cfa05cc0d981ab0cb614a4a7f8a0e836751cc2ac82e50365069e0d981a708d2064c0008565048a09ec50481a900324a9c15f839f07e9069e0c981a90a0a069c0d9865b0a5253fc03095e10a3906ce0d4815f03574a9cbeb41a78352057c95396b10391064e0d4815f254e3e0a0b9c6531391059e9f5814712dd057e035946082b705bc1e78028828f009c2b14143888211ea099c53d09c104c615a801c823b1c4c578871682332384596410388d216e41449610819b03348c641018cee051207fc07504c9032e1e980ca81eb06ac3e784eb168503a621484610db22c82065cd5f0fc63772059c81300d656440df401d803a0cfc13d8b6280bf006428e85630a7202041ed94890b4500765cd801d00be0294013801901660f6c290856281672e6c00c80ca80bf02940138019016500760528027003213f400e83db00be03a40409591107103a600c92bd07ee553408e405f814a009c00c805e81670e9c02fc5a3072a11ea02dc0070e9901362908592805712bc00cc019010a129c00c802b0ee21dbc13d804d012e383c0ec82ad0566383425d80b301ea017c0e285a101d2016c28f40e9a8be522404d965080bf02cc00c809700be517ca448a650c42185404d8b270f960e74682405f81d2017a07ac521007e4c7c04883dd0282004c32b835b06a60d7c1cd824d01c70bd468240b38032129c006883910765644074815b00bf006409f404d897600640158771094e00a405983bc805701342ce801900be013425d825104f6006421c81f3009a017c25d80e3005614842538019258a4ba4a4f864d0ae256fc22292a50cea20a425540e3894e0064b3980c304f610e40f98443009a017c25d85210d761a9407180bf25a21494974949f0ae256fc07a844481c700640719553005503d608b973081c7129c00c876b046e4b14015404d80be12ec13d84a70032025c707804d01c603d43b58daa81eb0064253843903e602a42e640e38032129c7078019012e) (q (ReplayFast.packedGroup 6 0x8a00bc01701d502962908147014902f66c1802c814b148400c8027014a163c09f802d017a20e4a14815882db0ab4011407796de178439089f52b762c6c062817700ee0d341c68b49164e07cc49d8989116a08541a081290dc62b9203bc52116de1c842f095bb02c22db44fa8b1b073e03140a081072b9601dc4c5898d15ca231c4ae8179025233ec0fc82a50dc60b0c0b641778a422dbc4fa8b1b073e1c842f095bb018a05040838343068a572c03b898b131a2b94463895d02f204a40fc82a50dc605b61398b4908d60c2a0b0c7210dce23e4069898506864bea0abcb6316d62414443896b11f648944c6895902da05845b787212b96055c1a1961316d905b65b18b1b02ba1c940ab8b6c82c30e840b081290b0a2db407684672f9602b457284f1166505860bc871f0aed055e0d1884312d625643a7817902520e040ab857d0a124a44526415792d625640bc8129110e26345b7925713ea11ac58d923f02ad014629085dd07462dac42295bb143a031458d814100a22db41f2815680a303142868b6b0b8e563c094815f12fe24bc1a08b3315ca5f9c152805082bf1b9c47e895d1a5603b207ec15d01fa345419f8b2a82bb2d8c68a8b1a82ab148401385b508b205ba0a5c5930059052639090c082871af4011413f8d76008a09ac32b169904be0e285952f6228aa095c5010316130cc4f4101804e162a065c023044a0404aaf80091405027e065884e804709ec01180a5013e2bd419f8ae4813f008c052833d013d048e00c8a38823b00645114071aa9a4af4038804482133dbc50480448207006420782988203006416b40c180321dca05ec02725d226dc41d40a9867e0d04572409f86822daa011c097003200d401680270046045c100409d80324dbc3af8490812b1484024865307c2047442486d12701021e51f80c081030564029c053005901ce257808080df0f2c037802c80d302340458024809f12fc2ab8085088610b404d84e91f8100360d1804f00b214f400688430ab2081c5e180bf04b62e4482882e100d22eac25f96670ba901a62b48bc7078e018e19a8b46809f00b408b804b86562d72006c00d067e2f1a01ec527005900ee0168423009e47a2016c063009600b401e803100d200ec5328127097604fa034c04b006212ec0344063809612ec031803100d3049c6cf4063807a025c0f1949b0076012c532944d292e012c016803d006212ec02a812723a2160c8929153210e180c46d82070412175c0399050809700b401e80970096526c0f181dd1a9e503c032806b239646b48909181229e420c30182070412346c824404b807a00b41ec806b281e353a016c04b005a353a025c03d007e024400a802d00c600f401f8091183200b402581a5004e50ca031c4fd2d4100b625d803d2cf600fc0188097183202440d4801300d2145401680a9293e4b141ee832d0872042c32b920123a2454c89293d3080622ac450815d2d9641449f890d0805b00f401f809100d2025c0d4944d183212ecb3d847900c600b42868acf0aca013c90091d1210e454c8ff9051224a19940ae889f0e964c9422d83ea809f049c018402d8a2a142c01e803f012201a402780970352513460c84bb2cf600c4196808708f200a421c810b021247448a9905127a614640a4809d1156481c43c8103005a4342043d0870a2241f2031c5150a1600f460c84bb2cf6084c567832d005210e41058d9e807b04ac25d8bde806f048c0184035891a0a4c01a91e923e210447df4035b2ee156427e851d0a0a4ba2018cead21ee006401884a3006a43ec01b90e90cee4afc08083f732ee00240138f790ab2055496690f9012a653c8724037a1ee00c425180371ef2101c04f4037806a43ec87b80310946526c870814321f20ffc8729553007e4014a2680d320bd00d687b809f21ee00c4251840b080a104487290e918323de2018c14321f200c40969096806300c486c814b21ee04bc7bc842321d210bc872814321f204d487d803b006e121c86e81b1006900de0978f79006243640a590f7084643a421790e5028643e409a90fb035200d641380370cca18e498a92c712820b549428449099a0262018c13521f6052c87b812f1ef2108c8748665085e43940a190f900624404413812d212e558417781a903aa4c5486e819b128224fc0319005250a4c94043855307d100c60978f79007a04d487d814b21ee108c8748665085e439431c814321f23ab43c9882109a600c484b818b006a23741e481c711be06a4286850f264a142c28a808f312a5e948818013009e583c82f84470b72125c97990fe806304d487d814321f220840a590f7025e3de421190e90cca10bc872815f035207540ef81b721ba43840188cc50179057e09a90fb028643e487b812f1ef200f424390dd029610bc872808f0026108c874866527e2401401881bb036d04be0a1812f21f1052e87b809f026a43ec20584050822439487484f31ef104d687b8019026a10ec2574143897643da09ad0f7003212bc21b812a822703e4267843e80830104cc380b881cf019412140bda00a4ea482f409f897643e2044c03f30b101ce23f986880c30f6425d8158809701fc1c7885d034100860109032805f00641ec400f801e0c72010d041080240a2007c2d90039000e025804d0112012c13d80210aa2003c03081a9013e05b4364827b0096) (ReplayFast.packedGroup 6 0x2c01a8007014a010440540098a4200dc00581430336064c00f8513006a008c00c81bb016e00241f181b700b6014c0d88011006201e44a383c08023002c0a18007004601b4008843303dd014e0058035028600dc0c98053001202dc00c80308023002c0a180230032080c008806880b700240058037006a02dc0a181930032016c33d8031806214648fe405b8a4200d400483e3001600dc01181bb0286066c00f8513000e02940b781c101ae132416885b900d65bec4054009806e002c0a18193006a019433e8009002a4a72004c521006e002c032801f0a26016c08180091539016e01b800b0286064c33e819b00b501ae290800b02ea00dc0d0819d0286064c01180190b661144237820300d25de416880f12cba07a41cf826f0281019600c91ca80a7002c00380a500a50086290800b0af6050c00380a51512024caac802080830e6c0224037803e002c0208433006e00647df4053b1b256c2020c521006a09ec0f9816d003e002c00380a50046006402980410aba06cc3b1845100d605041cd8065101607640ef84272242002c0a1802303521d3c018825d027623a431d83b509c901ae00581430032039c06740658082006409e8a388083014c0b6813f0016050c00380230082113c05180fb0e9a19f40db80b88083148400f8513001615ec032931902da04fc02040658a42014c00c85990e0a1c040b6813f001615ec05287cb008365d402093e90a4209ec052814106b60d4c1cd80e280a704fc05f8052807705b409f800b0286001cb44803a80bf14841b18ac880a70064007904880776364060402f8032412200fc521006a002c0a18007014a00642c9858d00fe00ec00f880b00a604fc00780bf046a00bc29080190016164c05f858d0af6050c00380a52ec605fc5d385530942413a029c521001600d401d80190a3a050c029401f8a4200ec00c851d006a002c0a1801f00a706840c9803d02e619f4ba7403d8016050c00c843f1bf205ea00fc5210076006401a858d00fe002c2c9857b0286001c052813f001e02fc1cd8045007a030400f93b302fe2e9c2a99050807b148400c858d00fe002c00380a52b62129411a403b8a4200642c6800b0b26050c00386190c42189c01d813f02da1c6c3a680c08077148431080190a3a002c01a814301b2068201ac5210016050c00380a5003214f402c849f01ca150c01a803b0c321ff401e813f02da1c6c29580c0807b148400c800b0a7a03942a1803b0f1a1ff409983ed093e01640a18007004606840c980d72d120e7c022821d29da07a201dc0350016006409983ed00b214f424f81430046070401e81a1032606fc01d809c807b1484052800b003204cc1f6853d01ca150c0038809006a103c0a1816d0e9a2b2c0608bb702f600ba01ac5210032002c09983ed0a7a03942a18143000e02943138617033620240b68acb04c200be01d80f88027019403380448017002c00c802d026e288c0b598b6801f09ec09f805c801709ec00581f3002602f4007802f00c1003e005800f003265dc8e540138a42007400c805f32ee16fa005c13f0032002c68d84fd006a08848e680de8017006427e8013017a148409f800b014a00642c68563174e021407080b31ea5004e00e801302da006401e949b09fa653c5db8a38807b0074009802f80a60742010c0a50e0a2a2404980c12ca21d32009c0190026122c3b683d8802704fc005802300320ad42ab801303ca03840104013827e002c00c80e108b9002e00c802f00d6048c005949b01bd002e080812300d600bc0a381310a26002c00985b3089e03ac29081b9022e6382009c52100320a142cc400b801604c42898101005e051c0ac816f0079002e29081310a2600642d98013032a598c6bd955d00161152009c0192c7e382c4ec800b8016004c0488abc8263048c035801902610406091806b099a006408081318b4e04c2091c4cd005e051ca2f8019006901ae266802f239a00b409b8213024500ce13d80a51a0900be26680a503aa0bc40178529033200fc98f944d04f601141cd82f91a0900be26681d505e2075c29081d50066133400c81830346210c2c68101005e517c035861f0122002c24c41838306075426680a500326484a2f83d8830700cc0ea8e0f099a0bc405280230032060c09f85610d56093c07a81f52355060e26680190066075470782f1154209ec02e4033899a075417880a50032060c24587050e0200bca2f992103ae00cc20a84d707aa10520ebc019218d060e0c18d1a80bb029402e4035806a00b4297810083ab13340ea852903a2008c95381ec83ab006419741d180320882019c101005a14bc01940d98a720362019c4bb0065011e0138046829f14140a741cf80320ea20e5c41d05d5035e00c80d68393153c19041c78742075a00bc1e5002d07160138548838709643694095814a02520dfc019093906ee00c82b0837302940f041b78946239a0dac53d1a8d05d60b681748367141450341b180322fca0d7c1b9004506ae29e9646810f09ec04341a7887e168a0c8c6470321060e09f8182820b029408241a58a9e086a0d0c5890045067653080228337006466e419580321de20c9c0190ef506360118af2831700745cc4187834629320bec023058105ee29c92ca82f3008c364417780460afa0acc6b10045051e3528022827f0acc01140eb876e))) (q (ReplayFast.packedGroup 6 0x2bd416f8b59178e292c1b6401d867a2bd4018836f31662f1c4258015018a0324595805b073e0a8c13d81210656071c5ac81290c5e0b1c19181f300920134007401580620a8c00a8bc502d262cc5e3801d02525ca4446401d806200540b498b3178e21145e282a304f600740358b2b02ee183c1c3872500a6234c46b86dd11762254090825701ba0df40b1977080d709ec15282fe803b00c400a816931662f1c1d18bc5003a1b7437e870f00a62cac0fc9797077e0482029c2a3070e1c9424d401d80620a8c090801d1656183c39288d311ae0a3445d88950d12095430d8a93030232cc57a401d874607e4b9697972e3e05c41df401580620a8c13d8843002a2f1c90d95f90bc20db41a3836b0dba0aec00e924b16862cac4fe97e6802b09ec1d196e10af2014c33d8015230201e4841404999821ba422b84bb0aee47d48c081510e3e1d0403796af00d601fc4469227101a46b48a791210006031c2e282fd032249440c2403f809200fc24740cf804e4d940aa8591089e059a065c4a3019e03e413281b507a214d40ad80cb0049033e03380fe8023009c0089429050d0006000812e80e70004039404f8002013a03dc00100f5032e29085b08183000427440bd8002067a058c521016102ee00081448173148425640b7800211b2059c0010a420bb2056c0010775029600082ce8147000411c40a18a420a9a04fc00103f9027629082cc8127000407440818002200a03fc00115a501e600082e280df00049b9406d800210aa035c0012c0501a600093d880cb1484b31405f8002498a02ec00124c1014e2908870808b000438c404180022d5a01ec001168100ee0008b68806f0004594403580022f02019c001178500c60008bbe805f00043a4402380022e2a00ac0010976128c0a280150021008639085e1089a0584618401f97362e344fa8b2a803b2e6c5b58bc70712486cae58347131a22fc448833d16560a9457a401b80022f0c1d58bc8803302b42784015856e002a008c08104a1003e16c843923a1002e290814a801300048ef91e309fa13b42738673239a053a003c0290a42141428e802d03122544144806e800b016401640018016050c0118019000200140b681a1032606c400480f7073e04dc0d780070a7a0164207810f013a02fc2d48a2900d1001e002816d001200041cf81af000e0a0409b811c801300cc003c005001605b40a181930002008c00c818f026e045c08690db04be07fc4b98069036e02ec0f54005801200140568001026e0064511800f0a42158c00081370016001c0528023003228e404684330ab611444b9880b09f247f2002c521005e00240008139001615ec0a18023003200440b28005017e612c09f81bf023606840c980a104620ebc4de84cb13b2144c00a4005803200040058143005e00440b28009000a14842b185050002002c2bd81430032097c94e80fb0c424d2400acf210b710016290800104f60024005819d050204342b18505002215ec9e68139000a050c0038023003206dc10185c1017227640508f2100be16c4b92836726920e0c31082f703be035a008c5210002002c2bd8143000e0064baa81a1018204fc05f856331b23c849a4848280131484000827b026e002c2bd80a50046006402c840f164e043c2d48009027e02fc00896a100d2077c05589451a0900462908019001614f407280a5000204dc2078059000a002401d8b27000e0044404853f037a15ec0a18023039603e2008c00b0a7a050c00c861507da06ac6fc855e80130064005840f0a7a050c00381a1007a0fb406b400584f600842b080bf0032017482440018a42001400d800b028600dc0cd800908aa064c0d0801f0a2615ec00881b100621484005814300460e7c02d826f03d2000432a995f0b7207043c7821c80230014c6380110ac20112008c0050016050c01b819b0046064c00380d70cf6631c11e8019002a00d4a58801d002201fa018c0f70d3602642649484800b1484005857b006a007c28980370012050c0c98005008235ec02f819b000e0e6c0368316800b14840028009001600dc0a181930af6008c01881bf0196014c13d800b02860294011859f02c63412018c005001200dc00581a10286064c003803108e5014e00581430032014a018c521000a00240058143006e064c0d0857b00321bfc065803100a74a5ca758202806300c409e8045806e002405f811c806301142908009001615ec0a18037032600140d086ff0196210c0cd801f0a2600d401197431af6073c02f808d06ce4b540f44005806e002c0d081430336064c00380230362001403680310ac203dc23e40318a4200d4005857b003e144c01b81a100120014705805f000e050c0c9819b00da008c018995f00a607aa018c00b000e050c0c9819b00da09c40d08023043a07a2002c0370016050c00f803500460014213929903dd0016005801d001200d400380a5004600640028561008601fc40580118062004202dc5211a2500460058007014a00d44058009006e068436e91dd00fe17740058007014a006404f83a5089a20fc2e3907b1df645ac87380d30a2e5542002c037001606c400481a1003e144c05280230022241c02d80f70d360014682405b8a4200240058143006e066c0d0802300321c6c329820300a7023454e40058a42210c1c9800506f61e1cab181d28023) (q (ReplayFast.packedGroup 6 0x643ac401b8e3e1f5cb9e801981b62dba00bc001067e00ea008c001067e000400b8b650ad2006402c8011007500660008b650ad2004c5b6803b002e07cc29d8011000e2ccc25180310002001c0f98b6516da1e745b791fb0fb66484a0d91fc802f000419f8001002e004c01d8b6516c22db42b486e70f3a608c4bf88fd12ba119c572801b003e112c34a812502ba0064076401f8002001c5b28b6d0f3a00ec5b086e7304625f448684e303e214f486780692195006e000800700762d845b2879d0dce608c4bf895d08ce2b9404c8a4f09e203f200bc001002607cc00b80f3001a00ec5b28b6111162db200bc01700361a5400ec00d040a000200dc0070002004c07a871d21ae0cfc22540178152000200ac01716c1004e006801316c2005416f8017800e000401d8b6302ae01da00ac001067e000404c8b65089615a486384bb21a1004e000800d00762d941a0833b06622b945998b4905be01f42d087b307362dbc1bc8197303230d408381f305562d8a008c085001f001c005802d001205e40079451022a045ca4d94011b323412007c007017619e40568179005a002452d80672936078c1cd83192802087a006c33f0001000e00380290a72026c2ab84bf02ce000c03d84691f6d000e0038557097e000a005c001085a02bc8ff40098b3a3efa003c813000100162a7804c800309ec005800116d5000e06080728003002c13d8b630016000451f827b00762dbc0018b61004227d45b68b1b078e2ccc00284b5064e2d22002c3c716660ce4572400384f6001c5b2803b147e2dbc390800509460024006800f15ca60ac00181493042112a007c721004e478c046800f02924c4409390f0801f009c09691e2801b128c0138fbd01065bd4572810f0d7e032a004c0a116da128c01d8a3f004e017c0018ae50d7e0024697810f0195002635f8a3f00ba00bc2518505004e02340458009019e069c2d984c70bb2009448081ff0156107cbaa81290dd20c12004c05d0a8e02f2002ca3f004e0cdc04280090b3a001490180b5026e04e4008805f002e00ba004c085147e009c00491e31f6e1a24017839f00260244a2c803f034d001e13d803b147e2dbc01382d31b6e2db40108b6100b2001a000c027001609ec0f9800d002a007c000801b0092128c1e68b6f03921c8400e82fd02160c9c59987c1034a03440fb84c1137a43c409c800f023500761e684a308ae009c5a4825900062b9435f843f0226341c94c91e3235247b48fb914d24ca52b200dcb6d16c205740108b6f038a030a000c02704f62bc43dc80a1025202fc232829b0002409200ac00d04f607cc0058015004e2d945b0855300362db41e3844b13c1006e2e1844d09721774013883f00422dbc0618f2d0e3e24740af81cc802b003413d81f3004e002c2828b65003e01242a984b9094602845b7829516da1c845a4853b23c62ccc02f802f00ba0b1c00187a515ca019467696fa801b002c13d803a80170054029801b001a02e40058035009200cc2838037073e009c00e8335008200f200ec27b0039003600a8053003600341b798b30092008c025400f84f6004c08a80750966003c0f9402386de62cc1518049004e09ec01181290dd233045978335168e335c163864303e657cc94e85dd001e128c0158bab0b8a03bc2a984b9069e470c4678493029900ae25180270f8224e425983cd014e023a011c04900c62384183829f01262cbc3c980c912124882006c2a3002a014c00d80490016008c5e4800d3166553c0158347131a238445f88911659008e02982a3002a006c024800b06da2f2200dc01500a6002c00d802305460db413d803904b65cac1154039808a02fc05190548047008c01a89830251006e00a801b00865cac01c404380360054029800b2e56030c09a871f2e561fec15198ea80370054029800b008e0a8c00d98b300560d1c1b5836f17da59fc08c8b448037012c5c8801b053e010c19e8af8808f00cc011801500a6002c4fa8039006e010c19e818c8083335c01cc32b008100aec59832b022100365a283251791002e13d83c70162002c015800d15e2054c08281870c3e1a9c01c847503e500e636e8099004e011c01c95f9059243442a98baa808f0a8c01c400d8016003402382970251011e13d81f3017e02c401583c70346009c02a87b9177601b402d8095071e04ac94e80470d7e05f4066813701a9016e3dc80b1004e09244a84055817e026402a8397025a414202ac0bf21a23fdc2a980e0801b02fc15083c7147e0b4c04c8129001a62cc01180a506fe3fda005c3c7004e09ecb7080a10016007c09b8139002202740388099035a2544109809703ca005c040805480a7005403580532e562e7c1c480b7078e016a035c18b054609ec0248b9f0712014c1cd805b078e335c5ce81f306de613c2ef81e711a627a43eb92231642549c43388e1134e04dc38f817d15d609e400183570385016e19a8b3880a70cac5a74049ae5628fc013857f0016021452d80871f89005600a8b9a80730cd401e403186fa0e8c28295790912027c0ed85310009007e01681f31ede0b6401c800e803b07cc084800e802b00545c6803104f60cf4090832b15ea2d64163801d178e0b7c5e2898301fa010c094401d802a2e3401882a30042007c1b68cfb1789005601882a3002a03140648b2b003a2f1419e81210656) (ReplayFast.packedGroup 3 0x9ec00e8001000e002c061871f00060044002841303e60cfc01d8b6116c6055c02840038002002c00180850886002400383a301660224ba5806128ba0c7cb9e40038002021422180030021002e005800d0029002e0088005000e000400680850886004401d8b6f009e07cc3ed834115ca001c01d800f0016002409480ad03ca0a6c8cb401180020cfc008801700262d94000812916da256c4bf895d0dd20a6c3ac801b00022db4094833116920cec599895b12fa24344bb890f00320ec40f98057023e57f42ee8b6280330004094829b16da1ba44ad897f12ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40675 : (runProg 6 (evenMask 217) (s40675,get4 s40675 0) p40675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h28 h40 h64 h72 h76 h78 h79 h80 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3043,Z6926,(R u1 Z3 1)⟩,⟨(R u93 Z1083 93),Z4273,(R (R Z7826 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1821,Z5349,Z1821,Z1821⟩,⟨(R u80 Z2470 80),Z5860,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u8 Z154 8),Z3328,(R Z7147 u40 40),(R u8 Z154 8)⟩,⟨Z1203,(R Z4522 u103 103),Z1203,Z1203⟩,⟨Z1967,Z5437,Z1967,Z1967⟩,⟨(R u113 Z2615 113),Z6196,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3679,(R (R Z7396 u64 64) u128 128),(R (R Z508 u76 76) u78 78)⟩,⟨(R u28 Z1368 28),(R (R Z5091 u14 14) u78 78),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2183,Z5592,Z2183,Z2183⟩,⟨Z2772,Z6576,Z2772,Z2772⟩⟩,⟨⟨Z936,Z3878,(R (R (R Z7666 u40 40) u64 64) u128 128),Z936⟩,⟨(R u93 Z1535 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2280,Z5711,Z2280,Z2280⟩,⟨(R u49 Z2895 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3066,Z6975,(R u65 Z31 65)⟩,⟨Z1132,Z4311,Z1132,Z1132⟩,⟨Z1850,Z5366,Z1850,Z1850⟩,⟨(R u113 Z2512 113),Z5968,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3489,(R Z7230 u40 40),(R u65 Z226 65)⟩,⟨(R u8 Z1220 8),Z4579,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2003,Z5464,Z2003,Z2003⟩,⟨Z2659,Z6268,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z569 12),Z3738,(R (R (R Z7545 u40 40) u64 64) u128 128),(R u12 Z569 12)⟩,⟨Z1412,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1412,Z1412⟩,⟨Z2213,Z5616,Z2213,Z2213⟩,⟨Z2795,(R (R (R Z6628 u40 40) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z984,(R (R Z4133 u14 14) u78 78),(R (R Z7740 u64 64) u128 128),Z984⟩,⟨(R u93 Z1594 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2310 45),Z5743,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2961,(R (R Z6828 u64 64) u128 128),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 (R u29 Z3121 29) 45),(R Z7010 u40 40),(R u65 Z66 65)⟩,⟨Z1154,(R Z4390 u103 103),Z1154,Z1154⟩,⟨Z1866,Z5385,Z1866,Z1866⟩,⟨(R u49 Z2529 49),(R (R Z6025 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3542,(R Z7268 u40 40),(R Z298 u78 78)⟩,⟨(R Z1253 u72 72),Z4656,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u109 Z2115 109),(R Z5524 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2675,Z6432,Z2675,Z2675⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3794,Z7600,(R u79 (R Z776 u77 77) 79)⟩,⟨(R u28 (R u12 Z1433 12) 28),(R (R Z5123 u14 14) u78 78),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨Z2237,Z5654,Z2237,Z2237⟩,⟨Z2831,Z6692,Z2831,Z2831⟩⟩,⟨⟨Z1001,(R (R Z4155 u14 14) u78 78),(R (R Z7768 u64 64) u128 128),Z1001⟩,⟨Z1723,(R (R Z5188 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u45 Z2332 45),Z5785,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2988,Z6863,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3232 u64 64),(R (R Z7094 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1179,Z4474,Z1179,Z1179⟩,⟨(R Z1946 u40 40),Z5411,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2576 49),Z6124,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3633,(R (R Z7342 u64 64) u128 128),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1327,(R (R Z5075 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2159,(R Z5560 u103 103),Z2159,Z2159⟩,⟨Z2742,Z6533,Z2742,Z2742⟩⟩,⟨⟨Z908,Z3842,(R Z7644 u40 40),Z908⟩,⟨(R u93 Z1493 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2253,Z5679,Z2253,Z2253⟩,⟨Z2869,Z6748,Z2869,Z2869⟩⟩,⟨⟨Z1028,(R (R Z4178 u14 14) u78 78),(R Z7798 u40 40),Z1028⟩,⟨Z1763,Z5328,Z1763,Z1763⟩,⟨(R u45 Z2396 45),(R Z5820 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3011,(R (R Z6900 u64 64) u128 128),Z3011,Z3011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3047,Z6952,(R u65 Z19 65)⟩,⟨Z1107,Z4280,(R (R Z7841 u64 64) u128 128),Z1107⟩,⟨Z1828,Z5353,Z1828,Z1828⟩,⟨(R u80 Z2479 80),Z5878,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u12 Z161 12),Z3337,(R (R Z7162 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1208,Z4542,Z1208,Z1208⟩,⟨Z1972,Z5444,Z1972,Z1972⟩,⟨Z2628,Z6212,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z516 12),Z3688,Z7495,(R u12 Z516 12)⟩,⟨Z1380,(R (R Z5095 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2187,Z5598,Z2187,Z2187⟩,⟨Z2776,Z6592,Z2776,Z2776⟩⟩,⟨⟨Z959,Z3882,Z7670,Z959⟩,⟨(R u29 Z1557 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2291 u76 76),(R Z5717 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u113 Z2928 113),(R Z6810 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3080,(R Z6993 u40 40),(R u1 Z38 1)⟩,⟨Z1136,Z4326,Z1136,Z1136⟩,⟨Z1854,Z5370,Z1854,Z1854⟩,⟨(R u113 Z2516 113),Z5989,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3498,Z7248,(R u65 Z239 65)⟩,⟨Z1231,Z4595,Z1231,Z1231⟩,⟨Z2073,Z5477,Z2073,Z2073⟩,⟨Z2663,Z6284,Z2663,Z2663⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z3759,(R (R Z7560 u64 64) u128 128),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u28 Z1418 28),(R (R Z5111 u14 14) u78 78),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2220,(R Z5630 u103 103),Z2220,Z2220⟩,⟨Z2802,Z6644,Z2802,Z2802⟩⟩,⟨⟨Z989,(R (R Z4138 u14 14) u78 78),(R Z7744 u40 40),Z989⟩,⟨(R u80 Z1640 80),(R (R Z5176 u14 14) u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2315 109),Z5755,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2970,Z6842,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 (R u93 Z3151 93) 109),(R (R (R Z7015 u40 40) u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1161,Z4414,Z1161,Z1161⟩,⟨Z1870,(R Z5395 u103 103),Z1870,Z1870⟩,⟨(R u113 Z2549 113),Z6064,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3589,Z7272,(R u8 Z310 8)⟩,⟨(R u93 Z1286 93),Z4680,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5529,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2679,(R (R Z6448 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3810,(R Z7606 u40 40),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1471 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,Z5659,Z2241,Z2241⟩,⟨(R Z2837 u103 103),(R (R Z6708 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z1005,(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z7774 u40 40),Z1005⟩,⟨Z1736,(R (R Z5192 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u109 Z2356 109),(R Z5795 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2992,(R (R Z6877 u64 64) u128 128),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3237,(R (R Z7106 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1186,(R Z4483 u103 103),Z1186,Z1186⟩,⟨Z1951,Z5416,Z1951,Z1951⟩,⟨(R u49 Z2587 49),Z6144,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3642,(R (R Z7369 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5079 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2165,Z5573,Z2165,Z2165⟩,⟨Z2749,Z6544,Z2749,Z2749⟩⟩,⟨⟨Z923,Z3849,(R (R Z7651 u64 64) u128 128),Z923⟩,⟨Z1500,(R (R Z5144 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u12 Z2258 12),Z5694,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2876,Z6760,Z2876,Z2876⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4183 u14 14) u78 78),(R (R (R Z7802 u40 40) u64 64) u128 128),(R Z1037 u92 92)⟩,⟨Z1789,Z5334,Z1789,Z1789⟩,⟨(R u109 Z2420 109),Z5838,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3028,Z6907,Z3028,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3051,Z6962,(R u65 Z23 65)⟩,⟨Z1116,Z4297,(R (R Z7850 u64 64) u128 128),Z1116⟩,⟨Z1838,Z5358,Z1838,Z1838⟩,⟨(R u49 Z2496 49),Z5906,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3392,(R Z7180 u40 40),(R (R Z189 u72 72) u76 76)⟩,⟨Z1212,Z4556,Z1212,Z1212⟩,⟨Z1976,Z5455,Z1976,Z1976⟩,⟨Z2645,Z6228,Z2645,Z2645⟩⟩,⟨⟨Z554,Z3718,Z7507,Z554⟩,⟨Z1402,(R (R Z5099 u14 14) u78 78),Z1402,Z1402⟩,⟨Z2198,Z5604,Z2198,Z2198⟩,⟨Z2780,(R Z6604 u40 40),Z2780,Z2780⟩⟩,⟨⟨Z968,Z3958,(R (R Z7681 u64 64) u128 128),Z968⟩,⟨(R u93 Z1580 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2297 45),Z5722,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2942,(R (R Z6817 u64 64) u128 128),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3099 u128 128),(R (R Z7000 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1141,Z4350,Z1141,Z1141⟩,⟨Z1858,Z5376,Z1858,Z1858⟩,⟨(R u113 Z2521 113),(R Z6000 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3506,(R (R Z7256 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1238,Z4616,Z1238,Z1238⟩,⟨(R (R Z2080 u72 72) u103 103),Z5491,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2667,Z6392,Z2667,Z2667⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3763,(R Z7570 u40 40),(R (R u12 Z587 12) u16 16)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R (R Z5115 u14 14) u78 78),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2225,Z5640,Z2225,Z2225⟩,⟨Z2809,(R (R Z6652 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨Z993,(R (R Z4143 u14 14) u78 78),Z7749,Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5180 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2320 109),Z5769,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2976,Z6850,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3181 u64 64),(R (R Z7021 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1169,Z4432,Z1169,Z1169⟩,⟨(R u109 Z1906 109),Z5399,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2553 113),Z6084,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3613,(R (R Z7277 u64 64) u128 128),(R u8 Z354 8)⟩,⟨(R u93 Z1299 93),Z4709,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2145,Z5536,Z2145,Z2145⟩,⟨(R u113 Z2713 113),Z6468,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3816,Z7614,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1483 29),(R (R Z5131 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2245,Z5666,Z2245,Z2245⟩,⟨Z2841,Z6722,Z2841,Z2841⟩⟩,⟨⟨(R u28 Z1009 28),(R (R Z4167 u14 14) u78 78),(R (R Z7781 u64 64) u128 128),(R u28 Z1009 28)⟩,⟨Z1751,Z5316,Z1751,Z1751⟩,⟨(R u109 Z2361 109),Z5803,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2996,Z6885,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3261 u128 128),Z7111,(R u65 Z127 65)⟩,⟨Z1194,Z4502,Z1194,Z1194⟩,⟨Z1957,Z5425,Z1957,Z1957⟩,⟨(R u49 Z2591 49),Z6160,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3651,(R Z7373 u40 40),(R Z455 u77 77)⟩,⟨(R Z1354 u92 92),(R (R Z5083 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2174,Z5582,Z2174,Z2174⟩,⟨Z2757,Z6556,Z2757,Z2757⟩⟩,⟨⟨Z927,Z3861,Z7655,Z927⟩,⟨(R u29 Z1505 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2263,Z5699,Z2263,Z2263⟩,⟨Z2885,Z6767,Z2885,Z2885⟩⟩,⟨⟨(R Z1041 u92 92),(R (R Z4188 u14 14) u78 78),(R (R (R Z7807 u40 40) u64 64) u128 128),(R Z1041 u92 92)⟩,⟨Z1811,Z5338,Z1811,Z1811⟩,⟨(R (R Z2456 u40 40) u64 64),Z5848,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3032,Z6911,Z3032,Z3032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u28 Z3056 28),(R (R Z6970 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1124,Z4306,Z1124,Z1124⟩,⟨Z1846,Z5362,Z1846,Z1846⟩,⟨(R u113 Z2508 113),(R (R Z5950 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3399,Z7203,(R (R Z193 u72 72) u76 76)⟩,⟨Z1216,Z4573,Z1216,Z1216⟩,⟨(R Z1998 u40 40),Z5459,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2651,Z6248,Z2651,Z2651⟩⟩,⟨⟨Z558,Z3726,(R (R Z7530 u64 64) u128 128),Z558⟩,⟨(R Z1408 u92 92),(R (R Z5103 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2209,Z5611,Z2209,Z2209⟩,⟨Z2784,(R Z6620 u40 40),Z2784,Z2784⟩⟩,⟨⟨Z972,(R (R Z4128 u14 14) u78 78),(R Z7733 u40 40),Z972⟩,⟨(R u93 Z1590 93),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2302 45),Z5734,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2952,Z6822,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3103 u92 92) u128 128),Z7004,(R u65 Z62 65)⟩,⟨Z1145,Z4364,Z1145,Z1145⟩,⟨Z1862,Z5380,Z1862,Z1862⟩,⟨(R u49 Z2525 49),Z6012,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3533,(R (R Z7264 u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1248 u72 72),(R Z4644 u103 103),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u45 Z2084 45),Z5503,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2671,Z6416,Z2671,Z2671⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3769,(R (R Z7577 u64 64) u128 128),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨Z2232,Z5644,Z2232,Z2232⟩,⟨Z2818,(R (R Z6672 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u28 Z997 28),(R (R Z4148 u14 14) u78 78),Z7760,(R u28 Z997 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5184 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5775,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2984,(R Z6857 u40 40),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3206 u128 128),(R Z7045 u40 40),(R u1 Z99 1)⟩,⟨Z1173,Z4460,Z1173,Z1173⟩,⟨Z1930,Z5404,Z1930,Z1930⟩,⟨(R u113 Z2557 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3618,(R (R Z7319 u64 64) u128 128),(R (R u8 Z374 8) u16 16)⟩,⟨(R u28 Z1311 28),Z4727,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2154,Z5544,Z2154,Z2154⟩,⟨(R u113 Z2726 113),Z6481,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z904,Z3826,(R (R Z7629 u64 64) u128 128),Z904⟩,⟨(R u93 Z1488 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2249 12),Z5671,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6736,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z1021,(R (R Z4172 u14 14) u78 78),(R (R Z7793 u64 64) u128 128),Z1021⟩,⟨Z1759,Z5321,Z1759,Z1759⟩,⟨(R u45 Z2384 45),Z5813,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3000,Z6892,Z3000,Z3000⟩⟩⟩,⟨⟨⟨Z139,Z3319,(R (R Z7136 u64 64) u128 128),Z139⟩,⟨Z1198,Z4510,Z1198,Z1198⟩,⟨Z1963,Z5433,Z1963,Z1963⟩,⟨(R u113 Z2605 113),Z6180,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,Z3671,(R (R Z7382 u64 64) u128 128),Z495⟩,⟨Z1358,(R (R Z5087 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2178,Z5587,Z2178,Z2178⟩,⟨Z2768,(R (R Z6568 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z931,Z3874,(R Z7661 u40 40),Z931⟩,⟨(R u93 Z1528 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2273,Z5705,Z2273,Z2273⟩,⟨(R Z2890 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4260,(R (R (R Z7814 u40 40) u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1815,Z5342,Z1815,Z1815⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5852,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3037,Z6918,Z3037,Z3037⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3044,Z6930,(R u1 Z6 1)⟩,⟨(R u93 Z1088 93),Z4274,(R (R Z7829 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨Z1822,Z5350,Z1822,Z1822⟩,⟨Z2472,Z5869,Z2472,Z2472⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),Z3331,(R (R (R Z7151 u40 40) u64 64) u128 128),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u8 Z1204 8),(R Z4524 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1968,Z5438,Z1968,Z1968⟩,⟨(R u113 Z2616 113),Z6200,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3680,(R (R Z7397 u64 64) u128 128),(R Z509 u76 76)⟩,⟨(R u28 Z1369 28),(R (R Z5092 u14 14) u78 78),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2184,Z5594,Z2184,Z2184⟩,⟨Z2773,Z6580,Z2773,Z2773⟩⟩,⟨⟨Z941,Z3879,Z7667,Z941⟩,⟨(R Z1552 u78 78),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2282,Z5713,Z2282,Z2282⟩,⟨(R u49 Z2907 49),Z6806,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z3067 28),Z6979,(R u65 Z32 65)⟩,⟨Z1133,Z4312,Z1133,Z1133⟩,⟨Z1851,Z5367,Z1851,Z1851⟩,⟨(R u113 Z2513 113),Z5980,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3493,Z7231,(R u65 Z227 65)⟩,⟨(R u8 Z1221 8),Z4580,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2067,Z5467,Z2067,Z2067⟩,⟨Z2660,Z6272,Z2660,Z2660⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z3739,Z7547,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u28 Z1414 28),(R (R Z5108 u14 14) u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2214,Z5618,Z2214,Z2214⟩,⟨Z2796,Z6632,Z2796,Z2796⟩⟩,⟨⟨Z985,(R (R Z4134 u14 14) u78 78),(R Z7741 u40 40),Z985⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5173 u14 14) u78 78),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2312 45),Z5747,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2962,Z6839,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 (R u93 Z3141 93) 109),(R Z7011 u40 40),(R u65 Z67 65)⟩,⟨Z1155,(R Z4392 u103 103),Z1155,Z1155⟩,⟨Z1867,(R Z5390 u103 103),Z1867,Z1867⟩,⟨(R u49 Z2530 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3543,(R Z7269 u40 40),(R (R Z299 u72 72) u78 78)⟩,⟨Z1254,Z4664,Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z5526,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2676,Z6436,Z2676,Z2676⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3795,Z7601,(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1468 29),(R (R Z5124 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2238,(R Z5655 u103 103),Z2238,Z2238⟩,⟨(R Z2834 u103 103),Z6696,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z1002,(R (R Z4156 u14 14) u78 78),(R Z7769 u40 40),Z1002⟩,⟨Z1733,(R (R Z5189 u14 14) u78 78),Z1733,Z1733⟩,⟨(R u45 Z2334 45),(R Z5790 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2989,Z6865,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3233 u64 64),Z7097,(R u1 Z104 1)⟩,⟨Z1180,Z4475,Z1180,Z1180⟩,⟨(R Z1947 u40 40),Z5412,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2577 49),Z6132,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3637,(R Z7354 u40 40),(R u1 Z414 1)⟩,⟨Z1332,(R (R Z5076 u14 14) u78 78),Z1332,Z1332⟩,⟨Z2160,(R Z5563 u103 103),Z2160,Z2160⟩,⟨Z2744,Z6536,Z2744,Z2744⟩⟩,⟨⟨Z920,Z3843,Z7645,Z920⟩,⟨(R u93 Z1495 93),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2254,(R Z5680 u103 103),Z2254,Z2254⟩,⟨Z2870,Z6752,Z2870,Z2870⟩⟩,⟨⟨Z1031,(R (R Z4179 u14 14) u78 78),(R Z7799 u40 40),Z1031⟩,⟨Z1765,Z5329,Z1765,Z1765⟩,⟨(R u109 Z2409 109),(R Z5822 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3018,Z6903,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3048,Z6954,(R u65 Z20 65)⟩,⟨Z1108,(R Z4284 u103 103),(R (R Z7842 u64 64) u128 128),Z1108⟩,⟨Z1832,Z5354,Z1832,Z1832⟩,⟨(R Z2482 u128 128),Z5886,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z177,Z3339,(R (R Z7169 u64 64) u128 128),Z177⟩,⟨(R u8 Z1209 8),Z4546,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1973,Z5445,Z1973,Z1973⟩,⟨Z2640,Z6216,Z2640,Z2640⟩⟩,⟨⟨(R u12 Z522 12),Z3708,(R (R Z7500 u64 64) u128 128),(R u12 Z522 12)⟩,⟨Z1386,(R (R Z5096 u14 14) u78 78),Z1386,Z1386⟩,⟨Z2188,Z5599,Z2188,Z2188⟩,⟨Z2777,Z6596,Z2777,Z2777⟩⟩,⟨⟨Z960,Z3883,Z7671,Z960⟩,⟨(R u29 Z1564 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2292 u76 76),Z5719,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u113 Z2933 113),Z6811,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3081,Z6994,(R u1 Z39 1)⟩,⟨Z1138,Z4332,Z1138,Z1138⟩,⟨Z1855,Z5373,Z1855,Z1855⟩,⟨(R u113 Z2517 113),Z5992,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3500,(R Z7249 u40 40),(R Z244 u77 77)⟩,⟨Z1232,Z4599,Z1232,Z1232⟩,⟨(R Z2077 u103 103),Z5478,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2664,Z6288,Z2664,Z2664⟩⟩,⟨⟨(R u12 Z580 12),Z3760,(R (R Z7563 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5112 u14 14) u78 78),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2222,Z5634,Z2222,Z2222⟩,⟨Z2804,Z6648,Z2804,Z2804⟩⟩,⟨⟨Z990,(R (R Z4139 u14 14) u78 78),(R Z7745 u40 40),Z990⟩,⟨(R u80 Z1646 80),(R (R Z5177 u14 14) u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2316 109),(R Z5762 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2972,(R (R Z6847 u64 64) u128 128),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3158,Z7016,(R u65 Z71 65)⟩,⟨Z1165,Z4418,Z1165,Z1165⟩,⟨Z1871,(R Z5396 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2550 113),Z6068,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3591,Z7273,(R u79 Z340 79)⟩,⟨(R u93 Z1287 93),Z4681,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5531,Z2133,Z2133⟩,⟨Z2680,Z6456,Z2680,Z2680⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3811,(R Z7607 u40 40),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1472 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2242,Z5660,Z2242,Z2242⟩,⟨(R Z2838 u103 103),(R (R Z6712 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u28 Z1006 28),(R (R Z4163 u14 14) u78 78),(R (R (R Z7775 u40 40) u64 64) u128 128),(R u28 Z1006 28)⟩,⟨Z1737,Z5313,Z1737,Z1737⟩,⟨(R u109 Z2357 109),Z5796,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2993,(R (R Z6880 u64 64) u128 128),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3258 u128 128),Z7108,(R u65 Z118 65)⟩,⟨Z1190,Z4491,Z1190,Z1190⟩,⟨Z1953,Z5418,Z1953,Z1953⟩,⟨(R u49 Z2588 49),Z6148,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3644,(R Z7370 u40 40),(R u65 Z446 65)⟩,⟨Z1350,(R (R (R Z5080 u14 14) u78 78) u103 103),Z1350,Z1350⟩,⟨Z2166,Z5574,Z2166,Z2166⟩,⟨Z2750,Z6547,Z2750,Z2750⟩⟩,⟨⟨Z924,Z3854,(R Z7652 u40 40),Z924⟩,⟨(R u29 Z1501 29),(R (R Z5145 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u12 Z2260 12),Z5695,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2878,Z6762,Z2878,Z2878⟩⟩,⟨⟨Z1038,(R (R Z4184 u14 14) u78 78),(R Z7803 u40 40),Z1038⟩,⟨Z1791,Z5335,Z1791,Z1791⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5840,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3029,Z6908,Z3029,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3052,(R Z6963 u40 40),(R u65 Z24 65)⟩,⟨Z1117,Z4300,(R (R Z7852 u64 64) u128 128),Z1117⟩,⟨(R Z1840 u40 40),Z5359,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2505 49),(R Z5922 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3393,Z7181,(R Z190 u72 72)⟩,⟨(R u8 Z1213 8),(R Z4560 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1989,(R Z5456 u103 103),Z1989,Z1989⟩,⟨Z2646,(R (R Z6229 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u79 Z555 79),Z3719,(R (R Z7511 u64 64) u128 128),(R u79 Z555 79)⟩,⟨Z1403,(R (R Z5100 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2199,Z5605,Z2199,Z2199⟩,⟨Z2781,(R Z6608 u40 40),Z2781,Z2781⟩⟩,⟨⟨Z969,(R (R Z4125 u14 14) u78 78),(R (R Z7684 u64 64) u128 128),Z969⟩,⟨(R u93 Z1581 93),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2298 45),(R Z5725 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2946,Z6819,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3100 u92 92) u128 128),(R Z7001 u40 40),(R u1 Z43 1)⟩,⟨Z1142,Z4352,Z1142,Z1142⟩,⟨Z1859,Z5377,Z1859,Z1859⟩,⟨Z2522,Z6001,Z2522,Z2522⟩⟩,⟨⟨(R Z272 u14 14),Z3527,(R Z7257 u40 40),(R Z272 u14 14)⟩,⟨Z1240,Z4620,Z1240,Z1240⟩,⟨(R (R Z2081 u72 72) u103 103),Z5495,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2668,(R (R Z6400 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3764,Z7571,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u28 Z1424 28),(R (R Z5116 u14 14) u78 78),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2229,Z5641,Z2229,Z2229⟩,⟨Z2810,Z6656,Z2810,Z2810⟩⟩,⟨⟨(R u28 Z994 28),(R (R Z4144 u14 14) u78 78),Z7751,(R u28 Z994 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5181 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2322 109),Z5770,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2979,Z6853,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3182 u64 64),(R (R Z7026 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1170,Z4444,Z1170,Z1170⟩,⟨(R u109 Z1917 109),Z5400,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2554 113),Z6088,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3614,(R (R Z7282 u64 64) u128 128),(R u8 Z356 8)⟩,⟨Z1304,Z4712,Z1304,Z1304⟩,⟨Z2150,Z5538,Z2150,Z2150⟩,⟨(R u113 Z2714 113),Z6472,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z883,Z3817,(R (R Z7617 u64 64) u128 128),Z883⟩,⟨(R u93 Z1484 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2246 12),Z5668,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2844,(R Z6723 u40 40),Z2844,Z2844⟩⟩,⟨⟨Z1016,(R (R Z4168 u14 14) u78 78),(R (R Z7786 u64 64) u128 128),Z1016⟩,⟨Z1752,Z5317,Z1752,Z1752⟩,⟨(R u109 Z2363 109),Z5804,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2997,Z6887,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3263,Z7114,(R u65 Z128 65)⟩,⟨Z1195,Z4503,Z1195,Z1195⟩,⟨Z1960,Z5427,Z1960,Z1960⟩,⟨(R u113 Z2602 113),Z6164,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3652,(R Z7374 u40 40),Z459⟩,⟨(R Z1355 u92 92),(R (R Z5084 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2175,Z5584,Z2175,Z2175⟩,⟨Z2762,Z6560,Z2762,Z2762⟩⟩,⟨⟨Z928,Z3866,Z7657,Z928⟩,⟨(R u29 Z1507 29),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2269,Z5702,Z2269,Z2269⟩,⟨(R Z2887 u128 128),Z6770,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z1042,Z4254,(R Z7808 u40 40),Z1042⟩,⟨(R Z1812 u103 103),Z5339,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5849,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3033,Z6912,Z3033,Z3033⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3060,Z6972,(R u65 Z28 65)⟩,⟨Z1125,Z4308,Z1125,Z1125⟩,⟨Z1847,Z5363,Z1847,Z1847⟩,⟨(R u113 Z2509 113),Z5956,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z3434,(R Z7219 u40 40),Z194⟩,⟨(R u8 Z1217 8),Z4576,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1999 u40 40),Z5460,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2652,Z6256,Z2652,Z2652⟩⟩,⟨⟨(R Z562 u76 76),Z3733,Z7534,(R Z562 u76 76)⟩,⟨(R Z1409 u92 92),(R (R Z5104 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2210,Z5613,Z2210,Z2210⟩,⟨Z2785,(R Z6624 u40 40),Z2785,Z2785⟩⟩,⟨⟨Z979,(R (R Z4130 u14 14) u78 78),Z7734,Z979⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R (R Z5169 u14 14) u78 78) u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2303 45),Z5735,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2953,Z6823,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3104 u92 92) u128 128),Z7007,(R u65 Z63 65)⟩,⟨Z1146,Z4374,Z1146,Z1146⟩,⟨Z1863,Z5381,Z1863,Z1863⟩,⟨(R u49 Z2526 49),Z6016,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3536,(R Z7265 u40 40),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1250 u72 72),(R Z4647 u103 103),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u45 Z2089 45),Z5505,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2672,(R Z6420 u40 40),Z2672,Z2672⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z3773,Z7588,(R u80 (R u79 Z757 79) 80)⟩,⟨(R u28 (R u12 Z1429 12) 28),(R (R Z5120 u14 14) u78 78),(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨Z2234,Z5648,Z2234,Z2234⟩,⟨Z2820,Z6676,Z2820,Z2820⟩⟩,⟨⟨(R u28 Z998 28),(R (R Z4151 u14 14) u78 78),(R (R Z7762 u64 64) u128 128),(R u28 Z998 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5185 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2329,Z5776,Z2329,Z2329⟩,⟨Z2985,(R Z6858 u40 40),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3207 u128 128),Z7047,(R u1 Z100 1)⟩,⟨Z1175,Z4468,Z1175,Z1175⟩,⟨Z1941,Z5405,Z1941,Z1941⟩,⟨(R u113 Z2558 113),Z6104,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3619,Z7323,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u28 Z1321 28),Z4732,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2156,Z5545,Z2156,Z2156⟩,⟨Z2731,Z6484,Z2731,Z2731⟩⟩,⟨⟨Z905,Z3827,(R (R Z7631 u64 64) u128 128),Z905⟩,⟨(R u93 Z1489 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2250,(R Z5672 u103 103),Z2250,Z2250⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6740 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z1022,(R (R Z4174 u14 14) u78 78),(R (R Z7795 u64 64) u128 128),Z1022⟩,⟨Z1760,Z5322,Z1760,Z1760⟩,⟨(R u45 Z2385 45),Z5814,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3005,(R Z6893 u40 40),Z3005,Z3005⟩⟩⟩,⟨⟨⟨Z141,Z3320,(R Z7137 u40 40),Z141⟩,⟨Z1199,Z4512,Z1199,Z1199⟩,⟨Z1964,Z5434,Z1964,Z1964⟩,⟨(R u113 Z2612 113),Z6184,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,Z3672,(R (R Z7387 u64 64) u128 128),Z505⟩,⟨(R Z1359 u92 92),(R (R Z5088 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2179,Z5588,Z2179,Z2179⟩,⟨Z2769,(R Z6569 u40 40),Z2769,Z2769⟩⟩,⟨⟨Z932,Z3875,(R Z7662 u40 40),Z932⟩,⟨(R u93 Z1530 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2274,Z5706,Z2274,Z2274⟩,⟨(R Z2891 u128 128),Z6794,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),Z4266,(R (R (R Z7816 u40 40) u64 64) u128 128),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),(R Z5344 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5854,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3038,Z6923,Z3038,Z3038⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3045,(R (R Z6931 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1091,Z4275,(R (R Z7831 u64 64) u128 128),Z1091⟩,⟨Z1826,Z5351,Z1826,Z1826⟩,⟨(R u80 Z2474 80),Z5871,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3333,Z7154,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1205,Z4532,Z1205,Z1205⟩,⟨Z1969,Z5440,Z1969,Z1969⟩,⟨(R u113 Z2617 113),(R Z6204 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3682,Z7489,(R (R Z511 u76 76) u78 78)⟩,⟨(R u28 Z1370 28),(R (R Z5093 u14 14) u78 78),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2185,Z5595,Z2185,Z2185⟩,⟨Z2774,Z6584,Z2774,Z2774⟩⟩,⟨⟨Z957,Z3880,Z7668,Z957⟩,⟨(R u29 Z1554 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2285,Z5714,Z2285,Z2285⟩,⟨(R u113 Z2921 113),Z6808,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u28 Z3068 28),(R (R Z6981 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1134,Z4314,Z1134,Z1134⟩,⟨Z1852,Z5368,Z1852,Z1852⟩,⟨(R u113 Z2514 113),Z5981,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,Z7233,(R u65 Z232 65)⟩,⟨Z1228,Z4588,Z1228,Z1228⟩,⟨Z2068,Z5471,Z2068,Z2068⟩,⟨Z2661,Z6276,Z2661,Z2661⟩⟩,⟨⟨(R u12 Z574 12),Z3756,(R (R Z7551 u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R u28 Z1415 28),(R (R Z5109 u14 14) u78 78),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2217,Z5620,Z2217,Z2217⟩,⟨Z2797,Z6636,Z2797,Z2797⟩⟩,⟨⟨Z986,(R (R Z4135 u14 14) u78 78),(R Z7742 u40 40),Z986⟩,⟨Z1606,(R (R Z5174 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u109 Z2313 109),Z5748,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2965,(R Z6840 u40 40),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 (R u93 Z3147 93) 109),(R Z7012 u40 40),(R u65 Z68 65)⟩,⟨Z1158,Z4406,Z1158,Z1158⟩,⟨Z1868,(R Z5392 u103 103),Z1868,Z1868⟩,⟨(R u49 Z2531 49),Z6036,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3564,(R Z7270 u40 40),Z300⟩,⟨(R u29 Z1255 29),Z4672,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5527,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2677,Z6440,Z2677,Z2677⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3799,Z7602,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1469 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2239,Z5656,Z2239,Z2239⟩,⟨Z2835,(R (R Z6700 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u28 Z1003 28),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z7770 u40 40),(R u28 Z1003 28)⟩,⟨Z1734,(R (R Z5190 u14 14) u78 78),Z1734,Z1734⟩,⟨(R u45 Z2335 45),(R Z5792 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2990,(R (R Z6868 u64 64) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3234 u64 64),Z7100,(R u65 Z115 65)⟩,⟨Z1181,Z4476,Z1181,Z1181⟩,⟨(R Z1948 u40 40),Z5413,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2578 49),Z6136,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3639,(R (R Z7361 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5077 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2162,(R Z5564 u103 103),Z2162,Z2162⟩,⟨Z2745,(R Z6540 u40 40),Z2745,Z2745⟩⟩,⟨⟨Z921,Z3847,Z7646,Z921⟩,⟨(R u93 Z1497 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2255 12),(R Z5682 u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2872,(R Z6756 u40 40),Z2872,Z2872⟩⟩,⟨⟨Z1034,(R (R Z4180 u14 14) u78 78),(R Z7800 u40 40),Z1034⟩,⟨Z1770,Z5330,Z1770,Z1770⟩,⟨(R u109 Z2411 109),(R Z5833 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3023,Z6904,Z3023,Z3023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3049,(R (R Z6958 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1111,Z4294,(R (R Z7847 u64 64) u128 128),Z1111⟩,⟨Z1833,Z5356,Z1833,Z1833⟩,⟨(R u49 Z2490 49),Z5890,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z183,Z3341,(R (R Z7171 u64 64) u128 128),Z183⟩,⟨Z1210,Z4550,Z1210,Z1210⟩,⟨Z1974,Z5448,Z1974,Z1974⟩,⟨Z2642,Z6220,Z2642,Z2642⟩⟩,⟨⟨(R u79 Z550 79),Z3710,Z7505,(R u79 Z550 79)⟩,⟨Z1400,(R (R Z5097 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2189,Z5601,Z2189,Z2189⟩,⟨Z2778,(R (R Z6597 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z962,Z3884,(R (R Z7672 u64 64) u128 128),Z962⟩,⟨(R u29 Z1566 29),(R (R Z5162 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2293 u76 76),Z5720,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u113 Z2934 113),Z6812,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3086,Z6995,(R u1 Z40 1)⟩,⟨Z1139,Z4336,Z1139,Z1139⟩,⟨Z1856,(R Z5374 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2518 113),Z5993,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3503,Z7250,Z247⟩,⟨Z1234,Z4608,Z1234,Z1234⟩,⟨(R (R Z2078 u72 72) u103 103),Z5479,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2665,(R (R Z6292 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z3761,(R (R Z7565 u64 64) u128 128),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u28 Z1420 28),(R (R Z5113 u14 14) u78 78),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2223,Z5636,Z2223,Z2223⟩,⟨Z2807,(R (R Z6649 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u28 Z991 28),(R (R Z4140 u14 14) u78 78),(R (R (R Z7747 u40 40) u64 64) u128 128),(R u28 Z991 28)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5178 u14 14) u78 78),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u109 Z2318 109),(R Z5764 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2973,(R Z6848 u40 40),Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z87,(R Z3179 u64 64),Z7017,Z87⟩,⟨Z1166,Z4420,Z1166,Z1166⟩,⟨(R u45 Z1873 45),Z5397,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2551 113),Z6076,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3593,Z7274,(R u79 Z343 79)⟩,⟨(R u93 Z1292 93),Z4683,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z5532,Z2136,Z2136⟩,⟨(R u49 Z2682 49),Z6460,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3813,(R Z7608 u40 40),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1474 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2243,Z5661,Z2243,Z2243⟩,⟨(R Z2839 u103 103),Z6714,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u28 Z1007 28),(R (R Z4164 u14 14) u78 78),Z7776,(R u28 Z1007 28)⟩,⟨Z1749,Z5314,Z1749,Z1749⟩,⟨(R u109 Z2358 109),Z5799,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2994,(R (R Z6882 u64 64) u128 128),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3259 u128 128),Z7109,(R u65 Z125 65)⟩,⟨Z1191,Z4492,Z1191,Z1191⟩,⟨Z1954,Z5420,Z1954,Z1954⟩,⟨(R u49 Z2589 49),Z6152,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3647,(R Z7371 u40 40),(R u65 Z447 65)⟩,⟨Z1351,(R (R Z5081 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2170,Z5576,Z2170,Z2170⟩,⟨Z2753,Z6548,Z2753,Z2753⟩⟩,⟨⟨Z925,Z3855,Z7653,Z925⟩,⟨(R u29 Z1502 29),(R (R Z5146 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u12 Z2261 12),Z5696,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2879,(R (R Z6763 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z4186 u14 14) u78 78),(R Z7804 u40 40),(R Z1039 u92 92)⟩,⟨Z1799,Z5336,Z1799,Z1799⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5844,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3030,(R Z6909 u40 40),Z3030,Z3030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3054,Z6964,(R u65 Z25 65)⟩,⟨Z1119,Z4302,Z1119,Z1119⟩,⟨(R Z1843 u40 40),Z5360,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2506 113),Z5926,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3395,Z7186,(R Z191 u76 76)⟩,⟨Z1214,Z4564,Z1214,Z1214⟩,⟨Z1990,Z5457,Z1990,Z1990⟩,⟨Z2649,(R (R Z6232 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u79 Z556 79),Z3722,Z7524,(R u79 Z556 79)⟩,⟨Z1406,(R (R Z5101 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2203,Z5608,Z2203,Z2203⟩,⟨Z2782,(R Z6612 u40 40),Z2782,Z2782⟩⟩,⟨⟨Z970,(R (R Z4126 u14 14) u78 78),(R (R Z7686 u64 64) u128 128),Z970⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2299 45),(R Z5728 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2947,Z6820,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3101 u92 92) u128 128),Z7002,(R u1 Z44 1)⟩,⟨Z1143,Z4354,Z1143,Z1143⟩,⟨Z1860,Z5378,Z1860,Z1860⟩,⟨(R u49 Z2523 49),Z6004,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z283,Z3528,Z7258,Z283⟩,⟨Z1242,(R Z4636 u103 103),Z1242,Z1242⟩,⟨(R Z2082 u72 72),Z5496,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2669,Z6404,Z2669,Z2669⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3765,Z7572,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5117 u14 14) u78 78),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2230,Z5642,Z2230,Z2230⟩,⟨Z2815,Z6660,Z2815,Z2815⟩⟩,⟨⟨Z995,(R (R Z4146 u14 14) u78 78),(R (R Z7753 u64 64) u128 128),Z995⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5182 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2323 109),Z5771,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2982,(R (R Z6855 u64 64) u128 128),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3183,(R (R Z7030 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1171,Z4448,Z1171,Z1171⟩,⟨(R Z1920 u103 103),Z5401,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2555 113),Z6092,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3615,(R (R Z7289 u64 64) u128 128),(R u8 Z359 8)⟩,⟨Z1307,Z4716,Z1307,Z1307⟩,⟨Z2151,Z5539,Z2151,Z2151⟩,⟨(R u113 Z2719 113),Z6476,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z894,Z3818,(R (R Z7622 u64 64) u128 128),Z894⟩,⟨(R u93 Z1485 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2247,Z5669,Z2247,Z2247⟩,⟨Z2847,Z6724,Z2847,Z2847⟩⟩,⟨⟨Z1018,(R (R Z4170 u14 14) u78 78),Z7788,Z1018⟩,⟨Z1755,Z5318,Z1755,Z1755⟩,⟨(R Z2381 u78 78),Z5806,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z2998,Z6888,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,(R (R Z7117 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1196,Z4504,Z1196,Z1196⟩,⟨Z1961,Z5428,Z1961,Z1961⟩,⟨(R u113 Z2603 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3653,(R Z7375 u40 40),(R u12 Z463 12)⟩,⟨(R Z1356 u92 92),(R (R Z5085 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2176,Z5585,Z2176,Z2176⟩,⟨Z2763,Z6564,Z2763,Z2763⟩⟩,⟨⟨Z929,Z3868,(R (R Z7659 u64 64) u128 128),Z929⟩,⟨(R u29 Z1509 29),(R (R Z5150 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2270,Z5703,Z2270,Z2270⟩,⟨(R Z2888 u128 128),(R Z6771 u40 40),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),Z4256,(R (R (R Z7811 u40 40) u64 64) u128 128),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),Z5340,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5850,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3034,Z6913,Z3034,Z3034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u28 Z3061 28),Z6973,(R u65 Z29 65)⟩,⟨Z1128,Z4309,Z1128,Z1128⟩,⟨Z1848,Z5364,Z1848,Z1848⟩,⟨(R u113 Z2510 113),Z5960,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3439,Z7222,(R u1 Z195 1)⟩,⟨(R u8 Z1218 8),Z4577,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2001 u40 40),Z5461,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2653,Z6260,Z2653,Z2653⟩⟩,⟨⟨(R u12 Z567 12),Z3735,Z7536,(R u12 Z567 12)⟩,⟨(R Z1410 u92 92),(R (R Z5105 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2211,Z5614,Z2211,Z2211⟩,⟨Z2786,(R (R (R Z6625 u40 40) u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z980,(R (R Z4131 u14 14) u78 78),Z7735,Z980⟩,⟨(R u93 Z1592 93),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2305 45),Z5739,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2958,Z6824,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3105,(R (R Z7008 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1147,Z4378,Z1147,Z1147⟩,⟨Z1864,Z5383,Z1864,Z1864⟩,⟨(R u49 Z2527 49),Z6020,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3538,(R Z7266 u40 40),(R Z296 u72 72)⟩,⟨(R Z1251 u72 72),(R Z4648 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2095 45),Z5521,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2673,Z6424,Z2673,Z2673⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3774,(R Z7589 u40 40),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z5121 u14 14) u78 78),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨Z2235,Z5650,Z2235,Z2235⟩,⟨Z2822,Z6680,Z2822,Z2822⟩⟩,⟨⟨Z999,(R (R Z4152 u14 14) u78 78),(R (R Z7765 u64 64) u128 128),Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5186 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2330 45),Z5780,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2986,(R Z6859 u40 40),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3208 u128 128),(R (R Z7052 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1177,Z4470,Z1177,Z1177⟩,⟨Z1943,Z5408,Z1943,Z1943⟩,⟨Z2574,Z6108,Z2574,Z2574⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3620,(R (R Z7331 u64 64) u128 128),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u28 Z1322 28),(R (R Z5073 u14 14) u78 78),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2157,Z5547,Z2157,Z2157⟩,⟨Z2734,Z6488,Z2734,Z2734⟩⟩,⟨⟨Z906,Z3829,(R (R Z7632 u64 64) u128 128),Z906⟩,⟨(R u93 Z1490 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2251 12),Z5674,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6741,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z1025,(R (R Z4175 u14 14) u78 78),(R (R Z7796 u64 64) u128 128),Z1025⟩,⟨Z1761,Z5323,Z1761,Z1761⟩,⟨(R u45 Z2393 45),Z5815,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3006,Z6894,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3325,(R (R Z7144 u64 64) u128 128),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1200,Z4514,Z1200,Z1200⟩,⟨Z1965,(R Z5435 u103 103),Z1965,Z1965⟩,⟨(R u113 Z2613 113),Z6185,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3675,(R (R Z7391 u64 64) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨Z1360,(R (R Z5089 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2180,Z5589,Z2180,Z2180⟩,⟨Z2770,(R Z6572 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z933,Z3876,(R Z7663 u40 40),Z933⟩,⟨(R u93 Z1531 93),(R (R Z5154 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2276,Z5707,Z2276,Z2276⟩,⟨(R Z2892 u128 128),Z6799,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z4270,(R (R (R Z7817 u40 40) u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1818,Z5345,Z1818,Z1818⟩,⟨Z2466,Z5857,Z2466,Z2466⟩,⟨Z3041,(R Z6924 u40 40),Z3041,Z3041⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3046,Z6946,(R u1 Z18 1)⟩,⟨Z1095,Z4276,(R (R Z7832 u64 64) u128 128),Z1095⟩,⟨Z1827,Z5352,Z1827,Z1827⟩,⟨(R u80 Z2476 80),Z5872,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u8 Z160 8),Z3335,(R (R Z7157 u64 64) u128 128),(R u8 Z160 8)⟩,⟨(R u8 Z1207 8),Z4538,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1971,Z5443,Z1971,Z1971⟩,⟨Z2626,Z6208,Z2626,Z2626⟩⟩,⟨⟨Z512,Z3684,Z7494,Z512⟩,⟨Z1375,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1375,Z1375⟩,⟨Z2186,Z5596,Z2186,Z2186⟩,⟨Z2775,Z6588,Z2775,Z2775⟩⟩,⟨⟨Z958,Z3881,Z7669,Z958⟩,⟨(R u29 Z1555 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2290 u76 76),Z5716,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u113 Z2927 113),Z6809,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z35,(R u28 Z3072 28),Z6992,Z35⟩,⟨Z1135,Z4316,Z1135,Z1135⟩,⟨Z1853,Z5369,Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z5984,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3496,(R (R Z7237 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1229,(R Z4592 u103 103),Z1229,Z1229⟩,⟨Z2070,Z5476,Z2070,Z2070⟩,⟨Z2662,Z6280,Z2662,Z2662⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z3758,(R (R Z7556 u64 64) u128 128),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z5110 u14 14) u78 78),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨Z2219,Z5621,Z2219,Z2219⟩,⟨Z2801,Z6640,Z2801,Z2801⟩⟩,⟨⟨Z988,(R (R Z4136 u14 14) u78 78),(R Z7743 u40 40),Z988⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5175 u14 14) u78 78),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),Z5754,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2969,Z6841,Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 (R u93 Z3150 93) 109),(R Z7013 u40 40),(R u65 Z69 65)⟩,⟨Z1160,Z4408,Z1160,Z1160⟩,⟨Z1869,(R Z5394 u103 103),Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z6040,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3575,(R (R (R Z7271 u40 40) u64 64) u128 128),(R u8 Z307 8)⟩,⟨(R u93 Z1281 93),Z4677,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2678,Z6444,Z2678,Z2678⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3800,(R (R Z7604 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1470 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2240,Z5658,Z2240,Z2240⟩,⟨(R Z2836 u103 103),Z6704,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u28 Z1004 28),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z7771 u40 40),(R u28 Z1004 28)⟩,⟨Z1735,(R (R Z5191 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u45 Z2337 45),(R Z5793 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2991,(R (R Z6873 u64 64) u128 128),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3235 u64 64),Z7102,(R u65 Z116 65)⟩,⟨Z1184,Z4479,Z1184,Z1184⟩,⟨(R Z1950 u40 40),Z5414,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2579 49),(R Z6140 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3641,(R Z7362 u40 40),(R u65 Z440 65)⟩,⟨Z1342,(R (R Z5078 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2164,Z5568,Z2164,Z2164⟩,⟨Z2748,Z6541,Z2748,Z2748⟩⟩,⟨⟨Z922,Z3848,Z7647,Z922⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5142 u14 14) u78 78),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u12 Z2257 12),(R Z5683 u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2873,Z6757,Z2873,Z2873⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z4182 u14 14) u78 78),(R Z7801 u40 40),(R Z1036 u92 92)⟩,⟨Z1788,(R Z5332 u103 103),Z1788,Z1788⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z5837 u103 103),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3026,Z6905,Z3026,Z3026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3050,Z6961,(R u65 Z22 65)⟩,⟨Z1114,Z4296,(R (R Z7848 u64 64) u128 128),Z1114⟩,⟨Z1834,Z5357,Z1834,Z1834⟩,⟨(R u49 Z2492 49),Z5902,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3372,Z7176,(R (R Z188 u72 72) u76 76)⟩,⟨(R u8 Z1211 8),Z4555,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1975,Z5454,Z1975,Z1975⟩,⟨Z2644,Z6224,Z2644,Z2644⟩⟩,⟨⟨(R u79 Z551 79),Z3716,Z7506,(R u79 Z551 79)⟩,⟨Z1401,(R (R Z5098 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2197,Z5603,Z2197,Z2197⟩,⟨Z2779,(R (R Z6600 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z967,Z3885,Z7676,Z967⟩,⟨(R u29 Z1568 29),(R (R Z5163 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2294 u76 76),Z5721,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u113 Z2939 113),Z6815,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3092,Z6996,(R u1 Z41 1)⟩,⟨Z1140,(R Z4340 u103 103),Z1140,Z1140⟩,⟨Z1857,Z5375,Z1857,Z1857⟩,⟨(R u113 Z2519 113),Z5996,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3505,Z7251,(R u8 Z251 8)⟩,⟨Z1236,Z4611,Z1236,Z1236⟩,⟨(R (R Z2079 u72 72) u103 103),Z5480,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2666,Z6353,Z2666,Z2666⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z3762,Z7568,(R u28 (R u12 Z585 12) 28)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5114 u14 14) u78 78),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2224,Z5639,Z2224,Z2224⟩,⟨Z2808,(R (R Z6651 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨Z992,(R (R Z4142 u14 14) u78 78),Z7748,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5179 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2319 109),(R Z5767 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2975,Z6849,Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z88,(R Z3180 u64 64),Z7020,Z88⟩,⟨Z1167,Z4422,Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z5398,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2552 113),Z6080,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3594,Z7275,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z4697,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2144,Z5535,Z2144,Z2144⟩,⟨(R u113 Z2708 113),(R Z6464 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3814,(R (R (R Z7611 u40 40) u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1475 29),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2244,(R Z5664 u103 103),Z2244,Z2244⟩,⟨Z2840,Z6721,Z2840,Z2840⟩⟩,⟨⟨Z1008,(R (R Z4165 u14 14) u78 78),Z7777,Z1008⟩,⟨Z1750,Z5315,Z1750,Z1750⟩,⟨(R u109 Z2360 109),Z5801,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2995,Z6884,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3260 u128 128),(R Z7110 u40 40),(R u65 Z126 65)⟩,⟨Z1193,Z4498,Z1193,Z1193⟩,⟨Z1956,Z5424,Z1956,Z1956⟩,⟨(R u49 Z2590 49),Z6156,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3649,(R Z7372 u40 40),(R u65 Z452 65)⟩,⟨Z1353,(R (R Z5082 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2171,Z5581,Z2171,Z2171⟩,⟨Z2754,Z6552,Z2754,Z2754⟩⟩,⟨⟨Z926,Z3857,Z7654,Z926⟩,⟨(R u29 Z1504 29),(R (R Z5147 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2262 12),Z5697,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2882,Z6766,Z2882,Z2882⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z4187 u14 14) u78 78),(R Z7805 u40 40),(R Z1040 u92 92)⟩,⟨Z1800,Z5337,Z1800,Z1800⟩,⟨Z2435,Z5847,Z2435,Z2435⟩,⟨Z3031,Z6910,Z3031,Z3031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3055,Z6966,(R u65 Z26 65)⟩,⟨Z1122,Z4304,Z1122,Z1122⟩,⟨Z1845,Z5361,Z1845,Z1845⟩,⟨(R u113 Z2507 113),Z5942,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3397,(R (R Z7187 u64 64) u128 128),(R (R Z192 u72 72) u76 76)⟩,⟨(R u8 Z1215 8),Z4568,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1996,Z5458,Z1996,Z1996⟩,⟨Z2650,Z6244,Z2650,Z2650⟩⟩,⟨⟨(R u79 Z557 79),Z3724,Z7526,(R u79 Z557 79)⟩,⟨(R Z1407 u92 92),(R (R Z5102 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2205,Z5610,Z2205,Z2205⟩,⟨Z2783,(R Z6616 u40 40),Z2783,Z2783⟩⟩,⟨⟨Z971,(R (R Z4127 u14 14) u78 78),(R (R Z7687 u64 64) u128 128),Z971⟩,⟨(R u93 Z1583 93),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2301 45),(R Z5729 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2950,(R Z6821 u40 40),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3102 u92 92),Z7003,(R u1 Z45 1)⟩,⟨Z1144,Z4356,Z1144,Z1144⟩,⟨Z1861,Z5379,Z1861,Z1861⟩,⟨(R u49 Z2524 49),Z6008,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,Z3531,Z7259,Z292⟩,⟨Z1245,(R Z4639 u103 103),Z1245,Z1245⟩,⟨Z2083,Z5499,Z2083,Z2083⟩,⟨Z2670,Z6412,Z2670,Z2670⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3767,Z7573,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u28 Z1426 28),(R (R Z5118 u14 14) u78 78),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2231,Z5643,Z2231,Z2231⟩,⟨Z2817,Z6668,Z2817,Z2817⟩⟩,⟨⟨Z996,(R (R Z4147 u14 14) u78 78),(R (R Z7758 u64 64) u128 128),Z996⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5183 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2325 109),Z5773,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2983,(R Z6856 u40 40),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3205 u128 128),(R (R Z7035 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1172,Z4458,Z1172,Z1172⟩,⟨Z1924,Z5403,Z1924,Z1924⟩,⟨(R u113 Z2556 113),(R (R Z6097 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3617,(R (R Z7291 u64 64) u128 128),(R u8 Z365 8)⟩,⟨(R u28 Z1309 28),Z4720,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2152,(R Z5543 u103 103),Z2152,Z2152⟩,⟨(R u113 Z2720 113),Z6480,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z895,Z3823,(R (R Z7626 u64 64) u128 128),Z895⟩,⟨(R u93 Z1486 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2248,Z5670,Z2248,Z2248⟩,⟨Z2853,(R (R Z6730 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z1019,(R (R Z4171 u14 14) u78 78),(R (R Z7790 u64 64) u128 128),Z1019⟩,⟨Z1756,Z5320,Z1756,Z1756⟩,⟨(R u45 Z2383 45),Z5811,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2999,Z6891,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3318,(R Z7129 u40 40),(R u65 Z130 65)⟩,⟨Z1197,Z4506,Z1197,Z1197⟩,⟨Z1962,Z5432,Z1962,Z1962⟩,⟨(R u113 Z2604 113),Z6172,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3656,(R (R (R Z7376 u40 40) u64 64) u128 128),(R u12 Z475 12)⟩,⟨(R Z1357 u92 92),(R (R Z5086 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2177,Z5586,Z2177,Z2177⟩,⟨Z2764,(R (R Z6565 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z930,Z3873,(R Z7660 u40 40),Z930⟩,⟨(R u93 Z1527 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2271,Z5704,Z2271,Z2271⟩,⟨Z2889,Z6772,Z2889,Z2889⟩⟩,⟨⟨(R u29 Z1056 29),Z4258,(R Z7813 u40 40),(R u29 Z1056 29)⟩,⟨(R Z1814 u103 103),Z5341,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5851,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3035,(R (R Z6916 u64 64) u128 128),Z3035,Z3035⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u28 Z3062 28),(R Z6974 u40 40),(R u65 Z30 65)⟩,⟨Z1131,Z4310,Z1131,Z1131⟩,⟨Z1849,(R Z5365 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2511 113),Z5964,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3488,(R (R Z7226 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1219,Z4578,Z1219,Z1219⟩,⟨(R Z2002 u40 40),Z5462,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2654,(R Z6264 u40 40),Z2654,Z2654⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z3737,(R (R Z7538 u64 64) u128 128),(R u28 (R u12 Z568 12) 28)⟩,⟨(R Z1411 u92 92),(R (R Z5106 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2212,Z5615,Z2212,Z2212⟩,⟨Z2787,(R (R (R Z6627 u40 40) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z983,(R (R Z4132 u14 14) u78 78),Z7736,Z983⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R (R Z5171 u14 14) u78 78) u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2306 45),Z5741,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2959,Z6826,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 (R u29 Z3115 29) 45),(R Z7009 u40 40),(R u65 Z65 65)⟩,⟨Z1148,Z4384,Z1148,Z1148⟩,⟨Z1865,Z5384,Z1865,Z1865⟩,⟨(R u49 Z2528 49),Z6024,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3540,(R Z7267 u40 40),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1252 u72 72),Z4652,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u109 Z2110 109),Z5522,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2674,Z6428,Z2674,Z2674⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3793,(R (R Z7596 u64 64) u128 128),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R (R Z5122 u14 14) u78 78),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨Z2236,Z5653,Z2236,Z2236⟩,⟨Z2828,(R (R Z6688 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u28 Z1000 28),(R (R Z4154 u14 14) u78 78),(R (R Z7767 u64 64) u128 128),(R u28 Z1000 28)⟩,⟨Z1712,(R (R Z5187 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u45 Z2331 45),Z5783,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2987,(R (R (R Z6862 u40 40) u64 64) u128 128),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3209,(R (R Z7067 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1178,Z4472,Z1178,Z1178⟩,⟨(R Z1945 u40 40),Z5409,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2575,Z6120,Z2575,Z2575⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3632,Z7336,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u28 Z1323 28),(R (R Z5074 u14 14) u78 78),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2158,Z5550,Z2158,Z2158⟩,⟨Z2736,(R (R Z6492 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z907,Z3830,Z7643,Z907⟩,⟨(R u93 Z1492 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2252 12),Z5677,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2867,(R (R Z6747 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z1027,(R (R Z4176 u14 14) u78 78),(R Z7797 u40 40),Z1027⟩,⟨Z1762,Z5327,Z1762,Z1762⟩,⟨(R u45 Z2394 45),(R Z5819 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3009,Z6896,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3326,(R Z7145 u40 40),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1201,Z4520,Z1201,Z1201⟩,⟨Z1966,Z5436,Z1966,Z1966⟩,⟨(R u113 Z2614 113),Z6188,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3677,(R (R Z7394 u64 64) u128 128),(R (R Z507 u76 76) u78 78)⟩,⟨(R u28 Z1364 28),(R (R Z5090 u14 14) u78 78),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2182,Z5591,Z2182,Z2182⟩,⟨Z2771,Z6573,Z2771,Z2771⟩⟩,⟨⟨Z934,Z3877,(R Z7664 u40 40),Z934⟩,⟨(R u93 Z1533 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2279,(R Z5709 u103 103),Z2279,Z2279⟩,⟨Z2893,Z6803,Z2893,Z2893⟩⟩,⟨⟨(R u93 Z1082 93),Z4272,(R (R Z7822 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1820,Z5348,Z1820,Z1820⟩,⟨(R u80 Z2468 80),Z5859,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3042,Z6925,Z3042,Z3042⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40675 ok40675)
