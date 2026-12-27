import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s28901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 8265006115321614434320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953567416) (lf 698139315498287116) (lf 12953567416) (lf 12953567416)) (node (lf 16040927463) (lf 1107963582249615374) (lf 16040927463) (lf 16040927463))) (node (node (lf 1188989885118226438) (lf 3260777) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 130303739125901) (lf 810742502201393196) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472298815628) (lf 828752501791981604) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16040927441) (lf 127551939608624) (lf 16040927441) (lf 16040927441))) (node (node (lf 9346855575561) (lf 918841536836894748) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 6715425586424339398702) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 1130537660177088582) (lf 122610110881991) (lf 122610110881991)) (lf 16443580601)) (node (node (lf 5838921751) (lf 963886881576763476) (lf 5838921751) (lf 5838921751)) (node (lf 1548467) (lf 9298077853035035983936) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 9076689871766028861448) (lf 16980353229) (lf 16980353229)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 9298113855443775946768) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 1098963530625744908) (lf 127008023044231) (lf 127008023044231)) (node (lf 197919140266056) (lf 8707754997987748134934) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 13624270987) (lf 3342711) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 963870387090407478) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436448785) (lf 972868789379727398) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 7969930297422576746566) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435957257) (lf 123156577935456) (lf 5435957257) (lf 5435957257)) (node (lf 65424633159703) (lf 9298023799943902789678) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549287205854937160) (lf 1130538760896692312) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 2072701)) (node (node (lf 14564139157) (lf 7526974222785304559632) (lf 14564139157) (lf 14564139157)) (node (lf 4362575917) (lf 1144037459110920264) (lf 4362575917) (lf 4362575917)) (node (lf 1013431976714764496) (lf 7305577262904345001996) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 7084324429206577840156) (lf 128104447385737) (lf 128104447385737)) (node (lf 5973352521) (lf 1130531059349127182) (lf 5973352521) (lf 5973352521)) (node (lf 13429788191944845590572) (lf 8707800041680603316260) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369129474381430828) (lf 1135030262674980960) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309215443) (lf 118757658394672) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 972891877311971408) (lf 16443416757) (lf 16443416757))) (node (node (lf 5570224147) (lf 878307492130979886) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 918833285130944564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 5239505895649074839560) (lf 1810643) (lf 1810643)) (lf 14093884496544902529086)) (node (node (lf 846763051944411276) (lf 6641602564839673528336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 698134917183275016) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 1062926485121531916) (lf 1925351) (lf 1925351)) (lf 3440941))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 7896071240443822080028) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1071941933398343700) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 891813885987192880) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 107212047974416) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 7896071249239915102252) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098997070630109332) (lf 1044936279022436408) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16577781975)) (node (node (lf 14295408787) (lf 954870336271843392) (lf 14295408787) (lf 14295408787)) (node (lf 12953526453) (lf 9371810780636921724982) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 747672313524437000) (lf 6510321741) (lf 6510321741)) (lf 3260675)) (node (node (lf 319523) (lf 810727102596153360) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 936833943771676680) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 972855590743572494) (lf 15906709733) (lf 15906709733)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 954842291477479440) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 85221546786828) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 8707691946493453205524) (lf 16577847527) (lf 16577847527))) (node (node (lf 11342520455) (lf 3244397) (lf 11342520455) (lf 11342520455)) (node (lf 1062944631225090188) (lf 1008900885806055468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436399631) (lf 1044925283906158628) (lf 5436399631) (lf 5436399631)) (node (lf 130857723298000) (lf 8560181064089500958776) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1140973577) (lf 94569275613228) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759972) (lf 8264952088618760306734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 972891879123910736) (lf 135804116066455) (lf 135804116066455)) (lf 135256306679992)) (node (node (lf 12282159239) (lf 1008923975214694486) (lf 12282159239) (lf 12282159239)) (node (lf 1564851) (lf 9298113881832055013440) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 936823497874341896) (lf 17114603743) (lf 17114603743)) (lf 3277079))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 9371909838938003128336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 738675560569667598) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908965) (lf 7674593222366639472676) (lf 1908965) (lf 1908965))) (node (node (lf 42334217674763) (lf 3375485) (lf 42334217674763) (lf 42334217674763)) (node (lf 131403384938639) (lf 918839888374759488) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 1062940781927301158) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329169461) (lf 8707836089169320017990) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059469) (lf 139649252352126) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730988573316399126) (lf 8265096203806836424750) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384981) (lf 1071984265065775208) (lf 14564384981) (lf 14564384981)) (lf 114852675792889672121417788)) (node (node (lf 118759605059732) (lf 9371648630159615164432) (lf 118759605059732) (lf 118759605059732)) (node (lf 4094074909) (lf 9298167931624653324364) (lf 4094074909) (lf 4094074909)) (node (lf 123709958062288) (lf 7305649320498383061004) (lf 123709958062288) (lf 123709958062288)) (lf 3227941))) (node (node (node (lf 738671712145571973) (lf 3539285) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1044928033423917192) (lf 7084333436405832597532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5973286921) (lf 1130538755930636302) (lf 5973286921) (lf 5973286921)) (node (lf 15906726061) (lf 936838891037130788) (lf 15906726061) (lf 15906726061))) (node (node (lf 112710479126669) (lf 107212852977692) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 783720897994670124) (lf 1466419) (lf 1466419)) (node (lf 5973385299) (lf 129752774836272) (lf 5973385299) (lf 5973385299)) (node (lf 2023543) (lf 1044953869396541528) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 918841538044854318) (lf 12013723795) (lf 12013723795)) (node (lf 171528109367350) (lf 8265096207105371308084) (lf 171528109367350) (lf 171528109367350)) (node (lf 1827027) (lf 7674476113383164837896) (lf 1827027) (lf 1827027)) (lf 1148555359906676926)) (node (node (lf 8117414155484147122316) (lf 7822194185559232315408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 1130484879457419272) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 7969885229540465754124) (lf 1990891) (lf 1990891)) (lf 3359023))) (node (node (node (lf 10134610055) (lf 3539291) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131661) (lf 918820090991411228) (lf 26941055131661) (lf 26941055131661)) (node (lf 7315529805) (lf 85222217875478) (lf 7315529805) (lf 7315529805)) (node (lf 7449927727) (lf 1098979471933243440) (lf 7449927727) (lf 7449927727))) (node (node (lf 122891) (lf 963877532305375248) (lf 122891) (lf 122891)) (node (lf 64324987412501) (lf 918828887084433452) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 101165472677944) (lf 65426915254343) (lf 65426915254343)) (lf 140204310421687)) (node (node (lf 14295474325) (lf 1008913531800387648) (lf 14295474325) (lf 14295474325)) (node (lf 1515701) (lf 8265105215404137693238) (lf 1515701) (lf 1515701)) (node (lf 8389369941) (lf 972852292208689160) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 1466531) (lf 9297969740255699828752) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 1044920334828765192) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 828740405352136718) (lf 15906676901) (lf 15906676901)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 1143993478645612560) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1459221260487196744) (lf 1130512367516958732) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 16577781927) (lf 1098959681529741332) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342585993) (lf 3482023) (lf 11342585993) (lf 11342585993)) (node (lf 1433647) (lf 918829992770109486) (lf 1433647) (lf 1433647)) (node (lf 1504262754050588742) (lf 90170356400164) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1990771) (lf 936849886153408568) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398543) (lf 105564391891008) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424645268) (lf 7896026214343152943150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 1062963871671484496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 134155989614776)) (node (node (lf 10134659209) (lf 1135030264486920288) (lf 10134659209) (lf 10134659209)) (node (lf 1466539) (lf 9371909865326282195008) (lf 1466539) (lf 1466539)) (node (lf 8657838173) (lf 9002983960264349253640) (lf 8657838173) (lf 8657838173)) (lf 3440925))) (node (node (node (lf 1409392645) (lf 3539277) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 774711505353801756) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028807) (lf 78073580355598) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 828752499980042276) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 1135012670488936512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027432081) (lf 1130538757541249062) (lf 14027432081) (lf 14027432081)) (node (lf 16443662549) (lf 1044943973791891526) (lf 16443662549) (lf 16443662549))) (node (node (lf 936828446616682632) (lf 878307491996762156) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135801968418967) (lf 8264961099116549947444) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777879) (lf 1130538761970434152) (lf 1777879) (lf 1777879)) (lf 1139548161054703804)) (node (node (lf 1286299) (lf 819747500822282256) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 9371954912317672259668) (lf 8389107741) (lf 8389107741)) (node (lf 827427) (lf 7305658327697637818380) (lf 827427) (lf 827427)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3473751) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 891797948303196180) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 972867688056160292) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552966797) (lf 774708755769425936) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 7527082324569524437036) (lf 12282405043) (lf 12282405043)) (node (lf 5973385237) (lf 135250333057072) (lf 5973385237) (lf 5973385237)) (node (lf 13798732086116386390070) (lf 1098997064925085784) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 29139004465171) (lf 1135014320561684532) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639157) (lf 9371954894725486215220) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 7305550239107557474312) (lf 1728715) (lf 1728715)) (lf 70927023611969)) (node (node (lf 237585) (lf 7084333429808762830864) (lf 237585) (lf 237585)) (node (lf 8523358271) (lf 747682759421771784) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 7969930265536739541004) (lf 7315726437) (lf 7315726437)) (lf 3506479))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350157) (lf 8265060165114212745244) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 1130517865746268182) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 1044943972181000240) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387271) (lf 92369916755996) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987297813) (lf 8265060173910305767468) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 1130522267014070342) (lf 65426781003799) (lf 65426781003799)) (lf 9372058511608756486326)) (node (node (lf 99516339626117) (lf 112163272884296) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515689) (lf 954868679756546112) (lf 1515689) (lf 1515689)) (node (lf 8389369885) (lf 8560117987306438590472) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 99517413531813) (lf 7527091316375616405520) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862534705) (lf 1071941932593037320) (lf 70922862534705) (lf 70922862534705)) (node (lf 7986815079) (lf 8707754993589701623822) (lf 7986815079) (lf 7986815079)) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 9298077826646756917264) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459221260487196676) (lf 1044920335097200652) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1621353597059760200) (lf 9076536757075279380502) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9597722763) (lf 3162487) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 98967321378868) (lf 61026049810471) (lf 61026049810471)) (node (lf 1504262753647902734) (lf 891803996086911014) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16443662515) (lf 1044936277210497080) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288473613) (lf 116559508168788) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 7527136368864564609070) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1044953871208480856) (lf 53332287348821) (lf 53332287348821)) (lf 2072827)) (node (node (lf 14563860617) (lf 6346382602065745772560) (lf 14563860617) (lf 14563860617)) (node (lf 2056363) (lf 1008918473160097864) (lf 2056363) (lf 2056363)) (node (lf 8657838161) (lf 1071931486695702536) (lf 8657838161) (lf 8657838161)) (lf 3359007))) (node (node (node (lf 172037) (lf 3457359) (lf 172037) (lf 172037)) (node (lf 128105521160359) (lf 918826693429919772) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 1130512367651176462) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 9076689887159191650340) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189365777) (lf 954875282463555660) (lf 26941189365777) (lf 26941189365777)) (node (lf 5839167571) (lf 108862053597232) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 8560262142076933308496) (lf 16980549845) (lf 16980549845))) (node (node (lf 114358941221000) (lf 1008913530458210348) (lf 114358941221000) (lf 114358941221000)) (node (lf 9076653869361651925158) (lf 7896071253637961613364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 1130537662727225452) (lf 680011) (lf 680011)) (lf 2089087)) (node (node (lf 1946329101) (lf 954855489643642896) (lf 1946329101) (lf 1946329101)) (node (lf 16980123837) (lf 9372081014206750490710) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 891789696731316236) (lf 1892581) (lf 1892581)) (lf 3309863))) (node (node (node (lf 4764852231) (lf 3211609) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 8264961085922410414108) (lf 11745468587) (lf 11745468587)) (node (lf 7181279307) (lf 972862741596012564) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590605) (lf 7969930279830390702118) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7527046286980976582794) (lf 864770297587589136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 8264961094718503436332) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 936849887965347896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880247)) (node (node (lf 10182981046450943836164) (lf 105557948629027) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 7822284278442500816950) (lf 12416639145) (lf 12416639145)) (node (lf 1663131) (lf 675614719486377992) (lf 1663131) (lf 1663131)) (lf 3162371)) (node (node (lf 794641) (lf 7895990169053459496976) (lf 794641) (lf 794641)) (node (lf 516143) (lf 828747552714588168) (lf 516143) (lf 516143)) (node (lf 893029) (lf 1062926486464200716) (lf 893029) (lf 893029)) (lf 3244337))) (node (node (node (lf 1188959098322862084) (lf 3342691) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90673421238059478307651620) (lf 9298167905236374257692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990906280989769868) (lf 1062934734277804054) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452463) (lf 1044953867785797680) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95667176464522) (lf 878297595318222876) (lf 95667176464522) (lf 95667176464522)) (node (lf 93091568025196665124454420) (lf 8265105209906579554348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419557713788950) (lf 1130533262130511942) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16577798361)) (node (node (lf 1237015) (lf 123158389325896) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 1144019866924679232) (lf 417835) (lf 417835)) (node (lf 15101304989) (lf 8560181037701221892104) (lf 15101304989) (lf 15101304989)) (lf 3293449)) (node (node (lf 125906229469349) (lf 864770298124697616) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115624304824) (lf 1130538755527983112) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927719) (lf 8781623034677966864398) (lf 7449927719) (lf 7449927719)) (lf 3309881))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 9298023783451228373008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953551032) (lf 698140415009931276) (lf 12953551032) (lf 12953551032)) (node (lf 16577798375) (lf 7674584206371291693076) (lf 16577798375) (lf 16577798375))) (node (node (lf 1188989885118226436) (lf 3309929) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 130303739076749) (lf 864785697729937452) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747531) (lf 891802896575283236) (lf 7449747531) (lf 7449747531)) (node (lf 15906709713) (lf 129750962896944) (lf 15906709713) (lf 15906709713))) (node (node (lf 1140973581) (lf 963859940924637212) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 7084360467899201519662) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1107994370387132486) (lf 135804250415303) (lf 135804250415303)) (lf 16443449529)) (node (node (lf 10256777044238822162438) (lf 1008922877850550356) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 9371864829330008408128) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 891787501600555016) (lf 14832738461) (lf 14832738461)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 127005338427527) (lf 9371900831738748370960) (lf 127005338427527) (lf 127005338427527)) (node (lf 126458200121538) (lf 1107970729880502284) (lf 126458200121538) (lf 126458200121538)) (node (lf 197919140249672) (lf 8560262110191096102934) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 1008906383364194358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223433) (lf 1130522264866586662) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 8560226107782356140102) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 123158389915744) (lf 44533509398537) (lf 44533509398537)) (node (lf 93694038668630720082395158) (lf 9371810776238875213870) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549291054346977352) (lf 118757658722392) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 70926889558125)) (node (node (lf 14564139145) (lf 7822122127965194256400) (lf 14564139145) (lf 14564139145)) (node (lf 4362575901) (lf 1144052852273938504) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764496) (lf 8559955859918876213260) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 774704902646890524) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047094345) (lf 1062934733740933134) (lf 7047094345) (lf 7047094345)) (node (lf 13429720636300764741676) (lf 8781587017975575740452) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369121227842879504) (lf 1144037461929738336) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134419) (lf 138003205521456) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461525) (lf 1044949471350030416) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 95668450951214) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 963869282075738164) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 6124949611188743929864) (lf 1810635) (lf 1810635)) (lf 1148555360443678942)) (node (node (lf 990878240020267148) (lf 7084324422609508073488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091053) (lf 698136016694919176) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 7305739392490930634764) (lf 1990887) (lf 1990887)) (lf 3457325))) (node (node (node (lf 10134560903) (lf 3440987) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 8265006121918684200988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7315497035) (lf 1098963531162615828) (lf 7315497035) (lf 7315497035)) (node (lf 8523735147) (lf 936849882931986480) (lf 8523735147) (lf 8523735147))) (node (node (lf 139279) (lf 918841536031588368) (lf 139279) (lf 139279)) (node (lf 64325255864371) (lf 8265006130714777223212) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 1130531062167699512) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577781943)) (node (node (lf 117108525670547) (lf 963875884313002048) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 1008906378532159542) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 828737101985349640) (lf 8389402717) (lf 8389402717)) (lf 3293443)) (node (node (lf 1351843) (lf 7527082309176361648144) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 1130517864806744072) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 78073915899918) (lf 16443580645) (lf 16443580645)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 963849490866438160) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5704884297) (lf 137998104920076) (lf 5704884297) (lf 5704884297)) (node (lf 16040911047) (lf 7969885233938512265236) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907717) (lf 3309933) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763674252) (lf 819750800967778350) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747471) (lf 1062939682415673380) (lf 7449747471) (lf 7449747471)) (node (lf 15973843152) (lf 9002902921859335503928) (lf 15973843152) (lf 15973843152))) (node (node (lf 26939175854089) (lf 107213927809068) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424759956) (lf 9297969756748374245422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 1130522267685158992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 135256306548920)) (node (node (lf 14429642887) (lf 1008923977362178134) (lf 14429642887) (lf 14429642887)) (node (lf 1564843) (lf 9371900858127027437632) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 8560262102494514708488) (lf 17114587351) (lf 17114587351)) (lf 3326231))) (node (node (node (lf 1409359877) (lf 3440973) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 9298167898639304491024) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 747682759824424974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241449) (lf 936838887815643172) (lf 15638241449) (lf 15638241449))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 954868685393788992) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388905489) (lf 1071947981182058534) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724936101522781798452) (lf 8781623065464292442182) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 114908697059465) (lf 139651064332414) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 8265105211006091182126) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 1130534363923857512) (lf 14564384981) (lf 14564384981)) (lf 114852565098911132447113276)) (node (node (lf 972878684649324680) (lf 774711504548495376) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8389107765) (lf 9371954907919625748556) (lf 8389107765) (lf 8389107765)) (node (lf 123709823844560) (lf 7674584201973245181964) (lf 123709823844560) (lf 123709823844560)) (lf 3260709))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 8264925057125391384604) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047028745) (lf 738675560972320788) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639725) (lf 8560262117887677497380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552868493) (lf 734172510832263184) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 7527055302971760164908) (lf 3691421747) (lf 3691421747)) (node (lf 5704933397) (lf 130852286480432) (lf 5704933397) (lf 5704933397)) (node (lf 69826975260759) (lf 1062968267906056280) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14161207443) (lf 1135014320159031342) (lf 14161207443) (lf 14161207443)) (node (lf 171528109367348) (lf 9371900851529957670964) (lf 171528109367348) (lf 171528109367348)) (node (lf 1827019) (lf 7969624018563054534664) (lf 1827019) (lf 1827019)) (lf 9408965512754617893054)) (node (node (lf 188431) (lf 8264916043329066860560) (lf 188431) (lf 188431)) (node (lf 4362592311) (lf 698140414741495816) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 8560181039900245147660) (lf 1925315) (lf 1925315)) (lf 3408175))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 954848888547246108) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 891797948437413910) (lf 5436448781) (lf 5436448781)) (node (lf 8523735087) (lf 101163660148784) (lf 8523735087) (lf 8523735087))) (node (node (lf 122887) (lf 1008913528579162128) (lf 122887) (lf 122887)) (node (lf 31339638464533) (lf 954857684640268332) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 936857584546742342) (lf 48934106488855) (lf 48934106488855)) (lf 140204310323415)) (node (node (lf 12147925125) (lf 1135014321366990912) (lf 12147925125) (lf 12147925125)) (node (lf 12953526441) (lf 9298167919530025418806) (lf 12953526441) (lf 12953526441)) (node (lf 6241820701) (lf 1044909887320358920) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 1351717) (lf 9371756716550672252944) (lf 1351717) (lf 1351717)) (node (lf 1144019871287656622) (lf 1130531058946473992) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16443547813) (lf 7674737325460087685134) (lf 16443547813) (lf 16443547813)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 7822338300747308433424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1459212463857270788) (lf 936833944040112140) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 15503777959) (lf 7305649325995941199894) (lf 15503777959) (lf 15503777959))) (node (node (lf 756683911430455428) (lf 3178869) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189316623) (lf 1008901985317683246) (lf 26941189316623) (lf 26941189316623)) (node (lf 1504246260973486094) (lf 91269867372582) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986913395) (lf 8560262128882793775160) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140957193) (lf 107215269986368) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 8264961095818015064110) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1071971070926241872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1024123)) (node (node (lf 12416376981) (lf 1144037463741677664) (lf 12416376981) (lf 12416376981)) (node (lf 1466523) (lf 9298167925027583557696) (lf 1466523) (lf 1466523)) (node (lf 70925010280529) (lf 9076770936559321677832) (lf 70925010280529) (lf 70925010280529)) (lf 3473693))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 783718704608559132) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528713) (lf 137998239137806) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 7674737337554715590692) (lf 16040960235) (lf 16040960235))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664227982) (lf 1144019869743693888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 91269868027942) (lf 15101206673) (lf 15101206673)) (node (lf 16443662517) (lf 1062958372301406278) (lf 16443662517) (lf 16443662517))) (node (node (lf 936828446616682632) (lf 107213927022636) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802505322663) (lf 864790089333997620) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 138004279591016) (lf 15101272277) (lf 15101272277)) (lf 1139548161054572732)) (node (node (lf 1269907) (lf 864783497096069136) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 9372081013107238862932) (lf 12953559221) (lf 12953559221)) (node (lf 942187) (lf 8560036924712169029644) (lf 942187) (lf 942187)) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3490135) (lf 4764803079) (lf 4764803079)) (node (lf 3154485291) (lf 7084369465202851627036) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 1130512368053829652) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484301) (lf 7969885243834116915238) (lf 16980484301) (lf 16980484301))) (node (node (lf 6346382602072256233604) (lf 878296495001272336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 7822230229749414133804) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610133) (lf 10402922544) (lf 64327403610133) (lf 64327403610133)) (lf 13798700558169410289718)) (node (node (lf 46731190509587) (lf 864791194952532022) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288719529) (lf 9372080995515052818484) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 7969633025762309292040) (lf 2056403) (lf 2056403)) (lf 70926889394241)) (node (node (lf 532509) (lf 783705504831881232) (lf 532509) (lf 532509)) (node (lf 4228309039) (lf 1130494775062216712) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 8560262104693537964044) (lf 7852597349) (lf 7852597349)) (lf 3522863))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 8265096193911231774748) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 972862741730230294) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 1062958370958917680) (lf 16040911023) (lf 16040911023))) (node (node (lf 783705509597364358) (lf 107213659275292) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93089501971846011145191444) (lf 9298077842039919706156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 1044943975603830854) (lf 65426780905495) (lf 65426780905495)) (lf 16577896681)) (node (node (lf 117108525670533) (lf 117660831105096) (lf 117108525670533) (lf 117108525670533)) (node (lf 499763) (lf 963875879145504832) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 828737106817253384) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 95119098552453) (lf 7822239221555506102288) (lf 95119098552453) (lf 95119098552453)) (node (lf 8657575993) (lf 1130534357481406472) (lf 8657575993) (lf 8657575993)) (node (lf 7047274567) (lf 891790800135438350) (lf 7047274567) (lf 7047274567)) (lf 3522871)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 9371864802941729341456) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 1130531059214909452) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 828744803398647830) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810447) (lf 1008905283852566580) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 1130512369261789222) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1062950675720011832) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957261) (lf 116561320149076) (lf 5435957261) (lf 5435957261)) (node (lf 65424767508519) (lf 7822284274044454305838) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 1130531064315183192) (lf 48934106603593) (lf 48934106603593)) (lf 2089211)) (node (node (lf 14564139159) (lf 6420169578360718196752) (lf 14564139159) (lf 14564139159)) (node (lf 2056347) (lf 1008922871206674504) (lf 2056347) (lf 2056347)) (node (lf 12987084341976316444752) (lf 7305550241306580729868) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3408159))) (node (node (node (lf 303109) (lf 3490127) (lf 303109) (lf 303109)) (node (lf 128104447402121) (lf 1008898685977493532) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745223) (lf 936833944174329870) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 891802894763343908) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416622097) (lf 1008918477992099916) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430150867) (lf 138001997414448) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 8707836094666878156880) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8265006135112823734324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007699) (lf 1108015261108060268) (lf 1007699) (lf 1007699)) (lf 70927023792239)) (node (node (lf 10478164998020038557708) (lf 963862688898400272) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12685058221) (lf 9372081019704308629600) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 936825693676109836) (lf 1925349) (lf 1925349)) (lf 3326247))) (node (node (node (lf 2617434119) (lf 3277145) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 864776895194464284) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1044920335634071572) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 8560262118987189125158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046286980775231620) (lf 864780748316999696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 864785691287486508) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269854716114) (lf 1130517868027969592) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 17114783975)) (node (node (lf 10182981059645083369476) (lf 105564055601216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639145) (lf 7896071254737473241142) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956932425629850) (lf 7305649318299359805448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3187075)) (node (node (lf 794689) (lf 8264925050528321617936) (lf 794689) (lf 794689)) (node (lf 8523341871) (lf 1130504670667014152) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 666610813397794830) (lf 7315693605) (lf 7315693605)) (lf 3309873))) (node (node (node (lf 9740205138888510980100) (lf 3178857) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238059478307651596) (lf 9371954881531346681884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963875027697804) (lf 1130534358420930582) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1144045712696983726) (lf 1062968266563715120) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95667176464518) (lf 819744752848519196) (lf 95667176464518) (lf 95667176464518)) (node (lf 93091568025198314593222676) (lf 9298167914032467279916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419557713690646) (lf 1071965573368102982) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 16577798329)) (node (node (lf 3691175955) (lf 1008918477656555596) (lf 3691175955) (lf 3691175955)) (node (lf 1007667) (lf 7822338327135587500096) (lf 1007667) (lf 1007667)) (node (lf 14832804045) (lf 8707754990291166740488) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 99517413499013) (lf 7527136352371890192400) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 85221279006728) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798663) (lf 9002983963562884136974) (lf 7986798663) (lf 7986798663)) (lf 3359035))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 9371810759746200797200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 738675560435449868) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1062930883168043028) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731907719) (lf 3342697) (lf 9731907719) (lf 9731907719)) (node (lf 846771849111306380) (lf 94569274867756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436432399) (lf 1130512369127571492) (lf 5436432399) (lf 5436432399)) (node (lf 130857723298000) (lf 7674737348549831868472) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 26939175854093) (lf 1008895937198424092) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322458773) (lf 7527082325669036064814) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1130538759688732742) (lf 119311441649815) (lf 119311441649815)) (lf 15638143161)) (node (node (lf 12282159251) (lf 1135023667417153620) (lf 12282159251) (lf 12282159251)) (node (lf 1548443) (lf 7896161332227578953792) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 7969930263337716285448) (lf 16980353181) (lf 16980353181)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 8265105194513416765456) (lf 127005875298439) (lf 127005875298439)) (node (lf 117661100425350) (lf 85221547442188) (lf 117661100425350) (lf 117661100425350)) (node (lf 1908967) (lf 972859991474765846) (lf 1908967) (lf 1908967))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 1135007172930797622) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436416017) (lf 1044926383417786406) (lf 5436416017) (lf 5436416017)) (node (lf 68727329415221) (lf 936857582734803014) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5436219409) (lf 138549740724348) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855654) (lf 1008901980485648430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346960968) (lf 138003205849176) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 114852675792889672658419804)) (node (node (lf 101165137297544) (lf 7895909104260166680592) (lf 101165137297544) (lf 101165137297544)) (node (lf 8389140541) (lf 8265096220299510841420) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095064) (lf 7305586270103599759372) (lf 123709958095064) (lf 123709958095064)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 7527046286976412385308) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436416009) (lf 1071941932995690510) (lf 5436416009) (lf 5436416009)) (node (lf 16980484331) (lf 9002947946860493013028) (lf 16980484331) (lf 16980484331))) (node (node (lf 112709673787525) (lf 3178881) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369129474381430800) (lf 1144052855092527228) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8929188018558074372242) (lf 127553751547952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 8707908156658962727000) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10134659219) (lf 107214061240366) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 1008905279020531764) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 630578717843881992) (lf 2056413) (lf 2056413)) (lf 1148555360443678910)) (node (node (lf 990895282651873428) (lf 774698305577123856) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091037) (lf 1130481580922486792) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 8560117989505461846028) (lf 1892547) (lf 1892547)) (lf 3506477))) (node (node (node (lf 11208302727) (lf 3473755) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 9298023790048298139676) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 738675561106538518) (lf 5167996941) (lf 5167996941)) (node (lf 8523735143) (lf 972878680487821360) (lf 8523735143) (lf 8523735143))) (node (node (lf 3154255887) (lf 954870333050617872) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 9298023798844391161900) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854716052) (lf 1062950677531951160) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 16577650871)) (node (node (lf 10537312389) (lf 963877535526600768) (lf 10537312389) (lf 10537312389)) (node (lf 12416622761) (lf 8265060179407863906358) (lf 12416622761) (lf 12416622761)) (node (lf 6510321693) (lf 891787497708060680) (lf 6510321693) (lf 6510321693)) (lf 3326211)) (node (node (lf 1368227) (lf 7822230214356251344912) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 972862740790706184) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 7305739393590442262542) (lf 15638241445) (lf 15638241445)) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109418018) (lf 1008885487811231760) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6778691661) (lf 828747552983023628) (lf 6778691661) (lf 6778691661)) (node (lf 16040911015) (lf 8560181044298291658772) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454789) (lf 3342701) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707709974640019669132) (lf 864786797241565230) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449698375) (lf 1071946881670430756) (lf 7449698375) (lf 7449698375)) (node (lf 15973810384) (lf 891813889879621688) (lf 15973810384) (lf 15973810384))) (node (node (lf 44531361898505) (lf 95668787241006) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 9371756733043346669614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1044949473161969744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1108019664322756792)) (node (node (lf 14429905047) (lf 1135024766928781398) (lf 14429905047) (lf 14429905047)) (node (lf 1564827) (lf 8265105220901695832128) (lf 1564827) (lf 1564827)) (node (lf 139653010940118) (lf 8707836055084459556872) (lf 139653010940118) (lf 139653010940118)) (lf 3375389))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 9371954874934276915216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416071) (lf 1130494775464869902) (lf 5436416071) (lf 5436416071)) (node (lf 15638241449) (lf 972867685371478052) (lf 15638241449) (lf 15638241449))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 963875884648546368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396644407632368042000) (lf 1130534359494672422) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13724904574675183108148) (lf 972886379753832518) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697043081) (lf 783720904101576748) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669479) (lf 9298167915131978907694) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 1130537662458789992) (lf 15101272279) (lf 15101272279)) (lf 139104664527037)) (node (node (lf 118759605059720) (lf 783718703803252752) (lf 118759605059720) (lf 118759605059720)) (node (lf 4094009373) (lf 8265105231896812109908) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 8560027917512914272268) (lf 843877) (lf 843877)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 7084360458003596869660) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333810761) (lf 747682760227078164) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980484325) (lf 8781623046772594769956) (lf 16980484325) (lf 16980484325))) (node (node (lf 95118293049477) (lf 878287698908119056) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187603) (lf 8264925065921484406828) (lf 3557187603) (lf 3557187603)) (node (lf 64327135158293) (lf 138004682096688) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 9076870059731589120088) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7748434236364146507923) (lf 1144009973803499566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 8265105214304626065460) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 8559919828922833928200) (lf 2056415) (lf 2056415)) (lf 70927023841377)) (node (node (lf 516111) (lf 6641611572038928285712) (lf 516111) (lf 516111)) (node (lf 4362592303) (lf 1130485978969063432) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 8707754992490189996044) (lf 1990819) (lf 1990819)) (lf 3440943))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 1008892084880998428) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 1130512368188047382) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718443) (lf 936857579513495600) (lf 17114718443) (lf 17114718443))) (node (node (lf 385039) (lf 1134996725959720976) (lf 385039) (lf 385039)) (node (lf 64325255864357) (lf 1008900880974020652) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1130517868967493702) (lf 65426915254295) (lf 65426915254295)) (lf 140204310323383)) (node (node (lf 14295408773) (lf 1144021520621748288) (lf 14295408773) (lf 14295408773)) (node (lf 12953526441) (lf 9371954895824997842998) (lf 12953526441) (lf 12953526441)) (node (lf 8389369933) (lf 74775381016584) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 10773348923200854310916) (lf 7084369458605781860368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 1062934733338279944) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7969885230639977381902) (lf 1892455) (lf 1892455)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 7896125277042280857616) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459221259950292996) (lf 972862741059141644) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 9076870068535266164902) (lf 7674584207470803320854) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 61026184060967) (lf 1144009974139043886) (lf 61026184060967) (lf 61026184060967)) (node (lf 1504262754050588686) (lf 828753601303609382) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16577896691) (lf 8781623057767711047736) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 11275624520) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796951) (lf 9371765740242601426990) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 1130534362313244752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040507)) (node (node (lf 14563860629) (lf 1144052856904466556) (lf 14563860629) (lf 14563860629)) (node (lf 2056371) (lf 9371954901322555981888) (lf 2056371) (lf 2056371)) (node (lf 6510288977) (lf 972852294893371400) (lf 6510288977) (lf 6510288977)) (lf 3490077))) (node (node (node (lf 106501) (lf 3408207) (lf 106501) (lf 106501)) (node (lf 128104447402149) (lf 864783497901375516) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852103) (lf 1130504671069667342) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726091) (lf 7969885242734605287460) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 112161460944968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329734800) (lf 101165472088112) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664576213) (lf 1071965571556163654) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114358941237388) (lf 918828892922937388) (lf 114358941237388) (lf 114358941237388)) (node (lf 135801968320663) (lf 7527136372163099492404) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777877) (lf 1071986464089030764) (lf 1777877) (lf 1777877)) (lf 1139548160517701820)) (node (node (lf 1269899) (lf 92368640999440) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 9298167937122211463254) (lf 12953559213) (lf 12953559213)) (node (lf 942115) (lf 8707610877302113878028) (lf 942115) (lf 942115)) (lf 3227943))) (node (node (node (lf 1543626759) (lf 3539287) (lf 1543626759) (lf 1543626759)) (node (lf 3020251147) (lf 819740898920677404) (lf 3020251147) (lf 3020251147)) (node (lf 1663051) (lf 936833944576983060) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 8560181054193896308774) (lf 16980484269) (lf 16980484269))) (node (node (lf 7526974222789667537028) (lf 783715955024183312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 8264952087519248678956) (lf 16308936883) (lf 16308936883)) (node (lf 6241820693) (lf 8590942256) (lf 6241820693) (lf 6241820693)) (lf 17114783987)) (node (node (lf 29139004465157) (lf 1008913531129298998) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526455) (lf 864791188845625398) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 639585922467348488) (lf 1728667) (lf 1728667)) (lf 1729453183866994784)) (node (node (lf 794653) (lf 7527055287578597376016) (lf 794653) (lf 794653)) (node (lf 516151) (lf 85221278351368) (lf 516151) (lf 516151)) (node (lf 860261) (lf 8707908114877520871436) (lf 860261) (lf 860261)) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 9298113862040845713436) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 1044920335768289302) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 108860241657904) (lf 17114718383) (lf 17114718383))) (node (node (lf 79174434898054) (lf 878296495806578716) (lf 79174434898054) (lf 79174434898054)) (node (lf 93091568025198314593337380) (lf 9371864818334892130348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788998) (lf 1130531063107223622) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16577896665)) (node (node (lf 117110136348821) (lf 123151745351715) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 1008911876090298432) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 7674737322161552801800) (lf 15101305037) (lf 15101305037)) (lf 3227913)) (node (node (lf 125905692598437) (lf 8264961079325340647440) (lf 125905692598437) (lf 125905692598437)) (node (lf 8657575985) (lf 1130537656016338952) (lf 8657575985) (lf 8657575985)) (node (lf 7047274535) (lf 7969930266636251168782) (lf 7047274535) (lf 7047274535)) (lf 3178809)))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 7896161305839299887120) (lf 127005875314855) (lf 127005875314855)) (node (lf 5839069255) (lf 1062934733606715404) (lf 5839069255) (lf 5839069255)) (node (lf 1621353597059760200) (lf 7969885235038023893014) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624254603) (lf 3277175) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 864791195288076342) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 936839992360697894) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 1071957874974769208) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 117659019796566) (lf 44533509398541) (lf 44533509398541)) (node (lf 65424767508503) (lf 7896071250339426730030) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348809) (lf 1062968269717995608) (lf 53332287348809) (lf 53332287348809)) (lf 2056435)) (node (node (lf 12416360585) (lf 7084252365015470014480) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150015983770) (lf 1008923970718318664) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123710025179345) (lf 8559928838321111941132) (lf 123710025179345) (lf 123710025179345)) (lf 3440927))) (node (node (node (lf 9463472261) (lf 3539279) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 6420241642551826022428) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964745) (lf 1130522263255973902) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 7969930278730879074340) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605713) (lf 1008922876038611028) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309199059) (lf 114359611818032) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 8781623070961850581072) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675923) (lf 1144021519279570988) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 9298023803242437673012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558312547454173258) (lf 1099009161364930670) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 14093889002893577470014)) (node (node (lf 103914386137229) (lf 1008898685172187152) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 127553751703656) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 972854491231944716) (lf 1990885) (lf 1990885)) (lf 3375405))) (node (node (node (lf 4764917767) (lf 3342681) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 7527136358968959959068) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1130531059751780372) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 8781623047872106397734) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7527046286980976582788) (lf 878307490117713936) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 7527136367765052981292) (lf 1482805) (lf 1482805)) (node (lf 990910679573217428) (lf 972878684984377400) (lf 990910679573217428) (lf 990910679573217428)) (lf 17114783959)) (node (node (lf 10537312403) (lf 107215269199936) (lf 10537312403) (lf 10537312403)) (node (lf 1515703) (lf 8265006136212335362102) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 7674584199774221926408) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 4362313745) (lf 9297942718657935556624) (lf 4362313745) (lf 4362313745)) (node (lf 1040447) (lf 891797947497889800) (lf 1040447) (lf 1040447)) (node (lf 958565) (lf 6789068429939049660430) (lf 958565) (lf 958565)) (lf 3375413))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238057828838834188) (lf 9372080982320913285148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 747687708499165220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960233) (lf 1071975465952673840) (lf 16040960233) (lf 16040960233))) (node (node (lf 95667109314694) (lf 864780749122306076) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573477) (lf 9371954890327439704108) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104419007622332438) (lf 1130534361642156102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16577667257)) (node (node (lf 3691175943) (lf 1008918479804039244) (lf 3691175943) (lf 3691175943)) (node (lf 11585104751533025017898) (lf 7896125303430559924288) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353237) (lf 8781541966586139164680) (lf 16980353237) (lf 16980353237)) (lf 3178765)) (node (node (lf 125906229502117) (lf 7822284257551779889168) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 137997837139976) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798631) (lf 972855593428254734) (lf 7986798631) (lf 7986798631)) (lf 3391803))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3350935) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8412526040113556504708) (lf 918813493921644560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 747682759690207244) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1098959680723877908) (lf 15638257831) (lf 15638257831))) (node (node (lf 92918464454791) (lf 3195245) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763674276) (lf 918828893258481708) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449747527) (lf 936838892849070116) (lf 7449747527) (lf 7449747527)) (node (lf 15973843176) (lf 7969885253729721565240) (lf 15973843176) (lf 15973843176))) (node (node (lf 44531361898509) (lf 1008913529384468508) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 7822230230848925761582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 138001997889606) (lf 135804250415255) (lf 135804250415255)) (lf 135256306680024)) (node (node (lf 14429642899) (lf 1144030866671910996) (lf 14429642899) (lf 14429642899)) (node (lf 2056381) (lf 8265096213702441074752) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 8560226073697495678984) (lf 15101321431) (lf 15101321431)) (lf 3162391))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 9298122862643030704144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 126457193447558) (lf 1130485979371716622) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257833) (lf 8707908120375079010326) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957888523) (lf 3219847) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384971431) (lf 105564391145536) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223377) (lf 1130531060959739942) (lf 6510223377) (lf 6510223377)) (node (lf 68727329300533) (lf 8560262136579375169606) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 79724190736521) (lf 138551552704636) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 8265060175009817395246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 1062977065811017832) (lf 123709622509781) (lf 123709622509781)) (lf 114852675792889672658288700)) (node (node (lf 118757323341960) (lf 8264843985735028801552) (lf 118757323341960) (lf 118757323341960)) (node (lf 4094074925) (lf 8265105227498765598796) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 8559964867118130970636) (lf 123709958095056) (lf 123709958095056)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468516) (lf 8264916049926136627228) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047159881) (lf 1130534357884059662) (lf 7047159881) (lf 7047159881)) (node (lf 15906726093) (lf 9076734923155465437220) (lf 15906726093) (lf 15906726093))) (node (node (lf 95118293082253) (lf 3342721) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474381414416) (lf 7084333445201925619756) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1744981) (lf 138004279394352) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 8781695132953935151192) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013707411) (lf 918829992434565166) (lf 12013707411) (lf 12013707411)) (node (lf 171527639580724) (lf 8265060178308352278580) (lf 171527639580724) (lf 171527639580724)) (node (lf 1810587) (lf 7305541231908302716936) (lf 1810587) (lf 1810587)) (lf 1148555360443547838)) (node (node (lf 990895282651873420) (lf 7527046280379342618640) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808193998979228) (lf 698139315229851656) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892515) (lf 828739305840508940) (lf 1892515) (lf 1892515)) (lf 3522861))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131685) (lf 9371810766343270563868) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 747682760361295894) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 1062950674377408560) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3154239499) (lf 963859940119330832) (lf 3154239499) (lf 3154239499)) (node (lf 64324987412517) (lf 9371810775139363586092) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1130534360702631992) (lf 1761367) (lf 1761367)) (lf 140204310421719)) (node (node (lf 12147990677) (lf 1008911876090232867) (lf 12147990677) (lf 12147990677)) (node (lf 12416622761) (lf 8265096208204882935862) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 936823494652854280) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 1400995) (lf 8264952072126085890064) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 1130522262853320712) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 9076626824669780443150) (lf 16443613413) (lf 16443613413)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1134986279256653840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5704884229) (lf 891797947766325260) (lf 5704884229) (lf 5704884229)) (node (lf 16577781959) (lf 8560262109091584475156) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342520453) (lf 3285391) (lf 11342520453) (lf 11342520453)) (node (lf 1062952877763625100) (lf 95668786495534) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449665551) (lf 1098968479434702884) (lf 7449665551) (lf 7449665551)) (node (lf 15839592656) (lf 7969930289725995352120) (lf 15839592656) (lf 15839592656))) (node (node (lf 3288473615) (lf 107214062026798) (lf 3288473615) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 7084369475098456277038) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 1130531063778312272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135255501242552)) (node (node (lf 963870385950048390) (lf 1144031966183538774) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056383) (lf 9298122889031309770816) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 8781623031379431981064) (lf 1843297) (lf 1843297)) (lf 3391773))) (node (node (node (lf 73733) (lf 3490125) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 9372080975723843518480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 85221681004558) (lf 5973286983) (lf 5973286983)) (node (lf 1908905) (lf 7674674287159932289060) (lf 1908905) (lf 1908905))) (node (node (lf 42334217707533) (lf 3441021) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071952929991475342) (lf 1008911880922333248) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206733) (lf 1107976778201088038) (lf 15101206733) (lf 15101206733)) (node (lf 16980549875) (lf 8707908146763358076998) (lf 16980549875) (lf 16980549875))) (node (node (lf 79724123619464) (lf 878297596391964716) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418983) (lf 9371954891426951331886) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 1108013062084804712) (lf 15101272279) (lf 15101272279)) (lf 1139548161054703836)) (node (node (lf 118759605043336) (lf 810740301567524880) (lf 118759605043336) (lf 118759605043336)) (node (lf 8389107757) (lf 9298167936022699835476) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 747674507178983436) (lf 942181) (lf 942181)) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962452104) (lf 810733699665920028) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852041) (lf 85222083657748) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 9076770951952484466724) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 92369916657680) (lf 112710479093893) (lf 112710479093893)) (node (lf 7717953587) (lf 7084360466799689891884) (lf 7717953587) (lf 7717953587)) (node (lf 7852466261) (lf 134150821412912) (lf 7852466261) (lf 7852466261)) (node (lf 13798732086116386390102) (lf 1071975467160813656) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1220629) (lf 1008913530995081268) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 9298167918430513791028) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 8707493781512778776584) (lf 1826971) (lf 1826971)) (lf 70927023841345)) (node (node (lf 157234323701774) (lf 6715398548333900709904) (lf 157234323701774) (lf 157234323701774)) (node (lf 532543) (lf 738675560167014408) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 891789700623810572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 7822338307344378200092) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315496973) (lf 936833944711200790) (lf 7315496973) (lf 7315496973)) (node (lf 16040943791) (lf 972886377069330480) (lf 16040943791) (lf 16040943791))) (node (node (lf 96216999387275) (lf 1144003925214478352) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 7822338316140471222316) (lf 64325255864341) (lf 64325255864341)) (node (lf 47834326425623) (lf 972886381565771846) (lf 47834326425623) (lf 47834326425623)) (lf 140204310192311)) (node (node (lf 14295670933) (lf 112155286896675) (lf 14295670933) (lf 14295670933)) (node (lf 1581241) (lf 918839882200711232) (lf 1581241) (lf 1581241)) (node (lf 6241755165) (lf 7305739390291907379208) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 10773348927598900822020) (lf 819734301850910736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362543153) (lf 1130533257969762312) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 8560181040999756775438) (lf 7449944167) (lf 7449944167)) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 8265060158517142978576) (lf 96218610196615) (lf 96218610196615)) (node (lf 1459221260487163908) (lf 1130522263121756172) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1908841) (lf 7969732112650693017622) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060943) (lf 864790095776448564) (lf 61026184060943) (lf 61026184060943)) (node (lf 1504262754050555918) (lf 1130504672680280102) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16443662547) (lf 972878683172438072) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 13087604808) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638441930775) (lf 864786790799114286) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 114359612211280) (lf 1777753) (lf 1777753)) (lf 1007731)) (node (node (lf 12416376969) (lf 756690508969115664) (lf 12416376969) (lf 12416376969)) (node (lf 1400987) (lf 9372081002112122585152) (lf 1400987) (lf 1400987)) (node (lf 8657838169) (lf 1044909888931430408) (lf 8657838169) (lf 8657838169)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3440975) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 92369446305820) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 891797947900542990) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 8560181053094384680996) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 3359103) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622125) (lf 123156577386568) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 101163324604464) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 1098987169320435782) (lf 16980549861) (lf 16980549861))) (node (node (lf 114358941237384) (lf 918841537910636588) (lf 114358941237384) (lf 114358941237384)) (node (lf 7010591510958326464662) (lf 7822284277342989189172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843417) (lf 1099008061853302892) (lf 1843417) (lf 1843417)) (lf 9335178535360133824700)) (node (node (lf 1286173) (lf 918826692624613392) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 9371954913417183887446) (lf 12953559197) (lf 12953559197)) (node (lf 13060808272824844976162) (lf 828739301008605196) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3260711))) (node (node (node (lf 2617368583) (lf 3178841) (lf 2617368583) (lf 2617368583)) (node (lf 7181017131) (lf 7822239228152575868956) (lf 7181017131) (lf 7181017131)) (node (lf 630859) (lf 1130517865612050452) (lf 630859) (lf 630859)) (node (lf 15906480301) (lf 891803994274971686) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 878297594512916496) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 7084369473998944649260) (lf 12282388627) (lf 12282388627)) (node (lf 7852433429) (lf 1130512370469748792) (lf 7852433429) (lf 7852433429)) (lf 16577880279)) (node (node (lf 46732801187861) (lf 1135014320695902262) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 7527136373262611120182) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 7305586267904576503816) (lf 2056395) (lf 2056395)) (lf 1729453183866765376)) (node (node (lf 532497) (lf 7822203192758487072784) (lf 532497) (lf 532497)) (node (lf 8523341879) (lf 137997836484616) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 1044912087954685964) (lf 7047258149) (lf 7047258149)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 8265105201110486532124) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062970472298815690) (lf 1130531059885998102) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773485231) (lf 972891874627551280) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783705509597364358) (lf 783715955829489692) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 8265096202707324796972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617969311018801217558) (lf 1062958374113345606) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 16577896633)) (node (node (lf 7822230220957683957892) (lf 123156241842248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516139) (lf 1135012667535720512) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 7969885227341442498568) (lf 16980386013) (lf 16980386013)) (lf 3260681)) (node (node (lf 99517145063557) (lf 9297978747454954586128) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788228421268288241712) (lf 1107970729612066824) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449927751) (lf 8560262105793049591822) (lf 7449927751) (lf 7449927751)) (lf 3277113)))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 8265096187314162008080) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504451858438) (lf 1071941932861472780) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1621353597059760200) (lf 8560181045397803286550) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476787339) (lf 3309943) (lf 11476787339) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 954863187835650102) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223437) (lf 1130517866820010022) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 1098979472739041336) (lf 16309182643) (lf 16309182643))) (node (node (lf 3288473609) (lf 117660831776854) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 8265006131814288850990) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 1130534362850115672) (lf 53332287332425) (lf 53332287332425)) (lf 2056427)) (node (node (lf 14563844233) (lf 702640711539064848) (lf 14563844233) (lf 14563844233)) (node (lf 4362575925) (lf 1135030259721961544) (lf 4362575925) (lf 4362575925)) (node (lf 123709890961617) (lf 8707502790911056789516) (lf 123709890961617) (lf 123709890961617)) (lf 3473695))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160357) (lf 6641602571436743295004) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 1044920335231418382) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 8560226089090658467876) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093899) (lf 3473791) (lf 112710479093899) (lf 112710479093899)) (node (lf 11215908654132681342992) (lf 1008923975550238806) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 138002668585008) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 9076770976141740277840) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570207763) (lf 864786796906020910) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 9371810779537410097204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1130538762373087342) (lf 1827037) (lf 1827037)) (lf 14093889002893577404478)) (node (node (lf 121506572181645) (lf 6420241635954756255760) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091061) (lf 129752774959212) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 1044912086343614476) (lf 1876163) (lf 1876163)) (lf 3391789))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 7822284264148849655836) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 1062934734143586324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 972868787567788070) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 89619861930000) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 7822284272944942678060) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 1130522266074546232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783927)) (node (node (lf 12147925139) (lf 918841539252813888) (lf 12147925139) (lf 12147925139)) (node (lf 106115288703145) (lf 9298023804341949300790) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 7969732104954111623176) (lf 6510321749) (lf 6510321749)) (lf 3219847)) (node (node (lf 303139) (lf 7084360451406527102992) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 1130512367248523272) (lf 12953575607) (lf 12953575607)) (node (lf 827429) (lf 7674584203072756809742) (lf 827429) (lf 827429)) (lf 3391797))) (node (node (node (lf 1188989884648439812) (lf 3228009) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 95119232770189) (lf 783720904437121068) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464460) (lf 90170355744804) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960209) (lf 118755846455344) (lf 16040960209) (lf 16040960209))) (node (node (lf 1187857) (lf 878307490923020316) (lf 1187857) (lf 1187857)) (node (lf 134702322573461) (lf 9372080991117006307372) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 1098987171132375110) (lf 119311441748167) (lf 119311441748167)) (lf 16443580633)) (node (node (lf 5838659591) (lf 1144026466477916236) (lf 5838659591) (lf 5838659591)) (node (lf 1564861) (lf 8265060184905422045248) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 9002902895471056437256) (lf 14832803997) (lf 14832803997)) (lf 3195149)) (node (node (lf 6641602578041397330052) (lf 7896071233846752313360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953567420) (lf 698136016963354636) (lf 12953567420) (lf 12953567420)) (node (lf 6912794663) (lf 8707908115977032499214) (lf 6912794663) (lf 6912794663)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p28901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6040800101050cb6196822c8337066c71f8e3300a63f6c71481e10bfe02043bc886b0f72083c33e8f811c853f6e71f81e50c0e3f8c7ed8e2e9fc7181c0f28e3300a602043bc886b0ff239247eccfd906263f8c1a446d1900e22847f586d106263f627f5c73b1fd319f47214fe787de0d227f2ce491fc70fc4715419b9c7e3d2c0cd4f81852a38aa7b1c261073922567c088128eaf00bc289419b9c8238fc719819b0ead1aae0f085ff0421066e029802f00fa1dec40388250ee6229c44a819b1c52181c37c8e471f7e38547b18e2f0dfe392472286930e461aac17781951c05066e029802f00fa1de443587b90ef6201c41281e10bfe1be47238fbf0422385418d819b1c5d3f860f083191f0f3e1c0404fcf8526083a3abc7570df62172463c29101f921767198e3d00a6391c7ee881d114a1dc404047579c66217471485ff03c238f40298e2f01021dec3bc880710d6209446387b91fba107c108820f1c8e139c18982911c560a547218fcf0e7239241f885970ead3f6e11c835d0459217671e8e3300a602043bd8807104a21747ee8e471fc23f6c70a4fe19c6638f42758fdf8a46165c7244fdd8bf613a420f4fdb8c0e079419a8fd98c5e08b27e0cfc10f753f5e18c82ef068e3eda7eac80710493f4e43587b89fa3152c23b461f8ba2187a7e7c6090de2172433d4fcd8c3e3dd443d4fcb852a083a289c5dd099e105a288c5110a92144a7e4c0731e753f1e25d850e9f8b134420b4f29880a01cc7944fc386423eda7e0c807110a186a7dfc5fb09e6107a7decfa900a6220c03f8fbb90d61de219fc60f00ce10a219ec33d07120cfa7dcc03d024e3e72377c1df0ddd3ede0f085f500b60842211c40508453ed60f0813d063208440c187b7111e1e22188c06d084d0c36188838106193c7e0398f1e9f6705a42bf84de9f63140c2114ac59f621d4c3a88ac49f632b043a78ac29f5f151429f83e70e8d3d7636f8f5c9f5b078c02281fe9f5722c43e1c8910f851f1e40887c69f5317cc30f4fa784a60a8a7d2c3e5066d3e8e41488ad10693b8615187151dc13d567aa834a9f43201c44241ed83be00cc13a81ec9f3f02640794f9d8132035a7cdc1e5045f184411745ab86da10022d4c5ab0a7e16a2461c8c3100b0df44088804917b0c9c45e87ed91461fb20e3c1b1038d3e6604c80d49f2f06d40d880d49f2b12f43504f93813203d27c8c1e704b600927c7c31b04213e361f083f8912f223c44b4f8b83ca18342e74f8983c20c8403c8f8784223e1607d87709f07018409a47a780fa1e9c7c0c8a70ee53dfe43f87d991361f627bec61d041e3dee07d887a8fab22943ea4f7984b20aaa422c8a310891a6e2e7871d0d36156a7bbc3cd07ed3dd6452881c9ee7151c2ac84789b77077c0f641218226048408f8dba8e4b1c4c39246978e3a1a5a7b8c5d50886105234bc6970ab51bbe17585d7006e07ba362c5d5088e187a1a3c3470f6222943fa40dd8d8a1cca06cc0d900160372361c71b0b161bbc3a346b58d861ad42e74f6f875e18fc3944f6d8abe147c2cd4f6b8e3215f435c87369ed31da43ce47358b021cd2201c7190e661cd434a85e70b9d1006201837f08011d7e003875f0eb93d9e31c845e885701c42154f658e361b543a385490d41142645b886c88571014284860f08553d8e0f2832b047208b27b0c5d703d91ebe20287ae9ebf0d743874f5d87ce1d127adc60704593d662f786209eaf0b641ce474b8e361d2a7aac8810fef223c3fb4f4d880a3d327a8cf510c3d3d4e12c8284988f311c622855a9ea33d3c43e481990d620627a7c8a70f4d3d3628284249e9718147a247af8a0a10a23b3c7670f5d028e0da80a29e93223c42d4f47880a10927a2c405084d3d0e30982ac9e77101479d42fd85fa17ac34c86c69e83006c0c74f3f89263b963b5879e90733b9441c4f3d906622a279dc613084d3ce6308822c9e6f07941174ed78af23b5a79ac3c103893cce0b98163004905b60b0816d00493cc612c82b0838b15fc0e24f2f82ca0092796c40508553cae2028f298c2610aa793c1e50c2608ba792c3b707fd222640a878191361e02419c8b910651e1644787848fcf226c444476f8ede1f9a791c7190e693c8645388129e3f184c116484b9172212a3b5c76b10711efe45687be90a721cc42947698ed2213a789c1b11e253c7640c886b0f593c6e40988a710b13b662c18ed89e27161478947458e361d1278cc61f1e2f204c453887c9e2b06d407a4f13878a071a788c7e1114622ba787c25905593c3645b88a89e170ed41fc4f0986d60fe21b0c3611db53c1e1c882b49e0b079c0f4839c9e0709641454f0180c2024c00580f49dd70f2c775478f915a1e3a77fceef07ed1f7e45687de9dfb101c204855a9df70b2c17b4ef9897213e277bc4050c163bd603884269de70b44778c25907760e72777c8ab10153bb61de81671da93bae16583269dd30d640d64ee78f4a03ee45287b081f303e400980fa90eb230c1fb880f8ede203a3e9c76f0fa51d6e3ad88750b6d3b86770873e9dcb224445f4ee3811206240d64ee1917e1f3e44887ce8f9322e43e44edf828a0092455c8ad11551e6645c87989dbb23043d0c8730f4122de45c88b686bf0d7c76dc3b307f13b660d880d11daf0f040e3476d8eda1e520e2c1b102d2071276ac1b103893b4e31d83970ab5) (ReplayFast.packedGroup 6 0x52e34b855b02961312108c1e1042126260f085f51fb52096080807c845f01bc0f28335045d01fe03f8e2a8ef31bd4722407f9aba01fc0018453104a000c229877b100e22143bc85ad0c451de63108002885313ac20f422d83c23f2a03fce3d0a6208b46ae8ddf1c061de4202807f00e210a23bcc0030c2e1de203fc02b00063854027844b00fd1de6305868c80ff1014001807f0ef61de4403886b110a1ee47ac89891c86182c2144ddf845a38f46ae81951c2a013c0178405023e01e43bc886b0f72262421485ed0c1e184c7238f891c512626001807300da38a444e8dde909f14f442788a310c522762fa885c845b38f46ae8e33045a38540018d5d1c6610fc0ca8e03005617547de422d80a6000c21f822d1f7e391c37a8e450ba63ea4441886b0ef22092196c61106592076015807e8a431dec7d0861c845b000c21f881d114a1dc44124003845a38fc30284051312148402d80031c7e1bec72385fd03c20c843808e450d261c1471e84ed0da6227444787b704213c7e7c280789deb1eec2db880710f12d0e0388fe293133bd470a45219c7e08b430284050a4238a23d8c05b1f69109e3028083880a020a001c22d1c7e181420280030107019c2134003931238a4717822d1aba2d0c0388e150632000c723805101061ec445287f51fca0d22001cd5d1c7e000c37c84491c792d0e1168f4b1c7d262671f822d0c0a1014290c073084d08b671f8e33045a012c4c48d5d00c601940308e151c52377c0f085ff0a4238bc38286fb0e0238f47238e4509d60c8434986d3113a223c3db8213052638aa290c9891aba14847154989968638ca290c22d00ca38a40318e150a4238ca443c8a7110d08b671980031c7e08b438286fb1c7a3924723843d09d23574121819706ba385428885a90b2e2da44c483211eb638a2116ce33045a000c2178e3c845b38bc7198b431aba38ac71f8e490df2391c78f8e290c0e08b278fc3f100be0c6c04188938f6222943fa8348845b38fc37c8e470dfe391434981e5047608b40cf83131c060bbc44985dd09ae1ab2449ce3f0dfe391400186f91c8e1a4c2fd8893114a226420e86d2968710cc0014a9586360d1c041485784e617642378fea8ff71e1c16147d581fa0a44161478b803603f23bbc1e10fa9148602f831912e61ec445287f51fcd0cce2c485a6810322e43fd837c800738fc040804b066601cc038806700da38a470a8d5d1bbe078429087050df61c0471e8e471c8a0c842fe84ed0d261b4c44e88a1111e201c3db87770f16084c0c1800301c201ea290c07100ce01cc7148d5d1c5e012c0368ddf1c2a0c642908e2a8c5b18b42e7452183c2042c14980011f0a082a199c081009638fc71985210666018c0328e151c5217fc38286fb0e0238f47238e4509d63f74349832115291b461f183fe866738fc04085211c66357438286fb1c7a3924723833309d2207445288570da121760f08fce904b047c00045218a42018c70a80610f111fe6275885c8a433574719804b0a4201bc0348e291bbe07842ff810900021de443587b901da083a3c4c1cb1bbd148670a8d5d1c5e38cc2908e2f009600bc3c48e2900fe3e144b9478980d61fe2290ce15104a38f42908e450de6391c18e87888a4313ac267852110b6223c3bb8000904b012c70a802f104a01ea42ec5ff10ba25ca412c77b100e20947df86f91c8d25ce18c86aa8103020407f8e2b021e04646ef8f931b55020671f8f4b0101227e0f28f1e89cb1b9419e40818102357471f8e3312e6090c38286fb0e0238f47238e4509d21a4c27281971c2913962fd805d1f7e208c435889f0da60c4c1908e2903ca3d6a270c4e10a8213924b9ce33168606640c88e3d12e638a47fb8fdf1c8d3fde02f8ff589d239047ee4fdf9c0638f471786f31c9216a4722830d0b2e0bbc5a24973833238f40f2823b0c0e08b41158335030a063472385fb09d2390420f80591bbe282c4b9808b01de0092720c81d114a215c7ef4b439c2a38cc7fa8e291c5e0c642ff805d168638f42758e41083d3fd6303823b03ca08b470a8e3316863fcc70a8b431c7a13ac7178e2b07de10045b94ff38dca14425a1ce2f0df21bfc298819f1c8e39141868e0309e60bbc5a14fd5800e107c7ea876482b300d409e84d10372056242ec85d083d3fc62bf81c29fdf267c4fc83b703811f5610782c50f0f1f543d8419b914a1e1a040c19b01013f6e18c8210952b208c7ed86d2810707840414859852a2a52409c81309a2229c42c85249fd718c43214fe9827a060a7f1c6050f5d3f662e285c700493f4e14880f69f0f0c847df8e418d5621767e988228ff304246ef419b823e38aa040ce3f0102066a368c5970a4502062d885af0b5a176472087f91c8e1b4471480511f0e38bc382885d1c92101430280810ef6201c450842909ce3fac3674f8780a20c6c7c346d18c0e3f8c029860703ca1fe472385d91c8216bc2d6802f00fa3924368877a8ff300042ec8e410ff238a40288fe91c551fe637d8e2f00021de443587f91c92180c0f28fd89fdb1b542e7433380a63f72197c32f06660e727f4c5b10b5a1de443587b9041e0a547f44fe39e8a38ca3c4c5fb0f113f6e435889e9f1f07941164f81914a2262410c89500f51e2602984eb083e207441088a5111e1dc43c4807b0006060a0cdce3f1e96066a041c5fd1f1d)) (q (ReplayFast.packedGroup 6 0x3bca7a8c5d70bde3d44019482580520134412452182260002280c52100f913fe28084ff0ab53fde7dd80009feb159c25c8ff188e220b44304f7d846a3df20c1c18309ce3cb2116c5f904593fbe2fc88769fbf01c47a541018bf200a40808fde9c93177c724445b88b618ea7f2c2d106753f8e30283109fbf0a747eec07d1f0a083a7edc06f1ef93f5e309822a886f10dc30e4033806609b46dd4f679ece1e92108c05b06320842282c5051dd5218e26c884510c53dfe2f582048c430b0c7bf86209f9f14fc2874fcb8b723d127dec3bb1e053ede0c3814c9f6b090402080651ef93ec62f282028efb025c136803300aa077c09e81b901661d643be45a38a92168a7d0c06301253e5602b82930bea1dda7c4c5df1b763c7420b4f879ea221aa7bec6070bca3dee7c7822b040a38bc101481f87160a2a214c81f08513dc67a7887d0c352a861a1833d06322a827b7c167077a160c76a4e338bea38ca240c7eb064d11ee23d854309013c6e01c8f1a9ecf03ec7e9820e9c330aa470bc60d1e6d2a561548a949c27385c2758e18931317544c4442980ba10a21aac35507f10a0614086371c253d8613e8f5b8f861ff27aac2d1060d3d36308822a9e7309842e74e138136098a276c4ed1c2522262ec8097006a09cc05a888908293c9e2a484dc9e3713442094f1987ce0e7278bc5770d89262678c8e289027016c4c4481190262042785c57309b938ce719889c9de7220c3104e29806a38a2727c5dd082d38e62ea88a49c3313cc7274e179c2e13a470c46238b06070a276c4eb09da38e2310c6230b5a1882775c0671e8d3b5e22e80a2990b320c642855a9da71d8c3dc4e4988d61052719cf7b1c65391e71985d5007221f479084169c830e0c76a489d80ae227271ec5f5041d38ce2ea861c9c5721ec30d4e2988d63dc270ac7110d2a1c3a701c0b70049377e31782469b5715e40e14a958c1a08aa4b9c441085a38d23c2c5d51f51001e3c2800691731814796414b9dfa052a456c0611e89229e21f8fbc914b17d46ef48a38bea188244dc05115291fe602f87f891231c7c7694879809a227243bc05110b921ce02f8f8690e3017c4b9486b83be3d82434c7131edd037638c80dc8e571c4c39541ef83be07ba433c3451dd5084e0f0821284170784105420f83c2083a106c1e104191d0638a87408e7b1c5439e47278e261c9a394c7130e511cfe38a873e9023111c72447f390221fca3d1c8110f451e5e4088796900721cc401483b90e621c2417c8731075201e439882e8ecb201c3b2477b900e1dea3b1c86b0ec5208e4358822905b224441647e191461f82400c8ad10011d864568760905322b4414485f9172217a3f4c8b90fd120fe44d883e8eff229c3bf4759914a1d622dbc8790b6d219643b85b68a7b21a429e486390c614f2430c8650a79217e42f853c9007219c29e480190c214f21bec80306f91ffe3ff837c8ffb20041be47618ffa0df2003c761000d1d663ac80068ec71d8c00347658eca001a643c1b11fe1228630584228d57017c3554311880a0c4244cc71d1f2907b62ed81ec910b101c7b347358e321cd23ddc3e11e151d260388f4c8e8f01c43d7474383623b5a0a6c1b302991a8638e86a084c7079c13147378e361d0a399c71b0e8d1cc638d874884570794115422983ca08a222fc40708bd07060d881c0838706c40e141c983620722103c1e3040d08160f182048403078c100420383c6080a113c1e5044d18ee38f863a8e5f1c6439946d38e321cc2362c7190e5d0b6e0f482da898b102426241ff83c607fa361c7190e6d0cd60378334884b0f9c361433f80e63c9a147c39107160ce203fc4bb0a15000e03f8003051e38cc19f81911c06066471e85f3190d0a3e03f833f00c63cec714840500fe0cfc0318425000614141478e3c8d2f111c362428f888e000c2fa833f00fe06443628e0285130a241c1828e867f385434b833f00fe019402e8f3b1c651a5e720833f9c2a0cfc71445138a263c6c29245af8a7a0df4715886689a7111c34b433f80fe016c2698067067e0c84723860f1e890cfe02d84d30da638f419f807f00ce000c2fa8fb70f76201c44288a11e8a000c30785af1c8d1b4e03f805b09a6000c2fa8e3f1c8e0c84369475d880a139c212433f880a0cfc03f46d39b563f047db45b590fa21ec45388a50eba226400385b50da50cfe27384ed067e391a720c07f1c82134a724c0390d2d39160338e438c163d12720c0671e7538fe2028503067d38be1f28ef28f2b1e541be8e2b90e6200a6d5c5d50005223e032823706591de640387ba89a701fc26987791c7a38cc0c88e1509d6000c21d85f31c82107a42dc5410a151de6269819f00fd134e7198dab0ef2380c7158e470dee392472284d3000610ec2f986211102223c42d85970a4938ae001843b1fe936ae6d58e3c9bbf078414a8f7c9b5701fc0d187788c33174c30c47799c661de400185f31c0638f4643c43b0d8b00e43628f170d2d1de60018e3308621de23c4cf550c351de603f87790332385219ac1e5066a3ce23bcce2f1c0638cc03f87791c5201943c48e2f1c560fbc2008aa68ef3000c7c38fd70ef2391a40fc75f103d1e2603f80911c5e38ac1f78c871f261e22643ce03190e36ac0dc81191fdd0cb60f2832c9abb183c7d845af8da616bc30d4843915a210a34bc5d51f89) (ReplayFast.packedGroup 6 0xeac3548726851b41943b6874312ba1f941e08ed91e6a2dbc5b88567210a2dd4844909503b22ddc59989f90e261aa4847902b018e150c0e0816502ba426c14685170a622dcc25c906c851b1aa41d587130ace06b41468b730a3212e426c8841108a217c45784630e55426e1e080c7038205740b2808501223e4483d428d875625744ad8179031606340128f9116aa028c1ea82cb01be073c3cd87df11560be439581eb0c7a0a32842c7e51e6a2dc476c83c112ba256c842857921263b540a78167166642945bb909b16e614bc0c581ad01122a9a84dc6a90e2614dc84cc4b913f22dbc2b385a90b4a126c2c48b7901c6115c1ee885f0a7a218442087a30ed613640e784eb092541b626c906d10811f9682d85370fc941b622b885e8fcb296c0e887e513f1293e0618a4ea0c70f0c8314e698a6e41aa731c1f1060d293e05c80248e871d0c832905b0a6e075c0e98743133e41943f2d06b20b51f7640188b28e87075c0e9876d20ca0f043ee90850af23b548538167149e1d0c4f782cb068a14dc3f2474383ae41943b687dd210a0f042bc88df11c21d0c0c48537035a295604489b4949f1a8c84d909d141d1f968519063141d1f7676c83c103ae076c1e781d3210241b45068b99038e3c4c0e08f350a7e15142ae8b9f029e059c0b2815d17361c4c1d28b450d521f7439388a9115e1e6445b87c90fc2293c1f78345156e2d8c048812f01be295404082f904a21f9252ac3c103620de41648a55073a0f941f38b2517420a7c39e8209039e1b240bc833c94ab0e2c7c8818904360cda527c3a50e4e22bc3f0905105f60b2416581eb16c60a141c58f9103120cdc10d8ab68fbb2e6c5cf8b450d521d3c1f983f5174239a46db846b08de398c73386510cfe1b1c34a87368edb41941a18a5507aa1db40e981db03ae293c82d906d141a0f0479a8f1303822e6c5cf814f02ce1c4c1d28b4505961aa417b87dd01020dc484c4a4f8eda075c0e98a55213e0b2c8538369149d429e1e090850af23b540b389e0a13f0da484f4eef87ee3bbc394509f8eda075c0e98537213e41ac4cf8a0f214b0f04831509f8a6e0d0c84f906b2147267c4f083c11db23cd42bc8ed5140e28240a7856720a21d3c2d28589142142862a8847ca13f14dc835909b933e278479a86a914111db652a83d5068641941b8836916660b2c84d85370eda1a8c84e8b770d52427a84ec3c30aee1cba3b6c34307aa0dc41b48b330596426c29b876d078242723b6c34307aa0dc41b48b330596426c3b6906316ed1db61a183d506e20da459982cb213614dc3b6909f96e23cd484eca5b03a241ac4fc476d87561c4c16583d5211e15a417b87dd0f320204128909d0eda296a84ec3d5210a15e44fc904516e6060407181cea1372ccc82d8b7521120f0479a81d916ee2dc44fc87130756423c35482f70fba020484cc25120f5425e0b784dea12b0eec82d8b7502ce07640e080c713f1424e2bc8742a12316242d250898786416c5ba8585205642223a1c7431daa010c05e815d0049423e0a7815714b60f0476a81c10af2031c5ba908983b227e2828c3ab20a21c9a843c8a910661252841c67507d20ab403582b094ab41948418a5503ae0d744f750858782421a52ad065210a420c1e08a54a10b419484290892105423625f814ca1171e5c4245089a10e29560e9835d14a9421e2bc902aa0b7416c52d81db14d94216842835d16c542160ed908386ba2d52840c95d03b625e283fc36f07f141ee063907aa0fb0c8c0e5829ea0f70704145828502ca41da83cc28520ef17a41025075876a1b42839c167061541c61da9040a0df031c789506d94da031c506506b896616a2834c4570929419e044824ea0cb0dbc20050638aee418632a8f22a0bf22cc41d859aa0bb03b40e74ee59dca125282dc1d503a62dd2461c7150d9a0b2c46150598c1e108a82bc0ed0e2a19ac24a8835107a1dac40087a3117e073c2788740a0ab115c41c47e583d60a123b6c3ab0d52055c17b87e50fc21db445781bb0e56029431e828aa0a719ac39f4f3f8302107479f81cea097412c24850519e220bda41cc73f10721252827c391050d41361c58286a09720e43a050498b1240da81fc3630801213e22b84b9109e40fa823c6bb0e5d41162c3852d0b49410e35c872e9187230c3a0504187c20ffa81fc41d0d9a146c25c84f4a07b1b3439e45278b0e149a81dc3a70ace02c481cc157037540de29985730b49149e29385a48fa71f4c41e503590a62302819c60f010540c640388b29c4737dc0e58e22a05f18fc43480b1205b22c44168470a057031c0e34edb87be0d3476d435786ae1002814c2150555409e0388f4686ab0f7c1aa4fc58bbe00ca292c4d10a4a3d2401c88171f8940962f280410405408e026810b00f13b7e0348edea04317fc107501f806604543d3501d828e0b6a70cc06b1c311e2e034878b031d406e15480fca0330a8c3e787fca02f01f47dd88831f51207604c80fc89a701b4721402b8056207444a84d2a02b04e44db4e4f89ae393a809c02f114d40460c0841ea01f1dac4304a9580d62a52806c0810f7a09ea805c02b08923f12804c0450405401e14982bea00b3eec03c5003873a1a6634c82da86970fc41a55001808e17ac18282049fff175c0194ffd9de601f27fdc7d905853fe62f9843f005a175c2804ef39f76))) (q (q (ReplayFast.packedGroup 6 0x2ffa854c405181e4206218893281bb15f41df80dca0b708541ac824c8c9f19cc7a246478c8e193c2e7502d8bce136a4adc3c50b0a256c79186af1731079e0f381e505553bee789804310d1384618287c69c0f097c1584b9b8ac242725ccc64d0c8a173a428c4930ed621425a2c3db0cd63b822a8c5510a96143a4bbc52b21c525d60ec895983aa2672430cd8708663a8a199c4450886365a146c087026d050e2b6902d2155050629985a881534194146833320b6050c0ed81d715da28340a08861015203043e3909f156d02a635183a112ea0f3c78984ef173e2e6c3898569156e0244264812f093612c406f8b99215618fc05448698b0a4362430c6a307420ef40b390bd038a3b540648b9b0aba16145cc8b9f0e2642ac454845710be12e45ce8ab702ce02441b28531035d05060a1905b210205020dec167061905060ed8aed0742075c506814101922e644348ba1173e1c4c2b690ab115206f42bf81bf10c106f60ed81d7141a029405b80c110d22e845cf80c9173206f476a895902ce2d120dec1db03ae28340648b9910d22e845cf83a1215622a42b68713037a115c42f84b709c621865cd886112ed2d8e1d082b7219d25de70383f51c2125661d090ab11621f0c45787e10c7e25dc76a814f02ba25640128ab703d602147ea8b63068a3bea434c1db10d22e7c5d0c58512b70f14397486983b6075c50680c91732030405b897710d22e6c0b4857f0a6a137c25f8025010a06bc1b88ab690d318fc2b6871303b6075c5068977079e1aa45a283bd02ce0da41858ed5061a0b241c482d30a7e07ac0128085034a062c5ce84b912b64394434495b8e260e841fa874f21622e8412987310cea2c920a0caed074228344ba83cf1e2613bc5cf8b9b0e2615a44ad8b990c7e2adc04884c9025e126c06f80a921561aa485e8b448153115c45488b10f3220cc42f882d08e2103c054814092b7283425884c9156d050e82d8b7503b227e40a18b6f019212c455384c9812204e20a1d05b15b613240a1863d0c7e2ddc415c58521511f1e2f5820689930ebc1d38b7716660dee2c290da82872dd42b081d913f2256c56d905b2102050c5bb8585078a3c4c86c90db038a029405b80c1029e05745998b71004a127c22b8471104e20ac41888070fc221143e384c910be1c541bd8b790e5e2a9c35184d905ee145c28c834316e614ee36e862f0e1d1326042853b099225640f58aa71faa2d541ea82cb06fa0bdc1298343162e085c1224fd586b2086c122495984fa0de417c44c98d461cba214c3e905671b742c5873282872dd40ec89f915b6416c22b8143093e10a2157c2b307160aba214c4290e26158445488b110be20b423880a509de2dc426490e70e9a2de433a83e909721cc42c58b7289df05a46434141839e124c24a814109de01742fb8fd488531c4c2b0886921561d348748b790cea0fa47ae873116aa14fc1ea8ed503860e0c05282b108e2037c214882682871c4c2b08959162e0f6424f80ed02861d345bc8429115242ac55386a321d20dc431780910e12093411781a488531e64419885f039e124c25b817909de2dcc2c585310dba143a0a1c0ed093e094c1ec87130ac221a487388a911621e64419885f010220b40e78493092a050c238805d0cd200d40548428a1d3059c0b48b710d522cca85ec3bd2179439e2b0905f10d1433e129827a90c3115c265885e8667419414690cf066639a443050e588ae1f7284cc4b910bd21862bc89f90a6e21841e28f1321b20714791872f029e16a45b884750d464262430c5370b522ddc2bc853721222de41ee871515b6126c8228b73095e43945b78827105a038c22b856d0f3220cc249886109de073a872c49b095e2dbc057863f0ada4272505c67521bd0cce83290cf0af2075c50590e51cd20ccc50850e59416075c2bc8537212212cc5084ff58d921cca505c1d7051a39a44e2908f093614dc38a81d70af212bc50385a5208a115c2a48a0b1fea283c3a7856d10d222a442f84b91412438e0b484dc9feb0f1478981c51e460294504863d1fe9438610a828f0559437e1f48730a1bb15e477650db82ce43661e28ed4a1af0f1486b8f12a13315dc8488b790e2a12cc2d290990b0e2dca86bc4750e69435633582a2a1a703240e150cf9cd2433a868c82d0f3d433e8678a5b03ae267a867c1d103a627e2866c3e306c1432e2bb8f228453184411450c987c23c22863c03f012543161dc8354a1870f8479250c187723c8a859c3dd0d9a42ca713c06b044d37fe71381cb1bfd421684288ae8e7f0f7439f50bf87c60ff285ec167038142ee2f482028fa70a8c3e98494a1730f841b050b7873a0b2485ac253201942ce0c087411dba073a858c0810f7a09e283ec36307f908062f482008fff1b7c39947fd87aa1ffc3fe87ed0f9e41f2788c3b706a90bd678882f48a4f15cc29350af8bd617a436150ad8ca61cd2855c63f0ada1caa854c3c51e4542262b6886886ef0f140e243758742422440583f706ee0dd413d82f70fc21f02844c7bf0fbe4222853c37904ce0bd2828c6a920a142962f5870c9e5f02441b881ad025e06bc0a2806901de3cba851c6751eb9427e04883710c5e093a423c4d9108e20b484ec45708e1425629b85a4a11f14dc2d4508984f60de417b5085908a1362836c21f1f491f9632886490b9d1db604581388e87) (ReplayFast.packedGroup 6 0x3f4614462d83be0e141cb828b06021ee44a580e683bf24ec1c2839705160c043dc80e721c6151c2a785590aaa22440138c051782176c6dd87a501f628f40ef8c07092b014411641df8c6230142ed80271b763d3c43e87ad1f761e940ef800f00222b2c60c8607092a1d6c348862c892b17dc6078fe309292b2e2f7844b0c3928f61c28397051606d487d8a7e92770e141cb828b06021ee407390e3127630142ed8631004e06c46dd87a90fce1f6432188c706062ffc14b8a3d03a20b0a181c1b5060524ee2a38559060211fc1c2839705161ee407390e31276252e0f687a90fce215a49ec297020a0b0a49dc1b508de2b2c5438297011a03cc61440e7a1c632340738c1f0ab2151c23f846f150d039e2ed8c1f03da1ea43d687811032039a497c0fd188d039e60f80270ab2151c23f846f15961054073808f17e1039e2ac854f0a8e155408a8433089602d467d8d2901ce3f8c62347b986020e141cb828b0ab206c42a3804708fe1ee460f8c6108de09cc47ac1b914891ee62a3855908fe0c040208027070a0e5c14588f5125e2f042ec87b9180e08ac2f6860721623062497c1b504e611bc565892f01fa43e2497cacb0a9e0e3411586110e9619ac57a48f5808e010401381f7125e23d249bc2950bf201441618787041d24d6281833a925f09cc0d8846f0bb2215c5658a4515a2222c14a8819082a10640ab8c4d178e08d42258c5a91eb01040138bc10bb21ee46038235183217bc85847b9836a0a542fc8051041e1ee47dd80fd092b408c5ff4301870a0e5c145855903660e342a381b5060212540f181eb08ca24d4012847f080a23d449782732026307c6078c0721d20ab414a8c1904822f042198944925f10142a3855908fe0e5c0d8838d183a34d467b892f055a32a414a8949016223e2497c5f7006a08cc11a8bed1a4e0454219805321e923d61c28397051612540da81b303c600942df820708ca06c41c6893711e912561808385072e0a2c0d9854f071a151c0da894b21fa438c4978495055a07940129081118e43b460f90a9183230943988f23127a24ec39d872318461bcc61050ed836223d405688d30966075449c5081a1c630748408c8a892b438c0d981b521ca43fc24a8d3519160a5465481e5004a420684090ed1a4d125687281b501fa06cc0da90f903ca125401250ffa1ca06d460f90fb852e03f45ff50e3a1f6438c60e50fd8ab2151c23f50fb84da09cc64550f9a1f20a5c1498caaa1f315642a785470aaa30ac14a8c469f0f06d407e494b870a0e5c14585590a8e33244a58c0886030e141cb828b0ab2151c1808cc9181224d44a5c47f18fe09d4237892e926b30246648385072e0a2c2ac81b30a8e06d40f18465004a11fc202846f197225c42188433198a09045ea4465836606d449a430186020e141cb828b1f0e15640d98547036a11941378273180a078c012847f080a303c4a588c7182643de2168970929709cc2028c0f0a8e156423f8c07072e0e3487b82ab17fe252c149863f129143de02f85ff086e2f0401790f388663f724a5cc07072e0e141c6854705562ffc1498f2312953f760da80fd1e2a0a4407f8fdc977f3e1403e49358406078c2df802488cb0e141cb828b1f0e0c042a3855908fe119449788c7036606c41c681b5104624d40f180250b7e23d44858207126f0d7c0e98930926b06cc0da8937004a24d44854937921224d63408248925f06cc0da8935126e0092463c46908de304a411cf15036606d430bc617004a0244485461781222422232c39703660e340da82ab21ca125401284651269125649b846581da11bc5ff443782563c52180c385072e0a2c7c381b3036a0c040128ca903c6322c60e85c71f8a1e9407d84371e8a33da21bc1b50bfe017c21b4301870a0e5c1458f871952307433081b5080a33dc01a85ff00be0c04645826d0bbe36ec23287a4860332a42028cf700be17fc01a85bf036a080c10383011a4e09045f68115086601f43b8846581f610de42e820f118e310a180cca9080a33dc02f85ff006a2efc1cb81b1071a10c42ea8301086e20644118417082a38a420f856708ca12e44008835092a037c14982ab11f202c4497443780be17fc0da87b911062274107843718860a446888303825603ca180c40519ee10c430b8ca900be00d45f6824d022a0c04181807d18be34dc3b98f211c9d3e1e2ac81b30a8e06d40f28025080a16fc23f8f87183a33dc01a90f31916080c119823517da349c08a844b00a617cc87ac5d50a0143ce136893708d6344484086811a4d43b62ef826d006a101467b890b04762fb421990eca10310148408cf69f0f151c2ac847f080a404c13785db126e11bc607803b21e630642f984311f0d43ce2a3855908fe09bc49b90f188de11a4877c681182543b6029901ea02716fc202901304e643ae2378936a027303c60285d9040608cc11a8bc120263062854c385072e0a2c60e8c09183e42a4874cc1f183a17441c28397051630240d9838d036a301c156829521ca09bc60281e3004a1014607805f08622292872c1b3036a24bc4968024a15317440d981b503ca009486d90a921c709bc60250db836a06cc2f781e52162009420285bf181e080c218848f046618745ff8bc1110600bc0298fbb00fa436607f8f14a163009c0208bc1089618744418fbb036a000481180ff01ea)) (q (ReplayFast.packedGroup 6 0x302465e8f7308d6041c55c444f804e0014604844f007e011c5ea8c7f0cfa332c23684958d0632f2236c117088a121c7248cb910362d0c3bd8c69009e01f2227c0050cfa332c62783850a9e0e342a383930aaa1bfc37c8705199e138c669873119a232d418584d70e760bbc5a5410798fe313c1cb8385071a0e4c0da808d0476090c1568cb5060e03cc1758c2f020e278a180ccbd091230ba139cf45197100ae22780a8800b00146048cc906021764237802b04ea09cc63f42f190361dec290427380822f540138273082a206c3bd80410a422f52139c44b08660bc4662402b8a8e156423f8005181233242378301070a0e5c145802b0082011c5ea827315a207dc5434273989e06c452285470aaa055c5748aef089610cc26e852b198a22e465c402b8a8e156423f8005181233242378301004e0e141cb828b00562f54024827317aa31fc23785d903da2a1c3d6824f1032105421982f19e9632e2139c46f0bb206840c98cc118d21124027811310421052015c1b1148a00fc0dc8c4e800b0c041c28397051615642a38005183a11fc0158bed0082438c1398cf705e2310c21b8d1108d610b45744453938a290c0568ae885e300fc62f81b1020a193a139ce43000a0c040158bed0082322c8718c1d1a6a3f1405487a90fb23d2c69384431a2224f421b8c4281cf04643be402b800a0e141cb828b06023074013811504e6322c02380e71a4e112c015845319ee0bc469a8f59062221ec30980fb092a32a2178cf8705520bc46544453889606d402985f300fa3eec07e8fdd110632a47ac82a91a6900ae0028385072e0a2c1808027183a09cc645804701ce349c22585d518be310c026882500561dc47dd8d1d01f6220c44e8ca90c3a17c42f98d3b19ee140c79540e781ce10cc7a58cf681cf317c07387731e42393c69b86ff18be06c42a385551a3a137478d84d115d602c453540e7822a039c0ef807d1a3a31e40298b4319ed09ce08a8fc50f5a3eec1398d271e9611b467b42739f8a1eb47dd81150896209403e8f511886014469a8f87055232a20efc04f00f1039e2909023087a114c6218cf71fc6349a05ac097020a02d2002c005070a0e5c145830101ce077c13985590a8e11bc23f81b1148a0e141c681d307fe2b72327c1b913320234518432b8c1a193c115430f836223d20efc0270ab2151c5e08041007e11fc8718c05065630640ef8681118e1bfc60085470aaa305426e84d115dd077e6008c05070a151c1c9855518420c3c27181de865717644358f4f10fa390c60784311f51001607380050656390c607432b800a039c180802706562ffc085869118321d6c21c90ee8eb7009c08586911832014c03e87731e423d3c3dc8c050bb61d6a3dcc027008e30042ec900b1c9e305437f8c208eb7438c6dd8c048c5b014c0da80fd0552301c2ff8fdc8657436402980271f0e0a441548c070bfe3c7c107400581ce0c040138115000a18b4029832b0d2230fc7c382a9194a17fc879469180a6174421f901686570454219832a8c5b009c721811504e633cc31687730fae0b0c1488f87204630da316c5d11e4211bc225841488fb3bcc41242f180a217d47ee4005822a039c180802705e2176c01987ad1f7618b4002846d80a601e2002c5db00661eb47dd87a90f020454139802700f2001402680b508da11f2316c68101cd11f661d84d319d50bc6073827306020e141cb828b0ab2151c178862d08fa011c0fb847f0d2211bc0d88a4515a2151c2aa875b02ae2bbc37f84dc8eb71bfc574844918b11a462a3855908fe0e140d885550d86138c8788ad1148a2bcc57786a902ae318a23ec27300ee0e141cb828b0a8e091438086c3191e11bc34085590a8e11f45798723192118b613980e7070a0e5c14585590a8e11fc8788a868a030fc454142f1822a09cc03b80e7070a0e5c14582f1152a26ac340813285e3039c11a82f1036a406a178c0e7022a09cc03b868105e10cae237888885e30e141cb828b0ab2151c23e8133000611b44e342399116206420a41df89ae0bc456940e7872e0e3407382b105220c041c2828b036a077c280802704720cac5e0804121c630142ec82c31b7618867a787d6847315642a38c1f17e209cc23f846f150e02344e341df872e0e3407382ad05620a4418080270472438c0ef85db1b761ea43ec82c3072e0e3486c82b084730e5c1c680e7055a0ac41808385051615642a381b508fe08e4280c0ff01e908e60238291004e08e4310862d0a0209cc16190050fb5140621985008c5b01f43b987751e421f641618273180217648058e4f182a308486d86ff183118861488c1f04e611bc54382351a52112c310423980a61404195823919f5140611c8c0e865709cc16187d7110e215a11cc6130621077e01385590a9e151c2aa90e3180a045428082c30fb63eec03c80530eb5039e1808385072e0a2c3dc90e301ce24ec0ef862d179e045411c893718f908e63dc893b0c5a077c5e78115070a0e5c145830101ce438c01386910a023cdc1958239190222443ba87d907de0b1a448c115004e15642a785470aaa408c03c8c2900a63f8c642432b804e2f3c08a8501049e32241958c65009e01e42f785d10ab2153c2a385550eea3eec3ec8883127a1874614843f0eb70c4464245018bda184c3038c831912014c2e8843f0a011a460da8a7f052e) (ReplayFast.packedGroup 6 0x303c23589010372074c628895f033a0fe2053c07b036606d405a8ceb080a029c0f180410049029e1388c13020e3c5461d8105014d02d66098107023202d403d8005036606c41c681b504e2078c2f48041004a045410288f3062b074c1b0891284e3304c03d8107072e06cc1c281b5050a000c13682710c2d0afe0d981b51212242c0124271836200fc0468c55041f06e4518415385860b1468b826504da0fc40018cd9008208f4232411584821a4468640fd83a60afa05acf15014f3274609807b020e0e5c0d98385071a06d41558c3b0526235c46a802500820a14001826d137d01ee1cb838d036a291408a80a719d602d4689807b055a03f42478c3a80f729140538be1022a33ac029802f020e304c03d800308662b2a03dc107148a16d408a807b0c0e02d41cb838d046a08ac44382b0814f083c01780a7022a12742358c0f02a6060e0c18c0e814f029c107c11517ba02d42438bf0816b041c00285b5148a045433e807a814f11140838a450b6a045403d80a7016a303a0c1c487183d054e244862d17fd02d600284871685029e0838029041e041c52285b5022a01ec00285590a9e151c2aa80a7190a121c18a40a7814e00a40838a45112200142da811500f615642a3847903062ad411a8c9900a201f43b987710efe03ec05a822d02a5060e0298a45014e00a408388910b6a045403d800500fa121c3b987750efe1f6405a818302a708d40a941838ab229142a38479020e06d44db87d50265054e33e8559072e153c1c685470aaa06d4156892e814f060c3b880fb0ee6041c1368029148a00142da811500f609c40a98487014e0c5633e8c8c814f121c7908265005215640d8854f0a8e155423c867d082a16b42d885dd1a7a12244a58c4718c23f746558235014d054e790826d04ca15640d88547190611e433e841519f616c42ee822d19fe32644a5823518a2029e51c80a702a509c60838a45112216d408a807b0ab2151c02980511932320c11a84792029060e0838a450a4101ee2ac81b30362151c0da8c1917d234346798029112210e4029846b00f609b464481e308f229a44b78971014e00940238c5b02a61dcc03e41539e421d7c0a9841280f730645f48d0d19e622442358053087200a42ac81b30362151c0da81831912078c23c8a6915d225c4012804703f6316c5a0815700f62254209418388d6014c21c8029036a121c03e901f1a521dcc2d6877f016a30fc7ee80fd0552329208ac1070b6a29147a58d0d189e34a45f48891177a30640da81b3080a04540f28025004e184c222846b041e32240238c5b0fb609c413487af18ea013c0c1807b06261dcc44f8f210462104c67084d50996120c18b83150b5d1ebe0da81b3080a07940128027183234341078c89008e316c23584450c2614843b98f211e361ebc68c4183809e04f403d87710336060a3edc1070b6a04547a58c1917d229144488d0d088a11ac0da81b3080a07940128027041e32243ed85590a8e11e457447db836a06cc20281e5004a09940f98fd705223fdc3ed82c2989f041c52285b51e962fa44488d0d183206d40d98405022a07940128027000a15640d8854708f211ac1078c89008e316c6278a95026606e44d04c4f8c6617a47c583850a8e07cc32f8c4d8d5e1cba107c445041d2d2e35786a0968719f460f4af580fa3e141164af3888a327245cc0511e3e08b243bc4451a25083e7e28f1d1c9104567a58a450b6a041c60c8be91a1a32940288115005211ac222807d0ee61dc479080fb082a16b443b820f117230fa522c5b5020e29142368c191a522fa45798af51e763294028822d0f663d3c7a2864f008e3f146444af5820e16d42368be915e629144638c19187e34a462d8af51e76329257ac097009a00a40f08101045a11243d98d190ebe1d2409e8c7495e716d42368cf317d22bbe21980a895d70ab47c34ad395c607545204ad187de0fd46744acb8bbe407a55cc351061529ae773820e948b19fc0024a43886611246774a3d8866390c679494b808e38422dac0050b6a19fc4a5497f88622f724a5c0a91277112c2218be08b6b02a422585b4926f15642a785470aaa321447a8cfa8b6b16d40838bc117e22f3c47ac5ef0bae3dc47ff45b58152112c5e08bf10bde10c42238bdd17ca231c5e181b50366078c2028025008e2f1c04b80350baa35743a48f471e8a2fdc5e584e70c26015409e8bd10c360c842da48c7872e0e340da80fd1e860c4245cc2911f0d17262e4865e9123048c08a8c129113301460780531ff1221e09c8f1490432f745f8848717c11f5e02f88a48efb0fbc0dc8a348a4300042908123182509ce22380a8820f041c6628273181202a43be844b17a91df60d8803f189e110c0dc877d185e040c04787b98116265a3bec43719791d6e0fd828484e7193c0838cc5015210c41394691886202a2083cc090ab206cc2a381b5020e1a440128405197211b465e847908d643da348c0050d060e5c0f28005181215642a7838d0a8e32f423c846b0cfa332c1568731128e19ac4bf464f836606d47ec461d985e123c66544e3891e30ba180c3011971113e21680a885e3170432f4107800a19f42278cc11812041c5ea844908da32f423584e3189e0bc478d44e38892009c0238c7f05e23922236c6830009041e0028683089e330401f8c4f09a215542a384dd0082)))) (q (q (q (ReplayFast.packedGroup 6 0x25d45004105983210c460740b5816a10c42238cee816b02d467940a7800a00cc3418105036a06cc0538025080a001403d8033011a041c1c2838d030619fc0f3823704660fec0f7811104da32246408c9108620fc44ae41ef95a224c20f3c39703620e34156830321f223e487280b11291060e08281b50366029c012800500f600cc0468107072e0e1413282850466060c33f840519e60e5c1c682ad1a520c0c2478c3e830710141cb838d0cfe0ab418190f9128a10c464c8c3719f622743c3893c820b06d40d980a7004a10140028033181e1a0c3488c18814f001403d8033020e0e5c1c281b10a9e0e340f181e5050a19fc3418731055a0c0c87c90e51286253447b89470162306460f8c250862111c39d8c0f182a38fc611408d811a00cc03d8107072e0e1405381e3050a2424082826d086e0794603838d03ce2ffc149890c820b171c0f18f45020a2452053c07b020e06c40538041007e060c6028c4b023206e43dc418380f6029c1c2839700820a140f7803f020e060c1368c0083070e141cb807b014e0104142808d020e06c40c180a90862111c6078c151c86231c0cc8bff0396300a0f7c1b11462074404589aa830709b410740a7836606d4053802482a7074447f41058862320a053c5bf03620e3447980a7062a0812053c405011a041c1cb8385050a0afc0828110811b029c0468c19020e0e5c1c281e3001e0a14644826d057d029e01980050cfe029a05ac42f1a31029e0468c1900f6041c0538153072e0e3415880b482a700cc21b807a816b0234694803300f60c0c7eb8c3f091e33ca053cd29072e0e3465282ad052a06cc0d881b51466243c012803f0372316a046c46d0067001405a8183006619f4686403380f6029c0f28183036606d4019808d008200942028ceb020b10c448b408d8306304c08380a7016a00cc54a8c3b020a1834115829100f6000c7ff87a90fb2054a019c07b014e07940c185d5182615642a38479020e0e5c0d98385036a08dc11982850826000c0198f4f10fa0234012840519d610c43c2408d800633641c281b1072600fc0468c55060e0c3c1758a3f015a27020c1c07b014e079408381b3036a060c0f7823b04660cac2028417811e0092195c32b191233cc235803504da177c6dd842d1e3a1052195c5590a9e151c2aa84431c52262440d85f30ece3ffc64241ef836a06cc05381e503de009408380b5152a060c08e85590a8e11e4235813511c507be195810703de029c03d80b5152a060c0208e2910361d9c7ff8c290912320a195c0a7065602d20f7c005014e15642a3807b03ca11e405a867d152a041c0c1839703660e140da846b03de10140128041007e0a146448c5b04da0c3a0f7cc3f091233ca0c1c0b5000a060c33e8c188307029c05a8183152a2ffc03d81e5036606d40f78041082d07be0f2844317fe06cc0da81ef082f00942028489181d07be01f8c0103de0cb461185f11c8e135c2688c210e0630520f7c03f180230141c28393181a0c1c1758a98830701ec053823b1832110c05440b580f6029c08381b3036202d40c182370466119426a8c051832307c606803b0bae110c7ac887d1e423d3c20b81ef0dde131c16e8c01007e05da26ac10700f6029c05a81830466119479d852109aa0442290c559020e01ec053854708f202d40c18385072e08cc14284651e761482232cc131a26343447a8002830702d42ac854700f6029c0f28479020e0e5c0d98385036206d42328183182634342d684051fae00941488041050a000c7ff8a31150e1ea40568ffa8b5b02d40c18d0d0d2233aa0c1c07b014e079400281b3036a16b42f48041040a193c0128f8f080a3b6c2d7846b030516be2ac854708f206c448081d312bd16b6083807b014e02d42328397070a0a1479d85590a8e11e4290c18308d62ba4216844319e5119613284650a42104a232c04108c914862908443183209b4644452183ca06cc0da8521022210140128027007e16b41368c89191a17bc4c445ad8362301460c8c1f1802177c2f78e471eb221f47a781ef02ae28da290c41b030613561368487191902d603d80a7020e0e5c1c6823b0c0e08ac15888ad016a09948128111089e104e609826d000504561ae818d0dca0cea05ac1b5072e0e34053860700f608ec11582b10ab2153c0f280051f1e03d42a38479020e0e141ff85a7016a0d742f081b115a2045436c8413087325a40ea88fe882706c42e7864915a504560d9838d0a8e0e4c2aa81b50676064426e808b004a257c4ae840b12c102d61c683930df21c140cc833a814f029c13880a71e2a029c083807b022a0e141cb8285082602d426981118ab2153c2a38555181e09b464240b58362208c01f84d3011a31441078c0e814f04540538107000a044405a90f90cfa10e42658fff0f5a206471444cb987e0a4c652443998fa0a4c61440b5820e04441c683970556104c1c28115050a02d42e3892d04da3d1464140b5814e041c088811d071a0e5c155841300f615640d98547036a11e405a8439004904461c683970556104c053807b020e303c6038bff02220a4c21c84838c9e3d1221cc5590a8e11e421c89d5093a274a21cc08d151e12745484413889e029a18bca07133e02c44e24271872e0e345754115814e06d40d985590a8e11e40f1807b0082009422780b5880a01ec1c281b1071a) (ReplayFast.packedGroup 6 0x1a4025807b0bea10fc0148c09181e300c30e8c1f0fae3f842e98c0d0dee308221fc5f50066012c03d90f4882700cc025807b198a30646528d2900522bd21afc44b086633ca0f6c0050c6600cc23e806900d60004025807b0cfe10fc0f6848908260a44078843300f600cc025800108fa01ac034848906be3064603861d0be638f434a80fb184221ec30c435f806611f4035804b00f615640d88547005201f43b8877501f61f6423c8a07133e02c41618cc51c7a324a0f6c03308fa01ac0008017003201ec03b80050362191c2e785e90ca20d7c12481ed146e2a140588ab4887f001433f8609087e33cc6078c9918d633ac681802908a22efc7e1443f8c3a00a421f8433194a31d44398d2e887f10fc7fe461d9832300c6038c23087e21ca209c47d000a19fc03b8412891333cc6078ceb005211447fe447d800212246798c37181e112c23e44898c3a0014316802917fe123c2448c1f0cfe304a316c033087e012c03d8ffc8c3b30fc316800486bf0d7c2198cf3181e1144675867f126d077e30e8cb882f719fc002410188963312000c03300da01cc038804b00f600140bd867f0002332c6498c2f198a302422581008003077c0008c45187e38e4615400180021dc47dd80fb1106132c43c8fef1a51132e6528f591955077e22581df089630fa0bdc03300e601b4038804b00f61bbc054817b187e114461d417b83be11446378c13193a00a404b829302f5077e60c8c75194a132c014809702f705ec3b881de8ddf00cc0368c2f198a302465e8451104a1dcc7908e288c5b123c2448d290cfe34322d8c0450b61185e2448bdc8be30c545f045d789162fc22dacf3b17a114862908d0c8b6317a41418202887310e42d7c1d303b6241a0c1c1d9030516b623a8f968a4310b46794487801200f401942bf80c232f415f8c2e860300cc03080670601043621780a8800b02a40868bed089610cc01784491a4e33dc68e800500e231e400c8009022e32a40368c4300963324232870519c91196149831920463e14105410d800a01840318c43039631e2002c00508ca349c0868d11090e04b4290448788ca349c243803d0a432fb426ac44b0151121e2328d27090e33dc7218d350bde10142ea81b3036206d432780d3022e009418882651952078c6218c8b00ae0a7401d84d4890f11943488d2688ef0e5c1c281b1036a035406c8045050d11960868d1108ca2fb47a58aef19ed1196232800508db04b401e809288cb0e5c1c281b1036a09040198287025a00f40694117836606d40f2807300490436232849b0a8e156423b8487022e30740868137072e0e140d881b5007a0a1c06d410d8936151c2ac8477090e310c2328c8b022e30742368f9704ca00f45f6810d088a01342ef803b0f4e36ea26aca6b1b75121e2328117183a126c1cb8385050e11b4093843717d911b62ac81b10a8e11dc06c44658152121c236806708c9131e0d1830a88db045c60e804503c606cc0da8025080a11962168cf6886f11140544117814a10dc6218465022e11b2232c465090f11145f6411788ca2fb408b843718860294002802900a201f43b88f7501f601b40348cf718f217fc80886aa88db32a4035803288cb10dc62180a500c2001221bc43717da122c2448d351c8a33da21bc0a5086e00cc039848919ed10de2228097009a32a421b8c79005220943b8817b0526332221bc48b1a6a122477b8cf682f7078407d820b02f61d6220bcaaf03df074c51d4183836207bc0d88182882704e407c435f998a10fc65c432b80ce10c461b4315857e08fa187c0731fad0c0e3e1880c857f122c2448cfa847f15642a785470aaa30ec6238487186d07be0e981db134d07b64448c18814f3ffc31082c280eb07bc3178033001201d45e1806b03de0e141cb80a705162fb45e0806d17ba2f440348bcb1f622f3c0f687a501f621c43558bd906421bec5fb40a783de00cc03a8bc300da2f740358bd10bfe2f045ea807b0096002415f826d014e2f3c11f8bd90cfa2f445ea8bf1052a1ddc1f88bfa857f07bc0198075178601ac5e88bd500f6012c107867d17e1083e14a87fb045907be019807517862fa403681e792fe02a20adc1d3132d044e19b810586322a2a003c00702b501d6019807517ba01c408340a784ca041203ac03300ea01bc0834075814e2f9420d80df17aa00cc1cb838d17a20aac03a8293178201ec0d8812f133606e40ca8bc6814f00cc083806f014e2f42083c1cb1795041613690bb179d029e0198bd50bfe012c42e80fb0912123c43d8be117e2029c34088a317d1029e21d868117d1023636e850a80f700cc03d8c090226040c5ea8061185d01ee08f8119021e2f040308bfe806700140538657014e001403d8033011a041c0d9838d036a079c0f185e9008209041038025080a07bc1af820f02320412107c95d057a24ca0f7c38d06be12c40d888cd03a623720f3c07b011a041c0f3811903de023c054810704da0014019864f1e8a04442188683191107be04881b3036a2344469841683cf00cc03d8107015207bc1818bff041e043c0f3420f806612c405341ef80f602341cb838d041e0ac415688c703dd083e03d8033011a0e5c1c684371c860aac0f7c23b0209079e002807b00660234083830317fe079c14b867f183d079e0d981b511ae235420b40a780f6023404780a68307)) (q (ReplayFast.packedGroup 6 0x94c1d7856d0c7e02bc3ab87c5100e1e9a408c2bd1511203615687d705611f5676a87d5038d1fee7828f3907391f6e15d82bd15991ee61e687b8865b01ac19647d780d63e3a3eac04301ad1ee61e58b1281ef0b541ce406980d203da131c065044d027e04f82628f5f19e42e747ad815e1e9e250909c8eaf18fc3ab47a58782034414547858cea1a1a3bfc7c316c505be0b784e08eeb097c13842a18cc20a823b9c5cf0ebe1dc611083388ebf1b6437185ce8eaf02bc13d474b84f611c43a3c8070f891d0e39a86868e7b0ef476a47358cde19cc2e746ef87aa3cfa34cc4132135119602884648d2f17d430f4695874e429a32ec2351fb51946223881082eb1b040ba464f81123f52316c4bb12ed0a36078828c8c3b127c5cd4617877a41ca2f8c03b1f11175e02b885c8ba70f5c81e41ed8a6a07b20f3c3bf03cd16d6033846c8307163c0c145ad80be40822c9c5690e8515662248756807300e47274521875e42aa275c3c12055138e02e8fbe85ff0edc0e240878bd2021a014c2ff0051045e202811689970ee4865449584824092244c1790a1d121e1f4867904323c3a241c1c71df6035a0bac2d102ea2ae223ec3dd0e79114610a8fa4889b1b643718646887f15d425785a0882b0f048494413818e42f21c9c2190ce63c3a1afc0c909dd0cae36f833a862b305c60a855a80630ef40e24007812e00c40034301818e132215fc5191df109c61f29028847f115c2b3853c83db14fc2a486c1212d079e35d86d2836b0eec827830882f71b7438541478b06071a091c65d0e6904461f486750e89041e36d8fec810f0114141820680eb00bc2ea88a6809b12e442884f68053051c34c400583a62dfa000c005000201340438bc300ea2f84083804d000201d45f080871786185c0148001009a2f9403a8be117d211345ea80871786101408881171c662f42088cbe517c22fa42268bd5001238cc2da4075800a1a0c0888001009a021c5e1802917ca01d45f4817b17e217bc2478bdd080a045c0218697178d0446000804d010e2f0c0148be5000a2f4402b8bd117aa19fc5f881110d062fa2088c5d5088e2292043c001009a01d400280870012044409485ac82230004026808700da2f740148be500d22f2c275854f0aaa14342a38be1086a16845fd85931739021e000804d00ea3e4c0148001009a2f9403a812917c21104054404d809a00a400280a9010a121c019864f02463d1403dc07b19de1104675407b885e10b4684404d80520134019807b010e019c05a8a54810f013401980670a9e155401480630a1a0e34032839700c20aac03d80050cfa021c87c8111048226b2043c067010d0446019806700c20e340328397055601ec87c81b513a6276420e811083370dc412340798bbe066a026c005090e01e2014c04d0052019c243848283bf024c0d18246809b00a4000804d17d23f8c0008005009a2fa43418be11786041e33e85d6809b00040268075015224ec0948bc301fe2f5401481df1f2a2f443098747020d077e1fa8bfa809b02a40008075000a2f5401481b1009a2fa449d84750b5a03640048027008a099472188c7179e21ac5f88bc30f520a5c0878ffa809b01d402680788053000401481e70052077c0548443086233aa0efc48700520014091803303be018c34881cb18d5077e030832b015100a60148001000a2fa424381df024600cc0308063187e072c63a41df80521484054419b8076066a0dac07b072e0e144df89ad04820a12091c12d0b59040601d85df1b75021e65c8ccb00c2138a014c625000a19f43418001005200cc080808700f200f4410410184e2077c1388397071a0ab401981b3070a06d441090f9007a0ffc080824315a224fc4a08024820306cc0da890d121e0092043c82100660e5c1c6812704760ac41154029800a19f43418001001200a403c808700ca01ac2f84087810e0afc5ea4087872e0e34156882100c243e41c2838d010e0ffc3828ad1151901e60d881b501a6195c06a4029800a19f41c685590d0600041cb854700f601d4030806505560c0423c90f91f06274c4ea8101093a344a000c005000202a40148078820303e418a823f091e33aa014c4050052045c091803300da04040028001071a0e5c155867d21f201c4054854f072607b46338cab0892328437c87050e960d046578cb3192a0c7439d8b1483db000408080a9080a00a408b812300f600cc038806d000a0e341cb82ab0cfa00bc30281ed21f2012c2a7855506be104c37d850f0845104e2248c7308ca33721afc07b00ee0e141c6870507f604bc56889d083db30ac45c8c44824700a4080800503da03fc091810b0b5a30ec0368f1483db0014000867d005e10140148117020202a40f68af3117221da0f6c0050d0600020cdc4151e3a36ea080c001000a02a42228494805300140008029015201e63418433088a33aa026c0091e9500a60048f4b000302a422580a900020014080802f086611146798d0d080a013408b8029194a19fc45c8d28809b112468c843319e600bc1cb838d0012010c0f68a3d18b634a44638c3f0562013403c88b90ee232940cd86131e560cfc3a384e706263fa463a41ed81fe042c78a8c3e805303fc09185ad1a190006019807b0096000423e806b03da0d7c2098c07005201f47dd88830995104e019847d00d607b4000835f0826) (ReplayFast.packedGroup 6 0x313e0af8c4e99830fac1ce4cbd8c26173a65cc3350a1532d62188d6e996710cc7384caf88663a22655cc99192b32546c54ca99ad610c46b24ca585722b9a184c38906fe0c22650c0af0285327600d800d01ad22261dd828711120a2a361c5850d85326622584331d4d32562188d76992715842af8b7a992310ac3864c4f89863242537ce271e9a3f924e3c5851e26026424145e38bc6179418445c9938e27ea092c1790a1904862b285610abe29ba08dcc4f0242046c0928d448b7b16f42e440c5818a0092648c2d31f6d0bc62dc82f0991f40b432f4c8d83b621ca53ac5630aca157c53a4c8b83b6075452e487383aa28d201fc03f10e51ba61f386e9182501260b580489913019c0208092990b01044664a7f8e360b4478c495983b2076c4ac49c793aa0adc4e342bd857a29fa641c5630ac22e02403cf05100e0e7253fca8d14fe2a0a4d5c2970526397215ec2bd1355051e064814684eb39ec6de82751c5932060ed81d913650c961e5832494ff0ae44d949ab935626b215ec2bd057629fa0a1c63f075e050a4d5c2b7135531fe2bf84ea98c70d74048862718c531f600a800902ed31e60c081ce97871ac45e14c75812204da170c57d05c131ce145804720ed31be1008fad08f505b629a816d035d00ce019839c98d73c343944c6985963092633c189043e0cf2632c1d7155d1b461db86d098c70874126462d8afe18b2630c57f038d317e2f4820698b7075c4b44c0d95462a6c1a28aae86cf30345a741f986ce07e262cc57f09b93156129901898a30334198c165038105261988148989f04846a481191acd313616590189897002c00480f48cb7196c623c6b70da505260a482da8d3b0d940fb808f04890b6e34e82da988b1b7c51f833b02f2073a112c2250679089e1d4822698870dc40d642278ad640e2037c22704c601bc0d24c3f8afa136a61dc5e70d8d30be2c18165185d2f860c28be0986f075c0e88a6290eb21d42e94bdd8b2612e43ee4bd983022f6213bcbdd04ee06ea575c3d715d50bde1cf82f6985f033c0e14c2b8dae1b843f2469b8c1e1a6a072c25305720392614c3d507ba2db2612c253074e1d823d2c6570f491cae1d5872a85cf16e42f48a5484f31efc3b082e704f128fe3cd879f0ec21f3c1648a3f053d048e1e1812298470f0c62641f583ea091a610c371183f18bc1264bff8dba2ffa60ec3b5182f0f8c784469f8d3e130c16d4c158caa2f043694c1385b20ce2607c21507ca3c3a606c34516d507960f181e5048d301e0fa86c6980b14c4372870e980715f48214c0185ae0cea5ffc5291f8d2fee36688668cb3160432c4bf7870601aa1bcc24706f209325e3c6b9178d196632c8bf18d6e1b12175c6050b9d0b8635c86c484ef0bac1708f5b04ed2f761d38bdc85cb0b9413b4bed80be3b4c2d64be98c7a1a1a228c2ad06b20e442284a398f9628e25f0c2d708a12f763c6879301021f0c16f437980821f1a16fc37905be09da5ecc3d70d9a22f42e9415182a205543b24bd584b23c0c5e8c287008a2f3e2f2820497970b643588898861f1b940c684e5061e25c23ebc6070fad2f1e29a870a97871af42e74bc185160a1c0228f7e977f011402183068f5f0efc83e46778cee1eba035c2b1055a01ac7c94bbd8026002406b40d3803e00440694b9d877a2e7257acaf500820c1a5cec167151e42f25cdcbf50e462fba5a1c25f017e3b5a5a0c74f15f92bd61838a4504052bce10c82ae95d71b343a04ae985a21afc359877295a31c7c7b14acb956a01bc15540f78e3a03da55ac2b1055618347c74a99877e411a548c29f02f2082419b497b92f625f40124a8f948a402418347ff87ce1ffa522c3070bd60c2a072c3db01ca19ac25084570fa51f6e3ed8a45163d2a1e0a7886886fb1e841be4a6b861217a44124a55848e093c0328f36948b0aec15c8ae2947f082419c4a3d8cc23d7251cc3db01ca43523abc3af0a423eac3ab4a378c5e1a3a519c5310e1d28c6338874493b306bc0d28531031d26fe42184d8936f018403282aa93130624836497fa09a0fea4bbc6250e1d214626086d70d6621424bac6110e1d25c62988510860b06ac182870c92df10c46ba494d85a20cda0b8c3bb02e203340e04949915222dc2e944c5898a156a114c5310451251e16886df0671251601e828492870ac4155860d128301947c7493f849e091c49ec0651f3524ee0328e16922f3b7439f422984520cfc113806f0a21234616888d11c5e1c7448b4937952a0ce2499c0df04120aba497c3bf215924b61d183a1148d245e1688e2f07ca1c7c3b949158c121bc2486c65503cd07e635f81f90619242632b82889203203430882ac91f31acc30b404d883a013247bc62f0d0d07a60f4880691eb09641f48675022220343088f0e91ab037c15848d382f20cea453c253114d097638f825d073923461dd81fd0d7e0c22466c0610125231e28d8ef89173129420e853909f91296252841d092522b60d78fa10351229e1648080914b06cc1698ef091470a7c1bc8328913b40c43d6489583d60c1a448c7f3116922260fd8f98910f3e7c0048f9c910701bc11547ad8ada18fc3d64879803e03d243bc39107060e5c3fd487382be009242ec5690e55214616a86a0904b0c2418580470405208e16a86b31ec920862b6857114e1201e16980248f8b1afc38447a78572))) (q (q (ReplayFast.packedGroup 6 0x329c20c8cf5047a338c63b887106321edc3fb8cc71fce338a20cc241198e08cc653823d083212b414a82931a56134c62044ad994e338c63b8319072a0e3c19b8399095a134c1568468895b329c6718c7706320e541c7833707320aac234ccc719c60e1c1c784ac883311a41208233194e08f4671842b1a620c6c1ca838f0672331c1cc838708320ab4256c3f907de2c3a234c241198e08cc65382951a561066215841888cb327c02f8cec883308f4282840504821c7c38e81e30c1642942e742bb8c3e186469c42498be617d464d410b99ea10cc5f540598bfe175c013cee70201002e25784b30cfe1a0406c810b0576375c6a68e451b96002c6ce805901b237546df8dad04de176c6eb80271b8a0fc401bc1010f521f6408782c6804f36fc6eb8037004e119201bc0371b66077e0328237012500de6df85ff0bae1ecc7a78dbb006e106202ccd9d00b236fc259846b1b6617fc14983f5021e1dda005c681057612cc25780d9021635347228dcb1b7e19fc6ea8dd70b1e09246d985d90016374c21781df04de36b4642823d1b8a1fe42928da70322368a0efc42f01b2077c6d68a850be2091c2688419833a368a0efcdbf190a08f46e283f108022b6a005c4b31baa02a46df819f1b4636cc2ff800b04de077c6d6400b833e368c6d9805f0bfe002c0efcc85047a06646e28da7083a1ec2005cdb300c236b40ef800b1ece040215dc10b096612bc06c867f057611a405484191a82134c25644199a9e174420c84ad8862351a20ccfc91a860a4c20c4469896612bc33f8e4508d2036405484ad099e10c46d844cf899e10c427f81a31b86204c0cc8da489ff17d42e88fc089ab09bc6dd44cf8862111c6e444ad8862373224ac10f1f2911a672284b3095e036408582bb0cfe0924054843108d6373c6e68d9b1b520fd4087846888d701940208233012511a61378353020111961fa810f1b760d4e31082c68577351472286911b71092615480f8821712cc25780d90d0219fc08582491b7e36bc6e0844b1812302c2c7869711023d2403a8db90c16390c211801309ce22141a985231b79092657784b3095e036434082490576182c7218423002622142258c1b18320d4c2248dd286a7167c27f42bb89aa372a124c10b00ee12cc25780d90d0219fc08f88df11c22714503899f057618fc50785771e46132c362837f07060efc4fc89e1056e26d44e982490cde19cc155894b0d6a134c6d0815714110aee6ec8dd51b9a36d42698d9f07ea3e52085c4b3095e0364340867f09aa3f246eb8dd51b7e372c2328433021608c46e283f1023e271450389f90c7e132c507410b9b7e01dc1278dad04de27140858d9d1c320aa41a98ac905762b6a232ca951b3a042c21989b4883317d430d887b01f6175c2d68d4109a6351a1a3c3631f190c261db81c085db0efc2bb9046836b320463289bc80fb01f41848d82823b0d1c3554105823a3a942208eac80a739fc2178e74809f1be402981b5009e01f408283091fc60bb455b842b089200bc72f8e7f08ca3892184c4491d590bb62248dfc820b1a040278d831fc636646b68d55052e10ac6ac90591f921b946b082af020906d60da8d95088236220dac449088a3b0203ec42f08663652029c04f0df61bcc37c8053023a1a0c340842f1cfe3b3c1f78e7f1d963b4420d841900fa06d413782ed12fe0c2454044199a46349424a8fb504ca397c208c05f052a08b43c382c0836b01f413782ed150606d454b411d823a10b4760411d883610d4697407d9a123942029c6030df2014c0418ead088234bc340846d025a39d403080651be60abc72b8293021e26b2029c6f30df2014c7568eb71b9e177422084cf006a34bc34186811cea3acc75a885708de106444540538c06020a027c6fb023a35cc735811f0df61be474b86f31d3e04746b9855910361dec0178d1d00fa014c0278e8d0856386a08ec6fb1cd61bec37c8e971a6e3a442ca86f30df61be474b8d271d3e177468e8d371d2211a46e3846b0822205441f811d095911a637d8d371d22347437986f91d2e00f42348e9b1d3e16cc718803b0b2a144a2d9c2410b6111a637d8d371d2234743798e9f0bba1be474b8d2708d2104440a88170fce225c69d86430b661ab416e8d3d1c6209045e74d3d8de61bec37c8e971a4e34742f88d3b84ca09bc24a8e309a6f347437d86f31d3e177431786830d023a6c74e8d3b1b8e04b469b4d3b88de00d411c88569a6f00f42da88cd1d1a123c6f44d1d8df61be474b86031a3934d62178e8c9a5f10bc7524d29883a35da693c4cf1d3d347621784491ae6020c7464d198ae6136a68bc42f1add344e2178d5a903331f486344199032106255bcf290dca227a289c4cf0a2525fe1da897e87fb102c55b430987660c241fe4d119b1a36543918d909a1b15cc26d85490b4934262178e3a9a070ee43694cff8ca60b8267dc3b9215933de1f4874499e718142114cef8b261aa48424ceb87ba073a659c44b1965251e1a889468cb70f0c32d4c7987aa31e25f0c35917c120862b1882099d30f6c8294175877a05d2461c397000218f41c2828a87af0f5c4614ce587ba415a670c3c120f52a860bc8aa099bb1b942854cd9954e14745564cd38886362a668c18d1fe5333e2c7843899974224520404983f60122664c5311e593316009800901b5260628e851f1301) (ReplayFast.packedGroup 6 0x6c0208bcf000e01840318065071e0e641558431085e331c6208ca71a360a4c0d1805680370e3c003806100c6019400c804b0e3e0e6438e839503c6021400d8c39193631b401f8cf50bca173c1558cbb0c060a4c1a08d050642038c4e7403f800e018c0258c6d00ca326c0308c39010a00e41c7839500ba335c0d1803e80bb0d0c18c833701c626c200dc431003500fe02584ac8037001c1c780610a9a018c032804b00720e642a982ab003600fc30186010a2a0da402e8ccd091e30ca02ec38f072a0d0402e8c7b091e309a02ec06f185a30d402e8c4880df01bc64b8cb1195a13cc18e8297162101be2478ce71a7e01762798aa080af31dc653838f072a044c671401b871e0e64003806100ca0aac042801900721c7c38e81e30b9e17940fe8cc706c20af2003c041009600e41cc83870126001c2df8203040a104c00d846d0516015c25686831a3610bc67a4057871e024c00d8361025611b41c383950332067c0d1820d0dfe00fc2188cd7197630443be8c52807f31dc0e58c4080370e1c1ca807509fe083437f8cf5085a343a003c557073200e40208093000e00fc00d804b070e0e540f18075033e068c02b8a4f151e07fa02bc0390082012c2ab83990126001c01f80750346067c0cc84ff01fe1c7c38e8387071e0e540f180a301de0fe40388a6f129a2bd452282650b9e015c2168c9b19ae32ec636831907de2a7202bcd0f197e327c2328601041e345201fc46d0256028a003c0390082024c025871f0732155c38e83870a9a0e3c2a283950aa6078c012813b00ba0654236812b00e20b7401f814d032e06145228ab50b9e01bc256800719e2346c6618315187a328c30089ab006a025c0f08bec800f10bc64d8c111872314c0f0805709a2001a0cac04b00eb01d4678842d1a1501d6220842f19d901c601c8399070e07fc10285e9051501760cc819f0299012e202871f0732155c38e839b0a9a0e3c2a2871b072a078c03a85d50896065402e869b0b9e17b43058231009601c4036806708422f341a082b5178a2f4c5fc8bf306420a740f08b11162a084c33186cb1de908c603a844b03c6065402e8447088608d45e9871d0e3e10142e7860b0a9a15142ab839b0d362fe45f38039071e0e543a48bcd06820c845f98bd307320e3c156823117ad08d60f1871d0e3e10142e7860b0bda017401c83990aae0e542a980411912080c13282350332067c0d1814d004a293c051812b1dd6327c6388c5719b6139c3d8423581fe342c68f812b187a330c6518057041d08360cf84c6832b01d4223844b0bd617a42dc85d5071e0e541888fcb009601c40398067179a2f4c5f38bef17ea2f142fa855917e618c414e820d17f21bf419b8194841b078434983210b6e1de41094075841a01d45f580671f9600e4106807517d6019c0208c89080a1c7c2ab871d073615341c78545072a078c02e869b0b9e08146538d310c1608d468784411a3606640d18c770676338c18e8468846b078416e83990aae0e542a9812b025a310460d80a300ae009401f813b029a3174003819909a2346a106c1e30bca0baa03ac44900720e641c78d1b00ea1bf4698874918ee083444f8ca7064215646958cc7055a08c614a8a8a841b1bf41c783951f920d0203ac74919c600e41c7839518ee01d465383370632065469885fd0a261c6401c8aa5113614d416e8a9f1efe1aa469641958e3a1c6c307850280eb227c49a8f288073148c7e480a90072148c11a820d17be112c67a405d8e3e1c742028cbc8073148c01c8235046201742f5871080bb083403a8523046a00e4118859f03c62f6c5eb871f0e3a0e1c1c783fb17fa0fc44ae89750b9d00e62cf8523046a083403a8beb0be617547e681e300720834291823100ea167c5eb8bdb0e3e1c741c3838f0e3601742e7821907f20fbc7c58bf3162e19ac5bc405d97ae2f6c1c3838f07f20fbc4ae40398a4608d4106807517d6167c2f9871d0e3616e42f485eb17ea0aec43e8f2100722f2402e841f09ce06545e684e317f21bc410a85950d0d06567908039032a2f2202ec05d032a2f322cfc523046a083403a843117d501d620d8523046a083403a810b0151165638f871b0cf5156638f8399071e1c6c30584d3055619ea291c3710a4514963ec83f5058d0bae38f871d080a0baa291c20d183d144e004804718ba1d743d845038a061bc2283c43317f914165fc84331a0910665e98433193509261248be7086633c2124c42f08922f7a106c233047a02a420c820d0a0a40cc2568e3f049114161068419015208f41198505049309242188cd7193631b428388128a0b08342a685530a0a143c7754505847a0244282450781f617547154505871e0e1c1fc8545033e3b54267852f1dd5133e4ac8c371402074c4d3420d899e1d2405484cf0856101420c823d0466090438f871d03c61c342f585cf0bda182c2238ca31986337c6908d1f06360a542ea8fc10419133e05484cf083113fe221843119d9133e0cc84ad8862111c6784419815208f4119824107320e1c1c7839519c6329c663841919ea12b42678313063634c42828609055a34ac14a819118ba13fc37a83fb1a6634b418583f105de2c0a282c71d0e3614143784469998e329c1cc838f055a34ac14a84688a0b141c27fc42f1a35133e6718ca719ea1aac3db87f71fce331a256c2410466)) (q (ReplayFast.packedGroup 6 0x16fc01f805f0006080c132820f040a2434493842d05ba047418d80b30212013a059cebf0d023b3201fc02700220064049803f00ea04ac23680030b7e080c10284130862374c47981b91c460644707403f8022000c00c85bf080a009c0498203040a104c75384431d4223cc236812b1b9206e47058191007d0146202805100e303f47374051802200640138093080a39bc028812b0d0237842478e7c800710140018e6f080a000c0388ea71c6a004400c8027012602cc750811304da09bc6e48ea9024e19f46f6848b1d55044e2028e350bbe00ec07f85c50032242c6dd87a90fb20b0c148822b1ca60a541498eab1bda19f409382888167101400180711d4e38d40088019004e024c2368683096237241448ea904da43aa038c405000638d401d80110032009c04980ff08863a84236812b1b9239bc6f6826d1ffe025c3d48781016606e4705819103963872001c00300e203f62188e7880e3000c038805100220064013809308da1a0c25882891b7a43ac73d407180060064013805108da1a0c13a4051885a39da001c0110032009c049840500e203f4341867d00a20414089890b000609b40fe812720d6248c251848f1be907f62168dd0800710144b98002822719544938109a0d6248c3a9874d122641d449540fd80220064013809301fe01d4236812b0862171400c8e4b1ba637dc01d809704da3f1402c87a91cb61e043ec822b01660a4407e40718032009c038807508da0a244858431011b392c1378ec480e301c40088019004e024c07f84050d02041421680031d7600ec2ef826f1b7614943d44075885a10c475c4071805a1a2a028c42d1d7900b60088019004e024c2e284050256107448f808d19a224ac7c782af121e26ac3358df8804f101412481090226290c10681fd00a21a04341807100ea084c21985c5080a0064008801f1d52009c1378f8f0456242c71783e504b20ac45ea8289005a0f0409480d480eb04242028113041a16fc2e2805100e201f4341868103fa290c03a82490032004410282031ef6079c1dd84331ca63aac14a89271246243c3a983471225014620281130c5e0832013c4051ca63aa4755805104de009c116421383fa044c20284331c6901c60fe8113080a01c20fec1fd080a044c106807d00ea18bc49389230e9a1474495808d123d07f62028113041a01d40fe862f1236147c491420d889232620ffc58b0ab5044e1068721021216fc008811303fe1a0c340862f03ce36346b48d8f040a17643188d5f007609bc320888d0ece1352089c20d03fa101403e810900ea16fc008840903c6084c341862f0226079c10287010de6344c68b850b0a7e3c8c86083c3085e35ec6b2826f0a01084e20281e1885e0782089c075041a07f40f18109080a1024341862f03ce1b14681853f0a16044c37d8d17181a147c48d41fd8d7207f2106c10900ea10141068213132602344c58d29131610141188681083a0782118c98b080a008c00c8f5d12aa063c0c0842f1aad084e03a820d1322101403e8109046210bc109423180ea08344c8840500fa04240ff86830d0234446c786f30e76364a109c405088e35e434186811af635f4391873b1afe1bcc6c0420d841a4194202807d0e9a1d4c4b6808d12ca1474694420d924e101403e85c50b7e006400882130a3a147c31783710e22345c387820d130a26343608cd112a2255c1a2896b1842093c79b87bb040d084e31781fe832b0ecc85f410982120652106c62f0b8a16fc00c80110ea61d34106824f049a084c4c78987180a1b0479b9071040d084e2df8011183a305c1d98206841b25b436e896483ff101464a41fd881230fa0f1c9811316146c4c1408d8b16023209dc9690a3a147c4b289610c5a333a03ac075085e04ea0f0c4471af104ee03a8449080a01f403a8109096635941fa813b033f419446e413b880a12cc00c810f023235447c98d4680eb10140ca807d027612cc2028433193212bc737811f07ea238c46e840b080223943808074827710146bb8249027607840cf80191ad2018408c8f931a9507862598194833f067c20e88e8833f149c2c388e51dfa102c2ba88e2832b10140ca8d77085a36120cac445080a10cc750413b880a290c5f24113880a102466e410988921014084410b889625ba084c441085e35d2046c4050812023203ac4091a3100be3cb823e805b10141328461005e176c0168feb1d5610cc03c402d805a099444687671b7501c62198e6e805f10147268e350c6200bc2ec84330472190a037c3ef092901860308063823e043c6a940619bc204246b4405d996632a202bc4751d5d012e2548c8a807f38740e58dec8073323420b401b958a2acc557874d1561001e05480070072006c0258625007d012e219842d17c500fe00380390096092400d85e50a0e1c1437f81e30e3a1c7c2e78387071e1c6434183fb08662f5c5ed8b9b07e225aa01cc0070096006c2f282490df2141438f871d0e321c6c0f18bdf088a33b43408cfd1a0e1cec01c86070b9e1bfc34189951a021c8c67c4039800e012c00d803904921be42828bdf088a33b43408cfd1a0e1cec20c8cfd07320e3c38d82ad10b232ea00dc01b000e012c085401b8862012c003844b17bd001e02580390082001c00d8bcf007e33d4256806500c631b464d806118720e3c1ca80850346017466b403f8072) (ReplayFast.packedGroup 6 0x39a0dcc003129e0fb41bd843882b3031c78140e78022008c00f801912f602342e585bf037e031c32f80751c09000e2d781591322039c4c186a90ad206e41cf808d00460064008801f0006145c298898b097233bc26c83f3109221143b788af020a0bec395897b03d618f403a80c70511039e0b4853501cd06e647583ed18b505662d782dd07da16fc0088c5b11d641bc103909f1245054e32a882a827b194c41541138b0a0f1441590ad022504ee1e186550da504761e19060822719542414109812e32bc6b84105880e160c080c4b1019211e207ec63d08fd03ce33a82b081cf102462c40b3878a0722046c0030a6a260c4bc808d029e02cc4a78157120e102c4be80d38b06434a059c00312f210141b480d3033202cc04b80030a6a260c4bc85311316101426b841d1d161bfc74440b38006034c0cc897920ca25a41f780b31245034e1b4808d029e0694048892281a30efc18540b585a20f9c19540b3880a18bc02e4097889632d2046c8eb20ca316a001c00312f101ee1d58eff0b2501d64c8863f127101be24f90e680bf0f9c4a340598a12166a02bc00312b900fe22b84a119c900de3638710806b115c650402d8b0e1432013c0a90007009c2178002804f009c01a802d007e1002013c019004e00b401a8037000600443178093096604ea02ac319112500d62028003088e33d405a802d006e009c2e285bf0032004401a8e3700aa04ac0488e711bde244c1028f7b21723954149890e80ab000c2238037004e16fc202801108d60154103805711ba24c402c8f6f01a623fc0558dca80b324c446e84050022007c4af80d7015e372a02bc4051ce23954008801901260ecc86484050032007c0798def0526038c46b4055880a000c2238e711caa015402b8def0526016408788d680b30f847bc4057803221e202ac4050006111c01b88dd00aa04646e54055806e237403780370022102400f895f01aa102c4b0805382d2316201ac4050006111c01a8e89005a00dc0138011003e014c72a80551ce2017c46e80591b96015c037895f01aa102c79a896080df03440a94057880a004400f80571261017e01a840080af09bc02b80d680b3101408c8e7080ab17142028019025a02447388dcb122608ac13687bb121500d60018447005a009c202801900220dc40498e71080a04ac0968091006a37ba029c20903d6000c223802d006e009c202801900220d0c02987a90fb239c4123809308da03fc0958dcb1bde09b48034053868608242028003088e00b40138e7103d6101400c8fc5048e11b46e5402d80061014016842f088e1104751402d800600dc01685a9080204ea028c3ef1cd900d62028dcb012e00d42df8011032e067470f8e0d02b2015409e81b901ce1e0c71b8759040a42f4464403f804e090c02c40378006101401b805100a600fc02cc0270032067400881970126000c20287010df612cc270851103c5014e223842f080a014c02c40518006009c202805104860164217844700a70fd473840518006101401fc03f00a20fbc0294059885e10142238eb080a3101469a404f8af2169201fc003080a0fcc21783f51cc100ee2238e70806f000c2238405085e11047518105005a0fcc742402d804e000c2028197033a1c0437d851109c216a40f14003805a00dc03a862f000500de001862f009e00ec01f8df71d9200dc72d802d0006009c73c85ff1d9216fc00885d70f6e1fdc0288265011a081c11e82dd06963a4a028c5ff0bae1ed43ec829300b20b0472583f1047a3a4a01bc003004e08dc1198e931cf2392c1f8808d006d00fe00c8027025621e201dc0270022007c01d812d08ea1a0c06b867f04ca0a0c01f8027025a00647c9403f805a000c01384311cf23b1c7648e4b1bee040414b80590f52396c3ec823705820fc4749403b800600b4013801100a2013c341867f0962374c73c8ec7007e39e47648e9307e2100401d4051805a009c028812b0d0619fc2188ec7091e37da028c003005a009c2e585bf00221a0c33f804f1cf2374c7638ec9007e3a4c1f880510cbe09942088e5b0466392c7e287a90fb204641634051805a17dc01380030caa01441368e4b08d6396c02f82950eee02bc2d5895e80a316ac498403f847a077c725803f1cb5013e218802c807f09b402f8119041d00ee08c88dc805b10140138003005a394c11d8ea708863a841198e350bbe00ec73782371d0e004400f804f00a23ffc43584d51b92099401f4051804e1014001802d1ca608dc7438e6f046638d411d8ea70bbe17143d487ab1e9e1f643fb887d07de186c1a485ef06263aac52a8e19052237b408782c4809f03fc0968dc907de09b41a98ffe805b1014001802d06e23a1a016c343005a08246ef8002807f035c23a8ea8805b1014001802704823a9c2218ea11cde08f4743802d080a3a9c2fa85d51cde3a1c2df801107de00fc10382dd0f1100fe2028e871cde3a9c0378ded0bea09942028e871cde0fbc75385d50032007c30d887f0fb23f4c160402d825601bc6f64003804e16fc00c80110126000c1028203121a00b4493840502123ab2016c0110032000c2df85c5085a001c202804f005a01ec7bd8e58805b00fc02886810059013e0088019004e024c07f800300a200fc2df820506d210b4101826500be083c0278e8f0d023a52027c05100220064013809301fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ea2d9c185031208aa137c26f190d03461a880d08b5f12bc84745ad84a61f4a2cfcf6909ed165635782b48aeb146c054456b893616a213fc27f01ad10ce22584331d61156e22b8ce481a30b44068455984b20ad447b8bc08a9b07c449f453d87ca438229cc9ed03b22d72293c15d0455012e02580a8884f111c21784491d323a342138d728a4b0f144e34523808e2f3a28ac3c1038d144e165905089c30e24783400f801e1382122c00f0489131e00784c6868f003c1a34003801e000a195c00f06550ece00783b2869b003c1a642bb801e0aea115c00f0455031600780c482db003c0b6431b801e0c6a18ac00f06290c4600783108617003c18542c7801e0b1a083c00f020d0b1600782c48583003c16042b5801e0ad2155c00f05550a5600782948527003c1494283801e0a0a13ac00f04e909be007826e84db003c136424f801e093a161c00f058508fe007823e847b003c11e4025801e0092284c3810e5a1a82252c4570949141e4fd81d3134107961ed8ee0801f07942839065001e2442283d0650a0d01f61de8146801f003c86e807c871b0e342a7873086670ccc761844b1b11141e48881db124114162c3852d087d140e2b1905f0b2514063a88a2e89ff227c65c44ed8d1a18cc34744e9849a010412344e58db20b6419d44e38ad6055c26c44e18afa1ae4170864d0c8a1cbc38383810c4a226411e44d78ada115c29e44d5895e16a2268c3c50d85131e0d9826d118512b63388f5c868f14d47ae835d0dbe19b4338831b0e15091612286b9068d125628b84de86230d4418844438826338219bc519066d042e221810a800f001c32e4483800e3df2226c35d089902d61a880b485d70e2c1754473800e3ed204ec473013909de1d6827686e70f4c451431187ca0c42173c5e105cd0b7e1b982de858f0d44163446b83b230da1ccc35d18090bae1cc82ea88cb0b6435043e387c60aca230c2590f49105e16b81851f4910560658908837f0f040df438785962f6217bc34505960bda1b0c67f055d0c3e1ae830e81eb1d342e940b38d4e1a942db407d83a601f40ed890480fb0fb423240218b0a02ca00ec7952075005e03e80a8801f0794007801703a223c200bc02103ca003c29b8579212203fc2e380170b9a00742d290450a9a247479680f501c637f46f981d709d2244470084170de1008601081e5124a14dc1c388f106c224a43a78414870f07941c38415a0ca24421c3c1dd001d07961b881e4801f003c734906511b5003e010800f1cd223b20bbc371070d003e00783431cd20794467400f9cd205dc1f684610af2171c00b904511ce3cb429b800f002e237c20e807d1d1a0dc4049417787da14dc3a78e6908c20d8447740218a6e15dc01083c5038e39a4007801d20c642b406b40218042431423240218aee4244822817706de008448181d312c500862bb9045212205dc1b783710b8e008400b818f1e5a10542358475883a02a2235ce1d0302254c0e988fa882b02a420a851b123111a670984ed1c6905de2e3800f002e00842e6818f0de206a45e3817688cb39a4230c46103a6075c465446191fa074446d445f8ace00fa226c18d09c910e62b3841f88ae3fc20f2c62f03c910662c58bfe882f06c41ef83b71e09091636d86d505060b820f9c64503e61cc429f854b1e460e0c31d41f386fe0e2c79185430c75035604781f30489004e009800901a9105635c8d0c846708cc4a0441185a22ae2204c7130ad22002203c6db0cf233da202c2b71eed100e29b836087f7161c2d243f98406164a1f0c56d007d0ece37586e7047909e613c872a87370da40d443958b161cda1c7c53909ed0e1e04881ae86c315e484843538e5e14fc2a387331e0a041a021c6e5031a25c2001c0990086000a15dc5c106a20b442e185b905750d361e18c230cb63c8c325823c869701b47a3434798060b841c0837f1eca1d14338828286831b7c7af4337897213da195c18503120312190c1291f39027631a809d08bd000e0018ede83d3000c0f4416d800605b218ec003100d0c6e0018bc2862b000c615431180062ba2185c0030ced0bee00187fa85d7000c43b42c780062342083c003020d0b16001844c8587000c20a42c180061f9215dc0030ee50ad600187348557000c3a1429580061d7a149c00312b50a0e0018b9884eb000c323426f80063cca136c003149d093e0018f2e8493000c34c424380063e42120c0031f1508fe0018402847b000c2e740258006009211dc58b0dba1cda11cc12b119908de25c856919dd080e10188a8846b309440540a7823209b40534231804e2b4c116c1d3148d031600180bb018908ae00180c11c050016645800514e1009e0ea81db1481008e0b38e628007009c011800284271a8c5d0420f878619547b54203916e33a20fec63d1055078e2c48736837f031c14241b98e9a42220cfc1a3032e1442013c537004d05be0488c20820b04146c1415998d61cfa082c4311b2d03ce1e081588047076c01140e7883a1242046c0a50c3901d61f480f280af115c07686ee8047419402b80230a6a25844ae840b12be0414667402383b2067a00fc6fb0d1d00661a681948007000c4b4840106da248a008c6c10a6a05ba001c003129e0fb404685cb0b7e008c00c8011003e316c21c81b911d60ef40a3897b217a3bb40b3841306d201d432f8e0907de) (ReplayFast.packedGroup 6 0x1cd65918735219d1e0e31e872a8f03181c5c7477d871630523adc6710479121e33a84871eba23d2263cccb14c90c7638d83e9114a09641dd8075210603bc263826d0eb60c7216fc2df1849034635d80d086c30d84415477b8c9a191414a47798e1e0cec19c862f0c4a220a3bbc77715ce1d4c57f47778ea21d34572439387420e7c4e042c789822d2a111c82d0f5908163b7875314f906fe3398af282e7088c15740f387ca06c41e08259018e03cc16381bf050a0ed40e082c1008e0e4c102416382e6058c3b9c0ef01e200923b7ca650e9a299a3b3c135026e00f406d45ff8c7e17fa0f2c0ed03c91d8e67488c11076166c25180a88ebf147c28143099e4a0e2c81f85ab076e031c0df8c7306111cb61ed871518d1183630688828dfb0e2453545438dfa142a253c4a70e59025e03b80968487090c2a14331801a0cc226bc71309ad134624f9068808b0114268475d8af24252011c365004504ee486813a8bbb1b642ee427184b209c215dc3e505751d6624f84a316dd187e5bc874d16ed103e5c5874d17111036207840d0c3d1d265af908915ad17663d38ae681cb0394572452996421d3459144058a52176417043ad8742101200ec3ad0596007202cc05919d11d0e56380af16311cd66528b228e5b127c4fd420790a21afc11e4021840e011c02280208e470b6411e4229861e08a2356c6ad0e11172e16d85ca8af715ec26e41ff8e3607fa382c53f1fa1093670c824c8dfb08bc28645558aaa143a145cbd1051517a638785e90e2115567ef850a8aa715542a9404184b226dc049804112891a7e34684ed0cf5025e04b8cae806f385401b45e98bd6175a142c28b0bd20a122a9c5530d3e0e722a1c025019a028a12dc25b0a850bd617a872a8de72e043a68b8283eb18bc1b881f48de32cfc3a68b3c8dcf16dc2e7823c89072d645ab840b16a907ee12c83bb1f7a0a1c4448687002607ec24145658d7e18a438843b387960f344e7439587660e5220cc5290976162c36e84190dce0e522afc5650abe297a375c50f0dcf142c0c58e428da70c3c31783988d8f1b1c38341c98782033412181650391196e32d89ae869b1614370834c8d97010c7e4844c8d8727f4501859313bd1b062a08fce8d6b18ec11e443382162182082c43302091ab62dc86c68d5702f434cc18b0d31033605e80cc8d4f062c2868067034d1a965c08b7b0b262cd22a6c58f0a9a197e83284ce8a9b1534352907103b2076c32f842914091a961e0854d20820f040ec81db1db227ec0e289fd02a619e450189df0d43164c34dc8b3107602a42548f6c8d33061c01245f787b203b42fb4693830e05740d4467982e219e22e5c24307391536832863103b619e434981d90cbe281421289df078207144fe89d10b2e1664298823b0b960acc501838b0d5203e4076854c8d2718c433c86928b9718c42e5469383b20f040e28ed902a61a4c2c586dd0e6e19840ed89d113f6280c4fe89df0b2603b434bc49f08ae421a349c69303b62812349c1db13a2280c4fe83f913bd15366fa8dfb0cfe15345e0467982ce313c85e80bd004a062c1cdc5310735172e4348f1302ba02f4012818b0dba172c4b8467787b617da32fc73902a614022a1c0bd0146150c28a45018cbe1d4c280465f940a1d34501465b868a26c2011c3c100451956832863489a31f1c04384d08c6b109c32a81d70c691956310842703ae0ddc5c2813d08762df22acd0d70b5104ee1e186550276196c3578558833708640cd41f38cea07cc505853f02221b6c36a864b05062fc2241c483055d19760a782f68c97041c67b46478f7e0e7c1e6825305cb0b9461240cd819a0092243c4870cea0fa431787850e8a1b5416046098c5e0dc470a87110c121c3a321c6110de118ce10b8089184115361b8862f0e1e15343888e15180e24fa310d0650c42109c0eb8b8e8c43419431084270c6616bc31a8b7d0a6e15e486e85a5167216a42a4849b08ae190c57080af02861a8c3548fb31709190e5b98b7d1e6a19062058b848c6b07445304621a0ca1882315c62b011e416a310c6210c67075c213463187823142310c42703b22e3230fc76310c9186e117870e8c3318bc38443b58e3a3d5a0a6c14d00490d561da83548c1f15a4354872a8c130de430882150de1181e3a68753172117f629b9090884f109c30389ff03a626941bb813d143a285421dc40b0151109e2fe85370c12181c4ff842706860fbc4dd862f1cfe02a43878e8120b210ec73a44278bfa1824054842706e226ea213c537084e3a5a304c609144e181c4ff85fd0e9e100c51446098c0e27fc0e989a48c0f10041b689ba8c0318fc84485ffa06218722feca2520ca076c4ff45f78cd6127c82a454d8c5e153438745f3856a0ac2198c22b066117c6260823c8bdf07c484f4133812204ca2f6c09103551796384862908ca08f22efc6df0ffe15242ee8faf1eba19c4336828317e208f22eec2d91695176e298885103ce1aec1b482830dc21c2a1a9c7191532079c1df86bb0a8214fc326864506a6041c1c486a10e6e19c414145d9801e193432285d78dc21b5c11e45d18c7a0b822e7c66d03e5084e10982f6811f023c5f08089004917360c480ce8b9708ec3058292819f02fc06780248b8f19b408345c582ce313c85e822b031602140d345c18a3e02a22dfc2930a621b844bb45b78ce2)) (q (ReplayFast.packedGroup 6 0x17ec202837720ca0e545bf8b8d16ba0b2c1098b1f0c12303414f86611201084e16583dd0e2a0e9c129872d07ae084c3cd829718f107f60fe813d0ca612c451b83f1a0ca00e20fed06503fa0ee65c38b7f20ca08fe2058b7483fb08fc832801d000a05cc0fe87c6847f08fc38a906507722e1c5bf8aaf044a4194531862f073200bc5c643b9844a0e56832801d000908fe8328395027a08fc083c5810ca61b1435790ad06fe19642e78107146208f211fc23f17290e56832837503e6177c1ca8b8716fe2c7c5ae83d901da0ee4531903b0f1a1e6463c81cf171a05e429886dd056616dc360838906fe0d8479143b9a0ca008484f8aae872b419400e8b2703fa00121bad065172a00745d5436381de381a16bc2d702c242321b0c6450c9a0a0c2eb82c6864b29c424e8a6c86070adc54942f795360b2c55142f386c60ee43d786bb0f090a7e1ee81810d9a22f4575427781223ba210bc35d1071084e5718807201900861e28585215e00820f7cf6918f1017600e81d3041e41bc539840b14d9007600e805d03de074c0b981f3042629ec52887151532176c06e855d14ee29cc4278a6c82e716141e28ed51e260a4c293867301e205ca0f7c1d305ba017400e8217068a30340f78a58842f085c51d86330122427c31783711842086413b87111c2a17ac14182aa84ef33241ca423f83a629ea10bc1ef042d08b62e78111141614fc11f421786ee0ff455e41ef8b0a0f1476a8f130a4e03c4146821706c1017600e805d03de025e048862f20b501762c283c51daa3c4c293808501e2087c1b08136803b0a7c00e805d012e2c2406e8302812f2c4c56687c714960e841658345012e1014594903b02ae1e443f082f303d60dd204bcb13068a2b343e38a4b165e1c54595802f165214d40078a93164a4164048862f06e2042202ec22510c9011602e83f10209007604b801d03a6193c15b804514da28ec048862f18420cfc02e40459e260dec022909f1535084e52c837b1661007604b829f003a08b4043c719036216141e28ed51e2620ac5d08281005300a4660401d873e0b7404b83cd053e0adc12982130ade02c417b8715064a09dc3e5808715460b2c00e900d0c7a0b8455e408786e2021a2e8c66b07ad0bde0588253056e0e7c1e68b6d05960d1417b801d201a17445d842f795860dc465b41fd873e0b742c283c51daa3c4c5d0814f014a0114351909f03fa0bdc55143a383fa0bda109c21305ba1c641f583a3036216141e28ed51e2620ac5d0815d0502400a1d1c71504a60adc1cf8a5905960d1443587fc84270e7c53d8b6d0b0a0f1476a8f13029e029410981fd84a60adc3f187c303fa09ea04bc1d3012d0a860b581a4810f024484f862f1b6e3084043820905421a1a192c2b707461e3c32381ba812f0a7c04b83248c9f291c1bd8ad4864b089430c8a50844b16141e28ed51e2616cc1128526812f0b7404b8a470b0a0f1476a8f13008a149c3278a88844b20ac322864d05260d741124097864a1b4c53d81e507e6025a2fdc35d05c21dec5e34097856e025c51d4395821229b204bc35d012230843178c631ac6086c796809714d90c9616e8585078a3b5478980450a4e193c1878585078a3b547898527010a02940a7837710562e8431e86a316c61f044228abd0ace2afc25c84d90a2e20fa112c29504490a7e14f886506ee0c0e594840b16490a7e14f822d06ee216214fc3030bbe1ee41ca886103a629641a282cb04a60adc1d087390e421d54462845701da3e04435829f0ffa1f343e887170fda1e84417832518f21b3c33485fb093121ae104816f14750e5615b87b90b9e16141bb837b078a20ac76a8ba11e2618f4326814f0d4602945b187bd0f821e643e487e110d62cc40768c791f4e0e545a6486b85ee10ec5b3430386061f1c432c1d314951f1e1bd8efb17421f1c1bad09f15250c0e2ef830306ea21861a9844383a629421bac5df0f720c0c49681d30462296415b8253068a0b2c7bb880919aa0202181cf1310d20ddc1bd882b17420294022814f0c7a1a8c221837506062b521bac37510b32bdc2058aec86eb0adc1ba4443a13e3032136c25908860f0431880c7038214ac0ae8772817302e41368699010a06b242bc51b10a613e21e8c3d110e920fe1ae85b3035920ee165834517b120e60c68531035909c629a84ef02d216cc0d440d5842a2f84138835901a9205e1fa8816902b2054741481b8302219a40bc3f31ccd20561f78e9a9017021401240d581e203bc06a80248a570244097416b82be05ac012407f8a5601fa403cae30162298a3fdc2272116138a3fcc49d01511fde07190b28fcf18fc0ac47ad8972107a255c4ab083a115c3d680e31f46124a3f2c10501511f6612982b716891dfe31f877f211116b633580ed0b591ec633587b083cb094c15b81e48f772524844477f8efe22c20f2c66b03c90c0e5b1830307590c7e18f8cea8f6f1894160828a8f6b19d408886db10191a5634a880481cf115c24e80e68f6703b463c402fa07612e401743958cc20e523d8c0ed10711eae3d184d68f131e2421147a9893a33923d2c49d0ddd1e5675c84491b0d1e261a5860b8c163f2415741e38dba078a3c3c62904791bf60f386bb077e24341b187af0b561bf2306cf5d00be183405a4619877e1aec0f3835105a219343228a6b052a18623c2c6fd03cd) (ReplayFast.packedGroup 6 0x574258858308f211740128085027111ce0a3838301a6057461780c90ee63b5c0128085025d04c676b880b0261105e1ee83d9164504164ac80a9191a02440b7862f1f92041216bc091188506160c282d687a312c433a81110daa150a1bac6750a6a282c2a4853f0c9618a48168686867f03b46fe4333894613a2186c35d031206aa11bc833109608dc24942f38cea11043b785e10c9509f603a838306e908de0e584f6841b076c0ea8a4c83f307540ed8a6083730d7463383e5075a0092029c53500a506ce22b8142834b2b746128b1882bf0c6c38840f7856e0d141e840f58a3208da06dc5190a05012e0ed8011009615747768a7505e6157a06bcae70c122b82062c4b1014500360068cc51e82036a03ecf6f217a2ef464e8eed0a7e059c1de836907d20d3c4ec803d01ae024c12f81f901ee0c2c86f404b86d20694389804b217a0294776853f02ce03d403e83bd018a076c0ec81b303720a5c505806f02be0f6413e8aa8837342f4052807d0c0227ea0d9c04b1dda14fc07a80c503b607644e182971416057c54141a580963bb429f80f5018a176c0ed81d914060a5c5058ab102bf02440b7862f067e1f92025c0f5018a176c0ed81d514ca004452f817b14c21464646858f04622564048862f0152012c25883328097322c02590e681eb4334062c0c50062419403e85db03b6057c0d982970b8a069456f8b7b17122d6407a8b84834b03142ed906502be06cc2e28297217a029403e81db037208340d286090a320afc2cd849f16ad06960d28b7c841b2b5c15f8ae083732d7c15f8b8e836742f4052807d03b6076450189fb138606962ff81b882bf00c403e81db03b22e5c5738a0517062e2c2e285d11721031683281db03aa0b74533801114be031403780270a321d8a062c1db03aa41944ac801114be0da453385db098e12c405181b302be313c53082bf14a60f941d6820d030a105c162830d034a11cc34740a381461c3407880c50eda0092263c1db03aa322c34d84c68bb70d4c1bd86fd03b60754533801114be176c15f861914a50afe0c082be8bb7076c0ea85db14c10c1e1b282d1042a2f844c4869d004a03bc3ba423383f206fc17582b50be60abc1c48233060d0d3e0b383bd03620b441f2874908210a5e1a7829686eb19d41ba8cf68edf19d4345461f87d219d485188f70f69116e5be851916f5103e178868685770bac22d40bb881e1d4c15d40a384be03bc22e80bb01450c4630f87530ea22e8a102c2050ea21dba15dc7511765083615d86bf0d660c441758275056a116a0f0ccab041a07823aac54121411d2656883108bc7178c412474583021c5e3d5844284fb094c84483af0c7e09f2386c137026a021406246f7989e059c85e80b7018208ac34c808503491b3e15c8fa68d77022c4054027a07e009a30bc62f0e21150e345868d040f189413a40278b66009c10381db0c6a2df41ec836903aa29841de837b02ce104c85e8b8f15c202943898253075e18fc13e85210d4606f430b81eb05923d8213ec8a9116202043e182c9112a09f2103c0270b66076c29882070bb6150c2fb85c503aa1dba2fbc1d90a01150e29882070a861aec0ea85f714cd1aee0ec8531040e17142fb8a048a87076c18285c519150c160ec89fa849b0cfc2a14027804e076c0ea807d14c1009e013892f03aa076c03e817b0edd08fe317824d0d19009e2d9892f03aa076c334807d14ca0c142988a53040e12045338027075e33a445d88bf11821f3c3d0823e840f214436e85b7047619b4103823d0c521c1a03ec07d0cd33dbc4ac45b380de076c8328b0280df419433487130ac6076c0ea81d91492274401890bd08263dbc2e28b1b014a2b1c58c8b1d0a3212e431f806f0b32107a179c5ab05e50a5e16883bd02ce42f42d9829682f70da42db817b047619b4103430586d214c4372818d061e02443178305213d14ee298853a82f714c40bd45c58a621712334c1db03aa2c841bd8a4884ff2efc04d827e8cb3243430c464f81c62742274c41d1d41091e12384e918bd184670c86888c1321b443788b71156174c3a48b568bd7146428e8b708baf12c463a42bf8d9a174c81a82be8ba3146403740f583723c3407a45cf8db22f2a24ec7510ea62d4a240c4b10196195c23d439d985e034c0a3815d070226241ce43d385960f4c612848088ab12c4064813488870f6482e44418cea1a32202c4b1019213221ffc2eb05590ff64a5870c878706bc4a58710877f12c4637414d811606740a6415182a206ea1dcc3e70dbe0d741d6c18518010e561d586a90ad20e5425c851b210909e61d58713115609e207ec45501f90e7601280ef16850e56354885c846b08d41d6418f8fe212e442b412383fa048a006c00d0012063a107d01d02d2083a18fcb4115f5083e1e3839c83fb110422387948247334c6c2405d8e621d142a4853f0dee137a00ec01d024600741e1805d207e16ac3be83fe80bb007410783b9003a41bc02e8004803b07f4497801c847f0f7438a82530cd603b43b0831f054900760fe903f06f600140fe903f077e300c00e823f170d0dd61168611055d0a5e0d2809115e907f683281fd052e04f41184297a0ca07f4571801d15e107f683281fd16760a5c09e8442852f419459d801d168d084e1d382530ba107f60fe8535001e0b8431e8cff048a0dd4601838306fe))) (q (q (ReplayFast.packedGroup 6 0x1c6c29a801106ea0f1c1308ad1041e1ed40a4805d0bd909ae02b8229068e076c3ac822d8b2e075452481a514a508a60ed821780ae322c0ea80c194be102c52d405780ae139c2c780c10da202761bb809c8183015c1bb80c109ce09aa060c05706ee03020e6c39f1e2621a4052814f0745030602b813d0b0a0474060837b0042177c84f81db039a2c6458b840b163507362f582170eb22d5c0d2c0ed00dd04c6354863f05e9042638986a910c502ee05d8b9716421cb45af40bb8e261d345918c6916c1015e0ed906500ae163c05d80e7880a006a05dd06500ae163c05d853502d205dc00d40bb80ae419405d831080af015c25880c90da20d7c6178405028e034c1c0837f0706057409880df0212076c07341458db628c2073c5eb01cd04261ae8f5d0dbe24da073c0e709462a9a073ca9d00df060463c879d01521da420e838f0ddd015e0ed86d10182166402b8031052e01bc05484e7083a03b423c8109030231e47b4833680af166436880c10152039c29a827102d205dc5548a8d00ae2a72073c5990b2e1b4464180c109ce039c12484eb018e0f0429f812f03821ffc06f814f08f212e40e6884109b2102c5c086a91669039e2cc8145034a0d741f38f5d0ffe1b7c25686610cda15242f286a304522dec56f80e71e7a1482114c713083a102c56e8b1904a60ebc1ec80ed092e20d441b87610ed20b244698336834b139c0d28b1b01da11e20d2c41d034a102c59a41a58e26120c20583d5059606040d2884d066d073620e884b04520cdc0c08b56818303040e683c5022219d413e822d0c061a340948f12839b076c0608a0b0a7e3bb42a490c307a2014c0e68309966a08de599840b166d07362f587590152107485181110d9219d41f484e7046e11e45c48b5901be07340e5871307560b2c15884fb04a2201442a4237883a320c505853f02221b2425c84f5109a210c45582370d52183c26c863d029e390430f423788162e02060c1db02e6030486183110de200c47b780bb8176102c37940c188e60302099c0d302ba028a060c1732186139c188878904da1ddc09980bb038a14d4138816909de0dfc1c1833302ee03040968321046d04ce3798457190612e406a8b970e2618fc3ee860e81ab12e422b8715100220d442684b90a32039c20e873b09e9032e32b80cb09620efc06a816f0c5e184409942379596069a084cb5908162d5a02cc1db008604241e081471e6a031c1248139025e037c24d84eb0aba14fc2a0906f04da104c054830900b21ffc0a2841508f21d7c7b68b35046e2ce223ccb7b16b22e1422b86ee882b1b7429886eb047505165c0840b171101660a284150a3e1d7c2d98059167d10565c58b1b0cee2dea0a2cb97164219dc5c04109821202440b7862f028904268328c8c808b011408443bf8cae10541df80cb1f7911360ed8a66828b3f243f241258836049205cc52b06e205dc16b80c3028a02e2199c51d0665105e2b4851283fb145c0fe43bf89020efa1fec3cf082d0a5e2098296858f1b5c163424f8b662c22013c2dd004d089615b8646800713240018c74800f001c1fe40f5914e0cea06bca2f057e27da021d0650085023607184a48087076c021804b159e03d456e8105011a2b9406b862d0d422b7a06bc04303b62b840468ae503b2270c07a8add0ac2012c5678105015212a428e875f0b362b7c4368271038a212c56b80d706fe014c0c084b70a923fd427c408d8086076c07a8add020a0ddc21d8ade8087093c0ed81050086113431684848087010c0ed8225049e116c84488b1105a18fc0828479011a12160ec89fc88f3174431a445b83b2280a127c105049e18b40ed844d0a6202a4555809106e20b5c84f862f02ee252c64881e0889b10ec021424f820a010c0ed824f089a02a425490e70a2e14745c2816902ee3362226c043049e1a6c844424f820a08940ed8b8f049e2e240b4853502ee2ac2127c043015212a47b6823790da08a625484b90a32115c20e8236844b010c0ed810506ee08940ec843b13f9089608283770096008402181db213e085e054840b1555019630e90d10885010e0ed80f5060a012c0ed80f5020a089422d8531049e2d5c0c6844d0086085c13b8065045208847a2424f8c5a0f5459a82cb0a622e0438983a70d4a22a4040825316322aa416b824f02ee062c293445b83b603d41128b81020a012c59a847916ae09c45bd845b0eb2140a23cc1db01ea0894082804b08f205a429a8177155111e65be8181166a0f545c0871319062dec352845b097222a4459850310061e6424281ce844b04144348f13016e053c07a81db06ee3bec1128b5708f214c434c82d7155111e607a81db16f6324c5be845b0972076c07a810503020afc5c181f316322e8422186a3137e1e6a22ec277061d02360b4808d190d09c61ae827084d7163c04ec86902ba3c4c2c28719036220ac149858d013a170c2624267950e136207ac45d01ea04560ed81d9138503d60ed8105185e11742c1804b03b2277c2638a0308f203d405f811513fa05a41b88535035e022425f8024822b02a4251875e81eb0764501871313be160c2778623038e1b0c4fe814f07020dfc45488af0d521f8407a8635074e163c29881150a720f54165808105f209ac13385c11b7912fe25f84dc898f04f4082449f86fe2fda23ccc8108bb04140648c2f01a6) (ReplayFast.packedGroup 6 0x7c4011862f20ce07a2007d065004e003c02c81b712b1009e832800f00b200a42c7802708d62672013c1d9001e010c79a8059090a3b64390854d0c42009c50282bf13da129c00780590e42010c2a686211e6a27f425c85191db227ec1e085630e26036c2cd89df10da21bc0b3885f1156104435184630e4900a60ec90650052003c02c899c805300a405a8065004e003c02182ff0a9a288432a8f1101ad02d6014800f00b2280a014c00f005101ae13a823d0c521a22025c16918c2061429a80cd136e0c32014c1530085009e007858f0052039c0258027063a01ac85e84ce804f039c01480b50b1e003c0138059099e059c39e853f0ffe0dec02583bb038a3b642d981d903b627ec22d84850a72040625c874480bf1b7c02f40e7801e016405a802903b607644ef40db801e036a05ac0b50052003c08240b583b6019400780b50a9a010a05ac0290c6a003c0218ed91e6a324c25384850a3212e4281859b08b6039c437407d87063b5a035c25907d219d40354065801e0162014c00f20ea010a007c1d900ca4194007850100520dec4ac4029a0ca00a400789df0ea227aa032c1d9001e4194032854d0c6a06ac1a984870022081425c80b5005216cc0ed810108b61c5c4fd406583560d4c8328029001e060c0ed8959022a040485e845b13f601f4052863f0b66009c05a806480bf0f9c7ae860d00be208c336862f0f8a0902102d065001e28843a989fc820341940078668816b41940bc8181016a04020d5d0650052003c0ed89de81cf2e8442186a304cd01be3138371043a0a54083833d0332092a014c1d9035608141498153001e04f429290650b1e00a40df81b4805306ac102806f20ca003c1bb80e71e2602944348113013620ac31e8ba1027a0f1438c81b1029e1a8c2cc85910b2e003c0ed89fb00521b4c31a84b9108d0816832806f001e17da0d5c00f20ca25620d2c35d052a1dc20b9c7110e1e0de449f893d045e252c0d5410786ba0a5438740e7801e27f43a88a22810f14fc2a4852309b901be83281db01ce003c10981f3048a177c0838635094e021c0ec89ed13fa03b428c806e81cf163c00782dd01ce03742cc83710c5e0754310808712b203e405481db034a14e41a38f5d0ffe0f9c36f83b9026212140fc853f0a961c240b9821b081603b420e83051bd6033c33f847e834b003c04385990b2e069431041f9884641642e186ac81bb0fa40888675080e23dc36a8275096a03720eac6dd146505ce19e833903320bf41254147847619b42db858b0c5217c420a41319eba19b4256835d0dbe0f9c85183410ef218a43914101801e27dc3a989ec81cf163c00781b4810f076c0ec89d0801f41940ed80870202039c007853110e605bc1b8909f0c5e086470a85e9050616ec155400f81ce003c0fc410182020814073c08702e604040078781010e163c298826d003602ee1b8909f0c5e02441e1409d874e04c2043c1db0202027436980bb010e14c4646816f06e218bc30d82d68177040405d8205013a1b4c29881010b1e13ac2a0853f049a05bc00d40bb8202027436980bb0452163c07340bb82021bcc3bb8101013a14c4365852901da0f640078027047e02ec3cd8835039e13440bc866b05ae2aca04ec101001e051c2c7809d03f1051e30387810ea22ee2080c10108520f44505854903b6003c5b98b7d03f2014c3204101801e009c080820d0202003c01381470426076c59c4147820216cc0078027001e16440ed8b3d16721c4c298858b0dba08ec159866106fe03b40a38227166a143c22b826a8203003c08081d503f2084e2db82b307120dfc1638361188e1b9a0eac1db0202003c0fc84250452003c08081f90476198415983c908321b742c585310b1e084c00281d514be2994076845709a220d441e84090f4612dc24481ce8203003c013810120de0a4c01085b7213e076c5564101801e08b421284ad1eba1ffc36f835d0cc219b42a4853f0a96179427586a30202076c58e8b8f15c22df407686970a4108b6007822d080a051c1bf81db05662ab2116c00f03b608b431681690a6a05dc556422d8b321644007822d16b62c3c5af8b570a62162c36e823b044e1c4c330850f08ae03b4135c4d1096e403a116c22d09d6150429f80a9082a19045be422d859609ac298822705ae08b2135cb1d16fa2e145c78ae107b2094c31f871307560204454860e845b2ab4298858b0dba16dc11d82b30cda0dfc11386c10a1e071c26080a5047a18a438386a315622a0c0d98aa8844f0acc1bf858b030e062c11581c70a82105210bc5490a11084e0ea8a48841f0b24469844282430a7419440d584ea035206ed0a308820bcc130862f0f69003e832800e81ab1a2c34780578cda1e1a007c1d5045a003c06e8057125e0484107875114ba035452f420f80ae083c226400f83b6085c29a822d0afa0474273820f0bf6003c35c84db097a190c0b78c03122a015c1c1837f055a08345598a83151a084c54e4217845a085c2c086530d8a12c402b8a37146a17ac55584b90d46083427188490f2e089c052847a81ab035452d423f893a1bc2116c20f00ae08160ea8204841f083c0f985df00ae16640ed822c841f083c02b823f045308a4646423f87a212c4646816f0bae086c40e84c8845312c404885d706e208fa107c05704d608a433a838d02221b54851848707d2)) (q (ReplayFast.packedGroup 6 0x27340eb8b02812b009c01f90dd00860ddc58384b91e2602942018b0d0e2a14dc2d4882b0ab2126c31e84391609010e83280f5012a010c01f802703ae437429b8acf0f4e135459a40f5812a00fc86e80271db23cd40eb8308812b0254021803f21ba009c4ef874f01da1f644e0803f21ba009c76c8f3501a3278c4f2840b13c1025601f840321ba009c59f803f0806009c86e81d713d5010e8328095007e4374013804303ae2cf2021c40321ba010a04ac03f080614dc86e802713d227ac1bb8f130e2a279441585590b52029425c863d012a278a01fc00f007e276c00781d720ca2c7a01fd065007d02fe0078a01145a285c4e5874f0efd00fe013803f01ea03441de8f6f038a02fc0eb800f0a722dfc0808b8681a3003c01380f50022287c7b7843b142d02fe1bd80be807f3c4401380f5077a059c0ba841101a21a8c05f80f7020a075c007802701ea05d41de816708221a8c06880bf01ee0414776855d1ede2e5401f8b7e820b003c5008a2d143e0e943a7856904061c9a07bc3bd02ce0d741688f55036229fc85e8f6f04fd02fe00780b5017d03d60078063167502fe0078b9306f62cea031c00f03ae279a02cc593143d009e03180f5001e009c02c81d713b5009e0318059004e02fc07ac75d0a92014a05fc1d7001e14d40b483ab01ea28b43a78f3509de272c05280f70efe27d450b835d017d03d600783cf068e27d479a89cb04a601be07680fc80c701640eb8059004e1c4c031806f0a6e041407a89d7097215a42c988a910be115c2d484af13a9041629b874f0b52288c2578a1b0816284207ac06f0a6e018c02c802701ea288c0828a130ada16a424d855a820b3b640f289c881eb14dc07c80a90a360cfa037c00f00c601640138a1f13b628b43a783f880c7003c02c83cf004e0eac3898403143e276c03180f901da01bc50b8ed91396094c15b80fd13ea0d741f386df147e073c1f986df06ba139c6f384f301e903f61d5871305960df463c40f586ba12b42118de480df003c07684b908ae1c5c2048181106a27d41f9835d0dbe3d746f3866109e61262031c00f0ad212e420183cf07561c4c2c988a90f32217c4de837101da110c22b8c7902f2285c4fa8ed907ce1b7c07a89ca80b3419402c80270a6e100c3ae85a901f2152425780530212038c031806f020a2c6a037c49b0d5201bc5638b190e8606ca037c56900de00fc56e8b6f057203f2031c4af0af20f0476a814f00c504264fc89fb081627f2031c0f901ce038c0318b1b162e038458c4063820a10ec5c18b6f083a19ac28d80fd1bda37e47228062820b2e2c1f08b7a81fb146c6f040e793f227ec4fe80e18a36115c2b684b9021101be2ec8b8280b3419402c4069801e2a8a02cc00f004e280458f80e107b204145ca806f15c60ae4129811316ba0d7402c84ef170e12e4354875716fe160c0e3838106fe01a42b4827901fa102202cc00f004e2c7c50080e1020a2e540378ae30572044c5ae835d02fe01645c381690a6a02fe0c285cd0351016600780bf0b06029458f8a0101c204145ca806f15c60ae40898b5d06ba094c25c86a90ad201640a7815d019e28e4007884309b2145c7718aae80b3094c1ec8ed507020dfc02c80698f361f2c54881ce80b315a435487131086039c02c84d91bba145c03481a882ff003c0528b1f15c6094c50082b907b203841d5871316fe221c31f8757201a1aa417182e9170e05a46ee406f801e04145ca8b1f0782071476c8b8700de2dfa08ec4b911561024231860e822b003c2b484b90a2e04245ba84670729044e1ec83ab0e26060416586cd18f242cc3cd879f0f3a1d843e787ed05320dca082c00f163e0f6407083ab0e26041457182b904a6044c3b082c905962d741ae83e71889044e00783d90f361f2c63c82a3147a2d72082c00f01b6003c1e08b1f097215a476c8b7f0e8a2d7436f81311f5e145c76a8457029e0422073c25307561c4c3df82e481b73cd45c340d78f361e742048769091a13f203cc2cb11561f7c1d584b90d52102430782f908c601e2037c569007d009e03781d7004d01be007806f004e0fb416e89db01ae2772037c02703ae036c03785370eba16a45078549095e014c072ca190816288206dc06f004e0fb416e80d78806010e789886910560a04021406f801e009c03780b583ae28aa037c02703ae003c01382dd016a28b438a8ba110560a4c0a986b70c8a00844e5806f13ea0604366834507a501be007806f137902d6007815313962e8435185df039a27d204ac49b0871019624d863d0871009e83280270b5e003c013813d172501663df82de804f009c0328a0316422e0402c8f3501c9019639c82dd0b0a0f141bb8f1310d2019483187d50136010e41586451742179c1e28719036214dc14986af0c4a041c0214065801e3c4c05285850e2a259c5bf8a01163e2e1c1ee80e10972159c4158113023a18f404a8ae3074e0ae4129900d04f60b3c16687bd0f321f2442f81cf0d9e11640bf8667081901665c0845f1711010e80e8cc0804f003c02180270da233ec2d78bba804f003c013813d008741940078027105618f40a983771e2602940218403140a2e2c5c18ae70942115c2b383a708e21d1c39a4043801e2dfc5008b1f170e2b8c25084570ace0e9c15c82530e9500a60078ac2804f2e4c2018b96801f076c007402386d2) (ReplayFast.packedGroup 6 0x8432a8531004e008432a80150c623b641e08531006e0c5478180bd009e12d400f404f8042195434c8693035a009404481b4806f008432a8015009e096476c83c1038a14c40328153006e0dc4033814f02ba064c0ce807912e21b0444f81c7019a01b425a82af00c202a40fe867d0515019e31883c11daa070435586c0806f008432a801500ca054c318804f04b20f040e285310d26019c05e851503821b040a7819100f23c0c142811b0d0600da03cc00f13ce28044fa834501a1019e2988699004a25c40d68421010501962438014809f18c429883c10dca06340dc86c1017a071a00ac0210caa14c400a80278b0e013a00ac0210caa009c37286dd07d60c54370834d0c623b641e081c50a6203e412d869900ce0dc437d801500f2019476a81c1034e14fc28685b5003d00561e081b1002a0b6c12e867b096a1a12033c00f0042195434c8693035206b4012814f0112303406b402781f2008432a86310a62096c34c86c1208a008432a863104b61a644b885310d8215441e08ed5004e019c0a981ad06e20d0c36581c5029e024c06bc0d1001e3192068c00f13ce28045158a2d13ea287c3a784168127008432a85310c62096c34c855107821b0476a802712e2108403381ad06e206c42c581ff09821ccc0a3870705820e2c5e0406d831601b44b8408f801e2aba046c00f06cd01e61e081b102ca057401385570b9501961e08541098607242a94059801e279c02c8a2a804f05940ae82428043009c01090b90047008c01090bd1ede32745de804106d2009c1a78167077a27647dc803d0466024a020c36905aa23e2011c02121ba42f40b880bd004606d201ac74f0ba5008601390c3008614dc26a8043004200d43ae854900a6075c0684035808600844ef8b35006a2cf40208acf09562cca020cb351e6a08da01ac403167e1c5429b83771e262cdc41585a9014a12e40324021804e430c02184030a6e009c3ae85a90a9212bc0298041006a008404681d701ba02a403c8a23142627244f9874f0f7501e6273878900f102360208021006a010c3ae85490a6e16a425780530806009c273835d01c202840eb80dd137202a403cc51b0816286c20e874f1d59008602185370b5212bc013882b05263bec78980210a4a1a0c5de80f70c16024c026c1e1015100d602080430eba152429b85a9095e014c24d840300f2039402680d702121c4c27380db09721aa42b4808d006a102c5ab86cd011d036e5b880e308f1023e0c0871309721aa42b4808d006a146c06d84f8809b2d7c5c08b8914062ddc04784570302038c02640e580f20104021875d0a9214dc2d484af00a6126c01380f5021203840728b7b16e212ac56f40e58e2612e43548569011a00d42058aa8806b00d45b740e186ba085431783790169023656e8adb08ae403c04640d78e262e0c5028ae7171618fc2b680af0f5901e602080430a6e16a4257802710560a4c77d8f13004214943418bbd01ee182c04980d68083010c3ae85490a6e16a425780530af2100c013826507820b0c09d8ed50c66053c020807901ca039c0eb874f0cb60e1c4f889f301c227ba073c1d71436288c0708a1081cb009c29b813b0eba15242d484af00a6075c06ec0e5141d01e606e80f501ce120c366818101c631e43cd879f0f3a1dac3b488b900f22dc207acb811712102c5bb40dd97062de45c580e1172d01061f2835d031201040d640db81c607ba06bc1e1154d023e5bb851b1711018e36c84648087003c013804321862cec0318043804e430c021404b801e2a8c56187bb1575010e02581d7001e012c021808f0e9e035c013408f8096075c007808f0096009c4fa82cb068a2f6406bca2d01ba26f2047c04b0086009c047874f03ae003c8518a2c811f012c0eb800f004e035c230808f1379035e025804303ae003c3898a170ada035c4e590891152115c42f9099096e014c50f40d7801e15b438984571e6a2f7450f404b801e012c5ae8027140206040718c790f3e1e743b58769155e03745ca86cd11722dd205ac3710c2d012e007804b15c628040218027016a2dfc0478aae8143108c30281f8811f160c1ae863317c20854317905b019e091c0478b43014211fa05ac00f06ba18fc11188b10a42183c3518b870a6a1c443178aae8097003c5008043004e0f042438461172a2dfc2b6804b16ba035c05a86a901b502d600781810d9a0b2c1ee80b50c5e2f54606863d064e224439540d78cc21fda05ac18105961a1c31e872b11521e643f48c7912660ca2025c00f004e010c12c83c107ca02d4354804b170d02d600783c10362009c12c83e5076a010c05a87b708c22dfc22b856d0e2618c479a8b872132035c4548783050d035e83b84b50d1d02d6607821503ea0ad204ac67507d208541ac853d0dd20ab4376825f0c560baa021c00f012a02d404a804301ae075c07a40f78c4a066a07ac00f13ea06043668ba110ce1a8c3f588690fbe197206bc02709ce0f945d0882b05261adc32286730442189437181a509c20d2c30a4095801e2e4c0138095027a0a4c29281bf155d02560078b930276009a021c00f004e010c05a800f004e07cc0eb8a2c8087003c5c981f3172900fe10a8450804f009c01f90dd0086273407a83b705fe1b445838b0d09720254585907f07be2c040c086cd01c633ac06b90b281eb00fc86e80270086)))) (q (q (q (ReplayFast.packedGroup 6 0x139c03e8181015a033413a87b30f3a1fb4191820902de05d2066ca0b0222152407b86c900a6219c0c7821c815b0604165839f0796039417c86cd053e2fec33087eb0fe21d843d0885301ee094463c88c701be0a6c10e8275038a0dfc15840838106013e832801d099e0dec027406180c2023a04dc82301a9020e200836d02e900f6041819e806f0fa418583fe804b0e9438982b718a9008e0fa830d0b0607cc29f85410e26097c01380ad0046059c1de804106d20294101817b0a620bec627839b0aca1a9c0d780cd007a06947dc80250c7e0ebc04d8037056a08ce1198a8f09fe138201bc1a5050a151c2a2810107d600dc85b430d88d6097a17dc167031a0e6a153c60b01050536042814c830b15cc7939036816b02d417d40c5830a0312147c2a7051d0c2607f802708d502b607f90bd004d02ae13280ad062e02ac53443059b9211bc7544303860638342238e0a815b02b418b4303886210bc70742ff9ba610c46e442fd90b61692057c6250c5202d2056c0ad015e05c217cc7150e260392033c06703490aa6154826685d315042d1410b82160ba217bc3d901da073c335891685d310cc222842d1af10b961e783d902010b8e0768ee508850b7e1fe81ce85bb205c40a42c78af2008416342db8a7e13aa16ac1b1003a06e2168c4b313850b3e36486c082e3419452081711cd2075c4cc42cd83a20492164c1d102790b1e8228426823b16ac08e42c38326012c0bf409d8ad2027215fc0ed049d0ae604781dd00f1030e0fa81d304cd01260618048829b065c0a642ab874a3bba154c1650e9e055a152c6d50d66208c16a870906fe18bc2f1400f801e0c92151c00f05ed0a760078302803b003c00e4299801e201a143c00f18190a160078c288503003c328427f801e2da213ec00f13b509ee0078acc84eb003c596426b801e2ea2133c00f14f1097e0078a0084bb003c50b425b801e2eb2126c00f14b1092e0078b30848b003c5b24243801e2d7211fc00f16d508de0078b6c845f003c50f422d801e2e92114c00f16cd089e0078b868447003c594421d801e2eba10dc00f1761084e0078af8841b003c53b4205801e2e9a101c00f171907fe0078bb483fb003c5db41f9801e259a0fac00f172507ce0078b7e83e3003c56a41ef801e2d1a0f4c00f1691076e0078b4c83b3003c59d41cd801e2d3a0e4c00f16a106e600789ca8367003c56c41b1801e2bea0d5c00f15e106960078ae28337003c57b4193801e2afa0c4c00f1535060e0078a9282ff003c5444175801e2b020b8c00f148d05960078a6282af003c53d413d801e29c209dc00f14a104960078a728247003c55e4121801e2aea08ec00f1379046e0078a2a822b003c5934113801e292a082c00f165504060078b1e81ef003c5cf40f5801e2e52073c00f175503960078bba81c7003c51640e1801e2cba06ec00f15f9036e0078b248027004c23640d78af23bb401340d1801e2e4c29b800f20d62e4a067c2b505d60ac205ec8c10f4222fc3b580ed0cd6110c0928498816b1c7438f823c81130dfc40f406f801e01f400e8b931676298c5c68b1f07b202d405e83c715c6094c044806f16b902260078ae3003a2e4c3898347170e00bc0448b7e817b003c58f8b8d017a2d7400780ed09022dfc22b87a516e902f6007801d17262cec1a3813109022e1c0678b7e816b003c03e8a63171a02d4007801d172615c405e40cf89721aa40ab8517022a1fea05ec00f172a2c7c2408b7f08ae1ea45ba40b5801e01f45ca8b1f07b200745c98b3b14c60ea45c68ae304a602d45ae82cb03021b3439680fd07ae1fac09040b580fa003c5c6800f163e2e5433580ed06ba2b8c12983d9003a2e4c59d808f0122427c0b7862f18c6082434f83c3054a12c429a87cb16fe04745c3409f8a6a0b5a049c2b72169022625883d106ba1b7c3ff8f5d07ce12b42a7866d01aa139460983b51106027c63a407d9cd200e4048837102de18bc794807b808a02a203cc00f1475000e0bb800305ad01968138f471dd631f40d34059875a028a00fc6530e0900560078027009e28ac389801513ce0e4c01086550c5a007c516874f0d96016200fc00f1396008432a8429084a007c1d989db047627d412980ed00f501660078a2b13ce287c35489f5068a0162027c02710d2008432a85310b0a0fec09e800f004219542988ba10b7e1c040ce84b5009e2832013c0210caa14c43168027001e00540eb8079027a2e4c3898ae3075e2cec010865500ca10a4212801f01c62c7c11d8b5d07b2094c03dc6611899019600781d7172a003c010865503ae005403c813d15c62e4c5c38b3b0e260ebc29883dd01c61b2c5ae82cb00f6183c31e808f06e202d43498065003e2c7c3358c5480cb18bc1b88c2f0c66019203dc00f16760b2c5c9871315c60ebc6178531115202041298b1f155e18cc1b8862f016a1a4c70a8c3b00cb0de403282a911ed01e601086550a62009c007807903ae0054010865515c62cec5bf807b0c5a2e1a03dc00f172618fc44e860e80f3075c01086550a6216141fd85bf06e2023a036c04f0151019e007831e80cb160c067802500fa071a02cc00f13ce28041c989cb1456016450f89f5079e1c4c45788b500f60b2c3f0869480c3003c408404f8246112c2228794803f007c01bc00f0fb5007e0078a0113960adc4ed4015a0ca) (ReplayFast.packedGroup 6 0x161c2138475106a124c0e58589140a12443318665030a277c00580470c7e0ebc0bd89fd03aa010429984570b0e109c2c48a0511b2078c3cd8ceb01d603a4010899d03c202c441881430f2e0544059408791ee0a24043868683c722ac29f85490e561a8c26d41e1816218fc23841df81123cc20eac56d0ade011c1bb899c817701042c38427017606de010899c817727ec00580470ada01040bd89fd08ae16245028587084e06dc1d8818501b21fe467289d104b214cc052853f0a923c2c26d814f0d7a1ac40dd82b50f26127c41680bb17d211c20c2c17b03da27f20bdc04102f6135421d89fa82f714dc02040bd86de02f2093c6c1208900b682285410d8240cc01640bd82f6049c05e818501830304083843b0217074408541078a0e077408341c383ae041a0dcca5f03ae268a0d1c5870a1a15042d240c18182141c21d810a8183075c0608106833b265c0eb8a34831f07440e989b2830b00540d1819d030905ee7348014829b39c40868e78824f068c26a8014817b005406b82c7033a15e476a83811b56068c09680b705d20532049c38b06fe02f200ac35d06d20dbc04780930082005415c409386de00e400e81750e260da4034836f011e0f2c0c4839f0546067412480d302fe048431f817b0a823b540e1837f0706029409389430126060a0bdc19d01a60484029843b024502a622480a882e710f40544167886a02a20acc5330309045e2fa811682970b440d240fd87aa03f2024c08b009101f61f6807c802b0fb400a40d781fe035a013c0ff004d00260048330808f03445014007808e001a0a3c3db0b5905061f487b480cb0eac17a403d807a078c29686dd208a019477b86c0811b075c020403d87c605ec01e8041004e0f8c267803d885200f2036c7ff008900f6046853102f61b742db8141028e08ec15981d50e0e0dfc1c5803d178219fc036408d811a05061b8853a811b060c0a083e3061e0b940bd80ff0476023433082a302fe03b4012414187c6023a066c0cd049d047614e817e823718d486086208217268c0e989fc821326a40e98a04820f074452e40e386ba0dc47c740658b0e0bf2011d06501fe038c0b3873d00ca075c01140f78972036a071c01101520b2420582cc817f01c4269868c81571dcc09a40a7803a0196390804506f6431426740418082029c32f82fb00c9010603280a702f6013c08d80e300821d3c08e825e8083047405581b901c6013c08d825f074a197c05383bd006208bc2b4806502ce0da402085311ede42f4776839b035e097405285410a7e3ee431f80bf02b209f433082328157029c32f867900c9029e08e865f002a097a032c65f0042109a021c5550e1d00ee2578140803f14b4363800b8e4202ac02285770a6e010c00586250df61c0478b872f0d060a0c10b85a08017010c1b8836f003e1c8405580450aee14dc73482ed0016063c8228635004201943438721008a418c10080f70152008406c81e1007620640cb888f04c6077c18184690522312c08382ff014e388a07bc5a90152078401d81090579010e39080ab008a15dc29b8e6920c60bb400585fd031e41140858e150e1e4164321804320ca091c31a80210152078407b8819055e312c456410b8e4202ac02285370aee16942a585a9001618a431286830aee042a00fc7210156011429b84af003e10fa085cf171e461abc1c186b482130abc6258238820f146c083818113e6074452b4107850210bc70f40f782e60af401d40ab8086193432280ab01ee14dc08340f7815615dc02186830c4a0a0c2ee85490b4d02ae862801d01560a4c3128021073218d2055c01d099d010e415820900161a1c31286290aee3c5c79186af0dfe0e0c11e863b0a961692005c00b003a010c31282930cbd010e390800b008a431432c801d073218d4021865e8017002c8474071821602a2005c72101ee011429b867f10561c8407b8045095e12cc831800b00e215dc11f84cb03ee079c34080ab03c200ec49d82bd06e20de207bc23f0d5e1adc0fb867f10560b843408719218a09dc2bb84af0966418c791800b07020dfc1c28071015603dc01d82bd06b604642e4810908de0b7207bc52d029502ae82288a080e302ac229403b81ee00ec038414b8b3a1bd438183390676090431c814a84ef007433f882b0cbd08fe33f882b1e2e082600e865e83ef1adc2ca419f8c4a1b8c33982210c29063e35c85331a19045e7e0881281ef106c217807081b71c4c22b87dd0a4100fe1f2803e819b075c0e9827d0226033413882230b261aa4457884501ee145c298810501b612e426c814f0816034c08a40f78262075c13e81d3022609c4111859311521e641f68183012209dc41f8179025e037c16f40cd8ae2044c2b4856d04460d7c08a40bda0f2022205dc62f0f6d02b629781a681070a640f94073874a0ebc0d24045808a01cc04190650611020e37e837b08d501ce022906503ae07d2022c04f010607d408d80ad011a427c0fb85ef0c5e05bc1b88091008a01cc3098117199205dc0d6842b000d011602280f6815b013c0ba408d809e020c08d808d03fe030c0fa823f079602b40728531019a09d405d8481018e0924275826b0272150429f866b08ae126c05e82e30e8205e416740cd84da02ee05d8174815b14c40a386dd0e1e0dc40ba408d809e08fc0e682cb010607d4046811b0796)) (q (ReplayFast.packedGroup 6 0x15a425c86a901b607cc202808e811b0284034ce8d07ea034a012c08d007a01b4004805f0da201cc390806907ce0d743ff86df21463d7409884ad01421524330866d0bca1bfc0128093023a042a049c09100f500961e787130426041412982b701da28fc107802480d3024c034821304fe076c1a2809d080a064a034c069097215a407e8151049606cc12286a901b503f62b482bf01da1aa413d80db022901a6202845501be054403440938ad21c4c1e881110d9203f4049821281fb03f413f81db068a027207ec5690e26024a04ec27f03b60814165809d03d6427c0c94093897215d423a84f5109a215440087f308ae07bc40d8244811b00f4036800900be1b44039871304b6066c0f483cf011a08a416581810126088c33a83e907a2044411686c908ae1fe423a88670fd61fbc3b0876b04a223542494093807a096c02f825301da03f2046c03d04b6017c390835d214602841118475056e034a036c03d00fa0024832806f07a2003200ac09100290026004906500da00f42438481000a021c044c243044e080c0ea8100810f10ec0434009a0ca01b401e83c1018e104c275824904da00240e0853f027204bc1a5878b011a068404987310e6e022436a86db0581024e3408e1902de01ec047408d82720b5c02680930d021cc2036c7ff06aa14fc275800e80bf017c0468113008a0fb400782db00d9023602f8045011a054c862800e811b023402f907503e9017e022805f011a002c04a405f80be044e00e8045012b0d5c0fa405f807a00740ff80ff05aa011404a90a300be0d74050810b88ea034e73083f31ce9025602282b704ea02540ba40c9985e034c22a8ed9096203240ae81b309921dcc15b8a8a81ef0624090812302ea05fc0c985670d5203da066c2430e9e08da01bc681019a39140cc8036819b39140958dff0d2237c40e58e20806f00dc76286911d51032e73a810d1cfd0316739810d1cf502e6730810d1cc9029e0c28e6e8147042c0dc409f9ace2bbc7364083889e10dc6c140438a7e15040214079844e10ec0f94049823a023a01fc0cd04e9003e01e90a300be01bc2674007831a14c422e4001800205e400380a3041a14c416b80788003027c0ab803f00020bdc089400181060594003801d04ce0e9401f80a3041a14c404f8157079e00040b880a701be03bc0e7879b0f3e1e843d180cb11561dac460813d1042003c393847d08ae135c24986a30d9212dc20d850b0a2214fc34c84db009204942c9813a814f001c051820d0a6200040b880b900f1028e0418165000e139c03e409f810603140b2403f800e0074041816501460aa2000c083099e0004126803f0276027c1838078813f00fc09d8083014e05241548157013e05920a4c001049a0524851811282930a44000824d007e04ec02fc35100bd00fe0418165007e0316046808302ca028e01e807c807f020c0b28157000e0074154803f013f0794089403f810600041268007003a0aa40a4818d02ae027c45488b70e7e198401f8078813f020c003801d0552099c000824d0b26422409280c50279001e041808d02c900061898045013e0104390808302d600f415481570a62028c1b48001027a12c4001807880030994844863f1152000445b847d00f21b240b7909f02ee001c16b40a381060594390816b007a0aa404f80410e260f2c09d82cb068a058409280a3046a044a0b0c08302ca0d140b58721007a0aa4298809f0082105c0a7817700f1028e01e80830e420aa438981650742028c09e8821211218fc22b88a911620aac040882d04d21fe423840a3897614c425880a302c215ea0b5c09f00820526041807d02c9027e23580838b5601e201bc273021a3aba017c56d02ca115c0f0400d83e6007406881a50c7e020c0b283b10e2615bc0888a0b08521b242a4853f0406115c006849b0286078420f84750d46209c41884b91066212c3cb8227092606ec0e5814f092a13ea006c42904060fa4088867506c61c6c0f9801d01a2069431f80010e260594345868d0ece16f417885e1006e0bac11e800d03b20f1c0178ad1065e089c0a4809f0fad0036078800d02d60cb419a86f90351078e73a8aef1ad907766c48aef1d4907560768150830b2bbc6b4414d829a1a441398e6e81af008c020406183ae018406b8184837f297c21d8a5c836f351c0868d4a836b06d46f686911bed06d608682731bdd0266011906501ae02640c2407180e2374c0868dca80e309cc3488dc880474194011402180421952013cf2900e1008e23580271ede008a0c2c1d1146905ce1b880bc82cf03d43668242813303fc0ee819d01fe035c0da402b8056359c0b98e6c8057059c0158d64801b0d9404884c918ea0a34183800d01320a820bdceeb069604da0a8c5750972060423a859f18f103ae2bc8021208a1952074c01d07da0a5c061404b8096064a05dcce90445021e0e98124808f086c3a7822680770104023817b007627f2023c0bb008205ec4fe85330ad601042c38427036e01042c48a0513f6115c2c3842702f627f40ea8ce513a2002c023818513be14cc29f854901d220a40f181e10c7a270c043866f0ce60c6c26d40e98082161c21384750b1228144fd845702f627f40ea8ce513a20614299853f0a9220d424884930cc2037c07489c3010e3cc432484db06fe0c6c7a981bf20023c2a074c04108ae) (ReplayFast.packedGroup 6 0xfe0488037816a009a018c0c7049204e2001c003004601040478027800a0244317802702dd00be3148625040e0ad415d806a8007008c02080050a62000c047402d81ba42240734025804a008c027804101a2011401180e90081009601280010046013c02080d1008a00b41f9835d04e21b2c0ff8475011900b60228023009e0104068802500020394017802d007d00be0118041000a013c0f28175060206c2016c09702e90096011804f0082074c068401d8386003a00ccc7d1e8900460088fe3017d004604181dc801f010483280eb0a0d0026297802c800f03b44cd81d30c9d001600484b3000e000483280250032007425880930936001406681d300ea1b2c03c801100dd00161ea831300022084039871300ce00140e980b10c7e07e401780f5083e115c4138831096e050c45b88330fd21e5c35181bb029e133409f8047002214d40ec84df05960554177853f0102095c12a800f013a1d0424882030d92106c03f400f85960f5439d8665064e02cc0be87648013001c83284b30012003c05d4007a0ca12cc258800700f241942598007006218b41014031a0ca001c259805701ea009404981a5096207cc31f84570ada1c4c24d8ce5006e0402003c0250e2612cc25880930936001c0298009001e09ec08a856d08ae18fc01888270135014e01280190e9e12cc2588087004a00643a784b3000e03848328093003a019c25880e70c7e115c2b68713006f00dc413803180a6217a003c02500321d3c25984b1000e00c40048086800f00641f98291004a1d3c259809320ca0074258805700ce039c044863f00ba001c31680cd04360b2c032802880bb009483280930966007400c805700ce12c43a780e70c7e115c2b6825301120fd41e6849b03fa11d413c883501da124a02bc093096212cc00e803d00d200240e2816909de14d41bf812d035e0174340804c804b12cc00e8045012a024c259801d0362011403a827504a60f6407684b104d6115c24d8025028e1f4c51e80e4803312cc00e84b10126126c00c906500be01ec0d881f504d609d40228457004a030c07481cd00ae03b4072842502d213bc0ff80a5025211d46188ddb0926089441a407b80be419400c84b30962024c03d827b046203b40d584570ada1c4c24d862d042611d424988351002014e25b805280f712cc83280190962126c03d81f308ae15b431f9089116220b4017809b88e20294277407b80be006425984b1093601ec08a84570ada18fc84488b1105a11c40f0809a80f70064259807b0efe074c04dc0a509de000203dc2b720ca006425984b101da001427781291bc5017e259906500ea003c00c84b100be07cc073824503a604f401881ef0c5a20ec102405f896601d402280190126126c04d81b300be18fc844807b0499026e2598075008a126c049906501360004118908903a622c4416802e813712cc049801920ca003c07f80310136052c06e81f1107618b4109409b8966006403a80450c7e422403dc8b1105a00de2bf84b300ea01142b6849b08ae11c40528c87038e058c1bf8383025e0ac433f803680bf15bc02281b308ae40ba00cd0650031015e1ee809a803312c4259805700f612cc049801d0012034c03984b1019e15b402f843b0e523c3400c40d381ca06c40fa81e504e9033e0738115035607940f9407b80f6024405ac5310c5e05bc7e4804c80f712cc03a8045001e024c25882c301221e2425984b10c5e0dc403d4075812612cc00e84b106ae01d404b86cb00720d3c07b407587ca01d405a807501a60a9c1f285cf033e033c2dd80d681a7035406986730cde035e29a835d02bd035634080d387ca0d8c03a82af043e088406940b58d020abc158822107220e0c1cb85cf0c5202d203ac0ef01e204ac1ae816c801f003c31784b100ea09842598093003a19d41f480090e621a1c2a4853f0a6a323a03ac00f07d219d4156821921060d8c259800900ea04ac069c0e302d9003e007861f096609841ba8008801f12cc0048093003a12c4178800f04c20dd2007c3e90cea0d8c259800900ea420c406812904de0d5c00740bb802200f4037409d81ea11d40b3904a8127027404984b3003a12c424d81210306115c832808f079a02ec014801b0f6102ee04984b320ca002463f8038813b12cc049809c8143074c000409d84da0fc204dc4570f61024e048809280cb15a4354806503d6427a049c5ab012612c4259862f06e2013429a807b80f601e2049c0911f923082044c1c90e9e0762043c21b0876039a02fc43b043a18fc0cd4057824610ec090402583620adc13a40198176086a004c0d7007a017c3908009001a12c403480250126065402b8079003200940498195001a12c403c812d012242f4043812080af003425880250126065403c803d00be1c84004800d096201a4049805680d3108c4508cf3081d015e034847504b610ec102401987de0fcc0f1400d804a00240068093054a1a2c347867100ad0036006802500320a5c007400d8126009400490cd054a02740448389173a003406a86710a85022601290cd01260024152809d028a026c00690bd1dda16c429f81bd0e621ccc35f85c6801b00340438004801b002401e800d011100ae01580a6813b18bc220868d09da0b9c3ad409386d20092036c1410c6e0bca012c06d0da2002402f803d004a089c10181d9034a))) (q (q (ReplayFast.packedGroup 5 0x63c0ce405186d602f2027c691021a3a4a025c10903ae07445334047808e3a22024c0f90369011e1398e86808b175408b404184e63ac201fc691021a3b2201ec0a3037e10ec083400987ea0fbc2378dc6800300240004039a092000201bc0ad000100d60d180008067049c000401f803e0002018c505000100be0ac8000805b1d74000402ba08a0002014d0370001009e2c38000804b14b40004023895e000200dc5a9000100562bb8000802314dc000400da0d60002001c0a7021a02a46b24001a0ca008c0208001000a00c40164001804e4194000804f011e000c00d80468007009c832808f004600040248041000a003401e8193000614d40b4801502f6042c0cb802a8007008c03e804080034194000802300820014014876f0022000c347835d07ca001401786ff00c613941958754800700040118041000a00a43b7801106ba0e7401383bf006e19bc1f2804f000602bc314802f052a1c2c16c86b309ca319c14783c7065600ca001c02300820014014868e8003008c020800500521dbc008802506ba000401b8661006a009c3c48003007200fc23a80450ff20482022c023008200140288e84807f0e940fe820504261d3c3f3403981e601f201bc02300820014014868a806b008c020800500521dbc3658010805300a40118041000a009c0369065002100a6011804106ba00d41ab8027005209c401c403587ca00141628058805300a41ab802d804e00e2014c0230082013c0138005052e00c436580f68003008c020856d0ae215a40008271073a08b2013c023007e010200ac023008206a400a81a68023008c02080030022013c01b4011808a008c0208005000600441f781d3000200fc011804104da0d0c1438b9d1ede1bdc85e82d302421e2405b87f90d76027a008c045004a000c1428011005209fc11b8023008200140138809005a22dc06f873f026e0a9c245848f002a3a12013c3a5004601040e983f70002032413681b3004e012a016c23700460104404880f0f3222dc0e7847d03a613c400084d702660912014c0230082074c000826d00a6037c01180410052009c0c940298046010463c879b0f4222ac4608035005a101401440538046010400281d3000209b463a8455058500460298023008200540028011026d014e02280230082001400181d30002014c0c58187045604d409c808b0ee5014e0118041008a001429881ad03521a4c04580850a4e02aa022c0230082000c0278045006f014c01b8ac480a7008c020804f01222b12022c02300820014001804500620282022c0230082000c0228091008d01160018045008f05fc0c181e50051011601180370081) (ReplayFast.packedGroup 4 0x8c23a8db908de070a003c00d000e005c00c80010036002c679868300460014007801d0002006c002802102b5005e00680010036002c6798683000a008c00181b7002e046400f800e800f000400d800b19e6001401080230026000c83280f9004e043c00340279aa604346a8402588ee036412c81fb093e0a2a006c01b004600140008021001633cc03b8003002e047c832800c803f419400ec03b08ea00a4182857513f9006602884008017000400580190e1e416402640198002006c002802106de0dc4029400b82e60004775804700160fcc01f80411d59002e00d80011dd610040238e150e1e001400586210042008c24d801d08ae11d400c803d007200bc0258191003e004c7808071020606d200fc6c91dd6007c012802b004e09cc72a402b84e6387a013c05b0632013c1a485f90fea412c07d83db0415009670e8ea7008a394a00fceeb0c86053410a810f009100660118005001b00ec01480c08003009c0148001004a00ac00c802500660004026818b003d0006013802d006200940068001032e10040604033a0ca18bc0128027005a0034029401f9e8a10ac2e185b900860da400f4019835a0da4013802d004a00a401a8033006e1b8400c401b8022006a027c0550421005631080150235005e00b83f50005011e027804680a7)) (q (ReplayFast.packedGroup 2 0x840118025002d000e00180070002006c0058cf30d021a0c00280210046004c05e800900c23c040ef4009801e007400482dc8007000400d800b19e61a0c00280210046000c06580190c5e004c05e800d0172003c1f9801c800f002c3178099000d0036000801b001633cc34180c50002006c67980050042) (ReplayFast.packedGroup 1 0x1100360014000800b0d06005400590650c5e000c00380010036002c3408683000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28901 : (runProg 6 (evenMask 217) (s28901,get4 s28901 0) p28901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h34 h39 h76 h79 h80 h88 h100 h103 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u98 := (R u34 Z1712 34)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,Z4854,Z931,Z931⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6034,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2602 113),(R Z7172 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3797,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1131,(R Z5314 u20 20),Z1131,Z1131⟩,⟨(R Z1976 u98 98),Z6358,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u120 Z2872 120),(R (R Z7677 u88 88) u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z354,Z4156,Z354,Z354⟩,⟨Z1347,Z5509,Z1347,Z1347⟩,⟨Z2220,Z6592,Z2220,Z2220⟩,(R u124 Z3093 124)⟩,⟨⟨(R u15 Z531 15),Z4652,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1485 93),Z5723,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6854,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z4887,Z980,Z980⟩,⟨Z1811,Z6090,Z1811,Z1811⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7365,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3857,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1170,(R Z5357 u20 20),Z1170,Z1170⟩,⟨(R u39 Z2034 39),Z6422,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2942,Z7769,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z371 16),(R Z4294 u20 20),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1380,Z5540,Z1380,Z1380⟩,⟨(R (R Z2266 u12 12) u60 60),Z6648,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3158⟩,⟨⟨(R u76 Z607 76),Z4759,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1502 29),(R Z5782 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2482 u128 128),Z6908,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,Z5091,Z1031,Z1031⟩,⟨(R u34 Z1829 34),Z6148,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R Z2756 u56 56),Z7541,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5410 u20 20),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2121 109),(R Z6466 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),(R Z7802 u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4380,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1412,(R Z5608 u100 100),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6713,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z718 u80 80),Z4800,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z5954,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6977 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z5142,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z6218,Z1924,Z1924⟩,⟨Z2787,(R Z7634 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z308 15),(R Z4012 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1310,Z5458,Z1310,Z1310⟩,⟨(R Z2186 u98 98),Z6510,(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u76 Z489 76),Z4528,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1451 76),Z5662,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2331 45),(R Z6817 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4828 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5998,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R Z7111 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R Z4861 u100 100),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6054 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z7243,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3813,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1144 u88 88),(R Z5322 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1984 39),Z6378,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7699,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4254 u20 20),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨Z2235,Z6602,Z2235,Z2235⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u76 Z546 76),Z4674,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1489 93),Z5736,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),(R Z6862 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,Z4893,Z984,Z984⟩,⟨(R Z1815 u100 100),Z6114,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7493,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z257,Z3873,Z257,Z257⟩,⟨Z1193,(R Z5364 u20 20),Z1193,Z1193⟩,⟨Z2041,Z6430,Z2041,Z2041⟩,⟨Z2965,Z7777,Z2965,Z2965⟩⟩,⟨⟨Z383,(R Z4310 u20 20),Z383,Z383⟩,⟨Z1386,Z5567,Z1386,Z1386⟩,⟨(R u124 Z2271 124),Z6658,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3182⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4767,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1506 29),Z5809,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6950,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3491⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3715,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1038 u88 88),Z5104,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u34 Z1833 34),Z6164,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u120 Z2764 120),(R Z7545 u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z288,Z3902,Z288,Z288⟩,⟨Z1254,(R Z5421 u100 100),Z1254,Z1254⟩,⟨(R u34 Z2138 34),(R Z6474 u88 88),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2999,(R Z7822 u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4388,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5633,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z6723,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z722,Z4806,Z722,Z722⟩,⟨Z1553,Z5964,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z7002,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1098,(R Z5148 u100 100),Z1098,Z1098⟩,⟨(R u34 Z1936 34),(R Z6246 u88 88),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u39 Z2806 39),(R Z7640 u88 88),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4028,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1317,(R Z5464 u100 100),Z1317,Z1317⟩,⟨Z2197,(R Z6530 u128 128),Z2197,Z2197⟩,Z3038⟩,⟨⟨(R u76 Z498 76),Z4536,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z5693,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u45 Z2335 45),(R Z6822 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4836,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),Z6006,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R Z7127 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z960 u20 20),(R Z4867 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z6068,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2616 113),(R Z7291 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3830,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1148,(R Z5331 u20 20),Z1148,Z1148⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6398 u128 128),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2893,(R Z7711 u128 128),Z2893,Z2893⟩⟩,⟨⟨Z363,(R Z4270 u20 20),Z363,Z363⟩,⟨Z1359,Z5526,Z1359,Z1359⟩,⟨Z2239,Z6610,Z2239,Z2239⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R u76 Z593 76),Z4704,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1493 93),Z5742,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u16 Z2451 16),Z6866,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,(R Z5073 u20 20),Z1017,Z1017⟩,⟨(R u34 Z1821 34),(R Z6123 u88 88),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2682 49),(R Z7521 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨(R Z1198 u88 88),(R Z5371 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2072 120),Z6444,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z2975 124),(R Z7786 u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4328,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1402,Z5593,Z1402,Z1402⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6668,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4787 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z5846,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2494 49),Z6962,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,Z5122,Z1042,Z1042⟩,⟨Z1837,Z6198,Z1837,Z1837⟩,⟨(R u120 Z2773 120),(R Z7551 u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z293,Z3990,Z293,Z293⟩,⟨(R u93 Z1281 93),Z5434,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u34 Z2151 34),(R Z6486 u88 88),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R Z3021 u60 60),(R Z7831 u128 128),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z465,Z4464,Z465,Z465⟩,⟨(R u124 Z1443 124),Z5646,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2322 109),Z6739,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3274⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4815,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 Z1557 29),Z5978,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),Z7009,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1109,Z5160,Z1109,Z1109⟩,⟨Z1948,Z6264,Z1948,Z1948⟩,⟨(R u120 Z2818 120),(R Z7654 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z332,(R Z4126 u20 20),Z332,Z332⟩,⟨Z1327,Z5476,Z1327,Z1327⟩,⟨Z2205,Z6576,Z2205,Z2205⟩,Z3051⟩,⟨⟨Z502,(R Z4556 u100 100),Z502,Z502⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z5710 u100 100),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u45 Z2339 45),Z6833,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩,⟨⟨Z920,Z4840,Z920,Z920⟩,⟨Z1624,Z6014,Z1624,Z1624⟩,⟨(R u49 Z2577 49),Z7140,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z4874,Z969,Z969⟩,⟨(R u34 (R Z1737 u33 33) 34),Z6078,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7318,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3850,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,(R (R Z5342 u20 20) u100 100),Z1161,Z1161⟩,⟨(R (R u39 Z2003 39) u47 47),Z6414,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u113 Z2928 113),(R Z7722 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4286 u20 20),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1368,Z5533,Z1368,Z1368⟩,⟨Z2243,Z6630,Z2243,Z2243⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z600 76),Z4753,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1497 93),(R Z5756 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2455 16),(R Z6880 u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3460⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3684,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1024,(R Z5079 u20 20),Z1024,Z1024⟩,⟨Z1825,Z6136,Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z7537,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨Z1204,(R Z5383 u20 20),Z1204,Z1204⟩,⟨(R u45 Z2084 45),(R Z6458 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2984 124),Z7797,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4352,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1408,Z5602,Z1408,Z1408⟩,⟨(R u45 Z2306 45),Z6680,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3211⟩,⟨⟨(R u16 Z682 16),(R Z4792 u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1530 93),Z5862,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z6973 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3726,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z5133,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1879 45),Z6206,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2777,Z7605,Z2777,Z2777⟩⟩,⟨⟨Z297,Z4005,Z297,Z297⟩,⟨(R u93 Z1293 93),Z5449,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,Z6502,Z2159,Z2159⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z481 u12 12),(R Z4513 u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1447 76),Z5656,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2326 109),(R Z6778 u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3317⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4820,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5986,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z7030 u128 128),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3774,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1117,Z5185,Z1117,Z1117⟩,⟨(R Z1972 u98 98),Z6274,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2831,(R Z7667 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4136,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1332,Z5494,Z1332,Z1332⟩,⟨(R Z2212 u47 47),Z6584,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u124 Z3086 124)⟩,⟨⟨Z512,(R Z4572 u100 100),Z512,Z512⟩,⟨(R u29 Z1477 29),(R Z5716 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2359 109),Z6850,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3357⟩,⟨⟨Z924,(R Z4849 u100 100),Z924,Z924⟩,⟨(R (R Z1653 u80 80) u88 88),Z6024,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7154,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z4857,Z932,Z932⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6038,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2603 113),Z7207,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3799,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1140,(R Z5316 u20 20),Z1140,Z1140⟩,⟨(R u39 Z1980 39),Z6366,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2878 120),(R (R Z7681 u88 88) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u16 Z355 16),Z4166,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1348,Z5510,Z1348,Z1348⟩,⟨Z2223,Z6594,Z2223,Z2223⟩,(R u124 Z3094 124)⟩,⟨⟨(R Z536 u12 12),Z4656,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),Z5724,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R Z6855 u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,Z4888,Z981,Z981⟩,⟨(R (R Z1812 u100 100) u103 103),Z6094,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7377,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1172,(R Z5358 u20 20),Z1172,Z1172⟩,⟨(R u39 Z2035 39),Z6424,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,Z7770,Z2946,Z2946⟩⟩,⟨⟨Z372,(R Z4296 u20 20),Z372,Z372⟩,⟨Z1381,Z5541,Z1381,Z1381⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6650 u128 128),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3169⟩,⟨⟨(R u76 Z611 76),Z4761,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1503 29),(R Z5788 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2483 u80 80),Z6911,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,(R Z5092 u100 100),Z1035,Z1035⟩,⟨(R u34 Z1830 34),Z6150,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R Z2757 u56 56),Z7542,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5411 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z2122 109),(R Z6468 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2989,(R Z7807 u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z426 1),(R Z4382 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1413,(R Z5611 u100 100),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6718,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z719 u80 80),Z4802,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1535 93),Z5958,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6983,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,Z5143,Z1091,Z1091⟩,⟨(R u34 Z1930 34),Z6222,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u39 Z2801 39),(R Z7635 u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4016,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1311,Z5459,Z1311,Z1311⟩,⟨(R Z2187 u98 98),Z6512,(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u124 Z3034 124)⟩,⟨⟨Z492,Z4530,Z492,Z492⟩,⟨(R u124 Z1452 124),(R Z5667 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2332 45),(R Z6818 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4829,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z6000,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),(R (R Z7117 u88 88) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z957 u20 20),(R Z4862 u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u34 Z1723 34),(R Z6056 u88 88),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2613 113),Z7258,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3816,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1145 u88 88),(R Z5328 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1987 39),Z6382,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7702,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z359,(R Z4256 u20 20),Z359,Z359⟩,⟨Z1356,Z5519,Z1356,Z1356⟩,⟨Z2236,Z6604,Z2236,Z2236⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u76 Z547 76),Z4676,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1490 93),Z5737,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6863,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,Z4896,Z985,Z985⟩,⟨(R Z1817 u103 103),Z6118,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2667 120),(R Z7504 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨(R Z1195 u88 88),(R Z5366 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2043,Z6434,Z2043,Z2043⟩,⟨(R Z2968 u60 60),Z7778,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z386,(R Z4312 u20 20),Z386,Z386⟩,⟨Z1394,Z5572,Z1394,Z1394⟩,⟨(R u76 Z2272 76),Z6660,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3183⟩,⟨⟨(R u76 Z615 76),(R Z4784 u20 20),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1507 29),Z5810,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6951,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3493⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z1039,Z5110,Z1039,Z1039⟩,⟨(R u34 Z1834 34),Z6178,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2769,Z7546,Z2769,Z2769⟩⟩,⟨⟨Z289,Z3978,Z289,Z289⟩,⟨(R u29 Z1255 29),Z5422,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u34 Z2145 34),(R Z6478 u88 88),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3011,(R Z7826 u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z447 65),Z4416,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5637,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z6724,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3263⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4808,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1554 29),Z5966,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z7003,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,(R Z5150 u100 100),Z1101,Z1101⟩,⟨(R u34 Z1937 34),Z6258,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u39 Z2807 39),(R (R Z7642 u88 88) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4032,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1321,(R Z5466 u100 100),Z1321,Z1321⟩,⟨Z2198,Z6570,Z2198,Z2198⟩,Z3042⟩,⟨⟨(R u76 Z499 76),Z4548,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1456 76),Z5700,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2336 45),(R Z6823 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3335⟩,⟨⟨Z883,Z4837,Z883,Z883⟩,⟨(R Z1604 u79 79),Z6008,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2557 113),Z7137,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z962,Z4869,Z962,Z962⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6070,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2617 113),Z7311,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3842,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1154,(R Z5335 u20 20),Z1154,Z1154⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6402 u88 88),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u49 Z2895 49),Z7712,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4272 u20 20),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1360,Z5527,Z1360,Z1360⟩,⟨Z2240,Z6614,Z2240,Z2240⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u76 Z594 76),Z4708,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1494 93),Z5745,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2452,Z6867,Z2452,Z2452⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,(R Z5074 u20 20),Z1018,Z1018⟩,⟨(R u34 Z1822 34),(R Z6124 u88 88),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2708 113),Z7531,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z268,Z3878,Z268,Z268⟩,⟨(R Z1199 u88 88),(R Z5372 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2076 120),(R Z6446 u128 128),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z2976 124),(R Z7790 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4332 u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1404,(R Z5598 u100 100),Z1404,Z1404⟩,⟨(R u124 Z2280 124),(R Z6672 u128 128),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4788 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5852,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2499 49),Z6965,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z5127,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z6200,Z1838,Z1838⟩,⟨(R u120 Z2774 120),Z7598,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z294,Z3992,Z294,Z294⟩,⟨(R u93 Z1286 93),Z5436,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2152,(R (R Z6490 u88 88) u128 128),Z2152,Z2152⟩,(R Z3023 u60 60)⟩,⟨⟨Z466,Z4470,Z466,Z466⟩,⟨Z1444,Z5652,Z1444,Z1444⟩,⟨(R u109 Z2323 109),Z6741,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3280⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4816 u100 100),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1564 29),Z5980,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z7016,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,Z5173,Z1111,Z1111⟩,⟨Z1960,Z6266,Z1960,Z1960⟩,⟨(R u120 Z2820 120),(R Z7655 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4128 u20 20),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1328,Z5479,Z1328,Z1328⟩,⟨Z2209,Z6578,Z2209,Z2209⟩,(R u124 Z3080 124)⟩,⟨⟨Z503,(R Z4568 u100 100),Z503,Z503⟩,⟨(R u29 Z1469 29),(R Z5711 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),(R Z6838 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩,⟨⟨Z921,Z4842,Z921,Z921⟩,⟨(R u16 Z1625 16),Z6016,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2578 49),(R Z7144 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z4875,Z970,Z970⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7352 u128 128),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1164,(R Z5347 u20 20),Z1164,Z1164⟩,⟨Z2030,Z6416,Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R Z7726 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4288 u20 20),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1369,Z5535,Z1369,Z1369⟩,⟨Z2244,Z6632,Z2244,Z2244⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z601 76),Z4754,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1498 93),(R Z5769 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2456 u47 47),Z6892,(R Z2456 u47 47),(R Z2456 u47 47)⟩,Z3462⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3686,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1025,(R Z5083 u20 20),Z1025,Z1025⟩,⟨Z1826,Z6138,Z1826,Z1826⟩,⟨Z2731,(R Z7538 u128 128),Z2731,Z2731⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨Z1209,(R Z5385 u20 20),Z1209,Z1209⟩,⟨(R u109 Z2110 109),(R Z6460 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2985 124),Z7798,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨Z1409,Z5603,Z1409,Z1409⟩,⟨(R u45 Z2307 45),Z6682,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3216⟩,⟨⟨(R Z696 u13 13),(R Z4793 u20 20),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1531 93),Z5868,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z6974 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3729,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R Z5138 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z6210,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z7612,Z2778,Z2778⟩⟩,⟨⟨Z298,Z4006,Z298,Z298⟩,⟨Z1304,(R Z5454 u100 100),Z1304,Z1304⟩,⟨(R Z2183 u98 98),Z6504,(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z483 u12 12),(R Z4514 u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u124 Z1448 124),Z5657,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2328 109),Z6797,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3318⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4821,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1568 29),Z5988,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),(R Z7041 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3550⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3793,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1119,Z5186,Z1119,Z1119⟩,⟨(R Z1973 u98 98),Z6280,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2839 u103 103),(R Z7668 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4142,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1333,Z5501,Z1333,Z1333⟩,⟨(R Z2214 u47 47),Z6586,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u15 Z524 15),Z4602,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1479 29),Z5718,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2360 109),Z6851,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3359⟩,⟨⟨Z926,Z4850,Z926,Z926⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6026 u128 128),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2589 49),Z7155,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z933,Z4858,Z933,Z933⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6046,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7233 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3800,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1142 u88 88),(R (R Z5317 u20 20) u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1981 39),Z6368,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7697,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z356,Z4170,Z356,Z356⟩,⟨Z1353,Z5512,Z1353,Z1353⟩,⟨Z2224,Z6596,Z2224,Z2224⟩,(R u124 Z3098 124)⟩,⟨⟨(R u76 Z541 76),Z4668,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1487 93),Z5732,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),Z6856,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,Z4889,Z982,Z982⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6098 u128 128),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z7382 u128 128),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1174,(R Z5361 u20 20),Z1174,Z1174⟩,⟨(R u39 Z2037 39),Z6426,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2953,(R Z7775 u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u16 Z373 16),(R Z4306 u20 20),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1382,(R Z5546 u100 100),Z1382,Z1382⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6652 u128 128),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3179⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4762,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1504 29),Z5797,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6923,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z5093,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u34 Z1831 34),Z6154,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u120 Z2762 120),Z7543,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z286,Z3887,Z286,Z286⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5417 u20 20),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2133,(R Z6470 u88 88),Z2133,Z2133⟩,⟨Z2991,Z7818,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z434 65),(R Z4384 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R Z5612 u100 100),Z1414,Z1414⟩,⟨(R u109 Z2316 109),(R Z6719 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z720 u80 80),(R Z4803 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1536 93),Z5960,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),Z6986,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5146,Z1095,Z1095⟩,⟨(R u34 Z1931 34),Z6238,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u39 Z2804 39),(R Z7636 u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u39 Z310 39),Z4024,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1315,Z5462,Z1315,Z1315⟩,⟨(R Z2188 u98 98),Z6514,(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u76 Z496 76),Z4532,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1453 76),Z5675,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2333 45),(R Z6820 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4831,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z6002,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z7119,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z958 u20 20),(R Z4863 u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u34 Z1729 34),Z6058,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u113 Z2614 113),Z7259,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z179,Z3817,Z179,Z179⟩,⟨Z1146,(R Z5329 u20 20),Z1146,Z1146⟩,⟨(R u39 Z1989 39),Z6386,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7704 u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z360,(R Z4258 u20 20),Z360,Z360⟩,⟨Z1357,Z5520,Z1357,Z1357⟩,⟨Z2237,Z6606,Z2237,Z2237⟩,(R u124 Z3102 124)⟩,⟨⟨(R u76 Z548 76),Z4688,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1491 93),Z5738,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6864,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,Z4897,Z986,Z986⟩,⟨(R u34 Z1819 34),Z6120,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u124 Z2669 124),(R Z7505 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨(R Z1196 u88 88),(R Z5367 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2056 u56 56),Z6436,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2970 u60 60),(R Z7781 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z392,Z4314,Z392,Z392⟩,⟨Z1395,Z5579,Z1395,Z1395⟩,⟨(R u124 Z2274 124),Z6664,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3202⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4785 u20 20),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1508 29),Z5838,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6953,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),Z5116,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1835,Z6182,Z1835,Z1835⟩,⟨(R u120 Z2771 120),Z7548,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z290,Z3980,Z290,Z290⟩,⟨(R u29 Z1260 29),Z5426,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2146,(R Z6480 u88 88),Z2146,Z2146⟩,⟨Z3018,Z7828,Z3018,Z3018⟩⟩,⟨⟨Z455,Z4418,Z455,Z455⟩,⟨Z1440,Z5638,Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6725,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3267⟩,⟨⟨(R u16 (R u15 Z732 15) 16),Z4813,(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,⟨(R u29 Z1555 29),Z5968,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z7004,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R Z5152 u100 100),Z1107,Z1107⟩,⟨Z1940,Z6260,Z1940,Z1940⟩,⟨(R u120 Z2815 120),(R Z7652 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4042,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1322,(R Z5468 u100 100),Z1322,Z1322⟩,⟨Z2199,Z6572,Z2199,Z2199⟩,Z3043⟩,⟨⟨(R u76 Z500 76),Z4552,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u124 Z1457 124),Z5701,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2337 45),(R (R Z6828 u88 88) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3337⟩,⟨⟨(R Z906 u20 20),Z4838,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,Z6010,Z1606,Z1606⟩,⟨Z2575,Z7138,Z2575,Z2575⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,Z4870,Z967,Z967⟩,⟨(R u34 (R Z1735 u33 33) 34),Z6074,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2626,Z7312,Z2626,Z2626⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨Z1155,(R Z5339 u20 20),Z1155,Z1155⟩,⟨(R (R u39 Z2001 39) u47 47),Z6406,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u113 Z2921 113),Z7714,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z365,(R (R Z4274 u20 20) u100 100),Z365,Z365⟩,⟨Z1363,Z5531,Z1363,Z1363⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u76 Z595 76),Z4732,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1495 93),Z5746,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2453 16),(R Z6868 u128 128),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3456⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3682,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1019,(R Z5077 u20 20),Z1019,Z1019⟩,⟨Z1823,Z6128,Z1823,Z1823⟩,⟨(R u113 Z2713 113),Z7532,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,Z3879,Z270,Z270⟩,⟨Z1200,(R (R Z5373 u20 20) u100 100),Z1200,Z1200⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6450 u88 88),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2978,(R Z7793 u128 128),Z2978,Z2978⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4334,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1406,Z5599,Z1406,Z1406⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6674,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4789 u20 20) u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z5855,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2503 49),Z6966,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1050 29),(R Z5128 u100 100),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R u120 Z2775 120),Z7599,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z295,Z3994,Z295,Z295⟩,⟨(R u93 Z1287 93),Z5438,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u34 Z2154 34),(R (R Z6491 u88 88) u128 128),(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u124 Z3026 124)⟩,⟨⟨Z476,Z4496,Z476,Z476⟩,⟨(R u76 Z1445 76),(R Z5653 u100 100),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2324 109),(R Z6747 u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3285 u56 56) u60 60)⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4817,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5982 u88 88),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z7022,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,Z3545⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z1114,Z5176,Z1114,Z1114⟩,⟨Z1966,Z6270,Z1966,Z1966⟩,⟨(R u120 Z2822 120),(R (R Z7659 u88 88) u128 128),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4132,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1329,Z5480,Z1329,Z1329⟩,⟨(R Z2210 u47 47),Z6580,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u124 Z3081 124)⟩,⟨⟨Z504,(R Z4569 u100 100),Z504,Z504⟩,⟨(R u29 Z1473 29),(R Z5712 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6848,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3353⟩,⟨⟨Z922,Z4844,Z922,Z922⟩,⟨(R u16 Z1626 16),Z6020,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2579 49),Z7145,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z4883,Z971,Z971⟩,⟨(R u39 Z1770 39),Z6082,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7363,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R Z5352 u20 20),Z1167,Z1167⟩,⟨(R u39 Z2031 39),Z6418,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2934 113),(R Z7729 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z369,(R Z4290 u20 20),Z369,Z369⟩,⟨Z1370,Z5536,Z1370,Z1370⟩,⟨Z2247,Z6634,Z2247,Z2247⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z605 76),Z4757,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1499 93),(R Z5774 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2466,Z6895,Z2466,Z2466⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,Z5088,Z1029,Z1029⟩,⟨Z1827,Z6144,Z1827,Z1827⟩,⟨Z2734,Z7539,Z2734,Z2734⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨Z1215,(R Z5398 u20 20),Z1215,Z1215⟩,⟨(R u109 Z2115 109),(R Z6462 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),Z7799,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4368,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z5606,Z1410,Z1410⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6690,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,(R Z3234 u47 47)⟩,⟨⟨Z714,(R Z4794 u20 20),Z714,Z714⟩,⟨(R u93 Z1532 93),Z5931,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z6975 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3732,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z5139,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6212,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,Z7614,Z2780,Z2780⟩⟩,⟨⟨Z299,Z4008,Z299,Z299⟩,⟨Z1307,Z5455,Z1307,Z1307⟩,⟨(R Z2184 u98 98),Z6506,(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u76 Z486 76),(R Z4516 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5658,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨Z2329,Z6798,Z2329,Z2329⟩,Z3319⟩,⟨⟨(R u16 Z791 16),Z4824,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5994,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z7042,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,Z3563⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1120,Z5192,Z1120,Z1120⟩,⟨Z1974,Z6350,Z1974,Z1974⟩,⟨(R u120 Z2867 120),(R Z7669 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4146,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1342,Z5502,Z1342,Z1342⟩,⟨(R Z2215 u47 47),Z6588,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u15 Z529 15),Z4604,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5719,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2361 109),Z6852,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3372⟩,⟨⟨Z927,Z4852,Z927,Z927⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6028 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2590 49),(R Z7157 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3613,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z934,(R Z4859 u100 100),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7235 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z173,Z3811,Z173,Z173⟩,⟨(R Z1143 u88 88),(R Z5318 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1983 39),Z6370,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7698,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z357,Z4172,Z357,Z357⟩,⟨Z1354,Z5514,Z1354,Z1354⟩,⟨Z2225,(R Z6600 u128 128),Z2225,Z2225⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u76 Z542 76),Z4672,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1488 93),Z5733,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6857,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3422⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z983,Z4892,Z983,Z983⟩,⟨(R (R Z1814 u100 100) u103 103),Z6108,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u124 Z2663 124),Z7383,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z255,Z3868,Z255,Z255⟩,⟨Z1187,(R (R Z5363 u20 20) u100 100),Z1187,Z1187⟩,⟨(R u39 Z2039 39),Z6428,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2964,Z7776,Z2964,Z2964⟩⟩,⟨⟨Z380,(R Z4308 u20 20),Z380,Z380⟩,⟨Z1383,Z5554,Z1383,Z1383⟩,⟨Z2269,Z6654,Z2269,Z2269⟩,Z3181⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4763,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1505 29),Z5802,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6926,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),Z5097,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u34 Z1832 34),Z6156,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u120 Z2763 120),Z7544,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z287,Z3892,Z287,Z287⟩,⟨(R (R Z1227 u20 20) u56 56),Z5420,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2136,(R Z6472 u88 88),Z2136,Z2136⟩,⟨Z2997,Z7819,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),Z4386,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5620,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z6722,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z721 u80 80),Z4804,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1552,Z5962,Z1552,Z1552⟩,⟨(R u113 Z2514 113),(R Z6991 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1096,Z5147,Z1096,Z1096⟩,⟨Z1934,Z6242,Z1934,Z1934⟩,⟨Z2805,(R Z7638 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u15 Z314 15),Z4026,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1316,Z5463,Z1316,Z1316⟩,⟨Z2189,Z6520,Z2189,Z2189⟩,Z3037⟩,⟨⟨(R u76 Z497 76),Z4533,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u124 Z1454 124),Z5688,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2334 45),(R Z6821 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4833,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z6004,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),Z7126,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z959 u20 20),(R Z4866 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u34 Z1730 34),Z6066,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u113 Z2615 113),Z7272,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3823,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1147 u88 88),(R (R Z5330 u20 20) u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1996 39),Z6390,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7705,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4260 u20 20),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1358,Z5521,Z1358,Z1358⟩,⟨Z2238,Z6608,Z2238,Z2238⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R Z564 u79 79),Z4692,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1492 93),Z5741,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6865,Z2435,Z2435⟩,Z3452⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3677,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z988,Z4903,Z988,Z988⟩,⟨(R u34 Z1820 34),(R Z6122 u88 88),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z7514,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z263,Z3876,Z263,Z263⟩,⟨(R Z1197 u88 88),(R Z5368 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2070 120),Z6442,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z2973 124),Z7782,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4316,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1401,Z5580,Z1401,Z1401⟩,⟨(R u76 Z2275 76),Z6666,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4786 u20 20),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1509 29),Z5845,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),(R Z6959 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),(R Z5117 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1836,(R Z6186 u88 88),Z1836,Z1836⟩,⟨(R u120 Z2772 120),Z7550,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z291,(R Z3986 u20 20),Z291,Z291⟩,⟨(R u29 Z1261 29),Z5432,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u34 Z2150 34),(R Z6482 u88 88),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R Z3020 u60 60),(R Z7829 u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z459,Z4452,Z459,Z459⟩,⟨(R u76 Z1442 76),Z5645,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2321 109),Z6726,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3268⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4814,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5974,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2521 113),(R Z7008 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5158,Z1108,Z1108⟩,⟨(R u34 Z1943 34),Z6262,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u120 Z2817 120),(R Z7653 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z329,Z4046,Z329,Z329⟩,⟨Z1323,Z5474,Z1323,Z1323⟩,⟨Z2204,Z6574,Z2204,Z2204⟩,Z3044⟩,⟨⟨(R u76 Z501 76),(R Z4553 u100 100),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z5708 u100 100),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u45 Z2338 45),Z6830,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨(R Z907 u20 20),(R Z4839 u100 100),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u16 Z1623 16),Z6012,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2576 49),Z7139,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z968,Z4871,Z968,Z968⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6076,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2628,Z7313,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1158,(R Z5341 u20 20),Z1158,Z1158⟩,⟨(R (R u39 Z2002 39) u47 47),Z6408,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u113 Z2927 113),(R Z7717 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z366,(R (R Z4276 u20 20) u100 100),Z366,Z366⟩,⟨Z1366,(R Z5532 u100 100),Z1366,Z1366⟩,⟨Z2242,(R Z6626 u128 128),Z2242,Z2242⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u76 Z599 76),(R Z4752 u20 20),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1496 93),Z5752,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2454 16),(R Z6873 u128 128),(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z5078 u20 20) u100 100),Z1023,Z1023⟩,⟨Z1824,Z6134,Z1824,Z1824⟩,⟨(R u113 Z2714 113),Z7533,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z275,Z3880,Z275,Z275⟩,⟨Z1203,(R (R Z5377 u20 20) u100 100),Z1203,Z1203⟩,⟨Z2083,(R Z6451 u88 88),Z2083,Z2083⟩,⟨(R u124 Z2983 124),(R Z7795 u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4336,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1407,Z5601,Z1407,Z1407⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6678,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,Z3209⟩,⟨⟨Z671,(R Z4790 u20 20),Z671,Z671⟩,⟨(R u93 Z1529 93),Z5856,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z6971 u88 88),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3725,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1051 29),Z5131,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6204,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2776 120),(R Z7604 u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z296,Z3996,Z296,Z296⟩,⟨(R u93 Z1292 93),Z5443,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u34 Z2156 34),Z6500,(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u124 Z3028 124)⟩,⟨⟨Z478,Z4508,Z478,Z478⟩,⟨(R u124 Z1446 124),Z5654,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2325 109),Z6770,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3289 u56 56) u60 60)⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4819,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1566 29),(R Z5984 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),(R Z7026 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z1116,Z5178,Z1116,Z1116⟩,⟨(R Z1971 u98 98),Z6272,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2828,(R Z7660 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z349 u103 103),Z4134,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,Z5489,Z1330,Z1330⟩,⟨(R Z2211 u47 47),Z6582,(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u124 Z3082 124)⟩,⟨⟨Z510,(R Z4570 u100 100),Z510,Z510⟩,⟨(R u29 Z1474 29),(R Z5715 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),Z6849,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3355⟩,⟨⟨Z923,Z4847,Z923,Z923⟩,⟨Z1628,Z6022,Z1628,Z1628⟩,⟨(R u49 Z2587 49),Z7152,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z4884,Z979,Z979⟩,⟨(R Z1789 u33 33),Z6086,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7364,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3856,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1169,(R Z5356 u20 20),Z1169,Z1169⟩,⟨(R u39 Z2032 39),Z6420,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2939 113),(R Z7731 u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4292 u20 20),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1374,Z5537,Z1374,Z1374⟩,⟨Z2253,Z6640,Z2253,Z2253⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z606 76),(R Z4758 u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1501 29),(R Z5781 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2472,Z6896,Z2472,Z2472⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,Z5089,Z1030,Z1030⟩,⟨Z1828,Z6146,Z1828,Z1828⟩,⟨Z2754,Z7540,Z2754,Z2754⟩⟩,⟨⟨Z282,Z3884,Z282,Z282⟩,⟨(R Z1222 u20 20),(R Z5403 u20 20),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z2116 109),(R Z6464 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),Z7801,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4378,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1411,Z5607,Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3235 u47 47)⟩,⟨⟨Z715,Z4799,Z715,Z715⟩,⟨(R u93 Z1533 93),Z5935,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z6976 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z5141,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z6214,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,(R Z7617 u128 128),Z2785,Z2785⟩⟩,⟨⟨Z300,(R Z4010 u100 100),Z300,Z300⟩,⟨Z1309,Z5457,Z1309,Z1309⟩,⟨Z2185,Z6508,Z2185,Z2185⟩,(R u124 Z3032 124)⟩,⟨⟨(R u76 Z488 76),Z4520,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1450,Z5661,Z1450,Z1450⟩,⟨(R u45 Z2330 45),Z6799,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4827,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5996,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z7087,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3795,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1127,(R Z5313 u20 20),Z1127,Z1127⟩,⟨(R Z1975 u98 98),(R Z6354 u88 88),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u120 Z2869 120),(R (R Z7672 u88 88) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,⟨Z1343,Z5508,Z1343,Z1343⟩,⟨Z2217,Z6590,Z2217,Z2217⟩,(R u124 Z3092 124)⟩,⟨⟨(R u15 Z530 15),Z4618,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1484 93),Z5720,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z6853,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3373⟩,⟨⟨Z930,Z4853,Z930,Z930⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6030,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2591 49),Z7158,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28901 ok28901)
