import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s32562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (node (lf 1351817) (lf 9297969747952281223198) (lf 1351817) (lf 1351817)) (node (lf 110514274869385) (lf 1062950677531951160) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016101) (lf 7305649325995941199894) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731907719) (lf 3514795) (lf 9731907719) (lf 9731907719)) (node (lf 1974417) (lf 9298059832039456702516) (lf 1974417) (lf 1974417)) (node (lf 132506252353737) (lf 8707502788712033533960) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 1153022670682914852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940559) (lf 9150296708473952649232) (lf 14026940559) (lf 14026940559)) (node (lf 12416639157) (lf 138554572243056) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248956272724) (lf 1153003977374351372) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9298276040563618382004) (lf 9076734934150581715000) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1515657) (lf 117659421818926) (lf 1515657) (lf 1515657)) (node (lf 1441187619047702584) (lf 1130493676355878932) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 7674593210272011567118) (lf 1990887) (lf 1990887)) (node (lf 141304224522429) (lf 1153052362060709992) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483101701) (lf 3408175) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 138549069316126) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 1130517868967493702) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1153012774138593302) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3342703) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 109963377180726) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820741) (lf 7305658325498614562824) (lf 6241820741) (lf 6241820741)) (node (lf 132507057856721) (lf 9003056033251550101540) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 7822239221555506102288) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 1130493675550572552) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1153022669072302092) (lf 1728715) (lf 1728715)) (node (lf 136905775308983) (lf 8560181070686570725444) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12819095695) (lf 116560447045686) (lf 12819095695) (lf 12819095695)) (node (lf 117111747322053) (lf 1130504671606538262) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1153029266276384782) (lf 15638241477) (lf 15638241477)) (lf 141303956250849))) (node (node (node (lf 13221666949) (lf 3473729) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 7822284272944942678060) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323589) (lf 140754334384208) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091621) (lf 8707754997987748134934) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339772796967) (lf 131954281152576) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 8707754990291166740488) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 1153029267886997542) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 131951059927056) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 140754333794312) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1153051256375050252) (lf 14832804045) (lf 14832804045)) (node (lf 8121131113) (lf 1153055658179723332) (lf 8121131113) (lf 8121131113))) (node (node (lf 1315106070263537668) (lf 136352864600136) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1468229558448218118) (lf 1130511269615927332) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7986798663) (lf 9076870019049658892302) (lf 7986798663) (lf 7986798663)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 3539277) (lf 13355786375) (lf 13355786375)) (node (lf 16040583343) (lf 8855355985369596788782) (lf 16040583343) (lf 16040583343)) (node (lf 44535388905489) (lf 140754334613612) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 1153051257046138902) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 95667175669776) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 9298122893429356281928) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 1153052355618258952) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641320661) (lf 1153052357631524902) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100615985488019) (lf 95669054717996) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592303) (lf 140754333827084) (lf 4362592303) (lf 4362592303)) (node (lf 6510321745) (lf 8559964868217642598414) (lf 6510321745) (lf 6510321745)) (node (lf 1153058410315284664) (lf 1153055658313941062) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15503581351) (lf 131955757547606) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 1130512369261789222) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 7674728321559367811092) (lf 66528037642313) (lf 66528037642313)) (lf 3457297)))) (node (node (node (node (lf 155659) (lf 3326245) (lf 155659) (lf 155659)) (node (lf 15637717129) (lf 7527136360068471586846) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035269) (lf 1130538758749208632) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 8781388851895389683734) (lf 16175145161) (lf 16175145161))) (node (node (lf 1122437) (lf 3228003) (lf 1122437) (lf 1122437)) (node (lf 3557187603) (lf 9298077846437966217268) (lf 3557187603) (lf 3557187603)) (node (lf 1080987069898653840) (lf 8707529810309797806088) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1657386792662138960) (lf 1153029267752779812) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14026940557) (lf 94567664025616) (lf 14026940557) (lf 14026940557)) (node (lf 1515703) (lf 9150666041026793046100) (lf 1515703) (lf 1515703)) (node (lf 778333) (lf 7305649320498383061004) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 9003056044246666379320) (lf 2023543) (lf 2023543))) (node (node (lf 221203) (lf 105565196386356) (lf 221203) (lf 221203)) (node (lf 175926223011896) (lf 1130512368053829652) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 9076545759876487626766) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513899808129212) (lf 9003083094431732973676) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 8855401012569777553438) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1130534361642156102) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 8560117995003019984918) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217674763) (lf 3482023) (lf 42334217674763) (lf 42334217674763)) (node (lf 134702322573461) (lf 9298059833138968330294) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 7231952413996934955016) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314385) (lf 1153052357497307172) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243022085866012676) (lf 9150404794865009737744) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 2056381) (lf 1130511267736879112) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 7674737324360576057356) (lf 1663131) (lf 1663131)) (node (lf 1117028513516142774) (lf 8707800059272789360708) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1302673) (lf 109964048269376) (lf 1302673) (lf 1302673)) (node (lf 117111478853765) (lf 1130517865746268182) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 8781541969884674048014) (lf 15906676901) (lf 15906676901)) (lf 1157563659344281792))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 9298059827641410191404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 1130537662458789992) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 1153030366324899862) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 17043571204107) (lf 3441021) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424767508519) (lf 9298276011418640646208) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667591) (lf 8560226073697495678984) (lf 7986667591) (lf 7986667591)) (node (lf 2007157) (lf 8781541983078813581350) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044239291965458) (lf 9298113855443775946768) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4094074925) (lf 1130494775330652172) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 6051198666989325418510) (lf 1826911) (lf 1826911)) (node (lf 141303956300021) (lf 8781587036667273412678) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15369412773) (lf 131955086458956) (lf 15369412773) (lf 15369412773)) (node (lf 126458200129735) (lf 1130517866685792292) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577798375) (lf 7674521155976508391444) (lf 16577798375) (lf 16577798375)) (lf 3178761))) (node (node (node (lf 11208417415) (lf 3178841) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 140753864188020) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 1153056754604359702) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 44531361898505) (lf 109960827043856) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076626847213796245654) (lf 131955086458956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 6789041407241773760524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 8560172056890246201400) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782210711) (lf 109962706092076) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 1130493675953225742) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 1153003977508569102) (lf 15101305041) (lf 15101305041)) (node (lf 2072827) (lf 9003056057440805912656) (lf 2072827) (lf 2072827))) (node (node (lf 127005875364007) (lf 138555109113976) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416069) (lf 1062940781927301158) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757368004680) (lf 8560181044298291658772) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195157)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 15637880969) (lf 112160789856286) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476249747652) (lf 1130517868833275972) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 7231871356900223533078) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 3228009) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 9150539922645040398388) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 7674521149379438624776) (lf 16309199059) (lf 16309199059)) (node (lf 16175194349) (lf 9076689887159191650340) (lf 16175194349) (lf 16175194349))) (node (node (lf 1712273) (lf 9297942718657935556624) (lf 1712273) (lf 1712273)) (node (lf 16711622837) (lf 137997836312584) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 9076536751577721241612) (lf 1810643) (lf 1810643)) (node (lf 7986896951) (lf 9076861034940148318264) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269899) (lf 116560312827956) (lf 1269899) (lf 1269899)) (node (lf 17248559289) (lf 1130533258775068692) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 8560117990604973473806) (lf 7852630117) (lf 7852630117)) (node (lf 210014640652350) (lf 1153055660998295662) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 7084360466799689891884) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458639373) (lf 140754334302278) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792233005) (lf 7674728322658879438870) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702859460757) (lf 9150548930943806783542) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206597) (lf 7305793433487435923464) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445818464107210014928) (lf 7674674288259443916838) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147925139) (lf 9150449830861283524624) (lf 12147925139) (lf 12147925139)) (node (lf 2056383) (lf 1044920334828765192) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 8707800028486463782924) (lf 6510321741) (lf 6510321741)) (node (lf 1112522164304265398) (lf 1153035866970128452) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1581201) (lf 131954281152576) (lf 1581201) (lf 1581201)) (node (lf 1026937276964864197) (lf 1130534358420930582) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892455) (lf 8707800029585975410702) (lf 1892455) (lf 1892455)) (lf 9482761497348356702400))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 34637770711055) (lf 8855392013067104190508) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 1071986464089030764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 9002947939163911618582) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961448974183116652550) (lf 3359103) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855638) (lf 9150503904843137646664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 9076734907762302648328) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305913909) (lf 8707800042780114944038) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 98966650126366) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 936833944040112140) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 7674512145478718750734) (lf 778327) (lf 778327)) (node (lf 141303956299961) (lf 8781695123058330501190) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1368103) (lf 1753174) (lf 1368103) (lf 1368103)) (node (lf 126458200121478) (lf 1130534359360454692) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040911047) (lf 6789140490831622602772) (lf 16040911047) (lf 16040911047)) (lf 3293449))) (node (node (node (lf 40133315338247) (lf 3359067) (lf 40133315338247) (lf 40133315338247)) (node (lf 1433745) (lf 105565196386356) (lf 1433745) (lf 1433745)) (node (lf 12396716473473078755400) (lf 6789032397843495747592) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1080995317913796782) (lf 7674593222366639472676) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1225023080250834952) (lf 117657408552976) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 35737953558581) (lf 9298113888429124780108) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272585) (lf 9002650696090946486284) (lf 6510272585) (lf 6510272585)) (node (lf 136905641205973) (lf 7674737348549831868472) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10134659209) (lf 131952938975276) (lf 10134659209) (lf 10134659209)) (node (lf 516127) (lf 1130512367651176462) (lf 516127) (lf 516127)) (node (lf 843877) (lf 7305649321597894688782) (lf 843877) (lf 843877)) (node (lf 1711436585663037500) (lf 9076861048134287851600) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 15637733541) (lf 9297933719155262193694) (lf 15637733541) (lf 15637733541)) (node (lf 4899512329) (lf 1130538757541249062) (lf 4899512329) (lf 4899512329)) (node (lf 132506789404873) (lf 1153035863748902932) (lf 132506789404873) (lf 132506789404873)) (lf 3277079)))) (node (node (node (node (lf 80273610948740) (lf 3391789) (lf 80273610948740) (lf 80273610948740)) (node (lf 11745468587) (lf 9298077834343338311710) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747592) (lf 1130533261996294212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726059) (lf 8707610882799672016918) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3195245) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 9298276004821570879540) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771796639890) (lf 8707601867903835865096) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419363537) (lf 8781587017975575740452) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 82814444134824463330082835) (lf 9150395787665754980368) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2039993) (lf 698136016694919176) (lf 2039993) (lf 2039993)) (node (lf 1827027) (lf 7674674273965792755724) (lf 1827027) (lf 1827027)) (node (lf 136905775538391) (lf 9076897063737167347768) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551960982613777399830) (lf 105565330604086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953868503918762827780) (lf 140754333892628) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852564517) (lf 7674728318260832927758) (lf 7852564517) (lf 7852564517)) (lf 141304224751841))) (node (node (node (lf 10000375941) (lf 3506491) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 7822239236948668891180) (lf 11611234445) (lf 11611234445)) (node (lf 130306155323595) (lf 1130533262801600592) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873069) (lf 9002893895968383074326) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835717) (lf 3277175) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 9150485886046581620800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 9002893888271801679880) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896947) (lf 8560172046994641551398) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295408773) (lf 9150485859658302554128) (lf 14295408773) (lf 14295408773)) (node (lf 1400987) (lf 1130534357481406472) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 9003056020057410568204) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393785) (lf 9003074065242245660740) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1351717) (lf 1638472) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 140747891458070) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274535) (lf 1153035863346249742) (lf 7047274535) (lf 7047274535)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 3227975) (lf 4765048839) (lf 4765048839)) (node (lf 11745452175) (lf 105564793733166) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898083468) (lf 1108015258624950299) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 9076843001849941131286) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 711647915559436422) (lf 3506559) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802102669479) (lf 136352864600136) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 8781713103371979554824) (lf 122609976533143) (lf 122609976533143)) (node (lf 112434676557187077582258228) (lf 1153035864956862502) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429708439) (lf 116558836432926) (lf 14429708439) (lf 14429708439)) (node (lf 16980091053) (lf 1130533258238197772) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 6789077437138304417806) (lf 15101321375) (lf 15101321375)) (node (lf 136905641238713) (lf 9076861042636729712710) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1324114368627269638) (lf 2064508) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729259987013) (lf 140754334023716) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 7674674278363839266836) (lf 15503777959) (lf 15503777959)) (lf 3162383))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417361) (lf 7896107282434980642868) (lf 1417361) (lf 1417361)) (node (lf 123709085556937) (lf 8707493781512778776584) (lf 123709085556937) (lf 123709085556937)) (node (lf 131407344877742) (lf 7231952429390097743908) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9731956873) (lf 6641539514444890226704) (lf 9731956873) (lf 9731956873)) (node (lf 1405158271937331252) (lf 131955623329876) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8120967253) (lf 8559955859918876213260) (lf 8120967253) (lf 8120967253)) (node (lf 139104664461493) (lf 8560226100085774745656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416376969) (lf 100067235512366) (lf 12416376969) (lf 12416376969)) (node (lf 12819226783) (lf 1130538755930636302) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 9076536752677232869390) (lf 1892581) (lf 1892581)) (node (lf 141304224719085) (lf 9003074085033454960744) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416508041) (lf 9297942726354516951070) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 1130512370469748792) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 1153055654958497812) (lf 15638257865) (lf 15638257865)) (lf 3473695))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 90117) (lf 90117)) (node (lf 1908901) (lf 7822239229252087496734) (lf 1908901) (lf 1908901)) (node (lf 128107132035271) (lf 1130533261190987832) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 7674584207470803320854) (lf 15638241481) (lf 15638241481))) (node (node (lf 1122439) (lf 3539297) (lf 1122439) (lf 1122439)) (node (lf 1080969475363537040) (lf 112162266251316) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 132506252353681) (lf 9002650693891923230728) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 7305793448880598712356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731940489) (lf 9297870661063897497616) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 138555109113976) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248285167688) (lf 6125057699778824273932) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9150688575524852891828) (lf 1153035866164822072) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 101165137297544) (lf 131953073193006) (lf 101165137297544) (lf 101165137297544)) (node (lf 1441187619047702584) (lf 1130494775867523092) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 8560036925811680657422) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131228) (lf 9076897090125446414440) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 4630585349) (lf 4630585349)) (node (lf 15771984011) (lf 8855392005370522796062) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 1130531063107223622) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 7231952421693516349462) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3375473) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 7896107283534492270646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433477) (lf 7674593206973476683784) (lf 7852433477) (lf 7852433477)) (node (lf 16175177961) (lf 9076843009546522525732) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161207443) (lf 7896026197850478526480) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 1130494775062216712) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 7305793435686459179020) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 9002902928456405270596) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14966579343) (lf 131953610063926) (lf 14966579343) (lf 14966579343)) (node (lf 125907840344261) (lf 1130511268676403222) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 7674737325460087685134) (lf 15638241445) (lf 15638241445)) (lf 141303956250817))) (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 15906349229) (lf 7896071249239915102252) (lf 15906349229) (lf 15906349229)) (node (lf 114912724033677) (lf 1062977065811017832) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 8781541974282720559126) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638441930791) (lf 136352327729216) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653250196) (lf 9002902895471056437256) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880243) (lf 7674737338654227218470) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 136349106503696) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 698136016963354636) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 9003083041655174840332) (lf 16980353237) (lf 16980353237)) (node (lf 66528306077753) (lf 1153056757691367492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12148121765) (lf 138551887888456) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504451858438) (lf 891802896575283236) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986798631) (lf 1153052356020912142) (lf 7986798631) (lf 7986798631)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3178833) (lf 10134610055) (lf 10134610055)) (node (lf 16040452239) (lf 116559910174766) (lf 16040452239) (lf 16040452239)) (node (lf 62128917192781) (lf 1130538762373087342) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 1153052356557783062) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 98965710602256) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 9298239987019668127816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 1153055654153191432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641320629) (lf 1153055656166457382) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118208171532435) (lf 98967589650476) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 1130484879860072462) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 8707538820807587446798) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1121531563521933496) (lf 1153056757825585222) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282290311) (lf 131956428636256) (lf 12282290311) (lf 12282290311)) (node (lf 7047028807) (lf 936839992360697894) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487820872) (lf 8560172037099036901396) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490065)))) (node (node (node (node (lf 1161938600137375748) (lf 3162407) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1515657) (lf 105563719991326) (lf 1515657) (lf 1515657)) (node (lf 114912455598217) (lf 140749837656120) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016073) (lf 9076536757075279380502) (lf 16712016073) (lf 16712016073))) (node (node (lf 13490004101) (lf 3342691) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 136351522422836) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898621072) (lf 1153002877594271752) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1657386792527921232) (lf 7674737337554715590692) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1187977) (lf 6641611572038928285712) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 9298239993616737894484) (lf 16711622839) (lf 16711622839)) (node (lf 778315) (lf 7674584201973245181964) (lf 778315) (lf 778315)) (node (lf 8121147479) (lf 9076843020541638803512) (lf 8121147479) (lf 8121147479))) (node (node (lf 221195) (lf 109963242962996) (lf 221195) (lf 221195)) (node (lf 1581245) (lf 1130517865612050452) (lf 1581245) (lf 1581245)) (node (lf 7852597349) (lf 7231952417295469838350) (lf 7852597349) (lf 7852597349)) (node (lf 9335178535360133824700) (lf 9076870070726705397868) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 9298122870339612098590) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 1130537660177088582) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 9076626829067826954262) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217707533) (lf 3539313) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025301) (lf 8855355989767643299894) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 7674674271766769500168) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248952553) (lf 1153055656032239652) (lf 17248952553) (lf 17248952553))) (node (node (lf 1243039678052057092) (lf 7379562399781945344016) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564851) (lf 1130512367248523272) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 8560181039900245147660) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1117028513516011702) (lf 8781587035567761784900) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1581215) (lf 112163071557696) (lf 1581215) (lf 1581215)) (node (lf 125907571875973) (lf 1130531059885998102) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 9076689875064563744782) (lf 16443547845) (lf 16443547845)) (lf 1157563659344150720))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 1130538761970434152) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 8560226081394077073430) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 25840603766799) (lf 3473789) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508503) (lf 7822338331533634011208) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839052823) (lf 8707800026287440527368) (lf 5839052823) (lf 5839052823)) (node (lf 68727329415253) (lf 9076689888258703278118) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10256777044238822162438) (lf 9298275985030361579536) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107765) (lf 1130504670935449612) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 6124985643284297842702) (lf 6510338135) (lf 6510338135)) (node (lf 136905775554793) (lf 9002947965552190685254) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517413499013) (lf 136353133035596) (lf 99517413499013) (lf 99517413499013)) (node (lf 117661167575174) (lf 1130531060825522212) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638257863) (lf 8559964871516177481748) (lf 15638257863) (lf 15638257863)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3211609) (lf 13355901063) (lf 13355901063)) (node (lf 1433773) (lf 7379517383576880857140) (lf 1433773) (lf 1433773)) (node (lf 53331750363153) (lf 140754334679156) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090799) (lf 6789149506826970382372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361882121) (lf 112159850332176) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 136353133035596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 7231763265011608305676) (lf 6510272597) (lf 6510272597)) (node (lf 139104933028069) (lf 8707746009480191049784) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118209782145159) (lf 112161729380396) (lf 118209782145159) (lf 118209782145159)) (node (lf 516151) (lf 747682759824424974) (lf 516151) (lf 516151)) (node (lf 17248821469) (lf 6125057700878335901710) (lf 17248821469) (lf 17248821469)) (node (lf 2056435) (lf 9076843033735778336848) (lf 2056435) (lf 2056435))) (node (node (lf 1035927981531652230) (lf 7527046288075924013086) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874309) (lf 1130533259983028262) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 1153030366190682132) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3277077)))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 1138823) (lf 1138823)) (node (lf 1044936279761125512) (lf 7822338308443889827870) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 936859236700815496) (lf 1044942876092203076) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960491) (lf 7305658333195195957270) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739467) (lf 3260777) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 9150593965840568942644) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 8707538817509052563464) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 1153030367264423972) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1204243) (lf 7084360451406527102992) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 138004682096667) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 1153011673955860492) (lf 1810635) (lf 1810635)) (node (lf 7986798679) (lf 1153051259327840312) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (node (lf 2105537) (lf 1130534358286712852) (lf 2105537) (lf 2105537)) (node (lf 7315693637) (lf 9076626824669780443150) (lf 7315693637) (lf 7315693637)) (node (lf 210014640521278) (lf 1153056760912593012) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 10000343173) (lf 3309881) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059428) (lf 7379508371979579588652) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 1044949473161969744) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 8560172038198548529174) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121270128132100) (lf 3342709) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322458773) (lf 9298276005921082507318) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 7674728314962298044424) (lf 121510330671253) (lf 121510330671253)) (node (lf 1990771) (lf 1153022670817132582) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 109960827043856) (lf 14295408787) (lf 14295408787)) (node (lf 1466539) (lf 1130531058946473992) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 9002947933666353479692) (lf 8389402717) (lf 8389402717)) (node (lf 2039929) (lf 8707908145663846449220) (lf 2039929) (lf 2039929))) (node (node (lf 1843345) (lf 136352327729216) (lf 1843345) (lf 1843345)) (node (lf 954875284611965060) (lf 1130537656955863062) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449944167) (lf 8781587005880947834894) (lf 7449944167) (lf 7449944167)) (lf 3162371))) (node (node (node (lf 4764852231) (lf 3342661) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 7379508373079091216430) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 1130534364192292972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 9076734915458884042774) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 3383707) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730988573316399126) (lf 117661166649416) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 1153035862943596552) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329300533) (lf 8781587019075087368230) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14429642899) (lf 105563719991326) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 1044920335097200652) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 8559955861018387841038) (lf 6376054815) (lf 6376054815)) (node (lf 136905775456441) (lf 9003056051943247773766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 56628540203047) (lf 1835104) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 1130537657895387172) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 7305649324896429572116) (lf 16040911015) (lf 16040911015)) (lf 3326217))) (node (node (node (lf 40133315338245) (lf 3391835) (lf 40133315338245) (lf 40133315338245)) (node (lf 1974447) (lf 7822284277342989189172) (lf 1974447) (lf 1974447)) (node (lf 12396644407632368042000) (lf 7305541231908302716936) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1080995317913796782) (lf 8560036937906308562980) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724190736521) (lf 131951059927056) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136309) (lf 8855401037858544992332) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967255) (lf 5534689831825006821388) (lf 8120967255) (lf 8120967255)) (node (lf 136905641205941) (lf 8560181064089500958776) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416376981) (lf 136350985551916) (lf 12416376981) (lf 12416376981)) (node (lf 12953575607) (lf 936833944174329870) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 7674584203072756809742) (lf 942181) (lf 942181)) (node (lf 1711436585662906428) (lf 1153052360450097232) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1515687) (lf 6641611579735509680158) (lf 1515687) (lf 1515687)) (node (lf 57729259970569) (lf 140748629696550) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 8707908119275567382548) (lf 16175145191) (lf 16175145191)) (lf 3326231)))) (node (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 116558836432926) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 1130538759554515012) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 8781397859094644441110) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 3244397) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 7379562420672666271798) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 9002749773083725561864) (lf 1744981) (lf 1744981)) (node (lf 17248952559) (lf 9002947946860493013028) (lf 17248952559) (lf 17248952559))) (node (node (lf 10134659219) (lf 9297969740255699828752) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 1130481580922486792) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 8560117989505461846028) (lf 1827019) (lf 1827019)) (node (lf 136905775538359) (lf 1153055657374416952) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10551960982613777399822) (lf 109963377180726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940561512800755716) (lf 1130493676490096662) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6778560549) (lf 8560172033800502018062) (lf 6778560549) (lf 6778560549)) (lf 141304224751809))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 8855256905078282829868) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 1130534362313244752) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 1153029266813255702) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774698310208405636) (lf 3342711) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002839869819446395028) (lf 112163071557696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 1153029265873731592) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 8707745999584586399782) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670933) (lf 112159850332176) (lf 14295670933) (lf 14295670933)) (node (lf 2056363) (lf 1130537656016338952) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1153049057351761932) (lf 15101305045) (lf 15101305045)) (node (lf 8121147497) (lf 9076861041537218084932) (lf 8121147497) (lf 8121147497))) (node (node (lf 1315079681447600132) (lf 116561655005256) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1630279) (lf 140754333909014) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1153049057485979662) (lf 7986864231) (lf 7986864231)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 3260743) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 7527172397661583638574) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 1108015261108060268) (lf 1712209) (lf 1712209)) (node (lf 9298240007368015970476) (lf 1153049058022850582) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783705509597364358) (lf 3539327) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669463) (lf 138551887888456) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 9003074032256896827400) (lf 135804653068439) (lf 135804653068439)) (node (lf 112434528969722038816768052) (lf 8707908129171172032550) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 131951999451166) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898681516) (lf 1130537656284774412) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14967038111) (lf 7231799294908138962958) (lf 14967038111) (lf 14967038111)) (node (lf 141303956185273) (lf 1153051260267364422) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1324114369164140550) (lf 131955623329876) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 40136939708425) (lf 1130504672680280102) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 9002839851673342902292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244303))) (node (node (node (lf 1188989884648439812) (lf 3375457) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1974445) (lf 8265042163909842763828) (lf 1974445) (lf 1974445)) (node (lf 132505178579145) (lf 1152998479547695112) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 7305739405685070168100) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 6715326490739862650896) (lf 9731956873) (lf 9731956873)) (node (lf 1405189058262908980) (lf 136353669906516) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8120868937) (lf 9076464693983683182604) (lf 8120868937) (lf 8120868937)) (node (lf 139104664330421) (lf 8707800052675719594040) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220745) (lf 109962840309806) (lf 1220745) (lf 1220745)) (node (lf 864796144030826654) (lf 140747891392526) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 6789149494732342476814) (lf 1925349) (lf 1925349)) (node (lf 141304224719037) (lf 9076861061328427384936) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15637880999) (lf 7527082316872943042590) (lf 15637880999) (lf 15637880999)) (node (lf 7047028745) (lf 936849882931986459) (lf 7047028745) (lf 7047028745)) (node (lf 136905372803301) (lf 6125057705276382412822) (lf 136905372803301) (lf 136905372803301)) (lf 3490079))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 155653) (lf 155653)) (node (lf 12416491657) (lf 9297978755151535980574) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 1130534360702631992) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 8560027923010472411158) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13490004103) (lf 3162467) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 7822338320538517733428) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 1152999579059339272) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1657386792662171752) (lf 7674728330355460833316) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187981) (lf 6715389541134645952528) (lf 1187981) (lf 1187981)) (node (lf 136901614297269) (lf 9150593983432754987092) (lf 136901614297269) (lf 136901614297269)) (node (lf 1549304248956272712) (lf 6789140486433576091660) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9298262528114529304756) (lf 8707908139066776682552) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269787) (lf 138550143057966) (lf 1269787) (lf 1269787)) (node (lf 175926223028284) (lf 1130504671472320532) (lf 175926223028284) (lf 175926223028284)) (node (lf 133056612319460) (lf 8707610878401625505806) (lf 133056612319460) (lf 133056612319460)) (node (lf 9445872513900345131196) (lf 1153055660595642472) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438154) (lf 9150539910550412492830) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128656552321162) (lf 1062958374113345606) (lf 128656552321162) (lf 128656552321162)) (node (lf 68726792478797) (lf 7305739397988488773654) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 8855337975369133785142) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704818709) (lf 8707610875103090622472) (lf 5704818709) (lf 5704818709)) (node (lf 17248952557) (lf 1153049058962374692) (lf 17248952557) (lf 17248952557))) (node (node (lf 7748434236364146507923) (lf 8264961079325340647440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 1130504670667014152) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 7674728317161321299980) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 1153030369411907652) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 122606218043535) (lf 136351656640566) (lf 122606218043535) (lf 122606218043535)) (node (lf 112713432342661) (lf 1130512368188047382) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 8560181040999756775438) (lf 16443613413) (lf 16443613413)) (lf 141303419248833))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 7822320301741961707564) (lf 15906218125) (lf 15906218125)) (node (lf 130306960662733) (lf 1130533264412213352) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823917) (lf 9002902903167637831702) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891648401540) (lf 3391869) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638441930775) (lf 9150539929242110165056) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 9076689871766028861448) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 8560181054193896308774) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256632915856606773254) (lf 138548129792016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 1130484879725854732) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1153052355886694412) (lf 16980353229) (lf 16980353229)) (node (lf 8121131065) (lf 8560226107782356140102) (lf 8121131065) (lf 8121131065))) (node (node (lf 15369347237) (lf 1671244) (lf 15369347237) (lf 15369347237)) (node (lf 127008023060679) (lf 1130512369127571492) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 6051207677487115059220) (lf 6912794663) (lf 6912794663)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3211601) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 131953073193006) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 140754334629998) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449960495) (lf 9076897045045469675542) (lf 7449960495) (lf 7449960495))) (node (node (lf 9346855575561) (lf 100065222246416) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 9298276015816687157320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 1153056753664835592) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664576213) (lf 7305793459875714990136) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (node (lf 532543) (lf 1130485979371716622) (lf 532543) (lf 532543)) (node (lf 15101321425) (lf 8781325797102559870990) (lf 15101321425) (lf 15101321425)) (node (lf 1153058410315186360) (lf 8707908152260916215888) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15503646887) (lf 136355548954736) (lf 15503646887) (lf 15503646887)) (node (lf 4899528713) (lf 1130517866820010022) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860044900) (lf 1153029266679037972) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3358995)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 1908921) (lf 7896107270340352737310) (lf 1908921) (lf 1908921)) (node (lf 128106595131529) (lf 140754334187576) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 1153011674626949142) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187977) (lf 3178857) (lf 1187977) (lf 1187977)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 6124994647185017716744) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107241) (lf 8560181053094384680996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026940553) (lf 7822203192758487072784) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 9298276029010826690656) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955020955674) (lf 8560027917512914272268) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8121147447) (lf 1153049060304551992) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302683) (lf 112162266251316) (lf 1302683) (lf 1302683)) (node (lf 1581241) (lf 1130531059751780372) (lf 1581241) (lf 1581241)) (node (lf 7047258181) (lf 7305739393590442262542) (lf 7047258181) (lf 7047258181)) (node (lf 7986864191) (lf 9076897092324469669996) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 9298239963929923944478) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1130538759688732742) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1153022669743390742) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887652990688889487364) (lf 3195253) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915996881045) (lf 131953610063926) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 9076626821371245559816) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175145169) (lf 7231952430489609371686) (lf 16175145169) (lf 16175145169))) (node (node (lf 10182981059645083369476) (lf 105562780467216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564843) (lf 936833943771676680) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1153030365653811212) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 9002947964452679057476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1843359) (lf 1572928) (lf 1843359) (lf 1843359)) (node (lf 125908377247941) (lf 1062934734277804054) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1153030365788028942) (lf 16443547813) (lf 16443547813)) (lf 1157563658807279808))) (node (node (node (lf 4764803079) (lf 3227973) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 131952938975276) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 140753058881640) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 8707800033984021921814) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603750411) (lf 3506557) (lf 25840603750411) (lf 25840603750411)) (node (lf 65425170161703) (lf 7896125307828606435400) (lf 65425170161703) (lf 65425170161703)) (node (lf 7986667543) (lf 8781587002582412951560) (lf 7986667543) (lf 7986667543)) (node (lf 68727597867093) (lf 1153030367398641702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10256777044239291965446) (lf 94568603549726) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107757) (lf 891797947766325260) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 7231790287708884205582) (lf 794719) (lf 794719)) (node (lf 136905775554745) (lf 9076734941847163109446) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125906229502117) (lf 138552156323916) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457260597382) (lf 1062939682415673380) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638257831) (lf 1153003977911222292) (lf 15638257831) (lf 15638257831)) (lf 3227913))) (node (node (node (lf 13356032135) (lf 3277145) (lf 13356032135) (lf 13356032135)) (node (lf 16174669997) (lf 9150404814656219037748) (lf 16174669997) (lf 16174669997)) (node (lf 62127843385361) (lf 140754334695542) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058031) (lf 7231871364596804927524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1224988445433233416) (lf 1179664) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 138552156323916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167561) (lf 8559928838321111941132) (lf 5839167561) (lf 5839167561)) (node (lf 139104933028053) (lf 9002893914660080746552) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7896026205551422750854) (lf 1409068) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228243487) (lf 1130494775464869902) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 6789140487533087719438) (lf 17248821457) (lf 17248821457)) (node (lf 2056427) (lf 1153049061915164752) (lf 2056427) (lf 2056427))) (node (node (lf 1368229) (lf 7822194193255813709854) (lf 1368229) (lf 1368229)) (node (lf 44535120437257) (lf 1130534359494672422) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860028488) (lf 8560226080294565445652) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3293461)))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 8855355976573503766558) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 1130531062973005892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 7674593214670058078230) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177462849682) (lf 9298167918430513791028) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16309215443) (lf 1153003977105915912) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074449) (lf 8560226089090658467876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 98965710602256) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 698134917183275016) (lf 16711688377) (lf 16711688377)) (node (lf 2056413) (lf 1153012773467504652) (lf 2056413) (lf 2056413)) (node (lf 7986667575) (lf 9003083065844430651448) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636696838159) (lf 136351522422836) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 1130537656821645332) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1153022669206519822) (lf 7315693605) (lf 7315693605)) (lf 210014103650366))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059404) (lf 98967589650476) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 1130531063778312272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 8707745990788493377558) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835723) (lf 3162487) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936804533563976614036) (lf 109964048269376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 8560172030501967134728) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986913395) (lf 7305793449980110340134) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283283) (lf 7822320286348798918672) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 1062934733338279944) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 9076734909961325903884) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393833) (lf 9003056050843736145988) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1843393) (lf 138551351017536) (lf 1843393) (lf 1843393)) (node (lf 1026932878649892996) (lf 1130538756467507222) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986815079) (lf 9002947934765865107470) (lf 7986815079) (lf 7986815079)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3162439) (lf 2617434119) (lf 2617434119)) (node (lf 11142112669538808283150) (lf 7896026214343152943150) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132620) (lf 1099008061853302892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 1153035863883120662) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911367) (lf 3408255) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669491) (lf 123158724870216) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 8707908112678497615880) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 9002947947960004640806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546503) (lf 112160789856286) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 1130531059214909452) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 6051207674188580175886) (lf 778271) (lf 778271)) (node (lf 141303956283625) (lf 9076843028238220197958) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1324087980348203014) (lf 1966192) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 44535120453701) (lf 1130538757407031332) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 7674584206371291693076) (lf 16577781959) (lf 16577781959)) (lf 3195149))) (node (node (node (lf 1188959098322862084) (lf 3490139) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174817455) (lf 9150449850652492824628) (lf 16174817455) (lf 16174817455)) (node (lf 12396716465226405969936) (lf 7674476113383164837896) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 131957436268718) (lf 9076545771971115532324) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9731956877) (lf 136349106503696) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 9150666036628746534988) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120885321) (lf 7231790286609372577804) (lf 8120885321) (lf 8120885321)) (node (lf 136905641074869) (lf 9076689898154307928120) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1237129) (lf 138550008840236) (lf 1237129) (lf 1237129)) (node (lf 12819292335) (lf 1130531059349127182) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 8560027918612425900046) (lf 942183) (lf 942183)) (node (lf 1711436585126035516) (lf 1153055658985029712) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1368201) (lf 7379481342685233922078) (lf 1368201) (lf 1368201)) (node (lf 7047094345) (lf 140754334040102) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 1153049057888632852) (lf 136904835915977) (lf 136904835915977)) (lf 3359007)))) (node (node (node (node (lf 872488965) (lf 3522861) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 131951999451166) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 140750642962500) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 9002758787979561713686) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3211631) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 8855301946572114755638) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933445) (lf 1153011673687425032) (lf 5704933445) (lf 5704933445)) (node (lf 16175194321) (lf 9076734923155465437220) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013707411) (lf 7379517363785671557136) (lf 12013707411) (lf 12013707411)) (node (lf 516139) (lf 1130484879457419272) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 8707691942095406694412) (lf 2056415) (lf 2056415)) (node (lf 136905775440087) (lf 1153056756886061112) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10671546511) (lf 112162400469046) (lf 10671546511) (lf 10671546511)) (node (lf 11953940565910847266820) (lf 747682760361295894) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15906709733) (lf 8781532962685419290638) (lf 15906709733) (lf 15906709733)) (lf 141304224686305))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 12684992677) (lf 9150404810258172526636) (lf 12684992677) (lf 12684992677)) (node (lf 112713566560397) (lf 1130538760359821392) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 7674737329858134196246) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918813498284261508) (lf 3449251) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424645268) (lf 9150503900445091135552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 7674737322161552801800) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 8781532975879558823974) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087049461892) (lf 9150503874056812068880) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056347) (lf 1130538755527983112) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 9003074034455920082956) (lf 15101305037) (lf 15101305037)) (node (lf 66528440295481) (lf 1153051260133146692) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1315106070263595045) (lf 117661166649416) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1468229559387750471) (lf 1130494776941264932) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7449927751) (lf 9076861011850404134926) (lf 7449927751) (lf 7449927751)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 109962840309806) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1130538762238869612) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 9003074039953478221846) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206245908618) (lf 86871082516496) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135801968418983) (lf 7896161336625625464904) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 9076861008551869251592) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187076642734132) (lf 1153049059096592422) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429642887) (lf 136350046027806) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 1130538755796418572) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7305586271203111387150) (lf 1843297) (lf 1843297)) (node (lf 1153058410315284712) (lf 1153052359779008582) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282355879) (lf 136353669906516) (lf 12282355879) (lf 12282355879)) (node (lf 5436416071) (lf 1130511269750145062) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1153022669609173012) (lf 1908841) (lf 1908841)) (lf 3375377))) (node (node (node (lf 1188989885118226438) (lf 3408225) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16174653585) (lf 8855337974269622157364) (lf 16174653585) (lf 16174653585)) (node (lf 114912724066449) (lf 6789041405042750504968) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 7674674287159932289060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187983) (lf 7379409277394614468624) (lf 1187983) (lf 1187983)) (node (lf 1405189058732695606) (lf 138552693194836) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8120967241) (lf 6051207673089068548108) (lf 8120967241) (lf 8120967241)) (node (lf 9298276040563618513108) (lf 8781587028970692018232) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1515669) (lf 112161863598126) (lf 1515669) (lf 1515669)) (node (lf 1581121) (lf 140754333843470) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 7231871352502177021966) (lf 1990885) (lf 1990885)) (node (lf 141304224653533) (lf 1153051262549065832) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15637733513) (lf 7822230222052832739358) (lf 15637733513) (lf 15637733513)) (node (lf 114912455614661) (lf 1130517868027969592) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145189) (lf 6789140491931134230550) (lf 16175145189) (lf 16175145189)) (lf 3522847))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 15637880997) (lf 7379562407478526738462) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 1130537659237564472) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712081641) (lf 8707601875600417259542) (lf 16712081641) (lf 16712081641))) (node (node (lf 13490004103) (lf 3195235) (lf 13490004103) (lf 13490004103)) (node (lf 3691421747) (lf 8855355988668131672116) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823225868432) (lf 7674512142180183867400) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1657386792662171728) (lf 8560172045895129923620) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14026940557) (lf 7527046280379342618640) (lf 14026940557) (lf 14026940557)) (node (lf 12953526455) (lf 9298167936022699835476) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248956256328) (lf 7231862344203410636812) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9298276040562678857908) (lf 8781695115361749106744) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 253979) (lf 100067638165556) (lf 253979) (lf 253979)) (node (lf 175926223028280) (lf 1130511268542185492) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 8781397854696597929998) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 1153056760107286632) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 9298113863140357341214) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1130533262130511942) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 7674674279463350894614) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 9150485880549023481910) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852433429) (lf 1153012773199069192) (lf 7852433429) (lf 7852433429)) (node (lf 16175177937) (lf 9076861023945032040484) (lf 16175177937) (lf 16175177937))) (node (node (lf 1220629) (lf 8855256889685120040976) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 882790748243132424) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 8560172032700990390284) (lf 2056395) (lf 2056395)) (node (lf 1117028513516142806) (lf 8560226106682844512324) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 8191210140077751713934) (lf 138550679928886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 936833944711200790) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 8707754993589701623822) (lf 15906676933) (lf 15906676933)) (lf 1157563659344281824))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 8855337969871575646252) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 1130534363923857512) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 9076689879462610255894) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 9298113881832055013440) (lf 31339772698647) (lf 31339772698647)) (node (lf 7986667603) (lf 1153030365385375752) (lf 7986667603) (lf 7986667603)) (node (lf 9224480056519836713138) (lf 8707755006783841157158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777031044682629126) (lf 9150539902853831098384) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389140541) (lf 1130493675819008012) (lf 8389140541) (lf 8389140541)) (node (lf 1135030266232471756) (lf 1153055654421626892) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8121032761) (lf 8707800060372300988486) (lf 8121032761) (lf 8121032761))) (node (node (lf 12148056197) (lf 116561923440716) (lf 12148056197) (lf 12148056197)) (node (lf 118210990497927) (lf 936838892849070116) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 6124994653782087483412) (lf 16040927463) (lf 16040927463)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3244369) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 136351119769646) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418129) (lf 1130538762775740532) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 1153055655092715542) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361898509) (lf 105562780467216) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 6051171644292049518604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664576181) (lf 7674728341350577111096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488007) (lf 105564659515436) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309039) (lf 738668406630473742) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 9076473702282449567758) (lf 17248821471) (lf 17248821471)) (node (lf 1153058410180968632) (lf 8781695128555888640080) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 100617059360903) (lf 138554572243056) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1130531060959739942) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 7674737328758622568468) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178773)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 1908873) (lf 9298059819944828796958) (lf 1908873) (lf 1908873)) (node (lf 128107132035209) (lf 1130512371275055172) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 6789149499130388987926) (lf 1925227) (lf 1925227))) (node (node (lf 1646729) (lf 3211625) (lf 1646729) (lf 1646729)) (node (lf 16308936883) (lf 8265096207105371308084) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 7305586267904576503816) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 8707755005684329529380) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14026940553) (lf 8855220860888101011472) (lf 14026940553) (lf 14026940553)) (node (lf 1515701) (lf 9298276037806919712880) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 8781388846397831544844) (lf 1827037) (lf 1827037)) (node (lf 7986896983) (lf 8781713129760258621496) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269907) (lf 1474612) (lf 1269907) (lf 1269907)) (node (lf 17248559289) (lf 1062934734143586324) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 7674674275065304383502) (lf 7047258149) (lf 7047258149)) (node (lf 7449862207) (lf 1153056760375722092) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 9298275992726942973982) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 140750777180230) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 7305793441184017317910) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9887797105876965343236) (lf 3228021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702859460773) (lf 136351656640566) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319253) (lf 1153022668803866632) (lf 134704470319253) (lf 134704470319253)) (node (lf 17248952529) (lf 7305739406784581795878) (lf 17248952529) (lf 17248952529))) (node (node (lf 1243039680132456452) (lf 7822284257551779889168) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1564827) (lf 1130517864806744072) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 8560226075896518934540) (lf 6510321749) (lf 6510321749)) (node (lf 1117028512710705334) (lf 9076734940747651481668) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15101075615) (lf 116561118134336) (lf 15101075615) (lf 15101075615)) (node (lf 117111747289221) (lf 1130533258909286422) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8560226076996030562318) (lf 15369543845) (lf 15369543845)) (lf 1157561459784024256))) (node (node (node (lf 1543626759) (lf 3260741) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810471) (lf 138550008840236) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132676) (lf 140754334580840) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 8781587010278994346006) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81604190059559036492267526) (lf 3539325) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424633159703) (lf 8855355999663247949896) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 9002947931467330224136) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 8560226090190170095654) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671546515) (lf 95668115193886) (lf 10671546515) (lf 10671546515)) (node (lf 12953559221) (lf 1130512367516958732) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 7305577264003856629774) (lf 6510338079) (lf 6510338079)) (node (lf 141303956300009) (lf 1153035867104346182) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1026919682631049348) (lf 1736788) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1035945575462789254) (lf 1130533259848810532) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577847527) (lf 6125057704176870785044) (lf 16577847527) (lf 16577847527)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3342681) (lf 1122313) (lf 1122313)) (node (lf 1581231) (lf 7379562419573154644020) (lf 1581231) (lf 1581231)) (node (lf 62128917192721) (lf 5460866824533992112136) (lf 62128917192721) (lf 62128917192721)) (node (lf 131957436268774) (lf 7305658340891777351716) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1225023080250851336) (lf 116557896908816) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1515577) (lf 8855392030659290234956) (lf 1515577) (lf 1515577)) (node (lf 8120885333) (lf 8781289767206029213708) (lf 8120885333) (lf 8120885333)) (node (lf 139104933028021) (lf 1153029269094957112) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237141) (lf 116559775957036) (lf 1237141) (lf 1237141)) (node (lf 516143) (lf 1130504671069667342) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 7231862345302922264590) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2072701) (lf 9003074071839315427408) (lf 2072701) (lf 2072701))) (node (node (lf 11208532105) (lf 8855211861385427648542) (lf 11208532105) (lf 11208532105)) (node (lf 7047028805) (lf 1130537658029604902) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 9002947938064399990804) (lf 136905372803303) (lf 136905372803303)) (lf 3162391)))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 1204363) (lf 1204363)) (node (lf 7181033515) (lf 9150503881753393463326) (lf 7181033515) (lf 7181033515)) (node (lf 1044945627757707400) (lf 1062957274601717828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 8560036930209727168534) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 3342697) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 9298239976024551850036) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7674584199774221926408) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 8707800041680603316260) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422740499) (lf 7822230214356251344912) (lf 3422740499) (lf 3422740499)) (node (lf 16711688377) (lf 1130480481410842632) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 7231952416195958210572) (lf 1810587) (lf 1810587)) (node (lf 113038991888536552793096246) (lf 1153052358839484472) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 52228882882575) (lf 138550545711156) (lf 52228882882575) (lf 52228882882575)) (node (lf 46734412161093) (lf 1130538756333289492) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 7305793436785970806798) (lf 7852564549) (lf 7852564549)) (lf 141304224751857))) (node (node (node (lf 13221568645) (lf 3391803) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 9297969755648862617644) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 1062963871671484496) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 8781532967083465801750) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759972) (lf 7822320312737077985344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 8707745983091911983112) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679251) (lf 7674728331454972461094) (lf 7852679251) (lf 7852679251))) (node (node (lf 12147925125) (lf 7896107262643771342864) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 1130533257969762312) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1153035863212032012) (lf 8389369941) (lf 8389369941)) (node (lf 8121147509) (lf 1153049061109858372) (lf 8121147509) (lf 8121147509))) (node (node (lf 123158188507280) (lf 112163608428616) (lf 123158188507280) (lf 123158188507280)) (node (lf 1026937276696404100) (lf 140747554906134) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047274567) (lf 9076734911060837531662) (lf 7047274567) (lf 7047274567)) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3211591) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 7379562416274619760686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 1130537662727225452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 8707908120375079010326) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6420178585566483398790) (lf 3441023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1153049057083326472) (lf 135804653068487) (lf 135804653068487)) (node (lf 112434676557187077582389300) (lf 9076734924254977064998) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282224791) (lf 1294366) (lf 12282224791) (lf 12282224791)) (node (lf 16980091061) (lf 1062934733606715404) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 6124994650483552600078) (lf 15101321431) (lf 15101321431)) (node (lf 141303956283577) (lf 1153049061244076102) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1324114369164197927) (lf 2031736) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 4899528773) (lf 140748495478820) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 7674593213570546450452) (lf 16577781927) (lf 16577781927)) (lf 3244301))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581229) (lf 9298023803242437673012) (lf 1581229) (lf 1581229)) (node (lf 101553901350691461164236816) (lf 8559919828922833928200) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 131957436235950) (lf 1153012775078117412) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9731956877) (lf 138548129792016) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023605) (lf 9298239989218691383372) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510256201) (lf 7674512144379207122956) (lf 6510256201) (lf 6510256201)) (node (lf 139104664461525) (lf 1153030368606601272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515671) (lf 98967723868206) (lf 1515671) (lf 1515671)) (node (lf 12819292319) (lf 1062934733740933134) (lf 12819292319) (lf 12819292319)) (node (lf 1594336947366314084) (lf 9002749776382260445198) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 14020088509751603462204) (lf 1153056758496673872) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1908903) (lf 95668115193886) (lf 1908903) (lf 1908903)) (node (lf 5436416009) (lf 1130511270958104632) (lf 5436416009) (lf 5436416009)) (node (lf 16712016103) (lf 9076861015148939018260) (lf 16712016103) (lf 16712016103)) (lf 3408159)))) (node (node (node (node (lf 1409359877) (lf 3359023) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 136350046027806) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 140754334285892) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 9076545764274534137878) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 9150449851752004452406) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933397) (lf 7231871349203642138632) (lf 5704933397) (lf 5704933397)) (node (lf 141303419347177) (lf 1153035864822644772) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161191059) (lf 100065222246416) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455200006170) (lf 1130485978969063432) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 9002839847275296391180) (lf 1826971) (lf 1826971)) (node (lf 136905775440055) (lf 7674737355146901635140) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14966579351) (lf 1490998) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565911115702276) (lf 1130494776001740822) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16443580645) (lf 9076680867865308987406) (lf 16443580645) (lf 16443580645)) (lf 141304224686273))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 7379562415175108132908) (lf 11611185293) (lf 11611185293)) (node (lf 121510062301381) (lf 140751448268880) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 8560181045397803286550) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 8560181037701221892104) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 9076680881059448520742) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 116557896908816) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 140747891343368) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 9076861010750892507148) (lf 16980386013) (lf 16980386013)) (node (lf 8121147449) (lf 1153052359644790852) (lf 8121147449) (lf 8121147449))) (node (node (lf 1315106069726666756) (lf 131954818023496) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1468220762355195910) (lf 1130504672546062372) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7449927719) (lf 1153051256509267982) (lf 7449927719) (lf 7449927719)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 12819226767) (lf 112161863598126) (lf 12819226767) (lf 12819226767)) (node (lf 62127843418185) (lf 140753327317100) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 9076861016248450646038) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206245908614) (lf 94567664025616) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322663) (lf 9150548940839411433544) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 1153051256106614792) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028083) (lf 9076861025044543668262) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 138549069316126) (lf 14429905047) (lf 14429905047)) (node (lf 4362592311) (lf 140747891376140) (lf 4362592311) (lf 4362592311)) (node (lf 6510338129) (lf 7674521152677973508110) (lf 6510338129) (lf 6510338129)) (node (lf 9445854497302812360888) (lf 9076897071433748742214) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745419399) (lf 138552693194836) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874311) (lf 891803996086911014) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642341) (lf 7305793440084505690132) (lf 66528037642341) (lf 66528037642341)) (lf 3408145))) (node (node (node (lf 1188989885118226436) (lf 3490145) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1974465) (lf 9150485879449511854132) (lf 1974465) (lf 1974465)) (node (lf 132506252353741) (lf 7674485120582419595272) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946257) (lf 9076626836764408348708) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026940559) (lf 86871082516496) (lf 14026940559) (lf 14026940559)) (node (lf 1405189058732695604) (lf 136355548954736) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1549291054145634376) (lf 7674521151578461880332) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9298276040563618513076) (lf 9002947957855609290808) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416360585) (lf 1425454) (lf 12416360585) (lf 12416360585)) (node (lf 1441187619047702584) (lf 1130485979774369812) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 7305658328797149446158) (lf 1925351) (lf 1925351)) (node (lf 141304224653501) (lf 9003083092232709718120) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1515685) (lf 9150395795362336374814) (lf 1515685) (lf 1515685)) (node (lf 128106595147973) (lf 1130531062167699512) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 7231862349700968775702) (lf 136904835899593) (lf 136904835899593)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p32562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a475d86a7088a12226cdc3fd1b35362e0758071008e00040b781771b16096c6a88d8f04ba07dc0f68db31b5e35cc3a385b320513f3e00380011f9d367e46087e89b1701142ec8dc1008e096c0fb8d8b2046366a6cec4d30a55362e2ec80711b8207b412d825d02ee05bc0238d4d808a00041e683d107fa13746a68d9d1b1635bc6cf85bb0e8e40a62c7829b204f17a40e09025a056223a811c3fd079922162d7804307691ed62dd85890c2217a444687b5110a1c442bb485190f221427f1c04b009201140758e15203a385c3a38071094a04ac7f184c51c363f762e883d09b83370415f80eb0092012c02680451fba408c71e8ff31c29408e075807100960134022816f02ee408c7618ef103d6174c2e681ed1e92409c7a2502381d601c4071804b008e01147f98d811bae3ac40ce80d7002e05b426284dd02561cfc76b4fdd9b820afc03880490096013402290231fba384c0f585d70ba617340f681f31c8e390c71f8e01205238927eec2bf1b82408c024804b008e01147f98d5701c6036c0508017001e03740d681ab203a385c1ca80a700de3f740be8e0f1fda386c2e8869d0ce60a0c24486150426115c0e1854102793f7602282bf1fe60124025901d1c2e1634038800700023f746e3502381c605bc0bb9023203e4092095c4a5000e00040954fcf825a3f3c281502b91822002814c73d1011409e3a38fe3101212946e9502580e2012c0268047008a35fc6a78d8d03d612942e985cd1b523f8c6d25023808a3fcc03880e30096011c0228001203a407c6a58d7b1b0612942c687471fc60e746c3884b0ba21ee41e8886b20431314281501f833a03727f6c0710092012c3a38fe31fda202425184331bf6387470c803f0b52090415981cea03b100c808c5cb0799403e08e833e9fbb12947ee839c901316cc2c680011fda17a40558897037e1efe3df8808814b0644052500d9b0e12947f1484f8b360a6c427839c9fc700042c685b30e8e403a6e0c0e31fc640346e081ad2039403607580710092012c0268047202e05bc0bb900d2022368c12d8ec2a023011400083cb079a13742d885d90b96375c76b8ecf094a1cec2c6900f8bd23f241ce500d872a03ac038804b00de011400380010836104c2e583d1098a13740fb8dd71d623b5c252873f0257140c43588c10fd204aa6e0cfe31b82402e023804901c609cc244856d1ad20124025825b1c4137067f180e302de05dc80f856d0ad215946e08273090d37061ca804b009a011c0378dc1082e402c0fb8d7ea017012c026825b1d9937061ca82bf01c6012c023806f008a100c8108dc102da40441e88017031e048c5b6857f200f10942954dc1808a012c07182bf20420e5402384dd09a61d9425d8dc11af6352c6c18747094a27726e0c071008e09ac6a98d91815625b26a9c25d1b82403c6c8900d1aa537068038dc12016364a810cfc704b6036480c801702da134c5fa852aa03f038c80ec2730911406e44f886ca033028406c5015853e2a427f1c26f072a03ac024804b009a011c03780451fc6404c80b819d02b240541e58da2a02f357c12d8e14a02b06740ac90111b01404e0d680e3202609cc2455013835a109c1ca80710092012c026804700de0114000847b202640546ab8e1304c6100c70d8e170b1a3fb42d9839b0e661d044258e1d1c421ee43d8888f0ef2179c33e8e18a02b0de40c6825b034e156c8085013872a01c4025804d008e01bc022819d02b205dc8088d7f1af6100c1e88d830b621d1c7e5501183c207dc1e884169fc7109c137839501d601c407180a70092011c02290110aba14f480984510a42108406c8d5f02de05dc6a884bb1b1e12944d782f51fc5404e23c89b8a023038c0db500f84b607b40fb8d74a01b0a6c7ed5001854e16b435f87048feb40043fa47c78f8e1fd2805c7471fd9402630a866ea00f1cec2da8fca9ab7096c6ad50058bb20f32801c1ad12a54006469887a9fff04cc09c80189ffb160c37f4ffb8a8212ea7fcc5d507a13fde7ef85629feb17641e84ff38bb207aa7f8c84b118220ba7f7c53d08f211423ebc8b70fad3fb62d98fca909f04b442787eb913e1faa44dc8b711353fae35d86fc9fd314f42284fcf9f9e1fa27f3c53f06ae3f963b487889fc700042838fd107313f86460884a9033231c40c47c78f8e21ec2b14fdf918a21f27eec84f0f761fac0954fdb8002166c1cd8fd983823f5e4288879100d3f562a284569fa7182c20d4fd190963f3e460886a862b0c547e6c60b0ec93f2e000858d073617a47e4c84b1182223a7e3c18d03220362464c6cf06961dca343c8a70d0d209e41388bd11913f162e4860c9f8715e43944fc18b02160c3374fbf8af215ec33748d18b9e1ca2453c8d111a6228a3e0c7c1114d3ef67cd88c29f770bb47dcc33304d13ede210852a9f6b1da41ac86530f151f8e7d883808f871f0c3f14fb384320d5419f4fb1918a20fa7d7c5ab076d3eb63ff8677917e202a33ac6750afe19da06ec0dd0026037a422c8db07021f163e288449f571ed44428576904722a4411481f91a6207a7d4c48f09793e9e0e38212918b231c4624fa580b603627d1c18706c60e140cd8fa1907a3e7e46987f49f3b23643fdc8810ff53e6e46988d09f33223445f888487130e141c3c8d111a620f218dc38906360e1a7cbc41f089d3e5631083390a55) (ReplayFast.packedGroup 6 0x17641e683fd07a23f1c0f981ed03ee3fcc095844500e2012425a8e05175638cc6e08dcb1a9b005c00780450bb20f440f981ab035a2f7c16e84d1067e14ac6a6813b0a82150c244827b06b5353600b800f027a0a5c1ab8fdb084e151a25ac12b00e2012403781ad03062f7c2688d4d1bfe2e8c2959027052e0a7409e84b51c7135362d980e31f96202421384331daa381a5efc2e709c60a2c247813c96d704ac024804704b62dac0fb81f31ac21d1c6ac4b6b84b6077409580710092011c5ef81f703da35844048d5485af0acc09e412b81d6038c025804d008e011409582d71b462dac76142d78256012c026804705ae35fc071819d1d9a0e4c6a5c56d036d12c625584b10a552f8e2ae81b685af04ac0268047008a2f8c6a58da904ba174c0fb81eb1b4a0b5c1708d8d1b5616d439e804d008e07dc6d2844500e2038c00081ed03e635c46c6858f0bd2223c44987b90f76200441881bf05fa089c118837d05061a9c6d34d4b8256353c5f1c0e3008a2dae0ce825b01bd213e38b85730bd1096600b80d88257353407580710096011c0228007000205bc0bb8b6b1b02375c758812b0e7e1d1c76b8ecf09ba17541e783ff04063adc73884a5109d04ae0bb816f1bae038c095819d1d62011480f83d101b2097c13185790baa172c00780171da63b3c0b6902905ca39c4145826b039d04ae0bb8eb102de375c07184c502563adc26984d9098a06745f28be3008a407c06c901904b2098c007852b1da636146c38ed10c423af48148d511ce21acc2d78585078a0eda5b5c1771a9a012c02380451d9635ec5b5873f0e8e36246c184dd1d7d2dae6a6804700963b2c0bb8d7b02de352c7cc8b6a9d7f100c6bec5cb079d2dae023804b16d62db403880e3008a407475f83d11b0635f42e8900c9f333534023804b1d9605bc6a58b6b16da01c40718045098a04ac75f8d7c9d9705dc6a680e3009601bc022819d203e036480c8fc704be003c00b8ecb203a084c137826b1f32408c1e88ff102d9408e26c84dd09a614ac5f3873b17e13b2e0718045033a0364007901f04be40740bb8d4d088a01c4025806f042609bc1358f991d96057c1e88ff18af217540e7828b05c93b2e0718045033a036400b8fc7203a40640bb816f02da131426c84dd09a614ac76581b707fa15b43b28aa69f3315a40db4ecb97ba04ac5c14ec9868e0e126cbc5ab008608f415781ce9a9b35342ec8d969d8f40ac4174d518b66184433e85890aee3e642f54d4d9a9a03ac0388047008a3fcc12d825d03ee07b40f98d8f1b6636bc6b9816f2052354275ac35706b2073a6cdc7bb10da140a6a6cd4d1b35391e11382829b3717640228ff31b2f01146a9c15f07a135362ec81f303da07dc12e8d5301c6365c038804702de01141e68d4d1b35354e2ec80451aa60f426e0c59b0002129414d839d1fe20bea4b9c9cb015625ca6a9c4dd01c6365c022901d1aa6057c7f94d53888a01c4023815f04d607cc0b78d53015625926cbc25b203d1ed644f8830888b0afc07580710092012c0268047008a00046e084450f6a38f46ae8e2f1c26096c0f585790afe16c42eb85cd03da07cc7238e3f1c0238942c7873d0bd2223c3dc8801037e089c118902f1c811ed615f80490096011c02287b51c2a405c7f947b5857e038c024804b008a2f7c70883fd079a17442ea8e1b1c3e3ab43da8e189ab7123c1db47b580960124022901d1c2e01c439d87b497bf012402380450bb23fcc8118d5a888b0afc0758071009601340238045088a2f7c6d18ec304b607ac2e985cd03da07cc0b78f491e8a3a2c77890291bcd2f7e22280e3009601340238d971afe407c025804d088a365c6e08bdf1d693abe021801897bf012c02680471afe098c764819d057e01c4071804501b205dc00b8eaf02da2f7c2b284db1d961cfc8188ec70f6a3b143568409091540c62208ed58d4e12225efc2bf008a012c02680471afe067407180d9002e05b40bb8eaf001e40641318ec917c22f7c03890311d8a1d1c81984d5091e3b2c3da8ed51d8d40ce2958569087e122413a81b6a06310242d08d8b076e40b6247852a9b2f11146e082bf00e2038c0268047008a000481681eb0af215fc2d885d70b9a407c6cb8dab1b4a07b40f98d711b1a163c39e85e9111e1ee440081bf044e08c46d3902f88821a9c32c502d888a096c023804d04ba36a46a7c04d008e05bc0bb8d4f1b1a01c4026804703ee07b46d28d7120530a6c813c0010b661d1c2c790269dab169c22083b8888b370415f80eb01c6012c0238045088a3fcc76a901f1b013b5615f8ff301c6407c6be8b6d16d63afe1fe83cd079615e42bf84d909a6362c2958437084a003c1da4d8b8ad210fc24244459b163704075807101c6012c023816f02ee111475b8d811bae3ac40ce82631da62f945f182bf008a036480c800f002e05b426284d909ba134c76b852b0e7e36146c38ed10f6a3af67678eb987fe40426c3c5a708920ee26c2c49b09623f3c14f8ed4888b05dc03880e30096011c2228d7d1af60ff403880e30096011c022901d079a360c2e885d50e8e361c6c487b51b0a3ab622086a7090d11160bb82bf008a067413180d9203240747e3800f002e05b426c84dd09a611141fe83cd0af20ed4220843f0a562fb45ed8be717e22fac3a387b4888b3af45ee8ead1d723afc29587470f6a)) (q (ReplayFast.packedGroup 6 0x409e78c804d2047225403d901790f21f42809c5d505d701841e742e985d20cac175500d806203cc71b500b8592076c6c185ea901f203c3edc8b70fb53fc60ec8fed9b1a01ea7f1c5b900aa076a7edc6bb0e9a1cb27eac115058e076c0a58fcb902228de44f87f0857b019c1e642bb857a0c8c15d4a31830e15341b887931f3a0662383c1590ab6138a380c70114ee0d345184701868e0d0c1a28a368cbf1c1c2be87008cb7197c2bd865a9f3314e405587bb0c6208d4465881b9152206a563c6cf0da22b1a40ec84710393c662db85e89dfb1d2474f4ed78b5e073a76ac4ad0a553b4e04c80ba9d971aec37f4ec98d7616ac37f4ebf86ea0b8a758ce411d62390477c4ebd8b4e113432f4eb18e8a3da2756cef91dfa19f477d4e519076225a727c7470e8a34e2726c5b70b723b0a721c027046206fa720c7470e823bfa71cc09901ad38de04c80be8e5f1aec381472b8e56160439748d78bae07aa45ec53b0a7a0ee2415c8d7117a20aa711c7290e4e0b842704e1f813202f270ec1910179386e24886c6915b23044564e198132036270bc21b003138566b0807c9c2301346b24e0f8592076a704c5c50781375e00e80271935372e3a087471e31371e04880da9b8301641e14dab900a22c644f88b09b530a2c19f4da78ba616126c6c6770f912526193852a9237252448d86cd122d252636786d11291362e03c88019002361646087ca9b0719dc4464d81974e218a6b2c3c11ac701e46b0c855117e1f2212cc01504b135761fc83df16552e56603829b1729356e01b83b69aa316143b586c10a55353602083b699eb0d841c04ba9804e00bc67a4ba7917e21525cec5c70c192a863b58aa096d716341f5839a95431af429548998536163c01581c0906316341f785e890130bec40588bf10591fb637d8786818b05642ad81a68183030400780c48f7b15041d084508def0d8476446e58dee1b942c247bb869a18c43ba47b9868e14cc2a587b78ac60e1443f888110851ec63b485430dda1e2a3c4c5450f11183e02083b2888b002c3dc87b685ab186c21241a180d6068212fc5630f2a068e7cd887a834313747fc412b8b420ec206fc58f037d01c6075804900960134023812b01be38f46ae8e1304b601c46a78e4280e304ac02480df009a012c70981f71c7e01c40f987471c4901c6095804901be01340258e1303ee38fc2d9812b0092037c026804b1c26011c6ae825b03ee38fc0758e3d088a01c4071800103da07cc7008e250b1e17a444788930f721eec4008831037e0bf4113823106fa0a0c3538e4081bf04ac22280eb00e2038c024804b008e01bc022825f1abe385480b85d91fe607dc72581ed03e6380c713874705aa037c06d83d1079a003c00b80a11abe068c0d08e4f1c96106c2c78ba9174e060c5ef84d10cea19e4295867b0d2215ec30784b30bda39341dc888f0462109c3dc88990c6512d63de87ec85ab392c2d9858f1c4e038c00088090bd238c444788930f721eec4008831038206fc17e829705360a74113823106fa37247288e4d0506010425b85ab0d4a0ee432387070e0a1c6c3b2425f825601240258047096a355c12f8e1b04c6353a12fc04b096a04ac0248045008e355c80e8e1701c6097c6a880df01b6068404f8b6b05aa11140388aa10092012c09584b504be011c6ab804501c6354406f8b6b071a036c0508733203a385c05383fd0e82388470e81ad0d5e1ec46a6848885ab0e343998b9f173a1cec3a08e1f1c42387416a856d0d5e1ec43bd833e9aa304ac25a825f0092012c022901d1c2e35441e685d50e76387a6a8c049009604ac25a825f008e355c5b5838d0e66011480e8e1701c6029c1fe8e110e8209cc8058e211c3a11e480987b1203235363bc8fd496d7012c0248045203a385c3a38e0e84bf012c25a812b009201140238d57203a385c5cf8b9d01c6097c06f80db0342068c00780a116d6358c6b28e1107fa362c1e683cb0a5615e46ad4b6b825612d46b08045025601240258047096a355c071825f01be4074222807116d60f3455385d5035a1d94357848a96d7012c09584b50092383c022901d1c2e01bc1fe8b6b1c21097e02584b50256012402280471aae407470b807101c6097c6a68d63071a359470883fd1d5a0f3470c85d51aa2387c35a8e1d1c421abc2b68d7f8eae1eba6b2c049009601c440481ff1bf5358e0258049008a407470b82eb1c1e17541e683fd1c223fb47f18dc69a9b12d40958d4d1ac3012c0248045203a385c222807103fe37ec4048e1107fa0c645534d4d808a04ac024804b096a4074222807101c609cc6a68e1107fa0f34553848b0baa15b43b24d4d8092012c7078e1700de2dae7f68182896b12d40958049008e2dac6a68d4f1ac9353609584b5008a011c0248b6b01c6036c050809f01be068c0d085d9079a0ff47e381f303da3fcc038806f0306353c5d88e091a9a38da6a7c69d0ce92dae12d825d1ac912d6095804903ee07cc25a87331a9e2dac72d4d4f8e661d1c7168b6b872615b435787ae896b2dac0f981ed03ee04ac222807101c601240238001096a35846aa8d590b66163c2f4888f11261ee43dd8801106206fc17e822704620df414186a71ac512d602285d903e607b40fb812b00e201241e683fd096a388c71488091bf912d60228b6b01c6036c050809f002e003c06f81a30342) (ReplayFast.packedGroup 6 0x14aa84bc17d00f6007c6ea43bf809601ec00283bf209a380a1dfc04b058e132c0a587f1113e0efa849c09901b5385612580da80fb3a5403e8e14a0ef05cc6ea407d8ae201f48498e9d03ee39c4824804b059241da849d05d00f9411e02685c080fb15c48238e9d03ee39c4025807d0fa221e4409908383b60b2484950478ae2411c0fb8e71009601f43e587d1118221e4425881303b60afc10690971cfa137483e8e02a0f30b7416f833ea08f426c83c8e8b2106161c8238e71009a15c403f87d30fa220ec43c885f10260f0c83f84c5057e1caa841ce970b263a1475c8e8b2106426e2e49078a107013474b85911d3601fc3e9883b10be170474e86bb0ae21f4c3e8883b10f2217c40983c320f6131426590831ce1421e41d88baa0e723044438576916b22fc45a42ab896e0aac3814239813203dc06d409b8072041404d823901754086002814a9c2b3a548398e15210e4084824d09b1cf9408684387330b3a01fc3e587d30fa2230441d8879109621bc40981f71ce2012c6a68e9b0e96383c74e4d4d8b9635341ff8e85004641226a6c3cf2042126c6a65087a10e424e1068e7ca10f421c74e807f0fa221e440981f71ce2422e0258e0f8b86383a03fc07d000201fa843c5cb210e39c4025807d0f961f4446088791096204c41990931cfa422c84a5093a14642b402585cb0b3a0bec0ed82970b7e1cbc74c8e850d1a42361ff860ca10f42748438001009201fc70187cb09ba0b84460884b212d421e2e5859d00fa1f2c3e988c11076212c43790ad210e425c26285032126126c30683ff1d0a008c8258e9b21523a7a843c07d0f9222fc3f787d110f220cc3e9883b10de1f2c460884b05de01bc15f82e11c060bec14b9087211942b62e5859d0e8a3a7c74d869f2152183424d83ff1d0a4216011839c9c2b421470a8e70a15718543394e159d16171402690ad1cfa42ac00f8dd51c2a132c85350ad9d161714026907d1c064134855c5c51c21421674a90ab1d16013403e87d31076217c2e09084a1573a542e690730b3a411e037904721261832854c6bb0ef21bf2849c69f1d3d420e39682e11c0541ce74a8e9720e607dc738804b210639f403e909b0f962304425909320220ffc7428023073a12948458dd51d3a0b3c853c1731c05424e02587cb0fa2230443c884b1026076c2e18e9d20220ffc742908b80460e7482584a50e5e3a6c1558dd4a107012c2e5807d0f961f4446088791096204c8419093058e0b247018e9d09ba422a849c1db211f170c842d05d1d39420e841804b00fa1f2c460884b0fa221e440990a510664214701908f05923a7426e9096a11f012c0ed82fb154e170c14b83ff1d3a42363978e84a10b012c03e87cb1182212c3e88879102642943e488bf0fde20cc3e9883b10de0b1c17d82972109420e025807d0f96230442587d110f2204c85288330b960afc84781db05f6380c2e182971d3a4234849872f2105429602587330e7e3a7c74e909f21470afc163909721431374701509f83b607542df824b1d321a4c33a509d83f639f284dc75b1d3d353625184a71d0a35346ea509984420cfa84bc5cb079e1cb41ff86bb1d0a422474d50959d0a0ffc1e64d859b0a212a849c15f079d424614b813ca11f0afc024807d0f961f4c3e887c9118220ec43c88bf109621bc45d88330fde0bf417d8297210a423474e84cd0a0614140a6852f0a9e0d8c74f87551d361ad438b85bb04bd42362e5872121171d2c1e78e9b07fe3a14844c0232095421602482ef00de421c7428023073a0e6c397849b094a10cc74e8dd51a16133401c90850295421e09f85cb07fe0f3c26281830a06052c020849b210b044c09e472f80460e74825849b1d36167c397508387fe3a12840c5c3059e076a839d0731d2941fe2e281daa0fb0b1c83bc1db20ee202a83dc5c503b60f0c15f84c50e59385670a83c2a0f33a2c0268e9d1c2a170283bc8bf0f9201f283ac85d20c20762839ce8b03ee39c4026807d20e31f4c41d885f1c1117062e084c9078541960208182a0bb1d3c74f4e4d808a419464b806100ba017c02d8e8b1c0639c47268d7307c6132c1e1885d10f2204c44a81d90bd2179c12987330cf64172832c3fb20c940ce8198814a0d30b1c3a1829f10123f8a832ce97008a41a4036806b1ce2380c2dc90711baa007c03d87d30fa220ec43c8897102617a42f3873320c941c6837817d1cf941be2dc82c70e8e3f8c6c19052a0d341a474585b7008a41b6822807aa0d71f2403d50699d16007c6ea817d0b6e011473e87471e32223445f88550786132c0b78e02a0cf16e4399807b0fa61f4441d8879112e204c2f390658cf619f482ed05d1d31418e7f08856a0c321e4409505f8a36113a82ec1db206a076415f8e9d0496416e2e788d120b3160c3385057848a02fc213844d1d0a008c1cd5055801a004c2c48e970b1a0914742844d017d414e2c485e8a0a317a4827cba71119413600f816f1ba9412e2cb904989460e72823c1f7083141163e9883b10be0f021dfc85b077d410e2008d5a89cf0a5c38144e589ca1464273500580da4012820c48f09c540fe35d85ab0b0940f60bd8dd4a07712941ce50398092052c002807aa06f00e470f5035859e3f8a819c83b112e1792818c7470e8239f41558e9aa05f008400e8d0aa0530f0c0a38a3710b5133e2e084cf0785))) (q (q (ReplayFast.packedGroup 6 0x1d0474e8e9b21ee39c42dc804b21f6380c16d8fdb0baa3a2c0b98dd5208a436a87dc07d0e763a743a08e9b21ee39c4025873321f2436c03d8dd50046434c74250f980fa43dc73885b90fa61f4441d887910be204c7f182bf1fb6175485c8e8aa1ef175c16c8fdaa1eb008c8118830a157097485550f3954214ac878c12309313af61228ebca1df01f42ee904d04251fce26687f2a09b426c82650eb823e14aa76ac4b31da93bf6020807d0bd2414c2c3858b1d2e3a6c35d84b7207e0ee431d8efd0df9413664b8e8b009a43ac701904d21db01f42db9044a1d73a2c03e85dd083243a62658ad28fe71cf416587f3109f16d442750e784a60762872c06b07a142de2dc90ae9c9b39340c980cb216d438e12e9054a1c341741299074a0af039403c505580d20b8446b4e4d81c6325c03e801320aa415c72650df8b4a42a245dc0fd01b9213e44b88bb109d1fce41d87d30fe640e20a5c04921b6052c85850dd8b161d0478c50db803e01ea826d04d00f5436603383d0a1a71aec155c5ab0555426e0368ff49ca31f4c72885e69fab39443e94e959b1a01d244ec4d7213501f674a820d00f9221e03584dd079d19a63348577113a230444348a180aa3f5241ac541097901f641a8e950b9601f41e988a121a301841e648a1a1a239c473e883500fa0f4c74a8c970096434c006806b1c060b1c4508e9d0b8613341f890c51faa3a1474d8dd50b42435e25b83b69143434c00688a1192e3a5441a85cb00fa0f4c5e48bc707e23a142d083b7076a150486b84d109ae1c64295841f0b09435e41a8e9500fa0f4c86750d587a60f32450cc9700fa3a5445085a107e23a12450ce7d192e20d4869806b1c06434473882c700ce35cc0258e950b9601f41e9860d0cf61a5c3518e991d2e16fc129861103b6205441d88a10cd1431602585c30e724312869c83500fa0f4c8088e94a1a33a5441a85cb00fa0f4c03683cc84bf153412f508f86e60b9a846c29f0e7240f616488091c1d1f6645f87d881c3005c07048359d1601f474a83e5041e325a3f8cfd5207907ee4698835063d052e3f8889f0f9d01f674a807d029608340368e7100ce35cc0308c9700d6380c022800d002639f40fd908f2119433e2e583c8a13f18042c2508d858e172c0ed880b102222fc44f87c90fe201ec81c8023098a3a141ff83c883f739c473e8e03058e07ec2df8e990d2e41f4742802300f61f4443c8813213e3a7a83ec5cb211907ee16385cb20fa076c07180e51016342c45f87c900f6008c74285a107fe183413d80ba829701f474a814b030207ea866c115094a00b409650cb894e140a0fdce9503f601f23edc6bb0e4d07ee0a5817703f639c40a580451c06325c74585c509960f0c42a88bf0f92425a0fdc1fb02951cb63ed905c82973a2c396805f1ce2171473e805d1c060b1c022814aa183132c860505d8b7a0f02396ce7d1d160114865806900c605540ae815b1ce2420c74e905d1cfa325c6b990831d3a172439686bb1d361d140b78e9b0b8a39f46ea82bb003e0a7c4ff8ff101963842865ce8b1c0639f402284cb03ee39c4860c5c521824326163907ea1431de474f407d80fa325c74a90a1218f172c20383cca18b383c35a90878e2e421c40a44c38e420ba225fc4bf0a22130a841c0592105052e26583c310b6227c3f8814b022a40f2861c72109c9428674a807d192e060485050c1a0c20f0a3edc0d10fb6216285dc5210a36137a850d0a11d1542de71c8d72a14307f485081751c05428673885c500b239f416390bb20fd425601684a5022a0e740a58849077f22fc3f7407d9d2a01f410683bf1cf91cbe01c813c877f42dc1df90950b961cbc2b881f71ce2012c03d87d110f2204c70781db1d3a42843a583cf1d360ffc2cb8e84a16f0efc84a872f2182342c03881f700f639c43e88879102642fc7078e03216e3a72860c0e32186380c86080472189430639783bf2186380c85b8e9d212a01ec3e888791026383c86050c5906635ca85bd0950b9615c426e83cf07fe3a142cb8e9b0d761cb415f82e11ce2012c85b50c38e5e0efc84a804900f61f4443c8813217e43060fb8e70a17f15c4857c2c703b5427601e909c877f0efc74550838b8241847075071809a4126838807a9a9b129c36d472f8e5e412439787330c02182c2fb81f71ce2012c8418e8b079e428484a807b0f961f4c3e888c1107621e4425886f1026076c2e18e9d0e96353474d50a185920b1c8508e9ca10707dc738804b0e5e417474e90af210521ae42584a5118221ac28350bd8c2218ca857d0af102942ee40a883b10be42e626583c2a16304540a5472f81c61cbc024804700e2380c6b988331a151cbe0fb8e7121623a2c3978e9d212a3fb4841c5c3210542de7f681daa12b172c84a50b5833a0362858c04d0e5e3a740fb8e712166380c826872f009a42c403d50b3859e133c83f9061a0c22172858ce9d0fa642be41d885f208d20ce0ce8e188e5f07dc738820d1cfa0efc74588330e5d0efe1068e7d03ee39c40259071077d42b6025807aa14b212c46090a38f9601ea84ec44d076920ce2e48bc9178e006c011902f1d0a16841ff83cf076a134426b844b889610f4295472f809601ec3e587d1118221e4425881310664294851804b0b92076c17d85bf052e3a6439786971d0a42362d0908ca12b008c84a509b89a2) (ReplayFast.packedGroup 6 0x39c0858932a11b12dc7d7507f80c20f2a6eac73d1ba941ee0308d7ca0ef05ec25e50678d761d2c3934fcb841e001483380611f9541d621080a497872f0c5e2852a9f770dd47dd5067800a0f2c7e55061885a0e6a82ecfc9208d41461fa83e91d0d3a3e6858e8ea09b16dc1e050478b1a179a822ce092087418474f50318b3a1832817c42d16d540a63b386bb0ec9409e83a8e08a017169c1da4b9d9f7e2e7242acfc110a935de1db85ab1aed400e068880f03b13fce28c84bc9fe32f240ec4fdb87d20f747414fcb87ea0f747464fb58bb20f3a066c0cd08893e6602c907a9c47175c7114f9580ae40a26eac5b92015234e0258ff0918f0f9c81347818b721e02460c5bd21c122fe025903c9173016486048b7869a3e62454c76d1f29227e1f190dc91170b24862488980964232440c055217d21fe02c90b290f3016486447ed8ed21fb243bc1b52005066e0c3819a8333061c0cc487387de3752423c74921bd1ff642387fc9077220443f47d390761f4a42ec87910b91f8645487e08f67231c3d9431f918e0c7a3f2c8d30fc90466469811890e3227c45c4867916e219a3eac8c10fa9002e45f800a8aef222c2bb4837911215da286c8770a191f96438850c8f6721cc286431f906e0c7a08cc7e50231002e3d9800a9dfb17441e44ebd80a6417274fc05920fd3a761f290469c371dac70d4e438b2a390a704c0591c112ea60158ba8818b063406247898ed21e22092c18f02491b1e3b586c68c431db431047878ed21e1a3c2c7690f091e0e3b48782834f06340d3478b8ed21e2a443c5d5110d3a6e0368ff29d3315147da4e979cde3a0c2dc87d09d17110c1da4e8582d2077406e4e7d8b6e41441de407d891e137a002c00502ea01f2738c14f00311f461f787d09c9b1ebc37687ac9c0716e41c581da912f0aa419f407d800a07d403e480b88020f3203ec80b00f921d633e85e29073143418f883910e9205602a90b11f963f8a3f9c3ef0fe51fc62ea83cc8fd313141e5407d800a380c73880550fd201f42dc8e7d102a0f4c3f88e8b0009205670187e9000a01f473e87471c9a39c42dc82c71fc6205441d886f112e20c42f48e850b0e1004821849b0a063a2e26284cd20263a72726c1f50009375601687f29aff17441e64d73a0c60f02685c5a7213920e64408838992f067406b4bc9907620523f4c00502f61fa25e3c42108a921b607d80d890ab173c393484b9b06179a3f4c7e91017060400247ef86fa0bfa3f4ce8b00fa39f43a383e31baa16dc00287e91c06132c1e18855117e21a4281849b094e129474d8e850b5600dc04783b68fd305d400247d1805a20c47e487f28f031cf4707838b9b0617a20a5d04f0bcd001664b807d07f6325c3f48e7100960e2c4368dd5214e21b46ea8c971fb60e2c3c087e91ce2052c03e85b921ea3a1400285e90bd6414c2c5867b1d2e3a6c75e902f00f61f4443c8813206a3a743a690d2800b21b46ea807d192e3f6c1c587810fd239c40a585b921ea3a1402084c5111e223444a88c1117e21e442587ef10161f440ec807b00fe092c002902f01c639340a3486d992e3f6c1c587810fd239c40a5807d0b72131486d87d3107621bc44b90cb0a0a17ac74d855d0cf63a7c1c78d7e909f03f406b414b898a01f4399873b0e823a7474d8e9f09ba1aec701814b1baa40c48698e850b1a008c8338e970b4a1de437f47e983e60e2a0a5c6bb00fa007c86d814b022a1f2c3e982bf118220ec468884b0fd2225c74c85b30fe63a144278e970b1219f42f3484f8b5642a43bc849b1d920a5c09647f38b1a40ea3c0c38b1fb6131464b807d0bba3a2c20c85b7009a0f0c42e885510f222fc44a87c921ba436c74d8dd50f023c6441885871d0a010486b4781a1b6375403e87330e763a748698e850c3b008c03d438b9fb6131464b807d1cfa1d1c822838b008a012c02480471ce2380c6b985d909ba096c74e81eb057e05a4427883b0fa601fc07180711c72342a1c5d04d02de39f4822807d0bba0e2c036821287173f6c03e8e7d0e8e411464b8e030fe63a742ea84d109ae41345e48bc710da3bf42b885b30b7217b474c8e710cf609740f587210ce2187430d90790a563a7c1c587810f513bf603e90f51dfa3a12436d04500fa325c70187f31d3a17543a38fdb098a22344498895117e227c43c87ef101621b43e890b70a0a01ec03f90391ce2157400280e3057e07ac0a3826f032606da826ce7d208a325c03e87471fb613146ea90db0fa61f4441d887910de225c40990cb0a0a3a6c2ae818309ba01ac74e85b51c1e213c82985eb1ce20afc74b867b0bb207ac1378e9f0ef21eb2822cc9700fa1d1c7ed84c50bba3a2c20c85b7009a0f0c87a885d10aa3a1443c88bf112a1f242f4905300f6161c74b909d205d3f6e877904d02e643bc64b81f31ce2012c8268c971fb63a746ea90771d1601ac03e85b5208a43bc86d90f50fa63a1441d88970bd2414c2f585870b163a5c33d8e9b07a20f2c2c0857f1d3e1de43ab865507421bf275ed0a11d7941de02685c11ac2436a7edd04d21de41dc877904d05b6411464b807d212e3a2c2ea8fdb03e63a6c738858b0b72012c2f48fd521b5425e02690ed21b5413670190ef209a39c48228c970092425c03e85b90fa61f4441d8879112e204c2f490350b163a7487c8e9aa08b43bc64b807d0e76)) (q (ReplayFast.packedGroup 6 0x7dc76f85bf04063a9c05f8cdd192e34fc00e8e1f1cf63594741500d8b32070270fc3d3017e337464b8d3f003a3a447c580eb00f21f2c7f08fdb1c3e3cea7edc59b20c13f66125901f1cbd387e1ff8e1f1eb13f2e09d82b89f2b107c3104ec785160b9a741cf591d0636f2751cec705f53a4605f8cdd009607dc76f4d779aee04b264bcf8b03ee3b7c2df80bf19ba012c1018ea7041a3c4464b8e9103b2381c12582531cbe36f403182389d2302fc66e80211026405c03d83d31b9f0fc479d803d1b9d325e05f8cdd1ee20fdc7c581f71dbe16fc05f8cdd0096080c7538021041a3c447b88e7b1b7a03dc04c8e9100f61f2433b8e071cbe018c64b4e979c8e06ea748c0bf19ba092c4694e8f8496409a741c067202139fe05f83f719b939ee2df804b01d239e612980791ceb36340ec4e739e7602fc1f88cdc9cdf100c15e4e6d817e0f9466e4e6b87fe0ed270fc5bd1acb013400e80eb1ac9052e0a583c09c2b0e6c7e485e69c1700b414d81c09c0f01548574e05805e0f640e090251e31380628784e29bff15e41e64dfd82763ea26fdc1530249374e017859b20760a6c7ec4dd18536226476382fe9b9f1684745456189960f741e142058b8e158205fc0bf0409367603090c69b3735bc2658d759b36216a05fc0bf02f637dc107820b04023dec7888ea70b7222648128d749af3070475340bf87a602fc6de805102f637dc1078f7b07c616e47ac8061041608047888ea711321ffc33b81d904a635fc7c5485980c24042087c3931f1d03ee34d8f8e817f083c7bd80bf1e760fbc05f810f1e7502fe047803704023a9c1078f7b017e34fc013858f04163c440fa8edf01f637dc84681711f1a397c14e805503823eb485b40fb84163c441078f7b00b603ec0fa8edf0e8e0804753858f10b2317462d829b1132201481587b5111e0bec6ba85e5058e0fd41f1867b1cbe3dc47ac848709160f2c21f84370aae36726bbc7eb1009043e087820f1ef521662dc820583ea3b7a087c1f5041608047538edf1e22043c6fb8899100e2144439410f82e2397c02a82c7122902fe07d8031013202fc7b88d7703ea082c1008edf1d4e16e41028f3b07d6043a102c3f50b1e16e4788805b0bce223c4468893205621643da88991eb237dc200908d1f1a372c0b8829d05f60b1c72f40bf813203ec02d8d791f1616cc0188201017e3a9c1028f3b0886387a102c3ef021f00bc2c785e7111e3f84815839b037e109c113900c817f026402d81f51dbe16e40878dcf07a608142058f591e76216444680be9b9f043c7c7867b1b8b15b42454d7984c6036a6bac20b04023c4475387470b1e17a2102c05b080a35d47b840bf81e60264018805b0b1a17a46bb8f71080a3d6442c87470ffe212478882051d4e00bc0df839b044e02fa6bbc05b1aeb1a047c58d7384c608e2414c5b903b10b463e587c9205619dc0e081bf03b2076c1a48299042a0d9c18f882905a1116602590da88a7114c2898458873300b41cc48598b8a016433b8e1503b111d62db83df078221645d38867111a11d20f5c2650ba607aa349c4cb0d2535c600c816101ad33f682e8028828b04540a243bd99fa0ef26b7c057217135b636f85849ad70a2c15a4d558526386a6a4c2210b0934462d287669a13133438b4d07896e0ee2682c57f0ca9157e2af8e0096cf109c5b340c98b8a014408a802d088a03247ca4d0388562daa1ccc4a5073133f680d885a99cf14fc3c14b6789360ee256cc055216d21ae435887295ab0b3c2668814809f023c0274ad38a7612ea05fc427017d2b3629e844e922b16343a38e02826b04d409247fd8b161d0c2f44029805240ba23ac4750bce109c3fe484d8b420ed2027c20f03ea013a3fec58707691a4e2648e0a809f060483f8fcb009e05d40bd86931bfa43a473d46938d262b4c3fe84cb1cdd1ff616390451d1a374c3a3906f1d1e3a5a349ce011b8a38146fd87470b7238243e88ba71bfe223468590531c0d1586349860c893f172483342c5922a250c17b892c812f0a44092404f812e05d400282c5009e339c6b78d55085a127c6b884cb159a05ec6a484a50ffa2b7224fc0611afa35ac6ba404f800a025c1628175093e41ec0bd8561009e00148748e831a12374c0148093085a04542528399001621223fec54109761484228456199fa38040738ad312662b640d98ad4893f001404b82c502ea127c2b090e92139158667e8e051c0237fc2db8053005235cc817455f89961334748450d90ce213224fc005012e0b140ba806120263ed40bd818105d2143402785610abe039c6838d051a22127c68145619d4639cc16790a68abf157c73c8dd11cfe39ac2c682cf0ac1157e2af8e6d1b9e39d42c682cb0ac3133484a455f858e023448e450d9c0a37f46ff8e0b1bf616340288780893f16343c042c59fb601846be9050812f05d484b8ce71f96001404b820f1ae9025e6aa8b67006e35ac6b88057099616dc1e1885710b628dc80d8d770abe15840bd81811a9235b408a802521621d1c0a38445058a140c04b819b093e1ff42864d778a0a13fc3a0849b1aed35ae6aa806120263ed46bc8d6b059e133439d8aa315be0c341744ad9899213cc7058e0d0e9e2b62853c4cd1545425e83f8fcb02ea425c00250a1876a0ecc2d584bc8bdb17b42b885eaa12f2b4c84e9097099633f284ecd09212f) (ReplayFast.packedGroup 6 0x244e05f8cdd07ee35dc78885df1dbe02fc66e8df7003e36f402380e900ea1f2433b87cb2056244c7bd90c1049607545d38fe11c123d6481d8f3b07fe24ac10182f11af143061418203044e06fc7534913817e33746fb801f0bbe3b7c6bb8f111b7a011c0748075202e22543e486770f9640ac2dc889907f220a40ed8ea70bd2092c14182f305ea070c4894d77817e33746fb801f0bbe3b7c6de8047041a3dec2dc83fb08b21f2c3e49017205619dc44a8829049642e42f3867b1f1e0e3c8608df7041a3dec85c820d1ef6041469f85df1dbe36f405f8cdd008e0fec22c801f18b235dc04985b90f960bbc16881150889430614181ff044e037c75350bf8736418c70450b98b1e35da728c5af1ca142d61028f8ea16720040e050af8d7e0a52854d05720d739e47c75057817e337402383d307fe0f047ac4f8b8f6a0bea70fc03d0765325e26c83d0906702fc03f8cdc904b16bc02183b88863163c218480f9d4e1f96010807a8bbf000c07d800304ba11d208fc11f093111d633a8002822f405c44a80bf19ba0f9c3a38f188007325c7bd8f8b20d6045c753858f0b66000c23a8edf106617a2001d06b000634fc05f8cdd112a405c03880bf19ba000c69f906b0fc911d605f8cdd1f16012c83580031a7e387c6de8c971ef6045c753858f0f1e3dc4080801d0b66179c2f4867b1f1e177c3e587c9205619dc06f81c1044e11d22f5c01d008e415a08bc5eb202e22548358f8b192e3dec2d990a9022e397c05f8cdd1f1607b476f804b20d6000c69f8e1f1b7a17ac3e48677192e3dec414824b0d023dc4080901e8bd741ac0018d3f017e33742ef807180e201fa2efd06b017e337400188251a7d045e83580bf19ba000c69f801d009201ec8358f8b192e3dec2d99017112a177c7b886810bd6203c08b8d7783fe3a9a2efd017112a1f245d38677022e3a9c05f8cdd009241ac7c58c971ef616cc6b78f591aee177c854d0a90bd5177e8578f3b07fa177a857d017112a3e2c64b8f7b0b6642a441845df992e3dec7c59017112a1f3c80d906b0b6616bc02183b70bbe17a4854c74703fe3c422efc49b20d6325c7bd85df0fd2140a728c043076d045e05f8cdd009241ac0018d3f1f16325c7bd85b30b1e1e3c7b881171eb23944853c7c920df2e9c6b74e51a0d602fc66e80031a7e0124412c01d00f51f9600e90228f1f00742d980eb0d0210c67288078822f325c7bd858f017e3374024906b000634fc00e8f8b0b66316403d87cb0f92405c7f0902b112a037c0e085e70bd208a411682970cf61ccc3a387411f1a045c79d83fd20dd045e81d839b073a10a421880a9093a002c08b82a3104a1f943c781faa0df02fc66e906b000634fc00e807b0f9219dc6bb87cf20360f2c1e6906f098a16042bc855d0e06126c27f506fa0d6000c69f8f8b017e33741e6848b0bb2040476f8e1f1b7941ae64b8f7b1feb02fc1fd8cdc9aef325c7bd8f8b00da019c76f80d11b79000e64b8f7b017e33741fd8002847335dc0e04003817e337400180471b7a012c76f80450227096c11c4003992e3dec0898ea70b1e000c7c585b3017e337403d87cb0f92405c8158677112a037c0e085e70bd2089c33d86811ee23e3c08484751dbe20ce0f9880f8e8e3c4223acf8b192e3dec2d9882903b6092c1798283071e3c420a3c0f51065044e00180bf19ba044c6de804700f6044c4078dbc822700ec00184751eb2325c7bd80bf19ba02640338019022603d470c81931fea01ec3e48677077e41ac2628163028e397a7fac0bf19ba01240258e5f1dbe058c7fa506b80ce036c1e8824b0bb2429a407c0bf19ba011c64b8f7b1f161f2433b81ed1dbe03461298828800711d47ac8c971ef63e2c05f8cdd0002006c001802100463a9c79d85af212e3dc483590a920de36f40f68edf04a603444078828a15302fc66e80e920de36f2835c4751eb202fc66e80231e76008475385af212e41ac7b8509787fa4142835cc971ef6006c05f8cdd00423a9c0118f3b003e37dc8358f8d0b16038c7c585b30d02179c44a901700fd41ae2d784b705660ee405b81ce88eb3e2c64b8f7b0b6602fc66e83bb009a41ac07183c11c22217400d8023112a3cec84b8f710d02106423a506b817e33740268f8b192e3dec2d9906b003600f401d80391e763a9c6fb858d2152408c2f350a9817e337402690a9202e436a854cc971ef63e3c33d858d1026201c70580df1e22089c1c7828303e6092c853c8291dbd41ae05f8cdd009a3e2c8358dbd11823af476f885f0fa601ec05f8cdd004242760f68ea6a12f325c7bd80bf19ba0084011801f1d4e3cec6fb85af08860ee484ac4b7113e3e32835c0bf19ba41ac0108ea720df08fc769414b8b661a040a5506b992e3dec05f8cdd009a3e2c2d9906ca08b018c82250678b421024828505d80824232828c03d1d15411607f90b49d733ae479d502f8b4239aa806c0f51da53a560368eb89d230a748064e798b3e1d543064d65817e01d466e4c979f1602fc66e8e91192e34fc00e81f71dbe16fc6b28e791b7a03941298e9503b1409680b80749fb301ac8084e79817e33747368f591cde0fdc7b84d659f1607dc76f85bf041a3c4405f8cdd192e34fc00e8e911aca3dc470f8dbd020239e48354e838b360e6a73cc67703b2381c7ec4e6f8b9639ba70fc5bf003a039473c4d659f16)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc66e880f003a34fc00f8df700463cec00d81171d4e02b40018c5d18b602dc03184cb1cbd02de04c85af003204740988133039e2094123823b016e0cfc13380da906707b476f480f817e33747bd83e706ce1f245d385b71ade203a0f5c06503d5203e7bd85b7017e33741f383670f922e9c1e184c50cee02b472f880f1dbe3a7c41482bf049620860ce80e180c603840b6480f822e42721b3c0bf00f6337208bcf7b015a031c0018661017e337462c802106ce3d6402683e7022e019476f807b045b163c01087cb0f9240ac33b80df038220a41a4821504ad045e05f8cdd1ef60d9c7ac83e70042208469f81171dbe203c1164117817e33741f3802103e63c44038858f022d20860568d7300050d9e056800300ce0d9c6b98d3e86cf000c2e880ad00ce435405f8cdd00420d9c407c807202e01c21b3c003015a174403390d5017e3374010822d1dbe0d9c3e7807180e201ea1b3c0ad0006019c0f582bf04c617441e884c5017e337423a82811d0a037451b8e5f032601240a6422d9ef602fc66e802101be08a411682270b1e070400180ad04c606e4063866118b2074402585b90426095c4098677202e223403c85e701c619ec1c6828284af16e4025882903b60a1c1b3831f1042095a34ac467217d177e0338d7e8967008c852904a8557007c86d8d850fe509460ce816c815f21746b740ad815a05f4057424d8496353a0ddc5b90e8e20c2057c2511e2206ec05f8cdd1b7a011c0578f3b0046093403c87c90cee1f2c8158fe10bbe3b7c00182ab1cbe0b1c85b888103aa3dec1cd824b0d2e430408281111a7e10b47b842ab82de02b2128c37d1e2206ec05f8cdd1b7a011c0578f3b0046093403c87cf0f6a1f2433b87cb1fc202b42ef8edf036205bc0da8e5f05d20b1c440892505fa13e41ce424d9b7a02fc66e80e91ee209342b68f8e849b000c05f8cdd1b7a03a47b8869d015a038c0dd80af1e76008c2ef8edf008e01ec3e4867702fa05bc7888e5f117242dc7ac8f7b0806122a0ddc0af1ce5043e2c780210b72011c3e587c9205619dc06f81c11052076c1438349049a0944066c1fb102e08d2057c0af1a7e36f405f8cdd019a3dec8338f7101d239fc08740cd819a02bc69f80bf19ba36f402383fb021e038c0748f710886030411f880e821f20cc066c5df1dbe02fc66e8dbd008e1f2433b81bb1ef616e406681db2172043c78841bb8f9e406c3e48ba7015e34fc05680410bbe3b7c00185c70b42419c7b88e7f1c123d641ff83b709360f2426285030e6642d2066d017112a1f2433b80ad0bbe3b7c05f8cdd1b7a011c00185b907f620a40ed85e90bce092c08787330e8219ec7888f8d03760aaa057c0ad0082177c76f8dbd017e33740578f7b0b7203348468f8d0b160fec3a085eb1faa17a2066c5df1dbe02fc66e80af1ef616e46de83d30bd61f2433b804703b6043c0668f108377160482c410f8bbe3b7c05682c702de397a066c17d015902be6de80bf19ba039400e85df1dbe011c0668f590b8a0f940578d6320ad02be05680bf19ba03347ac83e50b4236f40728093003a01041da84270bd61f2c3ea80ae819b168405680030b8e01041ff83b7095a033428d9011079201ac27140cd815a168402083ff076e12cc73580030b8e029c62e8c5b08aa3b5434a83c90aae19d4138848a815b177c76f80bf19ba36f40238df7003e35dc788810f01c601d43e580cd1fc2397c05685710b8a16e47ac8f7b00d63ae4097c01f07e240ea056c0bf19ba37dc6bb8f11021e02b47bd812f1e7604447b883ed1ba605161018ea6825f37dc05f8cdd003e36f46bb8f11021e011c07180750f9202b47bd82031d4e1f2c81580030d2e3a447c685c7174e42a2056cd771e2202fc66e8dbd008e37dc00f810f01c601d43e787b50f9640ac44c8ea7028a3cec02185af02223dc4097874705fe0a5c05681ce825f043c0828dbd1bee35dc78885df1dbe02fc66e810f008e007c07180750f9219dc0ed87cb2056226475381451e760bc42d780431b3e1f5469f8093015e2d9c0974145821e05140888f70828b02fc66e8df7003e36f4023810f01c601d43e58fe10052041469f40cd8f920efc33b87cb058e04540ea80cd0289043e0878df7017e33746bb8f110bbe3b7c00f8dbd008e244c2b88d651ee203a403a87cb0f9240ac33b81d9049603ec1418227015a06ec75340fb81f6000a056c0bf19ba37dc00f8dbd008e03a403a87cb0faa089c11f8d3f012602b26b2c9130ae237dc05f8cdd1aee3c442ef8edf003e36f40238d791aca01ec46987cb04961f548158283044e06ec8638ea69b9f20f41c241bb853606ea6b2cdf71af202fc66e8d771e22007c6de8ff51ef635943e587c9040640ac33b8ea7218a0a6c1258e96922737dc05f8cdd003e36f40238dcf1ef6244c1fd807a9227177c76f8dcf1ef6244c7b88df71af202fc66e8d771e22007c6de80470f961f243ea902b0cee22644148ea704960a0c11390c7847e34fc04980e50159373e4898f711bee35e405f8cdd1aee3c4400f8dbd1aca1f2c3e4902b0cee430412590c49acb02fc66e80471aca01ec07283d31b9e34fa862c5df1dbe02fc66e8dbd008e07640ea85c5058e3d6472f84031fb135e634e8002922737dc05f8cdd0bbe3b7c00f8dbd008e000c0748075202e2254489867b0d2e3dec2dc83f90bcd) (ReplayFast.packedGroup 6 0x1e43e48677174e074c07e88e883a706341ff8c250b8a3a7c2b083c303b20afc5d684c504960382085c0af166a007407583ed1fb6214c0fb87d317d2012c03c40af80062ddc0c8818d00b621b2001c003166a039c08588ec800702bc6008003003a063c1fb81ed03ee17ac5e68c430f96163c7f0902b03823f6c7488899052e305c62a8b8f008212dc09e40af83e6000e1fb85eb1b1a024c073804717d22dcc6288b51175a00742f587cb0f92405c7f0902b174e033c44a8e09184a000c7f18c43088a04541068b8f180202bc1018bcc815f116c2948517014e11547ed8e91182e02bc0208e6a8007092c00e82bf058e074c1678c010006083462181ff179a10c42c7867b0bd21ccc82d4b5197d2007402383f70bd61f2c3e48fe1174e382461290030cee076c15f8b50a00715c42dc85c31886316c44383ff20c2305a5a8c7c9174e011c0c7818d1c123094035816d09ba02dc7078b5096e7094c2df900296a305dc60047d987a601da067c7d90cee07540678141001510c61fc85b908612d0e2aa819a963316242f3481b9036210258acb19162a03940738b2c962b2c540748b5096332c645a180eb16e5352e0c68d4aa18f0074862c4cb022d42362d3803708164232860c18f032200dc00c50bf8dbe1b1a85cc15f03053ff67fe86569d7300fc75c50b78b061972347c68f0b9e4022038c01d00e142d602683c2a16316dc41850a98b4e423284ec2d90e5142562da873b0bd1423622083b4a0f7013403d506b831e41660c88018a0af15fc32e50258f7e15da80fc4c9022d3fd602480749faf40944034f9788660fcc1cd4f8f8736361403c4f8d809242c27bdc0e31f8d1fb62a183570fd935d62648d750b813dc609d830f030518de31b86430b093d663b6861b0a553cee23d83a508353c4623d86470a8a123c1d085f109723e5c3724edf891e12ea75cc2b31ce53a9e32086350b091be637386f90b093a8e2c085790e053a5e20d84130b960f422f8c5f1078a1042742c5210a36138a73fc617084939ce2d681ce9cdb39b453f82f514d539b617b82f1154d397e1c387929c2714cc46448b7842a22da092c497024937de1a98fe49b8f14442714dbd8cc6367e1b885550f291a1e23186869af31b0424c47bb8a721eea6bbc7990c8b1bbc3c341e783ce3afa31cc6450c72161262cc55118b135961b287929ac70d2c36a877290670d644194d618cc61e526a9c51b08a934fe2d383b699bb3ec43ba4ca18a421152415c82b0f25323e09d84bc85470d2c1518772906714fc4194c8d8b560ed262ec493024920ce3ce883298b31c2c3c94b6783860ada3e0c7c10d11249624784e09227198c34348338c923f92343c6870f29209e1b887931f3a066a410c5d507910a8e41382a2901f123c25c46998a6e1b343b946739f7a1dca23ac7150f250d9e1b5870d0f25099e2ea90d084cb010480542478b4a1bfc2c18654840f18c46a041f180d60f2a0a2c14503e2016402b8c8c83e305146508055191d0516024804b009a384a08bc04b07ca171403d8d61078503ee203907a817f3a4414e8ea2815f167c2d08f38815b00bc7488fd72095000e00180ad04ca177c7ac80af03ee083405f8edf1e221f2433b8878817f07c40a28246816f02bc05b820d1e2102de0f88117028a000c13280b7015e171c05f8cdd00f61f2c8158e911f1a03ec83541f1800602b413285df1cda3d6208bc003015a09942ef8f59017e33741f280af1d4e081c78880bf19ba000c05682650bbe3d640f88edf0b8a051405b836711a61f241258677174e045a132c3d3016e02fc66e826500f6051605780bf19ba00840a24265815e099c1ff8f590f9219dc23a80b7015a000c12582651dbe139e2e281d888eb02bc3048474822f21e474f83c3022e397a133c0af0c12182c30183d30006171c05680bf19ba3cec0118263041a080c7888ea70b3619cc2c182470f963f84815839d1d22070424d84e71f19091e05b83668477092c08bc2bf098a208205bc003015e171c05680bf19ba0114024804b009a397c76f8f5904ca354c74d40af817e337408b8ea7015e012c41940af822e3a9c0578f591ef6000c2e880ad00ce435405f8cdd016e37dc00f83670f9219dc13181ff03da3c4476f90b71cbe03f480f41eb823a0a5205bcf7b015e3d6400185d1015a019c86a85df022e3a9c05f8cdd016e3cec20d80230b1a01ec3e590171fc22254825839d1f1a126c2d682b303d61ccc3818f8f0b061a6433741eb9ef6000c2e880ad00ce43542f485ed0b7219ec76f826508e902de00180ad00ce174408b8ea7007e3dec86a80bf19ba317462d80b71a7e007403887cf203608ec412842703d616e4419423b800602b403385d107a2131486a849b096e140c3a08f8c83d702fc66e8c5b18ba000c05681171d4e00fc03380b71a7e00747bd85d121aa01c480b88950f961f542ef83fd1ee203ac2d7817d1e221ff47c682b3039e089c13180fd1b8e02c2057c1171d4e3dec05f8cdd0776203c00d8023003e007479d8df71a7e16bc0579095076e20942218418815f3dec2db80bf19ba0f9c407801d1a7e07ac12580ad0132225480b807f01c6036c03180af1cbd07ae05680bf19ba203c00e8d3f0132007c6fb801b1ef60f9c2db800304760f0c42d885f146e2f243e988291dbe01940f58019057e046c81c8e5e8477)) (q (ReplayFast.packedGroup 6 0x3002019c05d000630dc0548b35080a30942078c430102305c0578bcd0b3600bc1e9818f073a40ec24d8b8f006604f40bf829718021d1c70240a9815230940408c17015e2f34017805d07a6147c29280c309c241ec02e806f0152020420b8c25182e0f4c3e587c91fc22e9c8448e9d18aa127c62d40c3815230940268081182e02bc5e6859b005e01741e9816f171e40ec6c290da8153020460b80af179a00bc02e83d3020201ec08080c3171e02bc5e68003186e01742018c430102305c2cd802f07a6063c0c2818d0f963f84815839d0736070406f849b0a6a127414b8349027a1cbc0068b57045202ac21480a9088a0a240678b77045a2374088816f175904460ca81971071043e27c895c8203000c61b8045008e2ddc067c1011f8d030e0578bcd000630dc02e84031886020460b859b005e0f4c81d82ab10a6011402387d316ee3dec03f40af8102305c02e83d3000630dc0578035007e2cd45c780c3184a100c6218873019e214c3e9807e819f02bc01a8b35001a00ec5ab80e301ca10c2061c0af00ba00d41dd80810406105a057c0c3015d032639f8d7481870174061808f1669030e0408c170b1a01741e9818f0322008c00c804505562e3c03d87cb1fc20e74844849b05ae3152040c003186e02045ab81070d2d02060018c3700ba102c59a801d07fa30940268409188616dc1e9906c80d312dc16b405d818601a402e8b7700ce016c040405f8b320a8411c405d80d2030c02f8bad00ba01ac040cb3507ca309202fc0c9182e030c0068003186e017c0408b35004200745e68b570b5e3a2a040c0c30102017c08780690192305c0018c3701c601cc34b8b3516ae009462f405f80d2032460b80c3000630dc02f80e30d2e2d5c0728b3500c2083c61283e31885017e0618083000630dc0648c17045a1a5c5ab809300be2fa40618045166a04443e480cf0496094c6a78c508223030c0228074821f030c030805f184a04fc5f4851f065e0cd4292818109c2300417184cb058e248a02fc069018601b402f8c25166a0f9c5a84069800630dc08880c3071a01a45d6806516ee043c59a80c9182e01140018c37031a1a5c5ab801d01ca17ac04988fd0f96078c222814112390e360878b350192305c0618003186e2fa41c68b7701fe019c0318697184a2eb48638b56871b000c61b8111021e2cd40648c17000630dc34b87f316ad043e0c680c3008a000c61b851f0a4a016c02f806100ba04345bb8be9184a2eb427085c5099635bc506893710be032c7f840c9821e030c0018c370a3e1494088838d166a016c02f806100ba2ddc5f48c25175a13842e284cb1ade24dc42b80c918bf05ec5c7438d81860e345f48023021e011403d87c9174e030c0348bad00da30946b785b716a307dc621438d8046043c0618045071a30045a8807b175a1f2c3e4901700d63f8433b8ba7112a30948448e0f0376315462d8c430b921aec3a58f98871b000c61b811107192d460878b510186011460082c7122a02ba5a8c10f01862f342cd8023008a00340c7807b0f963f84815839d2076070424d9091171d043e08783f11669043e061806107ae3092061c0c318862d4460b83ef021e2d5c1168fc716ee317c3f98b3498bf41ac5a88c170a2e149401984bb171e12944dd4b51831e064400c810f16ae08b40618c43006e2cd47e38b7707f61fce07288e8821f000c61b81070186310c0018c370d2e305c835801b007600e45e68b8f0fe6000c61b8697182e214c3df810f18020e361c68d4b18bd21b67d681be8d2f00f42218e1c88633f1c5bb422d8006044461b41d38222121a087c59b032206fc7058227171e00e405d40c3800630dc80e8c25041e2cd4014c3e51371000e0c7819100062d5c061803d003200a4087820f1885043e014805d175a017c5f4810f184a0f7c45c820b1801043e061800316ae00f4014806120d500a60018b57018600f41168b7700522f340c28b35004203a402381d30ac22fa44368c01086201e473d87cb0f92043c628902b0cee310c34b8e911c1e41f462a874b18b521b659a83f70186000c5ab803d03a615845f48b35045a2ddc02380e900522f34010818500f2043c1068c4283a72cd461283e1045a2ddc0748029179a008470885b70b8a074c6214561831e0644036801882070ffc10240c380522f3460b859b005e116c28b8529089e08b45bb800316ae064443680e302062cd41f6804700f215843e582271fc2030c01c812f171d21b622d85170a52113c60b822d16ee00a45e6800316ae042c70e822700622cd407483ed008e15862cd802f1b1606fa116c22d00062d5c07b8fc700ca15845f4484f84c603722b0cc250b8a01640018b5701ee3f1c02d8b3507c2063474780dc845b000c5ab845b01ee042c0c8818d00ce09ac06b410b8a52145c0c880c10176041601e844e8053000c5ab803b032208fc08280ba8007000c5bb85610052213c5f44029821600a4057c203188500a60578b3501d6007402580790f963f84085800316ee116c2948517014e11540c781910bba00a460b8eaf110a019c20c410b815e2cd400e80eb000606145e6810b18860fe42c7886d17d2012c3c7822d00f121b60018b77109f06440c6806504b6213a085c10b03a707dc5f4410b979a042c60b81d30ac302bc218c3f71669074e0578b3500960074075800316ee) (ReplayFast.packedGroup 6 0x3ec467a51698dea3f2a6bac36f1ae9459e2ad9040951f1b34547516586a608b28b1c719092a137a885c7190e3a18e2411c5d51aa11fe6185891c84ab1fdc3fc831f10460a1488582548fe70d643f951619f42449a8afc359067d45762a0845708aa0e8424551519d9212f2583c6d1160d1afe35f86fe8d8b1b1424b8294a18b007c862414d86321d920a4c34322a1001e0a680070291456e3768e98a2b31c843b251578402060a116c5430459455601880bca2a716e40ed515186ca453e17b8382a29b191c3c1514b811e060a8a4c3e50b8a234a8a3c449097145062a29140a28b1bb43b051438d761ca28a0c64d0dd61e0a6b6c5450f121e1c31d864d1ad944fe2e58584a27b1bb43b3513b8dda1e0a0b4c37702d144e635d8ea30e513ff60ee8fba9daf16947fe4c5b88f63b5a3decffb0a421ef201ac03503050da61b48c5aa26f15e437f51358b3e1bfa886c6f10b091b76886883c8db31b742b986d8a267346465580e51b1d08ce1a2823290930c3c4245131857200fc15b5061838e4182897c55506e20662896c3570df6150c3c54b4386e22d0a895c3d31759362e2e78d8b003144a61e28418a24f0d7c1bf51258e1239c2891c5a30b3e0aea890c48f1ff70e847fd511f80b6386288ec5a90cad42663b6909882cf123c2a083a1097105860b381610031446e01c803b057540b62a0902ca2331aec7e186fca22f125c2955115870e444e1a28384a1bb0ddc86e5111856a16b415c419f833e43ca62fc28b18bd0896112833ea21f1514323878aa21b3e6c41c510b83a20b9287fd0ff0ee9422609b9088a2130d941c251078ab6069a882c6050ecd440e3038766a20310ac5d650ff8a121e520b4c55b02d2069a87ec5d50e5131f60758c7ca1f719d42ed415b82b6079a87cc5d30ce135ee38588269aaf35ec1658d569cd7125438c86e31cd543d614582e296f72dec59f80e516bd42ae8558d20a1df1724394503b893214aa2a9c55306e211d40a1903a9f3b0db47ce50ed854a0cfa874c60b042543861e985e89f3b198c6ba8f9d1b3d437e0f282e48f2319843c850dd8e4205a417350d79b561b6a86ac3470ee5434e32487970225432e33086b0a1931bd4863c13b057542be2e787308e3f0d5438f82b4a157039465750a98c0a1062848c52109c13e8e2a98fa2a113071c15d507b8df63092836c1d1018e0952830c1370569416e3238788a0773e740cc503786f203120a7c13b051a053a813c4331dcd40262878d52a0071db410e833e839b0d540e686f3056d35d62aa8d748f871f0c0774e718c0a1d8a0aac1551ce13fde31582150465053e0a78c5c9feb3e840cc4ff186da066a7d9c18f051a3eca747c0d51d1d3f6e0e5813705753ed6065836d192d3e6637e82b89ef715046834dcf9f3e373a424c28b03ba212276bc3a108a5077e7d0819a810f077c04382129d1f034c00c4e8b82de0ae2741c60b0ecd39ae14786c69c23182c3b14e0b8eea323e64788ce8f831f044204e058a820e8462884b89b97028404c84508f871f0c4214225883e10841124d8b843e09a2085c5170a52042c22a4d8580ce105a6bac0cb0335358e44d88029ac300f41dc4d4f911e40ac0de4d4b8836104403083d09a0f0e842274cfd843a3e5264bc5530335323e3e2838498bf0ddc19f4c5b828631562a9819898a314842274c43827612fa61bc28b02ae0b9a612c3a1097d1c7e19982488cdb1c6c38f85848cd719ac336858492270dbc489469588da1a523c7c3f90f1d305e02180ba929315144a4472f87b21cba096c02b025910a61ef842896e701445b940a98d4a02a258cc5b9163130061f2907a85570fbc155472d80a61cb20a5c3df02952fa62cd8e04979b0fac67e486b87de21aa48ac3ef12292d9e1b78d608b8f16cc2e344458b161112218c5990861040e2d081029247007c7fa48278aaa209a22cc35516cd06261fd845881a3012c06841198312046241cc555124511d61b5847482270d5c41c406580ca044a02ec10900b92eb60178e8289cf01642734b8f8a6e358a5bbc3f12111133e2e88c9680af015c26742a98e76372a08ec2a9023917ae2d585ea96af01b47da4b5180863b5a4a4c769088210dc4a48fe4966b0dc47cf8f9b0aaa248c0cc8709027e138a506c53108c6158a49bc8cf0f8a1bda491c3710f2524760ee8ebe88eb154423a48fd8a7a11fc2b743cf8baa13441e748c18dea12f243ac1a30f252166287851910971bd4647484982ae0ddc17148398dde1e12414c3470d311fce3298788889310ec224852a8e5f008c2c685b700f6231c3e587c91fc22e9c1ce84ef216903d607a90368d2f00842c788c6825b129c150812c823b0474857468d809620a22f5c0411a0d171e2c488748a3f103442c449d8ba219ba222c5b50e6a17a2218c2a1038110a602c814a871b00341e6438b8742106a16bc84b03b10a261c581d884730b1c701422d8dda1e1a114c06302d9065e0ba84e282230164088419580b223020c2c02f0b3606fa0bfc0f51c31050634685c7201104462e290268203166c70540cf87fa42a2057c3fd015d030e7fb8774815f110444240a98ef202061c787a880671a44019405d848a111c06040338ba642aa001c05d000630dc0548b35080a30942078c430b6e020460b80af179a166c1e9803310923f845d3888f1ade3c645d6874702f2))) (q (q (ReplayFast.packedGroup 6 0x405c03a80e301ca02c412581d90aea3532058c3e5181636b40ce80d6812b00243a7906701c21ccc3a5860100ee181c0fb80b3016210fc6fc849b034a049c00e804b0406366c14e85991d2202fc3ff880505820b0c16387b511620bfc36c86db068e1adc1c2883d0232002c0c5809503f5069624d801d0e9e1d2c6fc80770e663ea4096829f0f8615c42ba86db11661efc0d247c3803a012c70381d904960f9472487c300ea039400b8dac8f8700743e584dba056069674882031b3504b61f28dea81c30f9469640b19bf20f4c1da88850036366c7488807202e02c2059c3e51d9902c600d804b00ea038c24340098e9e1d2c6fc87330c0201dc30381f720ce0f4c63d8ca7198e080c6cd829d0b32009c40481c1057e0b1c3ff8803100a325433b87d70fd61ed445884e705fe074c01384270882337c1188009012602ca004c44119be08c421b842704962cfc5a0845b190a00246458041076e3b5426d81a501c1002601384a7025a1b6400486f70f8602c207fd17101c1005e07f819d002d20264048e9e9bf3338c1f28f609bbb37741f283f71e9d377666983dd198d366e64e83e51d251f563ea8f4f07d23c926cac29b053a37e2605cf611d9a45d4724492387e23c9242dc85b19760fa4669485b87ee0fc4798485387ae0f9465d47d587760f748ef40cf883e115203bc07707a6214c3a9874b0e9e3c6c30080cf0082010c01e80371bba3a04657843107ca201c77b9017110e1f544918e2c819f083c65783f707ca3c0c77b9097019e39bc69087d51e26365400e804700ea1f2c8158e4323d501de3a9874f00ee32bc8f0874f0ea6214c03b8caf0a3e3bdc300874b1e3610348f3873303fa3acc2e28d9a80ef1d3c3a9885323a638b403b8ef709961d2c78d86010e6607dc7598dc110b6406c281860b23cd01de3a7875310a617241ff80770faa419c78180e9057a36523eac06f1a4242ac0758e6f1e0501de3a7875310a601bc8e98e2d20ca40bc21380490c02302c7819097019e39bc6908f131b2a007404980770f961f54058823123d7080c7404c0b8e9e17243a587530c02214c8e983ff00de4194817845b23d60edc6058c0d23de10f48f88ed4a3df214c30083ff0e9e1d2c3a9806f23a641941db85c9205e47ac2568541181630348f7844923e3135c1e451ef8c02172422a8821083e47b638c8584a3d701bc83283b70a8247a67d483c8a3cf126c25383b7008237728e9c8530ea61d3c8e98ef707fe221a8e9c74f0ea607dc75987530e9e474c3e491e5974e38228f1c02100f1474e02690db02de3772429c74f0ea63bbc3a58f1b041e32bc5bb88530fa6008c8e981f7215a3aca6e0c5c51b8147860ba8e2ca3a71d4c3a78eef0b920f4c8e951df9e620f5c7a751dd9dde3d047448e3b1d820b1c14e82faa3b71b6c2ba8e069b5736ac0e051d98b7a3eaa8ebc29d1e593bfe0028eff1bb30a846ec51d580c2407272fc3650aa2397c8c44c8f8a9a323c6b251d387ae0fc465790d11ded47461908323110e2d5c17151cf9d9a0f5c76051cd8a9e158c0d18838a397155c49251c98a3215ba8e3c36b10eb153443a51c58a8212e282fc53d20be15ba8e1ce9307ae3a228e0c53b1f5146fe18b87a3220946f62a6834706ca158c43d887d11063e6c46287c51aca1dcc1c187090d920bbc3b14fcb85160c0c7e54cdd868e18ac66e9112a3771bbc8cc51b98c8e46ca8dbc3530f3e416a8b2c79b22c946d627e88e8a3671e5c6c651b186860bdc422514f8686453a8d7c3191d0541ee09d907a8e5f013439740a98eae02a2600c021180142261879088886300ac21844cf80d6133a8d6c02100090b4601582d09ae3018c6b840c38a66030a49bc9370f7546ae15b91a9a0ba0ad28d3c34d0ee5430e0af90c2a34b175439850c986264322087c10f12b137ee0988dfaa31716848c551a38b560ee27f8c0cb1fe102ee009800d017546862ec8584a33f00f41da4d61889a35828cec2230c41466e2908513097946661ab878a991f323c46c487590ea158a8cbc54d1ac946561958321056d464e2a683650f6d46461b2825ea31f14cc4e1518d88ca11ac4db4135892604d262fc18d18bd462e01e83b6a3130d1c884511ba23638da6fdc4971bf5461e2ec863695a3057c87a4acb88d6119456584f915a124e644283b10c1e16ac15d445d88ba24e2415c5a1076d0b4e41582d2a30b0d943fa51838a6214bc4e350b786ae1be43c5493d8a8a113a146c28d127940ee2be90b6927b0cdc147903a88bb117449e4135851a04d26fdc28d1bf5415e2bc9056a30313cc4d9517f86c60e128bec5330a62273206bc00f001a035a8bdc5330a5e277a813d0271df545e62d383b09ac3169c6b04975868a0d1c4ba5177815625528bac2c7017d077e1b181dea2e7015411c5171833a060a8b7c5ab0df91e3e024878e991f20ec2b148298b0215e437e47f5868e323c86a47e390520d1c3f1419b8ac61fd40cd4ab7956e2b1427b8ab894b711ac2328a5a956f13f427c8ab6a2db0ae435d8f99a2223e6289dc015001a04f2886c6e1221921161b2884518b136362a1913a960f125c3614a958d1a36340c44a8f8b5a1bfa114c229160e2a52114c6cf151d005e00b82289a8335040728dbea15742ac6ca40d9801e003406c4017802e005406b46c38d860a528b5c5a50e093ec61a382f1171e) (ReplayFast.packedGroup 6 0x12745f047fd8eda1da43fe45db8096383c33b888d1026405c39e85b5117e0a5c1fd878100f601c482985870036073c120823f16b112763b6849c8ae7080c1008b3316462c7c39e85db0ae620b459c85d116560f8c43f4573a06a19dc446881110e20b2439e85b90bca15cc684482d8eda1da433d867d166e1ff6120911c8bb740d433b888d0b7208043b6876b0aea2ca42c685e50cf616142d48b370cfa19bc59c414584060cdc19882e304021dac0a285db16662c8c58f8b3d0b722b642ea86770aea1ca44468b290e6620c22edc76d0a4e0cf428e85150bb62f9c5cf8bf10092175441185750b5a2f745f788530c39176e02585db0b6217546258bb515b2204c33b9017111a0fec416461d87e618722edc04b0eda1dac2ba85850b0e16b42ed887911021ff43984881976a319c3a182388ffb16e4025876b0a3a148c27187290e6608e42f48ba317661ff444748798bb630542598c4890a71f2c3fecfe116ed176e1fd83f118290516101833706620b8c10085db0aea1f9c0a2876b10f21ff45998b23167a2ca416387290b1a1ccc70147fd90f2214c3fe48798ed62eac5da8ba5174615c43988729098a1ccc1e1904f2161214e163885310f22b6461148538ed620444098a37202e40e403d84c500461cc460d47fd8ed62f9c5f08bf117ba1ca42c680230e66231a2edc201028a080c2d885db17ce2c8c5cf8be107ce429c1f3807100f62d2400f823f17063ae45f787fd105f41bc44645db8b6208040a282030bb6173c6258b3d176a30b41f38ad9102619dc80b888d105b01c403d87fd16ba007c633823f1d722e5a2edc5b104020514101833706620b8c2ed882d058e2c7c5d58ba507ce214c395882f10b722345d3904c90a7147429184e0905b147429184e10b62076c33b888d10221ed42bc820304021db43b4872b0e66216c416824b04d609cc32b885311022ccc59c8b37115b162433e85e490a716c410088531666414c59b48538af216c4469885305f5216e2d882011846216c3fe8c310e9230aa42dc3fb165520b639587330b62076c33b888d1026405c40887b5146e15e41018201105e20b433d827b10b622041f18b32910308041f382fb0a3e0a5c5a8485b840217b459982fb00f6214e14b801b039d20be58f8bab07ce1ff45dd8749176520b641683d3117120b639587330ed220b44178b39188e0f9c81c82fd1cbe2aa2417c663155920b62658a5490130b241678ba090072f6c5d08bf910fe30223f3c7e716520f9460747e787ae0fc459547d787de0fd460847c3981a1cf463647bf8e761d1c60446d987c60fbc60746b78baa1374398463397f201645ed45758eda1dac2d785848ae316dc2dc8be08a3f308c60a83db1665136e72884791049135e7d68184896b16ac8e042a58946165c36d41eb854a07aa246c5b90bd110fe3a58eca85ff19fc30882310c650b5e2dc82d68587198c12f412988de032c09442c186c6153c3db419b869a18ac06141298a9e14cc0cd412786ae14fc6bb40d785ea449a059c115005604a43f384b50cee201c44081c0801301dc3a9874b0e9e1ccc1e98607001202cc06b8127041207f476c8ec11dc639dc2cb84a3239e00bc74880fb100a201c262901b10a214041cf855d084e043424641278e9e002409381a590a6248c66341278e9e0f4c00480d7024e0fc40c5d005194d049e0fb8ec081af1ccc3a7874b00ee00241e980d71e82083c101885319763a247928021110e02fc1638e3a81af1d3c1e983f107ae035c443820f198d035e093820301ad049e399874f0e9601dc004875301660f5c1f88f611eea475467140d78e661d3c03b800907ae128c06b91c31c92038614e812c81af1ccc3a7807709460fc406b829d025a083c64a40d78e9e0f4c2e490d1193902ce1e9845b10b61f5410481fd01f6221c26280b307d23d0474491dd1c7620b41638055077e408405f40b387d23b02004c74f001202cc06b83dd01c237740fe8ecc81c3147c1fb8e95194d035e76c81fd1d2a3772059c0090e9e02cc1078ddc816700243a5874f0316035c0598c3f17ae0fdc1048b3e81671d3c3a580090166062c06b83d3110e049c03b86010b921ccc0d283f7000a3944442849b025a0a7c0708df0834b02cc28f874f0e9600240c580d707a6221c09380770c0217243998c9d1ca2221424d812d053e322c070c3c90e32135c0708584825b0b1c17d882d025a19dc440418b9eea0fdc28f8ce281af01dc3a7800907a6221c09382c70c021ccc14e859901ae0edc24d82fb025b20bc41688ad0cee476a093ce5507ee147c64a4119866a0cbc17140e1883e3b5206bc01b017d02ce30085c90161002630085c9001202c63b5876d0b090026059800907a6221c03b874b0e9e1ccc0588c6917723a545f980d7041e2cfa06bc2c7003a02fc1018bd681630f4c00480b100120f4c2e4838c81670024833874f01663a5468a40b3a0ce1d3c03b83d30012221c6808b5f0e96351c5b08733058e02c400d8043017e344a058c0950c021d2c2e483b7076a10fc21b8ed523d1025626b88208013083c3a7874b00ee419c6fc800901c2007404a84db10190256004874f20ce0384399874b0c0201dc30381f70166012c0588095057e3a7c0ed81d50b7e092c33a8f5c81630074059804b1bf20f4c1db8e510082366c096829d0b323a4440288071162)) (q (ReplayFast.packedGroup 6 0x126c1598704828b0fcc2c6802317c2123444a90170289052e3a38074828f2fc4084c04b0c3903463b68527067a147428a8c1b1046303a057c0750e8e01d405780d1049a04241f3814b05f200741df85890b16315c0a390ac877f0074463424d821212dc12642f985f215d43b485890b162d6c62b823f089a415a17cc075015e0344084814b07ce0efc246423b827639420a5c3e7009a15d411d801d169208fc5a88eb917de162c44f888d112a2e9c80b8e9d00fe2fc407185cf17da3af40a58b6d17ca110c88d423b8476231c120858b1d722fba084c3e7009a04245c18747003e436c11d8147a02e1ff444a867b0bd904261f3804d077615d42ee82010212106482483e7003e051c5c58d0b21062e445cb85890b9e10a45c9410987ce15d402182f9003e051c084823f0886420c71b8b9716c6173c0ca8b9285f30f9c838424d87ce01341dd85750b6216bc02185dd04021dac3b483b91ca21bf4382841908f61ccc14b81c30566110c220847d028e08ec03d88d30f9e092c3da87ef050508ee5f58589118d051e00e801f16890346057820100ea001c5918059040215d42d883e30e8e420c59e85cf167220b40ca85ed1636223433b8ba71d3e076411d83c280d3010c03440af8aea16bc10080750eda149c19e851d0662145419b80af16462cac41185d105ca2cf459c873d059220b45a08aad0aea16c4100827b0d4a2d4459b8297115a3e2c44940af81a202bc61387fd0d4a30c2057c0d100ea02bc2d7876d0a4e0cf428e85151046051c12087fd16a21a9414b87c317ea22fc636414797d621e405b40d180ea02bc00380d10aea174428e85af0a2a1db4293833d104601ac2c485b1049a1cf40c985e5112a0fec80b807100fe2d2484b8be501d2051c5b6424d8b1215d42d88bf118c6012c1fd87bf20a60b5c44a8253202e2de4038807f05f22d72068c58900ea02bc2ba85b117c2064c61685cf1852093444688950cee405c0688b7107f601c403f8b4f05f3038c11f8099182d09361fd8b1883271cf4819908a815f15d433d87fd015e2f84613804b0b1219f461485cf032630b2057c5750b5e1db4293833d0a3a145441185d1015e318c33e80b6815f15d42e880af18a62fb42c4804b03270fec3c040af8b5e0e5433e8681015e30e4845909710262d6480b801d028b0fec8564075800e08045928bdb00ea2fdc2ba814517f2172c2e88bff180a064c2ba85d1180a172c5ff806b00860be444688950cee405c0688b6f07f606245c2811b0032026412642f98aea172c5ff83fb05f105160a2820317fd051603a8bf70aea08045928bdb00960f9c0a282f9077f479444642f99632300c3fe86a5181909360388b4a828b16c433d87fd180619f43418c0517fa173c604873b20a6223433b824d03b101d603a8bf904062ffc100872f164901d63b6876b00ea2ffc2d1913e80eb2f6c0038201164a012c03a8c090b860fcc0a285d1180a15cc82381938cf619f43fe8c02828b16342e18201164a008c025876d0ed616142d485ad0392300c60381930d6a223c44690731fc219dc3088d0303b230145fe824b0d3a19c203ac76d0a4e1dac19e851d0a2a221c26e85d510460f4c39887270b0e180415f87331c062ffa003c20106620cdc1718203000e2c945ed8bff1742012c2dc814518120be41df8bf7093a16343b590470bd219ec39987fd11a201d460145738096127644a90170c390efe1008b2504062ffc17c85b90eda149c19e851d0a2a16bc4118bf9105e147428a876d0a4e0cf42d7882317f20804592820317fe0be42dc876b0ed2227c60383bf038609045478c030e66414a1dfc51d0a2a1db4293833d0b5e208c5fc8eb9218a2e1217cc3f307ce2fdc5fc85d50ae905161008007164a2f6c0258ba104062ffc81a88130cee405c446814507f611146038eb921b62e120c9c76b0ed216341f985e9088a1ccc5478c06828b080c0038bff04022c9413d824118060fec2c48bdb174240d433b888d0e1216e440185e7093a01d633e8c0480af00742c48f96800f080c100876d0ed60514384857300ae2f9c5d5804b0592170c8458811102628dc80b8075182a008c03d83d30a3e0fb461a8193052e0be41df81c5000e16121dfce73039e31242bc888b098a0f2217cc00d007e2e343f488a08327422c40887b505921da445f82f90e660df462786af0f5101d61018be72116204c80b8811146e0b243848575000e2d4414b873f117d001e1018be7009609ec11f826b04f22d5400e807100ea0f4c0728b7521f603740338193079613140034057828a15cc02b85db0ffa214c5f585890cfa0fec1df48538bb61ff439e85b50ae6012c84588130cee405c44688ad117e0a5c429861d1831214e3fe8b51047e2d641fd80708bb71cf42da85730cf609ec2ed85ed0bca0fe41f983e70b1202bc4298c110d5e307a429c85316a102be5f28bdd17c202bc5f545db8e7a223444988950cee1ed480b908b173e012416582fb0c3a0a5c5a88bdc80af05142b985db00ae2fb434d8bf480af015c43cc04b07f63752429c297117d176e02b87fd10a616242ed8bea90a71cf42da85e5111a19dc1df908b10f22fb21dfc5b50e7a17941df804b0f010efe44a9017111a0efc5cf82cb099a40e202bc73d0b6a19ec3fe85db17d62e7c5f6858910f217a44468ba700ae214a43cc3e710a7) (q (ReplayFast.packedGroup 6 0x2d3c0fa8bf5041e313c2dc80830e8e0f8c1f78c31183e35fc8468c6518c22d2c4564b4f96b22d3c1078c4e969f2d3c6064b5b8af21c9a5a2cc0d168a083c6278b4f16b307d45fa4b4f800e2f642c785b90e8e17a45a5c88f111a40ac33b889915b22e640b88bba969317240a54b459882083c1fa8c4e963b1bdc7d08d7495a311bc3db4ab986660c9415a472d81261cb2559c65b0b4e1142556c36522252aa63858d6485a70a1c1694a558a9a2d9a51ec46f05870dbc16149238a9a21e2469c79b022522e63d186050ec91d0e7de87ba8e7b0d8c88947398e7a1d0c7c387391e191d0e39a87431e391cf678d8f930e7a3e12322c3570c8922d6178834322c20da2160c533068e0b02459c361070922c61ac8fe491170ddc61b48898dea310a440c6ad09151e7e3cf87ec90ff150c25d487988ca158a42dc709232d214e2ab84de90631c143b3482f8aae1382086c10d091520b629f88238aae15ba401c58905ea0bc46a788ac8ffb16fc70346d780423a442cc829d100a22c436b47ef87ca0fec1f88f208fd30f5c1f18cb48f030fbc65f47179f5a3a4235bc3e907ae32f232ec30315a104a61b681288bbf023c20b45db8af215fc32c42a58b3200bc6d582a480f3011c07483f900f116a602487e48b27163c2f345778df63f2a2bac34d0c5614cc3ba45738976323425e451f8e8602fa1cec02f073913062ea903e89531c7426f449d89962eea23ecc0d0e8e313a200cd6f174103fe3a180fe87cf147429184df16462cf459582c909922a8a1dfc40120fd0e66270872a872319fc85e423f8d5e08fa19ec741180d005e8258fc9002d098e131867485f3014c82642f387261ea2064c4c91f9e032212cc69d03a909463b585d7213909363889072847f1da41c8856d0f5907563b6825d21f106ee1c987ac832b198c56b4147828e2cac1fb8c20828f0f941ee8b2e825f357459783e71841046e1fa83dd1845045e3b6876b234103fe3a38c0680ff14cc8de400783da001a03ac76b00e3175c1708730800f07fc00340638ed643f201dc3f5165d005e3a08830800f001c03a801700fe080c5f380710e6600ec62581170086046c07f80631719046e625908b1026405c293851504f6090413b823f16aa007408d8e51110a11543b187650ada393208dc3d32159045e01d8c150046312c8458813202e012c1f8807a81ff3ae43b14063911222fc62482971ce500ee28e81170a2a1db4293833d1046308c1f2803b182a15d42e78c470a3a045c28a876d0a4e0cf44118c230e3a19b410080ff032a2dd4031811b04a103fe0ca8b75171a007c8a4824b01fd00ee08b8201072a008c0dd803b215a1f2c7f081d5188a164c0a3812f1d722e320eac76d0ed2090432e8eb9084e0e645c6403b84020e540dd8023022e1db429385150ed200ec62282410ffa1a4432e827305021a9c6238c3508a239ec5ba8063212506ee1e988870a3d00ee6248597022e0ca419b81471d16188c62483950a4e145429181cf007e00ec5c684c116aa115c14f84a908662a120a3c023009608fc5aa8433214a0e6a08bc04b04021dac2bc85ad0b5e305401181bb1846147c2e2814703b60afc39884c5022d06ee60a804b0eda1dac44384dd07a61cc415f814703b607542df824b188e19c434d91ae828f008c7f64071840601fc00b8075000e1db43b58071028e16142c385a90b5a07146228c490376137439341bb97ce0cc43b4833705ca312c2e182c921161ce435a8bc9156628f43138576828f080c00b80710aea2f9c1008c230a3e051c0a5c76b0e4e1ca426282bf015d01c603f801704062f9c02580070b6215e40a385d50b9e308c623814b0e560afc0ed8813202e06ec5aa83e500e106ee6238c23040206ec5ba819507a60f8428f9051186906ee01d8063013203dc00c816104b1052e26283e5022e065400d801d16ea2d5411f900c828f005c1018be700ea0cc419b82e518960b2439f8aae828b39b454d8a6f05e62ae2084d08b1026034680b90ac815f410c6e0407f802e08041018b3280af1db43b5913e802f01d4003820106620cdc057805716462ca42dc858d00fe2cac068800100a22c6c0d082e5167a1cf41648017091a17941e9882d0bbe2ce200bc201167a16342dc876b0ed2223c4468fe10cee22d40eb824b002e131438b86b507de1f4459d839d163a16b4126401780d608041e885d1167220b40848017165d04261008bcd16d62c5c213803b047e03dc71b40d1840201fc59585b90ed606ec44686771c1e076c59e82bf0d6d01fe0dd83d900b2216a02bc0af0296015c03f80230b1a231a03fc3e70b6e01fc06885ec80ff0f9c026885a80af052c0578075000e015c5ee804b00fe422c33b888d07f616e46ea80d1a0a619ec3fe8c1880ff303c3b58c1b01a213742ea88870b0e1cc41e982bf1c05015e0a58075000e16341f98057028a01fc7f0888f0bd212342b881a117e101fe03a814b00ae0fcc2c68109202e2254246807e821301d40a58057021201fa0a2c3f30b1a16d42f4888f111a3f8433b908b00ff2ddc5f7405787e61634011876d0ed61da42d681450b6a17a4447888d112a3f8433b9017210a0e6c845849b084e1c140e381c30cba2fac02b807b00fe2d2402380e31c6e2db20a2c5ad07e616343b685270ed60cf428e8515028a161441185b10bd2225480b8146849b) (ReplayFast.packedGroup 6 0x29a03cc0af03e60834088803b01fa009c05380cd0b72001c38685e9111a225433b90170d1a199410b8c3b17a22c4c01081c101be01e41a48256819b0afc0038769177a2f945f6858f00421a0407b85b3071e164c026888f11222f84815886704a2037c5f882270e2241cc3088beb0d4a196c3d684270aba11c2053c02701fa00ec057820d03e604440038769014e2f445f6838f0b1e16e40258e0303b61ccc33b87a9111a19ec2c940a7804e03f401d80af000e1da42d981d7009603340ed80a70cee00145ea888d071e1a043a88b190f521a945e741d781fa009c01d81f317ca03dc0248177173d03de0038bbd004216cc34090230b2503362d980070096076c33b888d088a029c0028bd30d0202a458c8bce814f16cc0ed8677111a1da42c785931c06020633d87330101009e0c080fd007602bc10681f302220bbc0038b2f16462ce45908b11071e16e4340858f0b2610a4447888d16563f848158677020a2c6c01380a7013203dc129800100aa070406f8b1f0692089c4438b3d019a075c127824d04960a0c3528b37220235c401e8b28849b2a6c3c68665070241cc41e86b903f503361a482cd050e093430986110199094e0038b210b72164c447902b004e03dc033888d0cee163c16b81db04960afc1288e39167a40d40ce8b1e84a31d440314027800e2c843b685270a2a1da458b80271c86037c59b82270d4a2acc32b410584a6014416b40fd841a0944057838f0ed203f418c87a881fb083461a80af03e60444623800717962f9c01d80211cf62dd407e85270a2a1a94622827b020a2d5422a80eb085e08c448341058a4e14547698105018100ee106803a82231da41c7869b0f521ccc3ab87510302098c0884173800e163c2c58bd282230a240a38675049605cc1518b2b02222c8a144c0070eda1744338824b007605cc1518b3d16422c6c59185b50b1e014414442a38546163c01082d9111a0a9433b868d17c90b6624685e90b6a2fc2152c88d112a19dc80b868d00f22db2151c007177a2f4c5ea868d1b0611120b9c007179630d45f38c4b16ea170c0288b3301d205ca01dc03b186a0fdc128c181166500ee0c083fb007504be0978c3516660f8461141f98a2a148c850419587ea2f920b9ce7523c5052e0ca8a5c81a3172439340af815e313c10682a4815f02bc0688c3118da13241f185230a3a137c4de40af81a230c41f182a502e609445fa814b0af207e439582bf05b6127405741f981a230c40fc8c6507c6001c5ec85b7054a147429184c509c237040bc82ed00422d020b9c3e30b6e001c5ec858f0e661d342f48c6b111e22348158ba7086235bc5cc8173177507e60688c3107c616dc152876b0a3a148c28f8bf50ba60a8c71182d903f21d343988b4118d6131485a904f113d0a8e3b5876d01a230c428f8bf51b4e174c1f185dd054a0bbc28e87690a4631b426f84c90e762b8456f875d0de61b2488685ab14f22b7460f84a1094a0a8c143830b1545147e1f1800717b2163c02c851f18da425482785c08a3f01640038bd907c616dc2c785cf02961ccc2468e03111a0afc5d388d085db001c5ec876d0ed2215c42e902b112a037c2c982270cf619f432b8c6085c31ccc32f4107820e0302068c2e118da147419883370a46034460f851f1776138c2668b5717ea0bb41678aa307de0fc462780fb1681147e06882e118da147c7ec8c4e8a3f307c15285b50e761f440b98b9881a30b842e685d90b96313c28f80d107f605d45a040d185c217342ec85cb0a3e2fd406888131681147e6368c4f0e762fd428e8331066e148c5dd84e305da13341678ab1102a147c3ae45cd85c231b40038bd90a3a148c2e68c4f0b1e1f0c84a888d0cee2b945dd84e3206a2d5c5fa4ae585c217343e182a510262d0406881f317e903460038bd918da313c2c790950042034444a481382f20a923e1c2e118da1734627873b0b6a0a941fd83f5168231040308d7f211a0af46328c6116fa22b40fc888d17ea19dc129805103b117363b6876b08fb16842c242e1854a0bbc1708c4f00ee0c245a542e18baa0b848688b4085c3221c5dd82a5000e2f64010804907f601ec3e4867705c21ccc128806317ea0afc8a942e1910e2eec0038bd900420fec024807b202e22542c7848d200a2fd2152c00717b20a9462782e108fa2d145a085cd200a1a5c61845cd854a001c5a282128a3f41745cc42a585c211f4606800717b22d145a08329066e147c63685cd18d60adc3b0829d0d6a29fc45f82a507ca2fd460f8c310b42045a2e6c51f18da2d145a0800717b200843b6876b0b3e161402b85cd1862407c5fa451f85c21db43b585c9213e2d2a23ecc0d0e6611f45a5873f18d90b863e1847d168a2d043e18c4f10260b846188117000e2f646068021057e147c63585ab183e0fcc5ab84c506621da419b815f17760b9c2d487210f9e2b943da901b05fa141429991848f87204c1708c31022e30340038bd9168a2d04010859f0b4231ac60f8e91100e21445bb42e190260b840fb8c4e85c30eec409800717b22d145a0876b0a3a0cc419b852305c20b9c34b87331c450b860038bd9168a2d0440982e10f861a5a409c2bf000e2f645a28b4106620cdc5fa82e505c6221c6188e9f1026405c6004b4b8ed643ba468c5cf0ed6234439884c507860f8c0048c4e968b30340038bd9168a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dac28e85230e8e02b40fa811b0e5e30ac088802f0b1e1dac3b48fe120560e745d681850382126c14b87050b4a309c681862d0c6230843578ae28237163c3b5851d0ed2148c5958b3b17d23c6414b888f1fc240ac1ce8bad030a126c382865f0b4a1d2459b84df167a18c42648ae08223223c84a8c2d0e92388a084c0070a4e147428a852317822f0c39781f516410416802803a81ff015c01d83fb07c640140fa8b2a8077015c2ee8027000e00ec10940f78a9a230c4668f9b10761e54340856281673ef441c407981fe0cf201dc057004e02bc00385270a2a00ec35286af04f60a0403c8105021211540598b47000a2f3c21789b6816702bc01d86a504f60a04082802700ae01e40bd81090d3603dc2dc867b0b1e164c447902b0a2a149c35786a508aa022428a8523000e0cdc19482b506621da40fc817517520b8c4cd81c11012033404080b3181104260188ed281ef001c07b4105815e009c02b803b00f21a6c352867b000e041407bcbdb177a2fac5f687470b8e223c815889901ed0416003810917a22f3c5b48589020904262dc8593111e2234815867702122dbc44c8ad916c605c45b241098b72164c4468ba70cee163c028810503b6301416482c705f2318c5d88887185101e635787d7006e0a0413d86a50a4e145403c817b03f23b4c22a4079866214743578175050209fc0d380790f4206da03cc19506620cdc17180630f7e01e44048aae81fb1f14178912680f30fd461e40638a3a148c03183988077015c01380af00f205d401d40c98ed614543b485230dfe197c2d584ba81031d2432f8ec9097500ee040803b17b62e7c3a380c901ef05ec5c140c98ed2226414d8dd1100a0df43da87a905f61d24064403b866e0204003876b06521da42dc803b174205ec15a8b8501ee16ac37f874915aa302207bcb85000e0cdc19482b50a2a1da42918bf709760b843e8403b807603dc0bd8b7e81ef1d1c3b4889905363744402837d0f6a1ea417d874905922ed201dc7470b1e14743b48523058e015456c8239101a20441f1902b0f6a226417e837d0f521d24271803b20ba41fc5c4403b8ed200ec3eb4081800e0ca419b8bbf177a1d1c04082b520ba05c45e08b9b0b1a0fbc8b94081800e2ef45df808102ea2e6a040c5b9000e1dac3b482c700aa24545e0905d0b562e0437f88a10e9213345ea407982ea009c02b80af00f21774030876907261ea43f8876280f3009c198833705c6015c0b985dd015e1dac28e85150ed2148c27083930f521ccc3b187310af201e404086d880f315c42f4888d0cee2e9c07b807917f22b645d240f797c201e66b78e09173d015e03c820f00ad02a6615829d17f1020601b9077076d015e03c80af004e015c59286ab000e1dac19483310ed20cdc0fb80811676037c73c82b50b92172c82e82e50fce0f9a040cb23000e2c84592876d0ed60ca419883370d921d1414e82b701522cf43a785c9010229fc2c285a10fcd02a638482c905ca02a4536405780f202bc01381f7000e03dc08480fd00ae2f4a084c00707e20f945e081bb1789015e0038bbd00962efc293851d0a2a148c2598bc10b42015c5e1908302222f5207bc079015e009c0fb802101ee03f408d80810212051c604812f17e1051e010811b010204242e581470e7e075c14e88be8213301c5f7810918cd02061988337110e0b8c04041d797de02b45ee81bb8b42015a0a3c021180e2f6c02590a30eda1dac7f0904b08fa2fda08dc02102362fe45ed86332091046e010811b18562f84097ce91100242b208dc021009a30043e587c920562e9c74885c117de319c088c74f169103f603c80af0d561da43aa82f281ef02bc3b480f700f202bc355876905e6180402b40f78076051a06fc7552269033600380cd177e2f4c14f8b80819b2e5414e82a1170902ce05982c701930b2c5f840b396fe374c5d140a98bee427a053c00717aa0a6c5cb40818e9e2d2a03cc007004e02bc0408213000e2f2c599802117fe1db43b58769014e2eac02480790b521f2c3e48fe120562e9c01d8e91186a312405481170b0a308c2d883c08153001c5e585ab0b4a30548808c4480f32ccc03c83f71869029e0038bcb166600845ff80a7110e045c625858701520fc41fb8c15186a16ac2d38259189231146238e910d6a16ec30890248153312c5ff873f000e2f2c1948337015230542d582b718921d8c14e8a7e8153001c5e58dd302de2e32053c00717962ccc0108bff0ed2308c02680a700f61f2c3e48fe120562e9c7488c49015230542cd90850382126c14b865f0e92170462540a9800e2f2c5ff876d0ed60ca43b4833720ba16ac15a8b8d0b0a1bfc382829b0bae1ccc24d80c91895029e3b4803b025d02060038bcb004e2ffc0578329066e01e461a817b02ea0ad45c68bab0536029c8028080814f2eac28e85230236308c27084cb14f102060598be680f31da401dc6af0ada06ea013c0af047e02bc00380fd004e163c2c4817301522f3a013c027015e07cc1068111007603f405380cd00960afc00380790102223444a8ba7202e037c3f28bd481bf012c003875104a21cac2628dc10fca2f12040c5b90ed2020203cc0fd015e07cc10681110076009c05380cd0b721da403c888f0103179c040848c80f3037c07e80af03e60834088803b004e029c06685b9205601e483940df8e22) (ReplayFast.packedGroup 6 0x209c38482548d0b004424c438386ca0e245b342db85b61bda07bc74d01ee1a12176c83d11860e0c3a282ec906b1b2441a40d786ce0e1c06b4a6b85b64622532c5ab076129763648e7094670a4c85f49bd9cd6044c37783131d4e1c743b049b78a3e190431a89338e3a47b248ac7370ee5244e0418018843b087410d9006920f44948cb407f88ca01fa468c769091e1bb48a387b08a070fec2814815859e2052466c79d0fd922be05d83ca915b155c82048a79ffe00641d784ba914b133441c48a3800214aa44cc3c9079615e400683b491230ed423e486d8baa0af242ec3b3076200346ff48578af61092411c3a91dbd204e14590dc901f1b243ba86231c09202e2668e5e854714f415140cd8f8a0332404c4211ffd20062ad89248fd30d3c6d447e794ca032c50e40578baa015a097c2cf025d069e74781a68fcb18ec2c246898d12229c6cf47d78a7e1e2a3e8d19521e908a61148a93160a1b5458647c38d423f123dfc44122f119ce1b283470a660e0c39f87450ce6465a3dac3610f6d1e3629889228ed70d148c94757899a132471247519d321eb2195c32b1f710b6e421883b107a3e6c1b2854d0a660b6c1c0474d914622947cd88c521fd174e31485d28e5f38942648e2a8e4f0a8437f47118d6a1cdc68446ffa1ae070236cc5c90e9e183235cc5a50c2e161235bc05521011a4e17085211ff51a362a2914c80bf129c015805e8ce314c4319c343232518762ab83d08c270d8c0b945e986ae1c0a2e9c53902e517362ab82fa8b8f14ec240856e8b8308c4002419b88de066a2d4c79b06a635b22c9c5450f15162e3cc8ce6824b0a4409245778b320084600829d216515c644d88ae80bf045402f42e78e360a4c173455f8ade05f47f9451f8a861bb43cb91b30c8218d43c3875d064617bc70d85848a2b1d8400487668a27167c2ce87828a070124811909489670fc425942ff885e16547218d6305fd05e62728179082d0b862a082e0815f1dac05742898f3a0a22261c54d155112861f287e8893b16cc456448d8a76208a12bc54304ad058e2ad816288fb14ec407444586ae15da17cc3df05f110fe2cf843e886318fc67e43358bae362a146c335051910a61a68ff688030c4c8b443e7861a45621dec30f20c10e7614986c687331da48af41058b3604121c9c54d12250e3e0be84ba870314cc0b94259861a096219ecdc70add0bf6353824885f71e8447e42f38b321ad425382a121ae10c2176c53321a90b962a6879481870d34315846901850b8623d8d0685b71e5433f856285b30fac70a42d7870e33d2169c53b091e3ea43a684e2859b0bc418d42cb86163842152c53b0add0a8e23c856e851314fc47e847f0c8e354a143c6930abd098e04790e884b3057c26142578dda3ea2129c7af1fc9077e0ef831a84a30c84171424f8a261882126c6fb1bf908fe2e590d8847324cc10bc46b08d225020fcc465138907ce3f786b703cf1fa465841e58026003405e41db9112221486441d78516079a0eac13b238107461458303057106f61b18dcf1fe106562cf8fea82c7125c0b184e2830b153c7f84173868e382a0a3c3a1154904be010804b10da076a08dc08b010a0062088c3df08e2360482641098b1a012c30e8fd50919041601183ed00963e3a07fcaa109621c12066c34722fd02be19b87690652001c15a8704815b155c03e40a9807a35841dc80a78b561e2a03ac3cd0afe109202bc061101500ee01b83b2804f09bc13987ac800300ec80280ad01fe00ec02b85dd004e001c3b685270ed6147428a8523022200045e185b700ea029c14b80a90bae161481f8587019a3c644468ba71ade42d45cd8171164102a62918527000e147428a8bc300ea1dac3b484df15be1d8c2d5870509360ef428140a7807600042918527000e147428a8bc300ea009c02b8111015a03fc2ee8329066e029c38484df15be29e48d48762814f00ec00085230a4e001c28e8515178601d402b8027022203fc3b6876b17aa175c2c285871cf901d600384c50992132c5ea80751735000601380570076044405680ff000e1db43b583290a3a0cdc291858f000216ac82e8585056a16c42eb85e909be223c81580a714f207040f2802b14d61c545cb40a780ae163c013803b022203fc3b5876d015a00042d5858520ba175c05380a9099239f2054cbf905362e22053c0a71811000602b858f004e00ec08880ad01fe07442ee80070eda1dac194851d066e148c15b80010b4e16142d885d70bd2137c3b1888d15be29fc5d3855103ca02a46b78aa709920dac1694001800e0cdc1948027056e015c2c7803b022203fc2ee80af1806309c62b85b71e320a74447888d14fe40ac5d38763038235bc0008baf0786131403a40af804e015c2c7803b022203fc05780a9019a16dc78c888d112a2e9c80b8d6f020a05bc5d04105853a30045d98171167502be00383370652009c15b80570b1e00ec08880ff0bba29fc3b18709015e06f4519902b04f6223c0ea8f190b8e30a2057c0ff0ed22a04057862b14fa1e843d18a7b14de15341b291151ac902b607f803b00ae009c05781050212163c08880ad17ee303c2db8f19111e223444a902b174e405c44c8d6f18022e1c5d18171165102b608880ad17f216dc2c7872f1e321f44592888d170a05c45d3840082231dac28e85230e66388c3df40ad8b1e)) (q (ReplayFast.packedGroup 6 0x2b2656484e49237246c5334b058bfa1612574c29d1bb11df63be863d200d2b963688a2690ff123c43f4ae3878a17242724ae1892a112256cc57d1f852b2e39282e8959312543944ab78baa450a548c7230b090e7624a839c950741542704a7f88ca2a0a53dd00504ce0ba20b2c5110a1e252c13384e0824b0594092439d8e460e72040c081097929860658a688d8b29843b346c3867e1b1436184e294db11bc4ea4a618822106401b91a2941b3f6426f4a0b8eea27fe1a58992935315e4682499d831e403a46bce9b11ae13920bcc3c502f21d92418d029106124c649987648d8b148c362833e924711bc2328a609237032c50f4907869626d2468c3fb07de32ca467c463058523262ad8159034d002600489ac849b150c1264295852a282a441c51118a121b609d912090b7108c44e48138baa172420c4009801223b2383c48f09be01ac820407f891e1c1a004c55d036e01fc24780090e0f056438388010ea33dc404782668727172c27240cd88de0e4a03fc26d019a01fc0048aa911061f144ec86f704d625fa03fc55d00fe06da18dcac90ec501fe3a880090636181486989c500fe276218dc009019a204c3a888830f8a21ec7cd89c513aa267c1af831b0ba60bbc4ec860b0dde216c3b147b18a8a42da066c0cd04d917c636687f484db273c0a4c4f913ad033600480cd22f62aa48c140cd8ea2002449189c51552033423789d913aa09b44bf86f70626461441e86c91f36241a066c54d0ac5002647689ad001203342f8846f08ca275c4c789d5138a052441f84f9118a273c7098f1113b1192e298899c8be30334004855d13ae263c2f889d909f2273c3258531138a1fcc78887ae8c9718cc4c745f18a66232446787c50291033600487b108b611bc23285f1131e255c4ea89c50686052c4ec8533019a189c5c789ce8be31194237845b131e27544e285f1139e052c8bd89ff13b117c6325855b031a123c70283a10a8229fc2f8910c8f6315740db898f0ab60634319852d0a6614c429789d9138a273c1ac88d08ebb46d447a4009801223b23a8c9cf0a2b13dc4dc444f8a5e26ba004c55d001206da14ac0cb14b108668b382178e3a29ea0a5c7970fe5002613d800881730f3489d81828013157424581a30012056405c91671002123c13385d501aa2b6406287af0afa0de4669860d02960fec7b640b980122adc2ae800901721ebc3f98aca81ab05642ad870710da138205cc1a322f62a448bd891a8013068c2ae848b0172123c3d881590e0e200438e8009057a40dc0a540b9817226a427b89ae817303540d180b90fe6086410b40b981aa068c2ae848b02b2086410b8e990ca615143a88e85127a115405c8fae843305642ad818d04320de40628399052a24c48618b0709c10a568028259057a160438e81630529085e8c18ae11419035606a81a3842e11bc56b40d58aba122c3d6815901aa156c0d184e522c6138438e863f0a22148424b844f08aa02e40d38faf029614540c08ddc834715743d681590eba44ec0308319030503568bd855d09161eb45718379018a03543ae89310e12153453681a31ac91d761e690110b0215e438e87050eb92b8e2ae87ad154e45ec0a58ae189ee18cc4c84931833a1392495c93109fa24aa565d18315962b8448dc6331315246648d891895c311ac54846498c9246ca56fc4650c5d2b7601b900a801300247b683ef07f63cc402b8cd28f6305643d683590f61246648c894695232adc27e84f70c662a4256cc1690e512b560c791168ea31d243a84ac986b217d43aa878b91361e2a53cca79016a00624a0c94108c624ea563c363229d2b162bc83b894c7032c5314ab39a6a33440728db694ef3a6c1094a259992333433e8cca8a17142c5124a758426209420b416b82d6059400c4a7394e629d456486d5158929ce5638a770d9a29ca558d0c3200a0962409c3051025252e2888e009233252c36a89188ca318842c2463f8ca218fc2c24a7994f20062554c6ef1d312a9e237846515d12a961e285f90821052e33a814b1ee52a8e00390ec9537029474284231265069e1bc81a69427125427147b1a2ce284c3d84a9380ea14aa0a2d0ab028a11ac540ccd31b72039469b4a7f9eb210c253dc48f221a24cc1d691c494f3385c83a4a6f8cc62ba2536c54d0f1a158c2378ae89427193c31e8932941b052c8c846c7892a1b1a066c0cd119d10d60ae843493ff1b548c24861958613e455f484b884a160c2bf8728903b0d1c8c9481988ca2aea404c52f0a62284a349c48f0a82212a285c6d50d9a27fa21ac15300310c76033801885c3316c17086930176202211ac34508de14c4055862d063a2834285843510c21f1440e8234863b0d1443e888310321f1411ac235063a444a11ac0ab0c5a08d2360c6c121e1226e327863d0b0903f61a180fc90f3175c39847c7830a3e7c43d854f0a6221e23ddc1e51c3112fe1d784be8cd314cc2b18fdf0f7508f611b823d067d18be2a787c7030918962aa83630ba614e41a381730fea0e143178625107a3e6c6b28d9f0b7716ec35a86688ebf181c3af483788f23812407c89b106d002e00587fe8d0b1a141db474d882217546a546db8a621daa2b8d0bd0ae21b6a313c80f0ee5097e1a683710a66158c12f887b10fa3e6c4628839234e1dd435a85bb0b22189c334425586e2061c6ba80cb042a) (ReplayFast.packedGroup 6 0x242dd47a791ba253445b895e8b7725344ad836f0b751d764758a3d13911a4e349827f03791a4e0de81b112fa25fc349875d22fa09348c1475d92762a9c3174693819a25fc4be855d10462024349886d0f4e03740d1848b1b72032c3ae4823837a25f44bf88df049a20d449b84f910462be249bcaff146a250a487c8f7146a279a404d17b1011208e51a893e901323b4536862e85833e542c24277945a09dc507427d8cc628720dec9d1058225fc066827d135a255c0de8281001106f64de81bc8feb14c456f88ec84fb26b44bf82c104fa262c13d896d126e276213ec27d13890d7e74d882284fb27444d6835f05822ce44be897f04fa06f6140854f12ea06f4476435f901225f44bf835f0fe9218606589448feb0db4430826d091e150409d886d097a1b243fa8b0309fa2b6a430c53313b10d7e2ae835f04d920d629789ce901321844368ac309fa2ad213ec27d14651646299895e858327444ea883512fe03344d6890f101225e42c882c113b125e612691830b220b0a404c80906c225e2404ca55049a20241614a5588c62842487c313121e0b6c4ec490f9cd60d5c37785930c9a18ec499890f0b0928d6237862e906b27444bf897d131626b41b689d904da14cc16087f5091e04ec41a8590938314bc4ed498b849a09b24bec0cd12ad25e64aa8b1912bd25de145840092c304dc0c1490f8bee1d8a485c0cd17c52386181815f0e4a0ba42ec84e491bf1514591488b8b0244da3daca5508ea2a72066c0cd0e0306ac4d646f789d613cc4ee419d8e16269209ac19d02690d9e4eb8367133d1a1e52a89d48a4f0dbc52a8c5913c908962938224819b06a406645bb8a9a198c316868686bf0d5c1af4591954627122b8c0a502a90e064e884eb139d0d7e37d87ed221e1eba066c97f019a263a129c4f313ad058629889ca819b058406689d704da093427989d0839b13c44e0416186c203344ec853313ae17c44e789d709e601fc4e840cd91da094c51981cd019a25dc8698aa902c2248c4be836506be25e2066c0cd131e0d8451990d3155205844e48aa7134614c41af425384a615c447088df07022c5a2b8c253039a25fc066c98f06fa0332129c1cd04a615c4487890b0f2e26f43f689d109d624322b8c253039a238c47988df02261e5c4de83450fda27441b0870086bf1c5443a4253839a094c4bb83130dde260c4b08b390f2e44144be8a5b0ed5094e0e6898f04a627441af852d0c8a1e5c4ea435f86be25c43b5846b154e13ac4df907b13b50d7e2a586ef06260d840898b390f2e44148c685630f6e21ec1a28f9b08ea2592129c9bd13a9073612981cd06be28cc471897708de0d843dc899686bf094c0e6897706c2265c2998cdd146907362b881cd13b223b41a385331466152c2378ad10f6a0d7a2b8c57114d626122b8c97506c20e141c0c83d1f362952129c253070107361aa8313031a0ddc145888b039a400c336435f86be25e21c0c98506ca153429987f5070246242c8883d1f361e548cb86110b75094e47682531466152c11383610e66276429986f70f721fd41c0883d08ca13ac7cd85911cbe1e54387857084a7094c4764701870a20f42758f9b08ea2482129c25313260df438088b3107a3e6c1b089970a661fd440e91970d9211ac384898b14bb0c64738425386fa0a0c52e89d10a9a25d4459883d1f3611d48cb87090626222c1298533134d094e18983610f6e11ac1294a5d8626156c0ac8975116620f47cd91970e1241044ba854d06c245ec3db846b116620f47cd91970e12094e4ec89b914ba1fd2066c67b0aba28f4066852d0c46094a59dc34507052ce63cb85450c89229e2a088a696670c340c148d1802200340b6475f966623443af4b3387d20fd41fb8cb4965f33241f18cbc965701041da438f82fa45441c7481b865a0ccc18482e290031cac8a185d510010946191825085230a440998c5c8e4f1c9c372425386ae46ec129445388a611541d7842100311ec632687b08467085458b881b0465206600c8fff1031044e3cb8112922b0c348d98915228904c6098813700311d0e18c8fcc8397072c00c42f78e86316216bcdbd06860bdc16b4b298a7612f2590cea71fc91d7e79383f11991079e3f781e68e4f106c2e58412860b166439341138dde044c18286410c6a19b43af4399860243d210dc21f164105861458377031a0e6410d835520060582592c7970fd9058618286ef039a44c433681611d8d245632086350cd919ce303876485db0d1c1b2867305da20fc7cd88c5122a465a591c79b0c8919a6232866893df27bc3188a2c83bb07741094b2186ea36a258fc34712bd2a8e23189d4950702ac4a6461f8c3e10924f8c6290c5a27c2411ca8309bd187e30f833e9033150c41142d3903224b211cc55705a5068e0d1823892832a9c4a042ad855a2a8a25fc139097d26f63cb89bc96371e8488247e986e61fa23e1c59d0f8528ce00489d08e371c6c51941958e96065207fc5ab01fd200e2d9880285b3163416c41938b72064a00bc3ef002d27361a389cc92fb14c44be4b198c520e0258bc361222526de4db91b2903b14cc40e4b138cc62b02484c93b0c622422588ce6b0de61612483c42323390fce4ba89070e0104261f98108961b07bc0c14b078b96137a467c037077111a629888ce84ef11a4161400984ee0022097c5c3025d))) (q (q (ReplayFast.packedGroup 6 0x6c40de40f7898a13ac0d18a2706c218ac331836f069a03da0dec297004e06940ce810f0a9603341c0827f057106960ce8297066506761618297004e094c087819d22f645f409d86f5043506760ce82c3052e009c4bf810f0a9606944ec81bd135906960ce82c3052e094c1898027021e25fc1a781a505160dcc20084eb0362277c477834d04a9069613f8297004e043c275834f033a0b0c129897f0f02432420081b9050a06c410a836d030e243c1a6831f03f61fdc40b83691f6a10a4493419d838e0b0c14b802712fe094c087854b098a03342ae819d09e213ac10f83130aba1eb40d2897508721bd47418a4905b6291a21cc38314a106960d28a3f0dea46ba0cec28b052e094c013810f069e10040ce41c7852e009c066855d088a071c10fc281036d071e22282c3052e094c1898027021e25fc2ae87ad038e10e437a821f0ec204fc3848a30888b09fc14b8027021e25fc0d884398aa624147ce8a3a8587094c14b8027021e152c4bf838108720b0c296852f0c8a1e5c2448463088a113c59d89c0891325bc222855312c90b0e1298297004e043c1618b25022613ac3c042c385860e0414b8027021e152c4bf84eb091211144ed8b3b135d122614b8027021e0e0416184eb0872118e14b802712fe0db4087854b0f02087c09f81991f3e1fec41e88d9162e1ed222ecb6715dd0b0e12986ef052e0c4c013810f09e213ac1618b250f2e441452242c3852e009c08784eb09e225fc4b7897112d20b0c231907b12d510e614b802712160e0614b82530626009c08784c51646145c46f879b11a61bbc3b487610ece180430385db0cb2160c30c87e90e610cce01380cd1299094e14b802704a6043a112c52904490bb6279895c8573257c4ad819b11b9087e0468f70804f09c4013421b89e230948c741e9940a11d451541e1851624720e3c4eb0aa628e20d2ca4109d6290a0d1ca2309d628a2013c0270aba09bc0db419f80b605fa0cec4eb12dd053e541917713d504d6145815b026201fe0c8821a804f06a44248026806b0ac444b4027861e009c0bd81a3035604d401a917d004e05d40478089029e01fc04183cb13a2157424286f30dea233c15c87d509d626ea03fc9d10aba12143d5872b0fde0b4c8c6894505da1172013c30f006a15740139089029e01fc0ce87670ec246bc303882103b6121449c89411e9e3dd47988cd3009a12ca0cec135057101fe0d59089029e27441878035026a15743d5819c804f0c3c01a80c1026a15740f481e10de61b8c37a89d10a8e009c0e3821f0c16127c2fb8585033e181c242816f00fd067e1878939049615748b88183015e067c1398fd9128212240d2861b0d25071e18781c683d30c3c01a81e9026a06ac2ae87ab13a20676139819c83d305644b0814e80ff25043f7403580fe0c4c09a81e9006a05ec0d1c201057500d601a83130aba0ae48d787670ec2181c03b88210346122c7ba8cd31e9e15dc10180048573157401342af8aea1d8a0f4c07f062604d42ae86e30dea07844e884f109d626ec047860b043e071e0e381e8843f084c01386f883d30de40c68007055e4004159880883c30c4c250407f861e04d40d5855d0f5601fc844814f13a21cac2a684390276309486382030e720ae40f482730346158a0a7cdfb119101fe09a807f13a2153410f814f027613cc15c81e904e6158c22d81e103450ae629989e883d321ec7cd81e8843f04d421c807f861e0de42ad8159018a37ec03f88c9223220a409b8089038e055415e84e90a22148424a86fd0b4a16ac891845700ca084a0f4c475134907861d08ffb0f7a146405d8e9702ea022c0d341558116060a09ac76906ae04d414581570606056c62f8ebf043e07a409882b8826b0784377908906ae055406081350aba05540f0857109120ccc3779089006a2744189838109e213ac49a45718dde0c4c3cb91028703023c3058fd30ec615d41dc433382aa07843778333128246343cb91ae8667055406081e10dde422401a89d106ae13ac1c08135829e216409d8401026a069c8cd83330ae10e062a591830ac621ec7cd8475134105560f086ef21120d5c2c98381029e21644448135034e11342dd8154870300d41c0454589d623ba01ac3130ab605646fd81a7026e00d415d41e184e60782250c3790ab605640628dfb034e04dc044917088731bdc4e842a78d5e1a9c3c241e1835615743d787b113a20c3c0f0819d8e5615744a084891eee067484d84c91e9d07861ab85450f0e1b9c25087890c7616140f0830f0fda1da41bc818d0aba10e40ce81a3011e17e47d3821305660a9c404c33f043e05540c1419d8e563ddc76c8f030592067221cc6e7094218ec2c281e10a8a0c3c3b4848b0872023c2fc819f04260acc0c147ef9caa13347bb47b18ab605646fd81a7026e0c3c04481828f03154c4d044a18af215ec3d841e783ce1fbc2508780826b04d474747f59caa132c7a747a78a22328237cc8790ec917e62fc86030b09067e0c6819e85730de40c690990df20ae2349ca810d251cb656484e08d273d3c6dc8d370e5a3dca2ddc21f20e915d62be85790e610d86511857513d906f61b08b1710163fd2087c9d1037a1a4c2dd81b1019a25fc3fa810e8f3f182420c410f836200243d3879f137a043a2ddc97f0d2614c42dd8adf037a06c447645bb837a1a4c4bf80cd0362) (ReplayFast.packedGroup 6 0x1afc7cd854f10720d9c0af8709060e423a0cdc0b313ad05860b0813d036203f4476826f138a14c456f897e82c3052409e91b713b105264ea813d036203f44768f9d04de25fa059c13d062e00c48b280c301fa05248df88b90d921c244ec85330165052607e82550a9e097c0cd40b38166469a061c21f036203f42a781610292058429981b101fa153c06188f308d606f20b0c13d036203f40b089bf11d23e74137897a82c305840cdc13d006245944ec4149937e066c474403192da273c0188148840f367427240318a2a08d409e91bf042a1e8c01383170c0a20c42d2857b0af21b2445c87090a5e06c40188257069a1dcc4618f9b04e2030413a883922ee081c4aa42758a5e0d348df86c90ee6230c7cd831711721c2441c88dc84e318143d1847b0d6209d433c426d84fa27da11ac23504aa153c12b825f8336275212bc21513b109560d888ec846b06c410a80310a9a0ae210ac215043f09fc09e421589f2275c28a852f036204f418b88ed043e095410a825708ca097c11a875d1245097e27589e084af18bc4c14255827a11bc297879b062a1c248e642358f360d4c2d491410f1218ec2fa8930843f06c4476803112b604f4297803104de086651e894e842b09bc09e41b1836204f20fdc99101661a620e6c88d093905e638e8178837b153c0cd862f04bd06a62758ae6834f2a2c5c78afa801700b40058100834b3d9479384331a5d058e0a88290827b00c42ae813d036d058627e89d6818b064406241598a6225520a2cf9f1f362294897413d935a0a040fd80fd0a9e0d0c138897f0706275207ec03112ad036e09e818f21d5034e4b988f4818b15042958421114d00c60d58163006227442ad81592082031406980db03f245f4384854d004e158c64780fd10fa1c8446289b312ce0584709823481fb323c43a836b1331036e0628163006206a44e880d322fa009c1f9855b02b2410438480db128a0b4c8cb88d5118a24243ba40db818a058c01881a913a2034c2ad815920821c248be8c8f11cd034e0b18031035227440628027034e26dc12b81390266232414140c58356058c0d48031034a15040c680270aba27442ad8159091e138482081bd0f5603f4062910702d20e3c1988801205a059c8e28267089610dc0a240c5818a06f4247855b02b2138406a806701b6034c0b3842101323b5c8ae40fd82c606a401889d1018a03342ad815920821c240d2854d0506034c883816906ba20043c9816711b624ac07e891e81a70314247855b02b213842a080d500ce036c1d0847b1b950316247855b02b213841bc80c501aa019c069821e837b123c2ad815909c241042ea818d0ed240b420f86e502ce471406a8449220e0c842c941a78ab60564820848f09c206343b48543113a069c0b4829101aa019c0508818834f156c0ac9041091e13842a18801097a12e409c813316a2015c0d3902f06be05f410941a593a215040c6855b02b2123c270904104321db420f889c82c329fc538876b103a14c45444031839a00c40fc81a4806300c40e6896b0a6206ac01389630c66259a018c1ab006207340138215230246c40b0876a806306ac0e680310a96058c0138215034a06f48be82350cd21dac4d542358ed626d20dec51f0f2e1c2448a81bd1356266429891c6837b06f4325876a842b263436d8988839b25b40d581a50062009c0e6898f135a46c44eb816323720d24235845b06ca444c41f88c513b214cc31389b8839b08d40e6853309e61dac4d941cd846a058c0188027042a46040d48163236227a432382e1039908d60b18031004e085411a85330ed626b211ac163237206a44da8365037a444c4d3883d02ae0ddc1868f9b05ce465c38484f10992133417489c308f60b848c38e3c842b26241b291130f7220f44cb8f9b2372130c4ca4031806206a44a081ab034a26b410a89c90db625c210ac027042a258c338896a842b08d44e241a5835223b2045c8e311ce46c447a40318356022c01880272302263c086d1b113ad022e06689ad06860d941c2883d1f360692018c55d02c606a410a81ab133e055c148830d006223b453681a70a32022c4d883650f72279c37691c509e20e844df408b8a9609544b6819b13b100c62a0800f001a04e41d788a703061484018808b021a114212ac1630dda12fc0d38519238a0e8427889b884a7175486c4233811e182c1098e9b082d087e7ff8ffa8437394c2658f4c842b06ac0fd81bd135907ee013898e838f0c240c14163939e1c040b18365019a0d0c0d481c7070a13ac136883d13a225fc4b68259103e05a410a906c838f23b42a683430a5e0d9413684f70f6e0e1422d8a6d03f220f44bf899f13723e6c7d889d90c0a0b943cb86472195058e0d484eb13a2009c0d5898f135a25b42a681590a5e2ab441e883f10863e6c462883b171e158c27b845b13b235943848e8502c6232447689b914da07e432383a5127906f623a838705990696343897e8347176c818419d9a92188207bc03d2011009e07b852d033a094c14b8027021e152c066897f0b222c8c3228797129a254c59d895a81ef06f41408297004e043c4bf80cd033a06940d181c709e2094c189855d0f5a03dc37a8761235e1c245038e5f04ed071e14b8027021e13ac0d181a5033a094c066897f12b2432489681b90c4608cc4a941bd852e009c0668be30347)) (q (ReplayFast.packedGroup 6 0x10743cb86070d62162c18691050909025e20e87970c0e1ac404b82a70f060c941274097883a055c29f8511120e15fc3cb86070d623634089827f012d055e20e89070afe1e5c30386b11b1a044c7f28df7064a1884290830b012f121422881b702f6055c04b811a88a312142288453036e055c5994453a2760f9c1e84451882e468c0db830d02ae0d7a185c41d0f2e3f942bd86070d62363424083b1061619cc39091d1088a113e0f389b8888b0c8419181f502ea0b8a21ccd2307df0fbc4dc442d8dbe1c6c2888782858317bc2fd841d0f2e1a3482d86df064a0b02214c74b0ce5107605986910c0e1a743cb853f0ade0d3c2c58fe50dbe0c8c190841d0632023c85487652136133c17190ae883b1e5c29f8fe506420c8c2c586df0c0e1a741a78efd06321d94857841d02ea0ce220ec2e303ea0ce619c89b886370c6c7258e3107b238f2206ce51235510061da84b507650f7e7d785ab207e12c420f83b48693070c1a443838f3a20b2086c0671fb9002600489dd0daa27a2004c10d036a0022086c009070606b40864383953229cc1a381468527264c1c18b0f0daa2c220e5c15f0e460a4c82081ca867f0b3c6ac40a381460cfa18dc31b07d60f7c71743e593d21b444ef43918afa2d6a1c3c88b0fb50e0e36786d116150e0629f80b286f309ec5a841a78f42120430284110eca40a48d2410f88c236440d3810e86ef0dbc44843738b7e439a1b7c47d008247021b6ccdf0cfa33821b5c36b1bbe0fbc6f4436b87c60f5c6f140a7876245e4053436988ce364467b43678be62c12114c4a504510d8632687e486bf00dc83243558c1e0ecc01b818286a70d4c77383f51dd10d4e1f783e91df10d3e2ab818686973ab41a58f0f0d063c1a1a5cead06961a04782434b8cfe3ab21a4c355051e1b8c15b433986720fdc1fa83dd197d0ce659783fb07ca3d1217ccba705f10cde3ab8ef4866713242658e588637392c71f83d51c650c5e7758efb085a347218ac3032171087619c821c86270dec0cd43059a7e0ecc7d78592845b1e64116430189aa212c29541e186020782176c73f1f0d09de3a382768297052c08642e793e227ac3158a1885cb27bc50a42b5866e001c15a42e1a216284c31c42db8626057c586825885a710346ad42a98e8e0b0a114c3ef10e63f441544009801208a2088c00902210b0e004886a8573002423942a9801213fa148c0090a010a16004850484fb002423b42778012141a13ac00908e1087e00489e280b7016c6c242198ada106a10ac7630f5106ae10a88e9035623aa10ac9c503f311844dc41cb8cbe1b1a079c09901e645520d5c46111d906a627087f109c5069e1d98e1f006e31d20c3c53f0f3215ba0c2c0090366274a0adc3a11ef61de425c415986ca174a0a5c14b13fa1b34500414b8d9e2b920a3c363070a051641f88c5034e2c0a09ac13505523c2439f8f82826b1b2439b82a90e8a3c2a094c4431c3d043e69283ef1a5d04362858a2e819b0c6488140b38012274a03dc3d300f500c63318b00804f2c4c52c4009816609ac4bf80270252038c00480cd016628cc4d68343006220fc42188c510761e3427884eb021a14cc40e89cf138a08544dc410d81c602cc5198009019a00c4421883b0f1a15341b7883d1f361e548d883430706043c0a2854d06860e0c0598a33026a04348dc89d8828b2bb4537864915d5043e0718a3309d62be457d810f02962bf2094c1f911d9043e3c681a8804f06ac004c1f9043e002450e82750252043c0138009028a164410c41458166456c17641298012009c4a78a3d0a5e286a087c0270012253c0ac8a3c80630d0c459402791ba00262a78009004e0d544bf810f06da00c40a281850f8e1fec46c84eb09e2154c62c815b0252279420088890516051a0adc02706aa2aac22e897715e905164798031801225fc7ce810f004e0d54018855309e623944bb88f480631514087400992fe002447681850ff623647ce8031138214cc09ac0b31466149c8ad89e6806323b40c287fb11b2367c06588271f3a1fdc004862f08d604d422d86650cce153c0c38031016628cc38784c70f6610740a286531ef62b5a0a2c45b118a051454b8a7d13fe189a0a2c8c5084e243c1a587730396282a09acf9d016628cc094c4eb15f1002609a812914be00244c0878d028a21ea094c009030a1f1c06587f70ff6231446c815b0a6604a44e8862f150e209c6cf834b00621c3c38986650ee61dd40e5c6d3101e0e420adc1850ff6236406587c70a9e3e744138af715e61c2438a870b09d613c40598aab15ea11745678359061a08b437685431aaa0c6a09ac97f11d611a413b407f86aa0c0c03f8135051635ac0ad81ca84df240c13789f884ab298412a4279852a24b2004c009016509de4e488f313061f1c4ad4275946602ca138ca6904df032c510425f9d72060a12bc30d0cda1d9212ac861122108f66db84c91b4508d62269074843f09ec059421588b6189a0fcc2790165031606288a682f317d40bc4135860604d20dec54108a506c629d855e8337001c11e4031844e00c2087c297021d05863b4877c829306843a8413d8a6e17c207ec5990dfd030e0158304816725b4018c0fd03620584018853311da07e40de40318062030c0a4847b02c20d342998627118606c409e82e10c861dbc05980fd004e066c27989d102ce) (q (ReplayFast.packedGroup 6 0x2274410455d87e2333a18dcf4707b6332a10fc5fd0aba087c2d0859f0c0618042bc8aff06360f2423e847515f10c6e2af86010b4217f42ae860315fe167c22d820d041e0c6c1fb87451951157e30183e88abb02cc0d986030ab711b4476454f808e1f62297c52f15da18b4527454d96563b542a5c5790a8f143c00983cc8a8b2cd4508442d885610b22a1c56d067115063cc8d8c8a670dec4ce431b86363d2c66783db1e590f961f289968a63337c7ad83db1e7914be31586291495149e4e48b010c6229321f6cff52211028e051852a87c33d941f18f4687ab00148d6802f19650c6e18d8f2307c232e218dc3ed07a90c5e7808cad07c23bd212bc3170636095a287c57b075a10920dbc34512d9035628785110a7603540db450f825605a60b48f3107ee32ea0b4c3e907e2334a06ac0d502d10d56288815f0a1e02cc271853d060614ec1aa84e1070215a42938339032a057c1818529a00a080c3e845278166057c25f451f84fe15b427dc4fb0052331c1fd8f56890312040594519896245ba10dc21b099a132471e4517853637ba28acda30996357a285c3f518ed141e63a83fb1a5d141669483e31a5d140665d83d7198d13fe66b83ef197513f627e8daf07ba369227ec3f507c6368a27dccd707c6331a27ccceb07de33b221cc3e3087113de69283ef1a5d13d6253874520290f5666183d5199d079e29d848f124a079c29544f39f5a0dca278c557205913b601b83b50af24342275c127105d13a67ea847a89b31adc1679086899f360415c4489801a0eda216c31d03490cde39784cb066d0dd6244842c869b12041c1415b920207e450b407f86ea01fa062c34d12d902161d0876902b6031425c841f010a1c9a263c5cf207d130e01b8400897f14444a58267105d12f64e289d50ba6276225dc363139e275c3f189d8896b37242658de6894b34a42658cfe894314ec2b9449f9d1a0f5c743449d87d23cd2137c55704de2492244c4cb09923992242cf6307ae3d0a241cee31cce0b3c7c943d387a6178a23dc3d30bcd0ae61e982b8850b0f4c142427d87a609f21cdc3d307350f0e1e983c287830f4c1e0447787a617b213ac3d304e90fc61f889b880e701cc4dc447589f626e2236c46d13710fb61f689b887d70fac4dc43f787ee26e2239c4f5137111c627689b887c70f8c4dc43e187c226e21eec3dd13710f6e1ed89b887b30f644dc43d787ae26e21eac3d513710fee1fd89b887f30fe44dc43f587ea26e2215c5e113710cce199842a888b0d14422433b8416111210ec33b043909de1fd827684c70c64131437380a20dca237c4d50d810a9e15380b288d7233405942b586520ad2169c5a105a511a61c0919884670c6411941618ca60582232cb1d0c49118e83f90cf067111862d08b2a84df14ec2ab88ad091e47042ea84bb079a00341ef425584aa09ba1f4c3e913710cfe820848f14190b2623082c91ace0b1c6c942c985920cfa230cd571b11117e269818288bb3f640c144559fca17a43c14453891e1c1c82081530189114638c8a12885b3d7c72284e5099a2742215ce3f099a3d52173c61f0a550b960d0827e846b0b9c172416b917a0f440b58585083e2b5400c8223046a241a0b5c39d0e462a84742842102d510a673f852a883b1e9c804845509c6107c548441589a6136422443979c9613347b5436b8bb201b430e42c1a2660b0463e8ce886a7123c85d852a869f246c4a1433d8cc6299a19cc75f083626e218ec45f13710c6e21790268617001c4428e51086e40b2166cae10c6d0b0607480e718e10a9e1ab879d20b509fe20c833884af0c5c68b842b1a3107ce20a81f31371093e1cb89b883cf028418e41a78aae123c246894910fd053e2ab879d11f9050e0a18f850e763e4a0a1c7410e6e3e1a03fcfb300fd03de1d883b701ee23f2093c5112391044e2ab833c809f0c6402740b991c636444c6404f8c0e013a04bc53f0b163f9436f83250ca1013e05981a70f2e44f43b387650dd6013c23f83b1012e221c0ba844e812f1e5c04b80b30eca1d9c37581a7227a013c23f83b10aca20cc22d9029036a06cc0d681270e6602e44e8882110f2053c0c1806f016620cc4dc836b03ce13b408981431341079e08788dd01e21f84420895309da280c16689fc829f05ec75c82128173069c059853f0f2e049c20e89330e3a18d47f283250c42148427090d10171044e0898e3307ae38fa089c2c307c638ba087c14f11b9013e04b80b30f2e1d9c3758765205244f40d381b3035a20cc093834f022621e441083b104ae093c12580dd13720c6c027820103cd013e1a980c113a2084c037817b009e0dac14d8987028623e408789fa84af23440ba8e730425093e3cb80b30ece20cc1278eb922ad093e3cb81a7012e02cc3b386eb227a044c1d88765069e20848148879036606d44e881ad024e084c0bd827301ba013c127899b13ea295c45a8a52849f0dac1a9831b0536261c0a189f2834f025c0598797083a1204302834f02261ac431a8319227a1d9c3b286c50982069a0abcd91138d044e20e87970c8e0b043584097812e18d4320879704ae02cc29f80970f2e1a842f78ea723921c6a04bc097083a1e5c05984830b161ac43ac8428812f1e5c216841d012e450482d832306420c947ca81570b09025e3cb809702261bac303825682af19b418690de8227) (ReplayFast.packedGroup 6 0x71e0af81c685033a9c67341d789fe0fec1f88f3681ab057c0eb85730166155c246811309d615bc3928267036614f41aa83cd01aa003489d8401067109468e580b283af2ac40af81d709ca0a04128827e86630fdc1ee83e919610c563ce80b28503057c0eb84e501be0e745588181011a022404180b3239620bc0e8817b092e00641408223062a0cbe2ad89d4862b3ac419183151de2379c196c4a720290c561eb83e31e4e392c6f68e5100be0012140c79d062a0a04758800906473d2c1f18f6885030fd41ee83e905023d4c3a28008862b081434f890706cd0a0677982d31dc9075e0af81d7030229ea0ebc15f200a0a048028725079a0c540eb423b8c1e0ed42878ed483af2ac4059856b036a06cc19c872501be0e740af81d704f60c24109818304762d420ebc7a903ae0d643c541d785060c2410981d716a10c5655882518d56088e0188fc484330fdc1f48cb881bf057c12880010166155c2b68223115a086449287230e4a099c1e6800d05c639e43ce80de85c70ce41ef82d785ae30cc1fd8b2c85af0fdc1fa8b308447057c11184e5200a0a0618482e884470944140877b01661e742b687251cf2088c13383cd06720034182422384a202cc140879d0e4a39e4391877b0ef215b40da8185035a2ac40af882f04fe14840bd82db044624f438185ad05c603043dd84fd04d60d3c23a895914c623cc48b892f05ae2432171c27f05c609240fa881a85c70c5417180d302ae23cc21688ea850309440598ab10cbe0a040bd833b04450c56060847501a60b8e21c84f707ba34aa140cab10cbe0c0c12880b30ada057c0c1905d06720a040ca84e485b700dc182425181662ac40af855705b60b8c29d81b3091a410449287230e4a40141e6800d034e060c09d8251062a2a3c89a8212862b3f942be8361090d069e247855702be410429d8303071e05f40d384a085c70c2416d8ab102be060c82e82e3089e40141748725079a44ec159821285c70b8c14084e50f8613aa140c59f200a40442e582e922761834391828103290b8e2ab82e3200a4044174913b1fce0652171c59f09ca138439181950a22115216dc2db02be060453d84e50e4a1c8c25f831506c23f94191832103ea0b8a18ac2db02be060453d84e50e4a1c8c0d98557097e15bc243833b0af90b6e0af818114f6139439191cb02f62ac432f828b06763e6215bc8eb12da18c447b428186ae15f20e8c30302f6074415d832103de1972111c30305160864470855702be0c540e88d6b222215b416d81ef21ea0ba475f832d0e4645b44238585070619d453d90910c4108662ab830302be04ec4928a7b0629028e39287230e420c0c145815f077a028c1cc832f0662078c10c813b04dd08662be916d081a05ec355854283c7057c1cc8331065e155c0d683030902452c304808f050204ec10c821304fe037441285af078e1a6c0b540a38e461c942be872106060a2c0af80a322961824047813b043207b48b782b6814737ec14583bd03c600640c882df0e461c942be85570e420c0c000835520f2028c111848f09a20d9c8b6840d02f6113a2bec79d0af9164672484cd1ec5084679283ef1eae140410880311dee3f1439f84848b1736444e2427184e2246a2bec53f164115d602788f48ae706d40594551849e3d021bcc37904250e262a8836507123592257c3b9067108160188204823f12bc08f42e781460b9a2aec43700823b5441545318a7a2f1a279c46d03f227221edc3d71d250c6e642857d194d087e2798ee683b31574796403183ee168c10f8031000a08342d0859d0b3e17f4301857903b23bec7948f6f1da200bc74887ff0cee0c6c86882bd1b623efc298431b843e00c42ce81d90b42180c107831a83b317f47df85a3043e00c4002820d0b42167c30185790b0e0f6c86882bd079a3f641ea818503b2122c2b885311b1e36cc3fe8d5e8ae30fc4651453186e60fc4666448b9d6e3cac1b98d9883b3203481581c103b2203481581bf044e0704721848b09e70fc4655448b853a02ec69943db843e1684301820f0ac507668eb8ee68063083c0fb8603030a22042b68030804300847eb8e908063180c2d08501006208343008603030a22042ce859f19ce168c2d090cf1fb211f42b98073123246541cc81d907e2128c6578745128d07667608eef0e8a0b1c49440738aea338a018c5a10c0600c42b8807303b2401428041d9994e0fc476040738c0615c401885a10af207f48688ec107ae3b32018c5fd0c06038c245856d0af2180c27982bd0c0217f45ce80e3091616742cf8ce7090e109c10685a30b42161c03981d9041e14c46578ce1197632746638611005e3a443ff88070cee4764428803109cd07661078ce280e701bc039853103b23d041ed8f6083b3012c2c381d91dde3a247928e910ffe19dc7078e9f1e860afc56c41d980960f6c7ae8ef71d2616fc3088e910ffe201c33b8fab10a20764018c39f0d9600c2279c6010c0617f45ce820d0b42083c2798c8507e23682279c5a30b42167c2be80730aea168c2d083f11dde3a2479f84f31d2115f66578ce119c632ec64e8373005e1c5a2bac3f11e8109c613882950fc6298c4ac45739c760fc464a45018a0200a41f88f2488af386480c84568ae317f430180e31b8913662e184d88ac7158c65980291e3d158e1f883d719790c6e18d8f288abf))))) (q (q (q (ReplayFast.packedGroup 6 0xe6421080b90ef213fc3bf86530ed205dc0c081ad030a0ce413f843b089a0c3c5a88157060a0b5c44e80d902c22acc28380a901ca321c0028ccf0e6e0bca0b0c46d13a9055e13f83390ed211fc13883a5078e0d848358ae0817315cc18c847f00220e643d48420815336bc1fd8c7e802315cc23f8011030e26b41b284bc802305dc0be8181035a061423f8011070210843bc877f09fe029c12380a90b4e0ee400782710172226c24a80d902c22c5447640b9830a06040be81770022091c23f838108421dfc3bc84ff014e09c42d383b900362094054820d0cb20c2418785830c2a1ca447689d5048602e42c58d391a661a046a140b981720a840028d0f0d02343205cc15701a61b4405c42a18b320a846798c6f19f6140c67c42a1894e0a84542424388ce36441b48005048634ca138cae32251091e0c0820d0671090e02f8cfe814f0e04053833903bf0ac4111839280230c3c32d826b035a06042b781850672169c0be824709fe0ee406c80111ac2195430c89a90162196c0bb82ef0ae6188c013824311da11fc58a86c306ba09c42bb8a730296077c0b983e483bf14240ef457799e236d40758c828adf26a40bb85730b3a195418485830f521ca4089456d8082361a2b5c47f09610e3e2b583dd071d15ae77383d71de115a62b483f507c63d222b4cf5107ba3d9a2b3c5d5105204d20ecc433139102ce0ec80b2836b06d405941b3836602ca0aac155016507460e880b28acb20dc05945318a6202ca2b0cfe7016515062a080b28987130c05944eb89d602ca1a6c34d0165156e41780b289431284059455995a602ca278c4f101650dae1b580b284df09bc05945578b9a02ca0a7c14f0165150e7f480b28a7f2b34059453d965202ca151c2a30165049e09380b281ef03dc059436f86de02ca200c40101650e0e1c180b286ef0ddc0594113822602ca04bc09701650a9615280b2845b08b40594187830e02ca29dcb1b016514a63eb80b28a3f22b4059450f8b8e02ca0d8c1b101650bee17d80b2891b12340594239847202ca0eac1d5016502b605680b285130a24059447d88fa02ca27fd1c1016513d682f80b289b7136c05944f391fa02ca267c833016512fe45e80b2896721dc059447f8aae02ca23dc53b016511e62ac80b288ef1e9405941af835e02ca0d6c1ad0165113e23f80b2887311e4059442d8f3202ca210c56f0165105e2b680b2881b15ac05943df8ad202ca1dec56701650e762b280b2873314f4059438f87d23b921bcc0b30ada075a1adc70b07110cf60598557091a1d3c19f432d8b7a078a18dc85301650c362bc83b6860f181c24342ff80b63862030c0611fb9071e27981c711d50b9e20b844e85bf360c87042dd8a3e02ca0f3c0b30aae079a165ce2d09963bda158c0310c190a06688893084db389c1fa8e28847735f4112c00d1099019e033901883c7133c1e041d9814202647f741b58a7e1e742b741b3892e20ba0aac79d036a01e613980788293182406a403f807e0552051ceed1e1208a46ed4079804e05ac3d580d50902057c304808f2252150c1af807903c60de203cc15f01aa009c0b587ab0c12023c2a1835f0ad6120413f914b03da15840ec80791d920ac4051407982be0354013816b0f5612048a58609011e150c2b5835f04fe07b42b081d905ba0b7c38486a50d3609ec0d98557035a13140a48329022e028c2c383a3074e030411d800900f209b20a4c6090902023c13f84d104f622740a4835b044a0b9a0a4c6090902023c13f870904f60d7c1e3914b0cf613140a48131084202741dc8587047609b414085b308f6224c80d874105090a0606e874101a60d3c677426d84da037468d8ced1c9e0d3a136c0d3021e209c75880e711d908ee240823b04da3dfc7b48ea105fe34e2136c4810cf609b423d84770b661d1c78a426d9126406c1368d1f0e8e0a12136c895202e223c81580d3021e375c72188271c82326c074854e84773dbc7c48e5d1ef2336c3c78d3c83b3155c74288ad09c6148c24a849701b614648ca8bde82d71e84059402781aa057c01380b3035a155c0ec81b50f52430c39083c5078e19d416584e32296182c04785230a4a150c0d9835f0bd616ac06e816a83b30c1c18687a8804f061405981b5061203540af80b3047613ac0ec8d9d091a044c0ca83ff0cea06b406e8557054607dc10180270636370c79f8f91008e12ca11dc0d50166155c15181ad02be037433a81d9081e102420191cb09ca065418481f70406009c18d8f5d1f223aa42bb8f1683b30f9c33a80d50166155c15181ad0612009c0ec8f80804f09b4013821986e212f20ecc0dd1e2e370c3a3834e838f0c7427988f2834f3da41f78f2c81bf08640ec40d58166037c2b680d482330cf457f40df830a071c05980d501be2ac40af88ad23960dbc23e8725200a069c1e681190026074421b800109e1074623e91c106de155c000823a838f035406f839d1562057c05981ad0aae06d40e3818103a205ec53d84e50e121c9414088fd04460d5c1b3874107c63bdc1968dea86cf3c3427a8df486af3d841f18f848503121c261828103f60cee7b083d71e8107ee004814b14e60f941a386cf03f5071e0af81c706120cec28f850106ab0d7c415433ba00a2b2c1e641c781aa037c0af800d038e05f489d833b03ae147c26d90050fa10cee41585290a01) (ReplayFast.packedGroup 6 0x4de0d6808509ca04fc0ab895681db023c0ae80ed082504ce1c1809b010a015c23f81330b920654396817704060aea099c47f09be1aac09340ed88fe13540ca82bb104a0b34757409b810a11fc0b784e50b921cb2042c057002211fc06a815f06062384145855b09ca14442908525010a05ec09b84130b4235441dc841d0292247404d86751f290216181815f2295015e02b80850d56123202bc057048e029e0bd833880af029c247811b010a0e0c09980ed02ea015a099c47f02ee41042ea914306063b22076c0a70b5612dc247811b010a11ec23f818302ba054c0af84dd01da001c757804308a60644250852b078a108c2c286e9014504967ac8906822711ec25082d7001e2a4a076c48f014e12dc0c1815f010a087c08d40a7891e046c042801108fa13fc0ea836f02fa05ec0538565075a035405140a789fe05ec247811b014e3ffc1e382d703a1029e27f816f091e046c23f90410baa05ec0be836f03aa11f4042838308f6004c0c883cd074e02c444e84230b0a072c051c21f04f6073a042c48f08f611fc04280a302f605bc09c904104a21754053800102260b5c171889d0672151c1bb40a7814605bc128847f2082175409c8133027605ec0be8085091a11ec0d6848f030a00441e38fff0322029c19c85eb074e02c40f3889d0f52108c04e876f0a52161433783411d6a0d6435980ed058204944e48d911c9e2bfa092c47f024a093423391090a8a20f2092ca251d62001406986d71a6503b647982c50695029e0c885d508f640bc23e843f0ed2216c37240a3810a123c27f855901460ea4053902f015a09442e4815f2285029e247855901460ea427f85ab08fe046c1e283c70162029c260906b0962108c00c81252285029e27f848f0ab216ac051811b078a02c41d4847f0a3e10d40c884b108461b943d4848c8147123c2ac84ff010a11fc00081130986128408d82d7001e003403a84b0810b123c23f8085224213fc2ac800102260ebc229811b0baa43441714085891a123c23d847f02f605bc09d81332082028c0b383a1010a10fc19c40a382de094423f90410baa04e40bd817d091a123c00880d50002044c17182d7200a0af419c84f1075a107c2c28fc10f5214a419083251d6a09a453b401188fe028c06280a7054200442478167238a13fc0008113089205ec16b4011834e004405382e10c76194c23f80ed0ae617e424a8b35107a26b416dc1b72211069e00880ed018a028c06a81df027e055e4eb912f0ff6236441c870d133d004623f80a707321084170877f0ca60a8406280a3002206b42b9818502ae0354179817505b6069c18283090e5a046c0d984e5071e148434787450a8615a455780bb02fe0464561833505e208048ca8a8a8613055c150847f014e0e6421082e10efe0bcc16d81a702f603140518011030a099c09a820105762bfc476846d000a2ba4545430581120bce0ab82e10ed2029c008827f06720b5c69f841506bd055e1708769014e023c13f833902ae0f1c1d2906b08290b86053857308fe0e6421080c501461ea2166c39903223eda150c47f014e0e6421080c5014615cc3bc87a8814f15cc05389ac849b2aec49684671581029e07680a30432271406289d708fe0e0421087790172028c0088623014e09344ea428f84d625b2126c4671c821a2a053c0ed11561f1439e8ac712da263c327824d002211fc1c084210ef23f6c1dc863d0efe0314051845903860a3c15d858502f605bc55280a6848711fc13381968237156c0ba827e822711fc1588223160d03b60d68956818b031423f818713b103162b98623018a26b41b8847f231220f40b98b350a6e123c4e740c5896606b40088623068e44241b2883d107e05cc7cd88c50a1214e429b87711aca25644aa86c90e1211f41d0833d0ec502e60c288ec814700442b9818508fe0e0c35186a5084214b405187670d9202e447b918511cd02e605c817b0402004435286a301461d9c1218247070605d423f845122d62ae46fd85a50d9210842798185022613ac2ea82e1018214b42b9862313b203143bb88cb0fc203b48c289aa81db01bc6c880f101da07e40638a9b0235028e23f86a5084214b405c8175022608040bd8243048e0e0c00881ad0ae6188c15082bb01462a344a886131311028e05c817b040200441c18243048e05d4352811305420aec3518185098a0b3448c80a2859b0e0c05c817b04020044121824702ea1a9408982a1057611fc27986a3011e069c00486d11d621b3c0fc8af08147028c6ca8eaa854316947f54247891e15620d3c1a707ea1272121c0b902ea00dc02b808f1a7d015e12880570a3d02e6008847f0172090c351827f05ae0a8423d848f00021124123900a854345e469f835f00021052121c6090d4a090a123c47f001e0d7c2698428848709fc05c801108fe123421084f30ada20940c1815f043f084c1398e9a82c3087c1f483f7195102e619c869f0c1205a2008c011017218240c08177017209c4008847f067209fc2d383c70162058479d906b059905860c080b9063205dc1388011061209ec1c1903b0e521a9408940b9802205dc0be818108fe035405c833902c20bec11c917882c30b5c13f8339070611fc0b0847b0a3e123c27f848d00c602042ea86e90d7212c20b0c33908fe45e435284f281731a8c008c18511da08340be847f0022)) (q (ReplayFast.packedGroup 6 0xc4428c9910ba126c0618c89113211fc0a541538e6a04620a5c54d0c1d05261e583c90af212220a3c16b028b05141fb80291e9d051666383dd19a5046635a84d881db03b42b88eb681db0fa41fb8c9e811b03b404640fd882e00440a481470d3e105c0a580fd040a06140e381191e9200a466641198292051c07e869f034609ac4e88473023103f60a48417029603bc805801b22f2126c1328885028e16740a2869f0e661d6c3aa8185038e00140c181ad11a20afc07e8f4b0052333a07ecae9017e03f435a8316829705240a3859d028a1a7c20b8185038e27440ba821a8293105c0a4814b029f002c83f414b82260ce20a4c4170022433a0a3c41700aa2b7416e41458d3e1b62089c113044a4042089c13911320004247847f08f60b5c295854b076a2cac0068112827304ac1d8803b076615e41c6827e826f06b40cf4115841e03be198856281db03b41eb8ee881db0eec1ec80ec811b023477940b58fce23ca04fc0512079026e2c2866b033902465748516811b0fbc772405580aa0fd404d405580aa0f741f48f2080ab0524793402f87de3d5a005c17502f6023c00584270122027c046841700aa00ba044c08907ae0fbc6f440899bc60f8c6ef402f89ca022439980ab041207f43a58077067604e42cb83db1b2a00bc0e0880710a2128c1cf40ab82ca0f5c6f582c31ead02260ef816507ae37ac7ab8211058501560418089011e027c04680550032002c20b845b02f6091c048839901aa05d40c081ad0ae606140378d9d04ce0f343b285810af202ac22a87f3088e02d40ca8152816b23b414185bb018e03bc3ee8f9f16862572055c3cd0afe15e405580b50cad02ae6ce82670eca0f344148567200a0e6422b8a7904020aec1f980ab028a4422055ca7309062a7a04fc08f010602240ba809f04ce0f3428f830c813f020c044808f013e0154005847f21820c2c846841701220e640ba818102f606b42b9818504a20b4c7d78783015602d653c826b01b902ae3b382bb07e60d5c0a58a73052604dc0a3409f81060244005808f01aa02240ba818102f615cc0c2847f0022027c12884e50ab606cc16983b71ca23ebc38487a700320aec05a8ad91f7e061c2b483f3015644244d88abf11ce11b41f083230cfa129c6f640ab835a20f47cd883912ad027e047800101064304044817502f60f34137830c8123002c04780d5010602240ba847f029e0bec2278133011a0edc2bc80aa811b0044005808f02ea11fc441824309c1002e0478083011205d40c0817b0802023420b809f032e1d9c3b2871d00aa00640b3800b16221a9c34e890680171d94133804f01221d9c12388310b5a07d400540ed87c63b9202ac17501d9002e0b283d707de3bcc71f8de91d8a3a3408a80550015065e04f808d011e061418341398e6601dc6f28e3b1d82129c083c29f0259027e04780d5010605d423f809f03be17cc055c3cd0e59027e04f808d07be105c0bd808f0112100412380d5010605d40c081ad030a02ac3b481670272065c08383cd1d4604d20cbc4e522721a9c3c14167811e0614243808c8157027c046841702f6023c0448401048e197c0558167001215444ee416782f6023c0448401048e027c32f808d082e03540ba8181035a15cc09a870900c6041c0fd8356826f10ac1b3410787be023c0418089020e04dc82c889c815705ec05541378a42090a083c497048503b624b82430365027e046841702f6023c0448401048e020c0ba8181035a06146fd801901da04dc2b0809f02ce041c0a9ceef0e8e3cda083c191056a0f7c20b8153086603cc083809d04f60f5c108889d032b0fbc1768f0c82cf100412384170ac2027c09cc139090d0596792815787c63cda0a9cf7d07de3cf209cc27b0182034c13980dd069e13e209bc08d011e061424386a7011903ce69087471a7503b6044817b011e1004055c24701d9027e10482bb032a081a046c17b011e022420082470156027c04680ed939611d44e340ab811a05ec0478089080206042b9818511d602ac0e3838311d6091c06a83e901e6197c48c80ed1dd903ce0e38011010a09ec0608136815705ec123808f01aa06042b9818501563b9c076c8f508ea248417a892e811b061404680f301da23ca09bc3e907ea3ccc2178d2681e702340bd808f01121004123809f01da2722046c08f011205ec2008247138a03cc046413388fe11ec247848d0ae605ec0cb805711820202079c08f0022109c18e8629007602ac794408d88fe061c04f808d11ed03b6047847f02d610840ba81648157023404f808f049e23ba04fc20f011e020c04f8427007607e40558d7f013502ae0478427007607e404f80831e4e0f5c6bf8f44813f023c0fc8427007603540088133026e027c07984f7034a364405583ef1e563ca410080ec826f023c0fc8427007602341008005026e04e4802809b02930f5c7a24139884e0fbc0d28f671d9e36bc0608373044e135a09bcf2b1e523c9c04d900504ce122c79786770e760732099c08f0106022423f8019086a125c0d9826709c503b633e800504920d44105827b1362095c40189a281370f8c1f78f1e806300c47d384ae806307240188212810b02142e5805701360e34415409b813602142e582b10d5605a204dcd9d010b026c0428dfb00ae004423f8133026e17245a5914304461cb4234830f01d9) (ReplayFast.packedGroup 6 0x2140619041067e05dc079403b80f2002401d8075082e04e203ac47701361abc02b403b8136061401d806301a601d2031c47b091a123c0048079110a026c06a818508fe087403e853d06ee05bc2bc84e12082018c1e6819703ca0c9c17e407d88fe123c23d821d091a221482e85ab0942414400782fd064e0ca40cf8353060209ba03ac03b030a030404280c9001201e482e848f0136035423f80750186018c0bb82b480eb123c03c800920ba1284006800f08fe410403e817700ea0ad45af84b08193002403c905d091e026c06a847f0192030c03e8b5f033d030e82e84a1001e450c2bf85d50b9210942588b4d07c62d4a042c00b091e002403c888501aa11fc29e846102de05f410f84e0807701e40048013876215e41d9800d079a01e4004812b00760b72004c0790026002c1bc800880271ab4004c013013601e41c180c3001615cc042865f01be002423a89ce8187002c19c401388f6123c25c809b00f2035423f8013067e1aec877401388f6123c25c8247013601e406a847f01e2004c0058769018614ac0b78ab71d0903c6123825102e20b9a009c2470276026c23d848f0972222c03c80d508fe43441e680c30672004c0ae8707089e018c76588571139028e07380e90a15026e0b580790136002c30381770eca068416e409b80160c640c1816b00f20354066860720ba0b9c13d8eb9043d01e603c83190ae626b42408383035a01e42b9817702fa026c05182ef0975028e177895912be0d943f1895c813708e402b40798c12002c240827f067201e40c1815f013603c40518043043d03c6240827f067216bc10f40a388fe12042b984bf077210840b5805681371204005827f09a644a419c847f1e760e8c21a80b1059901e6240800b04fe0f1c8948339035a06141c1801108fe15cc0b780a300ae01e429085230a4a049c24a84d102aa146409a80f107461e9c04d817f1d360d3c1648aae81e3120407883388147155c2f5853a80f3002c2408339008205bc13f83c72252004423f807907320e8c05882cd003204c40c7844b083a028a03cc00b09020ce42b98057008244a441283b90af604cc03c81dd0cf101e624085730706004403c86b08267002c24083390ae6015c078c825043e09fa05acac507a1020605a802b08b6255c0d580f113b206bc04089ac81e306bc4d68365138a11e428789cf0a6a46240b99185027a20f431186c913ae3e6c52e86050e121e4435840b5805623b42b981ab138a26b4040846513b1020602784cf069a275c0db835b13a100ae4ea88ed08ce2712012c573030204cc0a78025030a155c4e882fb08f2013c0b5860704e61d9406e870909fa095472f8278804b0614197817500162744099802502f606041cc81ad0afe15e40c2802b1f4a04dc06e8bc70fea09ac21686568057020c0d6821b006e15e41db857f0056113405a8493010214f205ac01914f241d432b8325045900ae28a8083096a086c2eb85cf0b92061403783e102ce23cc05a832b04d6080462e896d000a432419a8231045608bc4c9835d01e20a6c14c87df17f60c7a012c9d1043605ec0c08025032a06940154195806e39441698faf076e0aec0ca402b93a2086c398817b030212d44e882bf0436083c1008005005602063a487f4805700ac39981a6804b04cc4e8821b006e34fc22685a7034a0d843988585004a058c30c90751225009615f84b5026611342528025006e34fc1cc81ad030a1ccc06e87f9041e0a2c1008005010212ac0d3c32300be02fc1364081843602043fa41a589221aec29e4133830a00dc01d8add109a22141da81db0a8215e4378813305d627440bd817503021d9c0b581c7032b001404889931f7e059e1f085690cfa3d142658e4a829716d42f28d830d6d040e72a83eb1cb502460488efe8187030c1fd83f11825030e59883ef164d000e00180290185000e00180b701860fdc7a340c3800602dc66083dd199502de00180b7082e00a47ad40b7882e337a049c55d08c1000e001809307d20fc46654093882e000c1f88cde8007052c06181030126059c0d290051db60e6400183f71eca10dc0ca80b7034e07c44e884cd1cad069e2e18003098a11fc29584d31cae0b3c35b8811146e21c47c687111be641747bc41a582ce052c06181030006172c86790111fb2003441584f1086e068c246907d08ee015a0b3c0c31e66172c7ec8e35219e13148028ebb02960e64081800302ce113c15887330346227405b84d90d6a3ce43aa8f3c834711fc228841f213d059e0d180928297030c08180930006052c799816703470fdc7944167830a121c3548f3c8297226423f814b0802003c00683cd00ea15e41d884b106ed040e62281bb1831025e28980968127030c65b8cd50b42172c049838d0769024e1cc85cb0b422cdc00190cf2022401415e847f001a329464083b709e210dc21e8ccb08420cf463c80e70206024c5b98cd88187000c1fd8cb7166e0fd466580c319b64174644819f073210dc0ca9005016e32940b384c508fe14ac26988151925067e2d58a65076a003c006889900ea15aa061c3f519962cdc00180c3016e025604a8195032d06761ef889c832f1754410814b079a00342004195873210dc2af40c387ea332c59b80030d6a030c1cc8437200a32940b384c508fe14ac26981531925059e4e881f1099a324a061c741166e))) (q (q (ReplayFast.packedGroup 6 0x14402d409d88b6040c1ca806d81a2150a028ce5b030a1a0473186831cc2116c08182450182109c04480bb00663f746b98e211c9235a42e2805103c5016e055806d013a396c2c6845b0206109c13e88651fc20e6c016805a813b116c0818e5b192a02ac011842716d6143413e406d88b6040c72d83950156109c044806d192a07cc01180e91ad2043473185b305b101b622d8103015602240718e5b0b1a0e5415184110e9a352c23c836b00c239a42d882ff1c42398c39d8d6906e6360c1e9405b82f63732022c0e9021a35a201cc6831cc1005e64a83fb07be0ff471d8017098a00e468080210452373201cc01717762ee40368e69113a131464a83fd1c76008c21c80d5014235a402380e50556153c6e687cf203605f414287471c59005e0368e690baa32541fe8e3b0046177484d83d11c4201142dc80170556399c6e680211a02016c39987da804300840648e21213632541fd843900da39a40c2803917722eec05e809d0339008664a85dd1caa0fe419c817d1c5a03bc710836b03da0a8c70680f50bd635a473380e9008e0082077c17d1c5a061400485dd0672325472a802b07f202242268e610b121a0c0c988f31cd203a41298d68819332541fd8c9507fa38ec084874702fa38b2036c4031cb61cec20283fd1c7616d42c690e11126406c0368e2121361314142406d992a1cec084405b9cb638ec2c6802300b601b46b48e2101ca032206ec89d1ff1035600482d51cfe398c730867d03b102366688c91059e328a044c47f0545018e55085ab0a5612c4342405585ce0604046817b00aa02244e8806307ae132c719817505cd018e1738f2101aa127c14d8101100a1fac866817500c5035610082e680ab01541f7841702c9034e66884c9197902b6056831b23161e9a068c51b054502ce0598fa4819f0e642c2863f019d033605883a30001032e20980ee819316e402590e11faa1f62061c4cd02a502ae0c280090055029603581ad02d900561e780151af1028e4d58955139a1b74884409b8b960ac2045c65b021e08d469840858a5e149a041c439081617ac0c140818012121a03ec00903a501d619c811304fd013e8678500806f14fc08a85cb219e3f640d1401181c6021412a4009802200dc302816b0012023c02780cd063209ec3b281a12136060c75c8262806f00dc01dc573135900de008848100ea06d42678315011e1824027833906d600dc1098b51054e1fb4018403780ea01f401d8037099e06dc0d680e305de0d94139837f069e20f47cf8c97143d01f603a803b099e06dc1ad4075807600dc03a89d70e1635ec72f80cb04e6261203ac03b035a2c7c1ad895c807700244e84037830a00ec00886090ae600dc0b583190eca1c2472f88e6806f01d401b88f480eb00443048481011e0ce41d081ad11d6237401d837111ea0bdc13d896c807700ec47b404f80221204047879e807715cc027803b08d6022a01dc575006f13bc4774011806e1ab4008403780120044227803720fe22641bc40378012274416e8011006e105c0bd8473015500de16e803b001200442278037110a0ed42d58391082e05d40bd818102860a1c1ba82bb066e0a744ca403b801205ac01d83190eca208416e403b830205ac008844f0ece00ec01b8c8c805f01d40178f2480eb0f5c0ab40639c7e0fbc717403b801241fc0b5873302f602aa008c009002205ac01d80250302018c02a90130ec9018e3038010807700440b580090076433c0a2403b802205ac004827f10420532008c009002200ec0c0817700ea433c19c806307960f2477e8899001a1ac41448d3f00fa06c2031c009002215cc01d82ef035a06040be8075219e018c18a833902ee1a943d38149079214f403ecf711115018e19c89d101fa2214001807d04f6018c4b680810b82141a040c96d030a028c04081b71f4611140ad4081957a35ec504407d81fa000c18a818504f60ada03ac03b0302051401d81810d5609fa01dc075007600245ab83cb0792433c83f81f1001a15e413d821303060edc09d8b50807700244e8803b00fa09fc0ba833307ea086a03ec075007609fc01b800907220edc01d827f040201f403a803b04fe020c00880090e56058c0de843b006e00640d68185010204ec55c80a504e60372040c07d007609fc041801100121cac0b181bd05120e1c352812702f614f203ec07d001206144e8827b08e6034a01dc075001206144e880110b421aac351827301ee06b423d88bb08424024230808100ae00ea03ec01100f2083c28283dd07ea34aa03cc0791a5200a463a407987ee0f7463940758012118c08a8054807701e411e401380d635f2008c03b0022004c03e8185035a447c03a40859cbe0a5203ac00913a206b427e818504e601d203ec20f007501e60c2807588e60d3a02bc1a501a100ee008827f0d5600440a240138022051c012860700a90046004827b030a22ba004c27b001201e4009844f013611fc279847700ae394400583990022035401d8bc70f4e01d4006807d02ee0214808821e810b01e4009844f0022026c004847f001613cc23b805700761e9c355811a80fb11fc0d4407581aa11fc1db843515b2138a01dc185007a02ec41583b71bfe0b72009c00900f200ec009406383f23644283403b80f201d403180b90002162c03c818500ea018c060848f0076002404d80d508fe) (ReplayFast.packedGroup 6 0x24603e84170e850226305807c806706140208fc70065021629b90d4810300244ad815912bd00be01782dc80ff006453c80990a6101de02082a3001901ce7a683f7198901462b9805080df09ac5a8406d8702025a032c1b901210186004808480bf10e41c5401589a2005202dc3ff047501661888348804f00240134057870222c2029c6bd023d01460048214809f010429184a9016101062b9804108f2255a020c00900822752026c17505c9010605c80411f3a25fa025caad051d01064d6847f13a2154c1b88549133e012c41e8f9f1f36325c0cc8d9f1072031c09f86610e120ef47dd909b0081012e28e917f05b60d0c03f898e808b00244ea4041802e132c2c8403992aa26ac004821880674064295402f882e05d4006402d801a3f64280402b88f62302011c827163d0086047800c803f16e416382df1fc500360068021003e053c017401f801a367400681fd0042003400589d100460024111874b067608240c0801e8047008424284c90b2100860c2800d002e00840bd80250016274483f84cb0046164402b82d280473d3c1fa8f56804300341ef800b13a20e740c0817b010210dc83f802109b607bc24d8001002e11cc26582cb185e37ac7668063020e3d82010c00d0016020483f843707be27441ce818102f6000400b802103fa132c00f8c2f00c63d82010c001099630bc7498deb00c6017c1ab401f802e11c423984cb05963b340708e92801b003400ec14502d200cc00e8f6d07ee335a00ec3fb07ea334a006c01d001a13ec00f81d70002025200fcb3f07f63132006c01d03ae005c01084cd13a211fc272904109b61efc09480b7003e3ebc00690051afe008c66b8ca706da162439d814a80470fec7528d3b1dba1654118812e803f00842668143003d008667283fb1f0d007e802801f07f63b7408c8f84803f335c67180c3194d007600e83bb0a02002400b84cb13a2077c27282510ea60d5200ec009002e007400f85010082010c6f58e93004627442c880210445008e00b81df09ca00863a5805f1ec1007e00e800d2039007600f801d07e2013c23f84c50a0239bc64280090136000400b80210eb21d2c8208e851296062c6728caf0e66027c2e182971142036c645402187e2013c00485010136131459f87330b960614000801700e6128c14888690cee121c80283990346329c44e86b719c9007e004801f0136077c111859113a1007e415849b0002005c399801f185e09444e885910e9601dc7b081f704060e747668e9301263654096401f909a168425f882b088210dc83385dd0012116c0c280011cde3a54867847f067e123c278821700ee1c840c68b7b17e622a416388f30cc21a2447d401d8012061424380090a02026c39980170b9630740008399200a433c76084c5034622747a182cf09b21ad4039875905d2267a00bcbbb1772007472a8009002e10e400f8e5b004239242e5901d01363674867800d192a11fc0d1902d07e220ac71d4021803a395400b8439004200a464a4021803e083c72d401f803a395400b843907de0f8c1fd8e3b1c92325400583be802f007c6e68017192a008c72d801d1caa00ac2058e3b05520604716401f802e05ec64a401780de00b400b8e0d03fe060a00bc0231cb6007472a806f002e00b4010870903060bbc6e6801f1c9201342db802b176e163c34b807b0e821f241688e67174e38841e184c521ed00b60118e5b003a395403780171c920b9c2f58e670e8200b434b8e0c805b008c72d801d1caa01bc00b82e70bd6399c724889f0046396c00e8e5500de005c17384db0936224c80d827703fe38b2015c0231cb60fbc1f183fb1c7639242768c948047007472a8009030a008c20784868047325400e8e55001206142438573004500860108e488047007472a84091c76008c2018e49009a00240c281f7040601ec7108e0d0f9645242cd902b0496391c0df40219cd2139426489d0803b002400e81850055007600e802107ba3922010c021003a00b471d845b00674044867800d091a20aa010c01d07ea396a00ec427005a38ec04483a1054611e40198e5b0072007464a83bf1c9216dc0108d6901f223c4264882711fd008602981e2803b109c044802d1c760e841518479006600e472d845b00de09fc84d8e2100960084680801d0fb21f3443382b8804316e4037802d1c7635840108e611b9a162434184e9031100e672d845b00a2398c01c8c95008a09fa01cc02d1c760efc72480591ad2039c0298d010222358401c405981c6213a028ce5b00b201446b440598d0200b471d80e9192a09d41df886305f23922028ce5b0d0200b471d88bb04b6092c7108051192a0efc72480590221014672d845b00de03ac54a827f1a0200846e64033805a38ec15184790742109c16983ff192a392402680331cc60cb42de80e901d60f046b48d0110be019445d8bc91c42092c2734033805a38ec04483ff1c9227442648e690012182c42a402d87d206140198c9501560224213802d072a116c15180cb06d608fc7108d6901d204141018e0c806702ac213802d072a116c20382a309ea392423c8141016608247318d691c1a16f4029912b20c60f02016c0ab08b6040c1ca806d00a2116c08180891cb616341ca805b0d061a047308e63013a373401680331c421a54724810d00c235a40748c94813b116c0534051813a)) (q (ReplayFast.packedGroup 6 0xe000860b001a00043a78017008a03dc001800b02ea03ec10d89d0800700ec0228017001a0004004816f0eb61d3c3aa80fd0006001c07b80df02c2080c0fb83d5000a0a7405f808d07e203b445f8f2e80131d6c3a7875501fa000c003845d0195001e07b80ff110a16840958461000a467c27f81db00ca274402d899701a601e41a3862901363e8c4fd4001801a005c02280070002002403a831901ee002c0ba817b004a274402a8b572026006c1f7839680130024005802520fe0152004c319081a0b7416b83390012003c3b18015110e12b40c1400f8a42417422f806280130ce416b80f700820304074841f00ce141c054809b144a174404f4007801a103400b80ff00760df4008813f02ee05d40b7841b083201ac00489d1001e007402f83a3004241ac00381030032068484d81510242014413183650d92007c13581b7221220f441f8f9f1f36231462a81e9010a2562003c007022e098a010c12300410076206817702ea05bc007800913a2106420d813f00460294091801d0772468c1574023881a05dc0ba816f001e002420c806b083603fc0a880190322008c29085230042039c02687628047106403589d1083604fc05a801d81fe00ac00e400f80121064035841b01fe003c1d4803d074a0eac1e8857f0baa109406c8051017a02bc05d402188de126435e8050803b00840408363003900861be8038803b31547cf883d070a0d0c1a3899680131064035841b01fe0314269912909ba01442d580b10066007400485830dc20ee4007803d084a02f405940098b5602c400e80ab06ca04fc2c28021075200f402187050e3e06dc004855507d9008621a906b020100761d2810308690046006840d002e03fc01d837d008a0c64047841b030610641af8011003a031407a83c704e202ac02f83a3004203342c2809701a2107c6a480db113a188402882610069007618c8419083602841af818301fe0df400e805f0746008c01387050566426c13140278746017c3b188130e6203342c2841f01b603940f08459012d008e4e880230dc601643b181b70e120e22011c58122760f4200ec37d0bd61d8c38480a2802300ec1be8017011e0114008801c80430e8c066807f019e10f4078401d93a209c420c83c701ea031418c841b06be060c07f801d04c609642d781eb0b0a41ac00f806f1a923dc401882ad04c23e5200fc313012d00760f6801d004e235a00ec25b04ba28948d6828510de1f4c03d8049008e357a008c03b002e023c00683190832106c262818301fe0df484d8263000e004402882e91d7201a46cb826b046e14ca008c37d0e120074037801100460e2200ec1c3009d006e7738e311e4e378475b84cd20d23cbc3a48f2c801b005c00d800d003a007c010841a803f006c305800c803b0034043801d0bfe12fc106835e803b021c1cc80f306320d7c8d187668037005c0bb8175003a006c3058087073203cc36284dd0ec9006e043839901e6007400d86c50eca1754872401b8c16007200bc03b008a105c00b843900ee05d400d802d082e10e41be807702ea006c18c860102de00041ef845b0886110421b801f007e00bc3b085c901c610c47ca8221012d00be21b84410632039c26d85f70c0201b4017403f882e064482280dc805f02cc075858515723e5200fc5dd0cc21f04025809480370c6420b802f110e1d9200bc41700fa005c00d80c3081610241fe8319235e1d0c04184c721c61db430d826314ea010c07380b701b9006e03e80170812105c01d8045003e006c4e883190eca1c241be803f009f06dc1c4403f84d6015c45d80111b8636fc33e8dba803700ec00b801f00fa0c64205840907fa105c1ef80450ece1d9404185ab1266057426a804f120e00cc21a801b007a024c1b680f90cfa16244638f5c803f01f4205840907fa105c1ef85a700ba007c02783190ece1d9414080830c2e057426a803301ba026200fc417063201f4205840907fa1d9c3b29029010601c41be801f012e0904131401f8ece09ac1318a75013a1bec5a8401780fa02242ef803b008a0df420b8089007e01f404880611ff210140d082530baa426c07784170126037400b83df063246bc13190290306038400381c50482014c2c280990c360db407c867d0b12007c77040418082228a033c18500cd018e0208062801300240c2808a8023004405c410380820b32080c041024903fe020818681f3350405c40f788da02e207ac04108a103ce02082a481b7010406d40f180822b5206cc18501b103be0c281e481d7010407f40e98082112a073c04109610396020828c81c701046a840e1a15602e206ecb7b017103567ce80b881a3061408540c99aea02e2061c185109d03060208448817b2c5405c40bb808243ca05bc1851c3902ce0208aa0814f010427140a188ce02e204fc0090cdd0276004865a8137039405c4099808214aa04bc009030a0a0a04ac0090ce9021e020842080c3061400482830632023c8d782e71ff2068412f8086807f061405c803b008a0224048807d082e0f7c1be800b07ce05e438c82e703420f1c18c91af229600fc0608eb904c608cc12d825d16f6024c030876901ba1ae41b68d410cfa370c0728d4480c3061405c80090182196c1b680611a8100fe1e381a10632452c1f391af023a09ac1bd8233007e41ac0cd40938172335c6dd80e51a75) (q (ReplayFast.packedGroup 2 0x3ff2000c1ad13ae005c00680010eb61d3c0018005018a001c30580371fb202b2003c0c509ca029c28f888307fe0d52002c045002e0034000874f000e2744002821b0c16433a002c045002e0034000875b0eaa1d3c003817502de182c4e8801301a6080c0fb800500ca00a40398ef1117e3b0a003c60b01ed) (ReplayFast.packedGroup 1 0x1ad12ae00044b6826b008a03544bf40018ae626b4000873d107a3e6c7cf83450aaa035c8978b43019235946cf899f027e031c4bf87090cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32562 : (runProg 6 (evenMask 217) (s32562,get4 s32562 0) p32562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h76 h78 h80 h84 h88 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4157 u14 14) u39 39) u78 78) u103 103)
  have u81 := (R (R (R (R Z4158 u14 14) u39 39) u78 78) u103 103)
  have u33 := (R (R (R (R Z4159 u14 14) u39 39) u78 78) u103 103)
  have u97 := (R (R (R (R Z4160 u14 14) u39 39) u78 78) u103 103)
  have u63 := (R (R (R (R (R Z5171 u14 14) u39 39) u78 78) u103 103) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z5245,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1848,Z6514,Z1848,Z1848⟩,⟨(R u84 Z2669 84),Z7311,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u84 Z173 84),Z3763,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z5615,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2073,Z6743,Z2073,Z2073⟩,⟨Z2846,(R Z7521 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u88 Z389 88),Z4781,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u84 Z1441 84),(R (R Z5833 u39 39) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6931 u64 64),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2995,Z7710,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5109 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6180,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z7099,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3200,(R Z7839 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3538,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z6572,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R Z7331 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z3825,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R (R Z5664 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u44 Z2147 44),Z6809,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2878,Z7554,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z446 65),Z4842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),Z5976,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z6991 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3035,Z7735,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5131 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1749,Z6252,Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R Z7136 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1134 88),Z5457,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1962,(R Z6628 u64 64),Z1962,Z1962⟩,⟨Z2771,Z7365,Z2771,Z2771⟩⟩,⟨⟨(R Z297 u78 78),Z3868,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1362,(R (R Z5728 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2187,Z6851,Z2187,Z2187⟩,⟨(R u113 Z2933 113),(R Z7596 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,(R (R Z4879 u39 39) u103 103),Z524,Z524⟩,⟨Z1500,(R Z6028 u64 64),Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R Z7030 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u44 Z3066 44),(R Z7767 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5154 u14 14) u78 78),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6364,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2589 49),Z7168,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1183 88),Z5555,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2043,(R Z6688 u64 64),Z2043,Z2043⟩,⟨Z2787,(R Z7391 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4754 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1406,Z5777,Z1406,Z1406⟩,⟨(R Z2237 u108 108),(R Z6880 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2975,(R Z7629 u64 64),Z2975,Z2975⟩⟩,⟨⟨Z550,(R (R Z5088 u14 14) u78 78),Z550,Z550⟩,⟨(R u29 Z1555 29),(R Z6100 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u44 Z2446 44),Z7062,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3101 u108 108),(R Z7795 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z5179 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1825,Z6416,Z1825,Z1825⟩,⟨Z2645,Z7249,Z2645,Z2645⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1031 84),Z5259,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1856,Z6528,Z1856,Z1856⟩,⟨(R u84 Z2673 84),Z7316,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3769,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u29 Z1260 29),Z5623,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2080 u103 103),Z6759,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7530 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4805 u39 39) u103 103),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5847,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2297 45),Z6950,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,Z7720,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5116 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6200,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z7105,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3208,Z7843,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,Z5299,Z1101,Z1101⟩,⟨Z1931,Z6588,Z1931,Z1931⟩,⟨Z2748,Z7347,Z2748,Z2748⟩⟩,⟨⟨Z257,Z3830,Z257,Z257⟩,⟨Z1343,Z5670,Z1343,Z1343⟩,⟨Z2156,Z6829,Z2156,Z2156⟩,⟨Z2883,(R Z7563 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4846,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1488 93),Z5992,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z7001,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3047 u127 127),Z7743,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5138 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1753,Z6264,Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z7141,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,Z5471,Z1146,Z1146⟩,⟨Z1967,Z6664,Z1967,Z1967⟩,⟨Z2775,(R Z7369 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z302,Z3876,Z302,Z302⟩,⟨Z1369,Z5750,Z1369,Z1369⟩,⟨(R u44 Z2197 44),Z6857,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2946,Z7601,Z2946,Z2946⟩⟩,⟨⟨(R Z535 u12 12),Z4887,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1505 29),Z6052,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z7039,Z2382,Z2382⟩,⟨Z3079,Z7772,Z3079,Z3079⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z5161 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6372,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),Z7180,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3725,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,(R (R Z5564 u39 39) u103 103),Z1200,Z1200⟩,⟨Z2047,(R Z6706 u64 64),Z2047,Z2047⟩,⟨(R Z2810 u39 39),(R Z7397 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z360,(R (R Z4758 u14 14) u78 78),Z360,Z360⟩,⟨Z1410,(R (R Z5792 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2241,Z6890,Z2241,Z2241⟩,⟨Z2982,Z7691,Z2982,Z2982⟩⟩,⟨⟨Z557,(R (R Z5092 u14 14) u78 78),Z557,Z557⟩,⟨(R u29 Z1565 29),Z6116,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2476 80),(R Z7067 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7805,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z980,(R (R Z5190 u14 14) u78 78),Z980,Z980⟩,⟨(R u44 Z1829 44),Z6430,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2652 u20 20),Z7259,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),(R (R Z5277 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1865 u108 108),Z6540,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),Z7322,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z194,Z3795,Z194,Z194⟩,⟨(R u93 Z1292 93),Z5635,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z6771,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2870 88),Z7537,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4824,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u84 Z1454 84),Z5874,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2314 109),Z6957,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u63 Z3012 63),Z7725,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5120 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1651 80),Z6216,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2527 49),Z7122,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7850 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5432,Z1114,Z1114⟩,⟨Z1942,(R Z6600 u64 64),Z1942,Z1942⟩,⟨Z2754,Z7354,Z2754,Z2754⟩⟩,⟨⟨Z270,Z3847,Z270,Z270⟩,⟨Z1352,Z5695,Z1352,Z1352⟩,⟨Z2179,Z6839,Z2179,Z2179⟩,⟨Z2887,Z7580,Z2887,Z2887⟩⟩,⟨⟨(R u76 Z488 76),Z4856,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1492 93),Z6006,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z7011,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3051 u127 127),(R Z7747 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5144 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1759 u97 97),Z6280,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2575,Z7147,Z2575,Z2575⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1165,Z5490,Z1165,Z1165⟩,⟨Z1972,Z6674,Z1972,Z1972⟩,⟨Z2779,Z7374,Z2779,Z2779⟩⟩,⟨⟨(R Z323 u39 39),Z3880,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1383,Z5758,Z1383,Z1383⟩,⟨Z2229,Z6861,Z2229,Z2229⟩,⟨Z2962,Z7607,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z5060 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1528 93),Z6070,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7045,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3085,Z7783,Z3085,Z3085⟩⟩,⟨⟨Z936,(R (R (R (R Z5166 u14 14) u39 39) u78 78) u103 103),Z936,Z936⟩,⟨(R (R Z1817 u97 97) u103 103),Z6388,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z7204,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3357⟩⟩,⟨⟨⟨Z148,Z3733,Z148,Z148⟩,⟨(R u88 (R u84 Z1233 84) 88),(R (R Z5600 u39 39) u103 103),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨(R Z2051 u39 39),Z6720,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2835 u127 127),Z7493,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4762 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1414,Z5800,Z1414,Z1414⟩,⟨(R u44 Z2247 44),Z6898,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2986,Z7697,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5098 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6136,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2490 49),Z7086,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7810,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z5220,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1833 44),Z6444,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2660,(R Z7271 u64 64),Z2660,Z2660⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3528,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1070 93),Z5283,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),Z6552,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2714 113),Z7327,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,Z5650,Z1315,Z1315⟩,⟨(R Z2133 u97 97),Z6801,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2874,Z7542,Z2874,Z2874⟩⟩,⟨⟨Z429,Z4835,Z429,Z429⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5958,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2318 109),Z6984,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3028,Z7730,Z3028,Z3028⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5127 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1734 u33 33),(R Z6232 u64 64),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2531 49),Z7129,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1124 88),Z5447,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1953,Z6612,Z1953,Z1953⟩,⟨Z2764,Z7359,Z2764,Z2764⟩⟩,⟨⟨Z292,Z3855,Z292,Z292⟩,⟨Z1356,Z5714,Z1356,Z1356⟩,⟨(R Z2183 u108 108),Z6845,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2908 49),Z7591,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z500 76),Z4865,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1496 93),Z6016,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z7024,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3056,Z7760,Z3056,Z3056⟩⟩,⟨⟨Z883,(R (R (R (R Z5149 u14 14) u39 39) u78 78) u103 103),Z883,Z883⟩,⟨(R Z1763 u97 97),(R Z6290 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2579 49),(R Z7151 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1177 88),(R (R Z5534 u39 39) u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1976,Z6681,Z1976,Z1976⟩,⟨Z2783,Z7386,Z2783,Z2783⟩⟩,⟨⟨(R Z348 u103 103),Z3885,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1395,(R (R Z5765 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2233,Z6874,Z2233,Z2233⟩,⟨Z2969,(R Z7611 u64 64),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z5066 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1535 93),Z6084,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z7057,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3093,Z7789,Z3093,Z3093⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R (R (R Z5170 u14 14) u39 39) u78 78) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1821,(R Z6400 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z7240,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3382⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3756,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z5611,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2067,Z6726,Z2067,Z2067⟩,⟨(R (R Z2839 u103 103) u127 127),Z7512,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z384 80),Z4771,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5819 u39 39) u103 103),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u44 Z2254 44),Z6911,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2990,Z7706,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5103 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1593 93),Z6164,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z7093,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3195,Z7834,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z1023 84),Z5233,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1837,Z6500,Z1837,Z1837⟩,⟨(R u84 Z2664 84),(R Z7291 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z5251,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1850,Z6516,Z1850,Z1850⟩,⟨(R u84 Z2670 84),Z7312,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3764,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u88 Z1251 88),(R (R Z5617 u39 39) u103 103),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2076,Z6745,Z2076,Z2076⟩,⟨Z2852,Z7522,Z2852,Z2852⟩⟩,⟨⟨(R u88 Z391 88),Z4782,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u76 Z1442 76),(R (R Z5835 u39 39) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6946,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2996,(R Z7711 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5111 u14 14) u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6184,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z7101,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3205,Z7840,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1088 93),Z5294,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),Z6580,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,Z7343,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,Z5666,Z1330,Z1330⟩,⟨(R u44 Z2150 44),Z6810,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u88 Z2879 88),Z7555,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4843,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),Z5980,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6992,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,Z7738,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z5134 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1750,Z6256,Z1750,Z1750⟩,⟨(R u113 Z2552 113),Z7137,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1136 88),Z5458,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1963,Z6654,Z1963,Z1963⟩,⟨Z2772,Z7366,Z2772,Z2772⟩⟩,⟨⟨(R Z298 u78 78),Z3873,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1365,(R (R Z5729 u39 39) u103 103),Z1365,Z1365⟩,⟨(R Z2188 u108 108),Z6853,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2934 113),Z7597,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,(R (R Z4880 u39 39) u103 103),Z531,Z531⟩,⟨(R u29 Z1501 29),Z6030,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),Z7031,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3067,(R Z7768 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z5155 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1789 u33 33),Z6366,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2590 49),(R Z7169 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1184 88),(R (R Z5559 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2044,Z6696,Z2044,Z2044⟩,⟨(R u63 Z2796 63),(R Z7394 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z353,(R (R Z4755 u14 14) u78 78),Z353,Z353⟩,⟨Z1407,Z5784,Z1407,Z1407⟩,⟨(R Z2238 u108 108),(R Z6882 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2976,(R Z7631 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z551,(R (R Z5089 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1556 29),Z6104,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7063,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3102 u108 108),(R Z7796 u64 64),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z5183 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u44 Z1826 44),Z6418,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2649,Z7251,Z2649,Z2649⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3498,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5260 u39 39) u103 103),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1857,(R Z6530 u64 64),Z1857,Z1857⟩,⟨(R u84 Z2674 84),Z7318,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u76 Z182 76),Z3774,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1281 93),(R (R Z5629 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2081 u103 103),(R Z6763 u64 64),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7531,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z4813,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u84 Z1448 84),Z5848,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2303 45),Z6951,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u63 Z3005 63),Z7721,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5117 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6204,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2524 49),Z7118,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,Z7844,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,Z5301,Z1102,Z1102⟩,⟨Z1936,Z6592,Z1936,Z1936⟩,⟨Z2749,Z7351,Z2749,Z2749⟩⟩,⟨⟨Z263,Z3832,Z263,Z263⟩,⟨Z1349,Z5676,Z1349,Z1349⟩,⟨Z2170,Z6831,Z2170,Z2170⟩,⟨(R u88 Z2884 88),(R Z7565 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4849,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1489 93),Z5996,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z7003,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3048 u127 127),Z7744,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5139 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1754,Z6272,Z1754,Z1754⟩,⟨(R u113 Z2556 113),Z7143,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z5473 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1968,Z6668,Z1968,Z1968⟩,⟨Z2776,Z7371,Z2776,Z2776⟩⟩,⟨⟨Z308,Z3877,Z308,Z308⟩,⟨Z1370,Z5754,Z1370,Z1370⟩,⟨(R u44 Z2198 44),Z6858,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2952,Z7603,Z2952,Z2952⟩⟩,⟨⟨(R Z536 u12 12),Z4901,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1507 29),Z6060,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z7040,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3080,Z7773,Z3080,Z3080⟩⟩,⟨⟨Z926,(R (R Z5162 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1813 u97 97) u103 103),Z6380,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2604 113),Z7182,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5588,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2048,(R Z6708 u64 64),Z2048,Z2048⟩,⟨Z2817,Z7490,Z2817,Z2817⟩⟩,⟨⟨Z366,(R (R Z4759 u14 14) u78 78),Z366,Z366⟩,⟨Z1411,(R (R Z5793 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u44 Z2243 44),Z6891,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2983,Z7692,Z2983,Z2983⟩⟩,⟨⟨Z558,(R (R Z5093 u14 14) u78 78),Z558,Z558⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6118,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u80 Z2477 80),Z7082,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7806,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z988 u81 81),Z5213,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1830,Z6432,Z1830,Z1830⟩,⟨(R Z2653 u20 20),(R Z7264 u64 64),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1039 84),Z5278,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1866 u108 108),Z6546,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2694 49),Z7323,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3797,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),Z5644,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6774,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2871,(R Z7538 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z406,Z4827,Z406,Z406⟩,⟨(R u76 Z1455 76),Z5938,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2315 109),(R Z6958 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 Z3016 63),(R Z7726 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z724,(R (R Z5123 u14 14) u78 78),Z724,Z724⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6220,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2528 49),Z7126,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7852 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3586,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1117 u24 24),Z5433,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,Z6606,Z1943,Z1943⟩,⟨Z2757,Z7356,Z2757,Z2757⟩⟩,⟨⟨(R Z272 u14 14),Z3849,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1353,Z5705,Z1353,Z1353⟩,⟨Z2180,Z6840,Z2180,Z2180⟩,⟨Z2893,(R Z7587 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4860 u39 39) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1493 93),Z6008,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z7013,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3052,Z7754,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5145 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1760 u97 97),Z6284,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2576 49),Z7148,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,Z5511,Z1167,Z1167⟩,⟨Z1973,Z6676,Z1973,Z1973⟩,⟨Z2780,Z7375,Z2780,Z2780⟩⟩,⟨⟨Z340,Z3881,Z340,Z340⟩,⟨Z1386,(R (R Z5762 u39 39) u103 103),Z1386,Z1386⟩,⟨Z2230,(R Z6862 u64 64),Z2230,Z2230⟩,⟨Z2964,Z7608,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z5062 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1530 93),Z6078,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z7047,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3087,Z7784,Z3087,Z3087⟩⟩,⟨⟨Z954,(R (R (R (R Z5167 u14 14) u39 39) u78 78) u103 103),Z954,Z954⟩,⟨Z1818,Z6392,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7206,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3359⟩⟩,⟨⟨⟨Z154,Z3735,Z154,Z154⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5601,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R Z2052 u39 39),Z6722,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2836 u103 103),Z7495,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z380,(R (R Z4764 u14 14) u78 78),Z380,Z380⟩,⟨Z1417,Z5803,Z1417,Z1417⟩,⟨(R u44 Z2248 44),Z6901,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2987,Z7699,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5099 u14 14) u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1580 93),Z6138,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z7087,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7814 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z5222,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1834,(R Z6446 u64 64),Z1834,Z1834⟩,⟨(R u84 Z2661 84),Z7278,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨(R u93 Z1076 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),Z6564,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),Z7328,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,Z5653,Z1321,Z1321⟩,⟨Z2136,Z6803,Z2136,Z2136⟩,⟨(R u88 Z2875 88),Z7543,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4836,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5960,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6986,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3029,(R Z7731 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5128 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1735 u33 33),Z6240,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2532 49),Z7131,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z5450,Z1127,Z1127⟩,⟨Z1956,Z6616,Z1956,Z1956⟩,⟨Z2768,(R Z7361 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R Z294 u78 78),Z3857,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1357,(R (R Z5717 u39 39) u103 103),Z1357,Z1357⟩,⟨(R Z2184 u108 108),(R Z6847 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2921 113),Z7592,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4868 u39 39) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1497 93),Z6020,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z7026 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u44 Z3060 44),Z7761,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5150 u14 14) u78 78),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1765,(R Z6292 u64 64),Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R Z7162 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1180 88),Z5542,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2030,Z6682,Z2030,Z2030⟩,⟨Z2784,(R Z7387 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R Z349 u103 103),Z3886,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1396,(R (R Z5766 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2234,Z6875,Z2234,Z2234⟩,⟨Z2970,Z7618,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z5069 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1552 u78 78),Z6092,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2421 109),Z7058,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3096,(R Z7790 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5174 u14 14) u78 78),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1822,Z6408,Z1822,Z1822⟩,⟨Z2626,Z7245,Z2626,Z2626⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3758,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5612,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2068,(R Z6730 u64 64),Z2068,Z2068⟩,⟨Z2840,Z7513,Z2840,Z2840⟩⟩,⟨⟨(R u88 Z385 88),Z4772,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5820 u39 39) u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u44 Z2256 44),Z6915,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2991,Z7707,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5105 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1604 u127 127),(R Z6166 u64 64),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),Z7096,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3197,Z7835,Z3197,Z3197⟩⟩,⟨⟨(R u84 Z1024 84),Z5238,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u44 Z1838 44),Z6501,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2665,Z7307,Z2665,Z2665⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1029 84),Z5256,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1851,Z6520,Z1851,Z1851⟩,⟨Z2671,Z7314,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z176 76),Z3765,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1254,Z5618,Z1254,Z1254⟩,⟨(R Z2078 u103 103),(R Z6747 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7523,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4801,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1443,Z5844,Z1443,Z1443⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6948,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2997,Z7718,Z2997,Z2997⟩⟩,⟨⟨Z618,(R (R Z5113 u14 14) u78 78),Z618,Z618⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6192,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7102,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3206,(R Z7841 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1091 u81 81),Z5295,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6582,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2742,Z7344,Z2742,Z2742⟩⟩,⟨⟨Z244,Z3827,Z244,Z244⟩,⟨Z1341,Z5668,Z1341,Z1341⟩,⟨(R u44 Z2151 44),Z6813,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u88 Z2881 88),(R Z7556 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z455,Z4844,Z455,Z455⟩,⟨(R u93 Z1486 93),Z5988,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6993,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,(R Z7740 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z768,(R (R Z5135 u14 14) u78 78),Z768,Z768⟩,⟨Z1751,Z6260,Z1751,Z1751⟩,⟨(R u113 Z2553 113),Z7139,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3310⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R u88 Z1137 88),Z5466,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1964,Z6656,Z1964,Z1964⟩,⟨Z2773,Z7367,Z2773,Z2773⟩⟩,⟨⟨(R Z299 u78 78),Z3874,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1366,Z5735,Z1366,Z1366⟩,⟨Z2189,Z6854,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z7599,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4881 u39 39) u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1502 29),Z6036,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),(R Z7033 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u44 Z3068 44),Z7770,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R (R Z5157 u14 14) u39 39) u78 78) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1799,Z6368,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z7174,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R (R Z5562 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2045,(R Z6700 u64 64),Z2045,Z2045⟩,⟨(R u63 Z2802 63),Z7395,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z354,(R (R Z4756 u14 14) u78 78),Z354,Z354⟩,⟨Z1408,Z5786,Z1408,Z1408⟩,⟨(R Z2239 u108 108),(R Z6883 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2978,Z7688,Z2978,Z2978⟩⟩,⟨⟨Z554,(R (R Z5090 u14 14) u78 78),Z554,Z554⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6108,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u80 Z2470 80),Z7064,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3103 u108 108),Z7803,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z5187 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1827 44),Z6420,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2650 u20 20),(R Z7256 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z5271,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1860,(R Z6532 u64 64),Z1860,Z1860⟩,⟨Z2675,(R Z7319 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3793,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u93 Z1286 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2082,Z6766,Z2082,Z2082⟩,⟨Z2867,Z7533,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z397 80),Z4819,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u76 Z1449 76),Z5866,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6953,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u63 Z3006 63),(R Z7722 u64 64),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5118 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6212,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2525 49),Z7119,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u63 Z3229 63),Z7846,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,Z5308,Z1112,Z1112⟩,⟨Z1937,Z6596,Z1937,Z1937⟩,⟨Z2750,(R Z7352 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z268 u14 14),Z3843,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1350,(R (R Z5683 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2171,Z6837,Z2171,Z2171⟩,⟨(R u88 Z2885 88),Z7578,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4851 u39 39) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),Z5998,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z7008 u64 64),Z2329,Z2329⟩,⟨Z3049,Z7745,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R (R Z5140 u14 14) u39 39) u78 78) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1755,Z6274,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z7144 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1160,(R (R Z5484 u39 39) u103 103),Z1160,Z1160⟩,⟨Z1969,(R Z6670 u64 64),Z1969,Z1969⟩,⟨Z2777,Z7372,Z2777,Z2777⟩⟩,⟨⟨Z314,Z3878,Z314,Z314⟩,⟨Z1378,Z5755,Z1378,Z1378⟩,⟨(R u44 Z2199 44),Z6859,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2958,(R Z7604 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z5058 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1509 29),Z6066,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7043,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3082,Z7774,Z3082,Z3082⟩⟩,⟨⟨Z927,(R (R Z5163 u14 14) u78 78),Z927,Z927⟩,⟨(R (R Z1814 u97 97) u103 103),Z6382,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),(R Z7187 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1231 88),Z5595,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2049,(R Z6712 u64 64),Z2049,Z2049⟩,⟨Z2820,Z7491,Z2820,Z2820⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R (R Z4760 u14 14) u39 39) u78 78) u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1412,(R (R Z5794 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u44 Z2244 44),Z6895,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2984,Z7694,Z2984,Z2984⟩⟩,⟨⟨Z564,(R (R (R (R Z5094 u14 14) u39 39) u78 78) u103 103),Z564,Z564⟩,⟨(R u29 Z1567 29),Z6120,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2481 80),Z7084,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7807 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5215,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1831,Z6436,Z1831,Z1831⟩,⟨(R Z2654 u20 20),Z7266,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5281,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,Z6548,Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z7324,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1304 u81 81),Z5645,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2121 109),(R Z6778 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2872,Z7540,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4830 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1457 84),Z5954,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2316 109),(R Z6970 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 Z3018 63),Z7727,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z741,(R (R Z5124 u14 14) u78 78),Z741,Z741⟩,⟨Z1712,Z6224,Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R Z7127 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1119 u24 24),(R (R Z5435 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1948,Z6608,Z1948,Z1948⟩,⟨Z2762,Z7357,Z2762,Z2762⟩⟩,⟨⟨Z283,Z3850,Z283,Z283⟩,⟨Z1354,(R (R Z5709 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2181,Z6842,Z2181,Z2181⟩,⟨(R u49 Z2895 49),Z7588,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z495,Z4861,Z495,Z495⟩,⟨(R u93 Z1494 93),Z6010,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z7014,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3054,Z7756,Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5146 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1761 u97 97),Z6288,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2577 49),Z7149,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1169 u24 24),Z5526,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1974,Z6678,Z1974,Z1974⟩,⟨Z2781,(R Z7376 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z343,Z3882,Z343,Z343⟩,⟨Z1390,(R (R Z5763 u39 39) u103 103),Z1390,Z1390⟩,⟨Z2231,Z6869,Z2231,Z2231⟩,⟨Z2965,Z7609,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z5064 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1531 93),Z6080,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7054,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3089,Z7785,Z3089,Z3089⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R (R (R Z5168 u14 14) u39 39) u78 78) u103 103),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1819,Z6396,Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7207,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3739,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1236 88),Z5605,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z2053 u39 39),Z6723,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7499,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4765 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1420,Z5811,Z1420,Z1420⟩,⟨(R u44 Z2250 44),Z6907,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2988,Z7703,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5100 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1590 93),Z6148,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z7089,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7816 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5225,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u44 Z1835 44),(R Z6448 u64 64),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2662,(R Z7282 u64 64),Z2662,Z2662⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3534,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z6566 u64 64),Z1871,Z1871⟩,⟨(R u113 Z2720 113),Z7329,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3820,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z5659,Z1322,Z1322⟩,⟨(R u44 Z2138 44),(R Z6805 u64 64),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u88 Z2876 88),Z7544,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4839,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),Z5964,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6987,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3033,(R Z7732 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5129 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1736 u33 33),Z6242,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2549 113),Z7133,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1132 88),Z5451,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1957,Z6624,Z1957,Z1957⟩,⟨Z2769,Z7362,Z2769,Z2769⟩⟩,⟨⟨(R Z295 u78 78),Z3861,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1359,Z5722,Z1359,Z1359⟩,⟨(R Z2185 u108 108),Z6848,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2927 113),Z7593,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4873,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1498 93),Z6024,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z7028,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3061,(R Z7762 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5151 u14 14) u78 78),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6352,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2587 49),Z7165,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1181 88),(R (R Z5543 u39 39) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2041,Z6684,Z2041,Z2041⟩,⟨Z2785,Z7389,Z2785,Z2785⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4751 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1401,Z5768,Z1401,Z1401⟩,⟨Z2235,Z6876,Z2235,Z2235⟩,⟨Z2972,(R Z7622 u64 64),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z5070 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1553,Z6096,Z1553,Z1553⟩,⟨Z2435,Z7059,Z2435,Z2435⟩,⟨(R Z3099 u108 108),(R Z7793 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z5175 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1823 44),Z6412,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2628,(R Z7247 u64 64),Z2628,Z2628⟩,Z3392⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3759,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 Z1243 88),Z5613,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2069,Z6737,Z2069,Z2069⟩,⟨Z2841,Z7514,Z2841,Z2841⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4774,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5821 u39 39) u103 103),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u44 Z2259 44),Z6918,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2993,Z7708,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5106 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1606,(R Z6168 u64 64),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z7097,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3198,(R Z7836 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u84 Z1025 84),Z5240,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1845,Z6504,Z1845,Z1845⟩,⟨(R u84 Z2667 84),Z7309,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1030 84),Z5258,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,Z6524,Z1854,Z1854⟩,⟨(R u84 Z2672 84),Z7315,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3767,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1255 29),Z5621,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2079 u103 103),Z6756,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7525,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z394 80),Z4804,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u76 Z1445 76),Z5845,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6949,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2998,Z7719,Z2998,Z2998⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5115 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6196,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z7103,Z2522,Z2522⟩,⟨Z3207,(R Z7842 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5296,Z1095,Z1095⟩,⟨Z1924,Z6584,Z1924,Z1924⟩,⟨Z2743,Z7345,Z2743,Z2743⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z1342,Z5669,Z1342,Z1342⟩,⟨(R u44 Z2152 44),(R Z6817 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u88 Z2882 88),Z7559,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z459,Z4845,Z459,Z459⟩,⟨(R u93 Z1487 93),Z5990,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6995,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3046 u127 127),Z7742,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z776,(R (R Z5136 u14 14) u78 78),Z776,Z776⟩,⟨Z1752,Z6262,Z1752,Z1752⟩,⟨(R u113 Z2554 113),Z7140,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,Z5469,Z1138,Z1138⟩,⟨Z1966,Z6660,Z1966,Z1966⟩,⟨Z2774,Z7368,Z2774,Z2774⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1368,Z5736,Z1368,Z1368⟩,⟨(R u44 Z2192 44),(R Z6855 u64 64),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2942,Z7600,Z2942,Z2942⟩⟩,⟨⟨(R Z534 u12 12),Z4886,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1504 29),Z6048,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2381 u78 78),(R Z7035 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u44 Z3072 44),Z7771,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z5158 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1800,Z6370,Z1800,Z1800⟩,⟨(R u113 Z2602 113),Z7175,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,(R (R Z5563 u39 39) u103 103),Z1194,Z1194⟩,⟨Z2046,Z6704,Z2046,Z2046⟩,⟨(R u63 Z2805 63),(R Z7396 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z357,(R (R Z4757 u14 14) u78 78),Z357,Z357⟩,⟨Z1409,(R (R Z5789 u39 39) u103 103),Z1409,Z1409⟩,⟨(R Z2240 u108 108),Z6887,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2979,Z7689,Z2979,Z2979⟩⟩,⟨⟨Z555,(R (R Z5091 u14 14) u78 78),Z555,Z555⟩,⟨(R u29 Z1564 29),Z6113,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2471 80),Z7066,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3104 u108 108),Z7804,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z979,(R (R Z5188 u14 14) u78 78),Z979,Z979⟩,⟨Z1828,Z6428,Z1828,Z1828⟩,⟨(R Z2651 u20 20),Z7257,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z5275,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1863,Z6536,Z1863,Z1863⟩,⟨Z2681,Z7321,Z2681,Z2681⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3794,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1287 93),Z5633,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6770,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2868,Z7534,Z2868,Z2868⟩⟩,⟨⟨(R u88 Z398 88),Z4822,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5869,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2313 109),Z6955,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 Z3011 63),Z7723,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z5119 u14 14) u39 39) u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1650 88),Z6214,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2526 49),Z7120,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u63 Z3231 63),(R Z7848 u64 64),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,Z5310,Z1113,Z1113⟩,⟨Z1940,(R Z6598 u64 64),Z1940,Z1940⟩,⟨Z2751,Z7353,Z2751,Z2751⟩⟩,⟨⟨(R Z269 u14 14),Z3845,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1351,(R (R Z5684 u39 39) u103 103),Z1351,Z1351⟩,⟨Z2172,(R Z6838 u64 64),Z2172,Z2172⟩,⟨(R u88 Z2886 88),Z7579,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4852,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1491 93),Z6000,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z7010,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3050 u127 127),Z7746,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5141 u14 14) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1756,Z6276,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z7146,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1161,(R (R Z5486 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1971,(R Z6672 u64 64),Z1971,Z1971⟩,⟨Z2778,Z7373,Z2778,Z2778⟩⟩,⟨⟨Z321,Z3879,Z321,Z321⟩,⟨Z1380,Z5757,Z1380,Z1380⟩,⟨Z2209,Z6860,Z2209,Z2209⟩,⟨Z2959,Z7606,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z5059 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1527 93),Z6068,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z7044,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3083,(R Z7775 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z5165 u14 14) u39 39) u78 78) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1815 u97 97),Z6384,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2612 113),Z7202,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3732,Z141,Z141⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5598,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2050,Z6714,Z2050,Z2050⟩,⟨(R (R Z2834 u103 103) u127 127),Z7492,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4761 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1413,Z5798,Z1413,Z1413⟩,⟨(R u44 Z2245 44),Z6897,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2985,(R Z7696 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5095 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6128,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2482 u108 108),Z7085,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3158,Z7809,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1018 84),Z5218,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1832 44),Z6440,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2659,Z7269,Z2659,Z2659⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),Z5282,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1868 u108 108),Z6550,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),Z7326,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1307,Z5648,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6798,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2873 88),Z7541,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u1 Z420 1),Z4831,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1458 76),Z5956,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2317 109),Z6982,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3023,(R Z7729 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z742,(R (R Z5125 u14 14) u78 78),Z742,Z742⟩,⟨Z1723,Z6228,Z1723,Z1723⟩,⟨(R u49 Z2530 49),Z7128,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1122 88),Z5441,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1951,Z6610,Z1951,Z1951⟩,⟨Z2763,Z7358,Z2763,Z2763⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨Z1355,Z5710,Z1355,Z1355⟩,⟨Z2182,Z6843,Z2182,Z2182⟩,⟨(R u49 Z2901 49),Z7589,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z499 76),Z4862,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1495 93),Z6012,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R Z7015 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u44 Z3055 44),(R Z7758 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5148 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R Z1762 u97 97),(R Z6289 u64 64),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2578 49),Z7150,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1172 u24 24),Z5532,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1975,Z6680,Z1975,Z1975⟩,⟨Z2782,Z7383,Z2782,Z2782⟩⟩,⟨⟨Z347,Z3883,Z347,Z347⟩,⟨Z1394,(R (R Z5764 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2232,(R Z6873 u64 64),Z2232,Z2232⟩,⟨Z2968,Z7610,Z2968,Z2968⟩⟩,⟨⟨(R u76 Z544 76),(R (R (R (R Z5065 u14 14) u39 39) u78 78) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1533 93),Z6082,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z7055,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3091,(R Z7786 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R (R (R Z5169 u14 14) u39 39) u78 78) u103 103),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u44 Z1820 44),(R Z6398 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2616 113),Z7219,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3375⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3741,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5606,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2056,Z6725,Z2056,Z2056⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7500 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4766 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1426,Z5812,Z1426,Z1426⟩,⟨(R u44 Z2253 44),Z6909,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2989,(R Z7704 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5102 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1591 93),Z6150,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7092,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨(R Z3183 u61 61),(R Z7817 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5227 u39 39) u103 103),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u44 Z1836 44),Z6496,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2663 84),Z7285,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3536,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R (R Z5289 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R Z6568 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2726 113),Z7330,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z5660,Z1323,Z1323⟩,⟨(R u44 Z2140 44),Z6808,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2877,(R Z7545 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4841 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5968,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),Z6989,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3034,Z7733,Z3034,Z3034⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R (R Z5130 u14 14) u39 39) u78 78) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1737 u33 33),Z6244,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2550 113),Z7135,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1133 88),Z5454,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1961,(R Z6626 u64 64),Z1961,Z1961⟩,⟨Z2770,Z7364,Z2770,Z2770⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨Z1360,(R (R Z5725 u39 39) u103 103),Z1360,Z1360⟩,⟨(R Z2186 u108 108),Z6850,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2928 113),Z7595,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,(R (R Z4876 u39 39) u103 103),Z512,Z512⟩,⟨(R u93 Z1499 93),(R Z6026 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z7029,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u44 Z3062 44),(R Z7765 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5153 u14 14) u78 78),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6360,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2588 49),(R Z7166 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1182 88),(R (R Z5551 u39 39) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2042,(R Z6686 u64 64),Z2042,Z2042⟩,⟨Z2786,Z7390,Z2786,Z2786⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4753 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1404,Z5776,Z1404,Z1404⟩,⟨(R Z2236 u108 108),(R Z6877 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2973,Z7625,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5071 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1554 29),(R Z6098 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 Z2440 44),Z7060,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3100,Z7794,Z3100,Z3100⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z5176 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1824,Z6414,Z1824,Z1824⟩,⟨Z2639,Z7248,Z2639,Z2639⟩,Z3393⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3762,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5614,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2070,Z6740,Z2070,Z2070⟩,⟨Z2843,Z7520,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4776 u39 39) u103 103),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5832 u39 39) u103 103),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6924,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2994,Z7709,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R (R Z5107 u14 14) u39 39) u78 78) u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6172,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2511 113),Z7098,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3199,Z7837,Z3199,Z3199⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5244,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1847,Z6512,Z1847,Z1847⟩,⟨Z2668,Z7310,Z2668,Z2668⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32562 ok32562)
