import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s38448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 1153055654421626892) (lf 57349)) (node (lf 125905692565637) (lf 900805697045331996) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 810742502201393196) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 738675560435449868) (lf 16577781927) (lf 16577781927))) (node (node (lf 1122313) (lf 109962102702152) (lf 936839987327434790) (lf 1122313)) (node (lf 130304812884133) (lf 100065222443062) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784583) (lf 8264952087519248678956) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986913395) (lf 1071941933398343700) (lf 7986913395) (lf 7986913395))) (node (node (lf 43433863667727) (lf 139646432993310) (lf 1153055660595642472) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 9371720694350722990108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 9371900848231422787630) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089087) (lf 1107976778201088038) (lf 2089087) (lf 2089087))) (node (node (lf 12282159251) (lf 1008905283517022260) (lf 12282159251) (lf 12282159251)) (node (lf 4362575925) (lf 819749693805658142) (lf 4362575925) (lf 4362575925)) (node (lf 15101305041) (lf 1144019866924728384) (lf 15101305041) (lf 15101305041)) (node (lf 3227941) (lf 1130537662458789992) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3309933) (lf 8560117993903508357140) (lf 1335431)) (node (lf 127005338443943) (lf 116557896908830) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528713) (lf 864790095776448564) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 1071941932861472780) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111941) (lf 123154966773795) (lf 8560226100085774745656) (lf 110512261111941)) (node (lf 96218744414351) (lf 1144024266179592264) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 7896107278036934131756) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 936833944711200790) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731956873) (lf 13087604814) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 7822230220953321111580) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 7527172400960118521908) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 1130538758749208632) (lf 3195139) (lf 3195139))) (node (node (lf 1515657) (lf 105558351282211) (lf 1515657) (lf 1515657)) (node (lf 1564735) (lf 963865983540641822) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 9371900862525073948744) (lf 1876163) (lf 1876163)) (node (lf 3391797) (lf 1108016360619688046) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 9002839852772854530070) (lf 2483200005)) (node (lf 128104447402121) (lf 783720902826508332) (lf 128104447402121) (lf 128104447402121)) (node (lf 127557309112518) (lf 1144019869743693888) (lf 127557309112518) (lf 127557309112518)) (node (lf 69826438324303) (lf 85221681168398) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 24740957888523) (lf 900827138327379996) (lf 1062958370958917700) (lf 24740957888523)) (node (lf 1466419) (lf 92369445961756) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 7084360467899201519662) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 90170355908644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 94563234840611) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 7822320292945868685340) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 8265105214304626065460) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 138005219033156) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613777399830) (lf 963880282359513160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 954863182198259742) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 698139315229851656) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 936823494653018120) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 11275468835) (lf 1044925280483311652) (lf 2617368583)) (node (lf 11745452171) (lf 95667175931950) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710733) (lf 1008922876038611028) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960233) (lf 140754333843470) (lf 16040960233) (lf 16040960233))) (node (node (lf 112711552868493) (lf 100066497314846) (lf 140753863868484) (lf 112711552868493)) (node (lf 64325255864341) (lf 864783497901375516) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 7896071250339426730030) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913337) (lf 140754334023716) (lf 7986913337) (lf 7986913337))) (node (node (lf 12147925125) (lf 95668451000366) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 9371909845535072895004) (lf 1548467) (lf 1548467)) (node (lf 6510338127) (lf 8265105215404137693238) (lf 6510338127) (lf 6510338127)) (node (lf 3211543) (lf 140754334302278) (lf 3211543) (lf 3211543))) (node (node (lf 1368227) (lf 117658683621454) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1144024264971190302) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1130531058946473992) (lf 7047274567) (lf 7047274567)) (node (lf 3178833) (lf 9002749775282748817420) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 1153012773601722382) (lf 155659)) (node (lf 8412490009117514285188) (lf 963856091828633628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 954857690277511212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257865) (lf 828747552983023628) (lf 15638257865) (lf 15638257865))) (node (node (lf 1188989884648439812) (lf 112163273441356) (lf 1153052357631524902) (lf 1188989884648439812)) (node (lf 1062944631225090188) (lf 1144014370574942262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556295) (lf 7822239236948668891180) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 1107970730417373204) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961593105864873598982) (lf 95668787241006) (lf 1153056760375722092) (lf 9961593105864873598982)) (node (lf 65424767508519) (lf 7379481341585722294300) (lf 65424767508519) (lf 65424767508519)) (node (lf 712789) (lf 7379517383576880857140) (lf 712789) (lf 712789)) (node (lf 141304358953199) (lf 101165472186424) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14429905047) (lf 864791188308672547) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 94563234840606) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 8265105220901695832128) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 140754334580840) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3342703) (lf 1044916484390289428) (lf 1597579)) (node (lf 127005875364007) (lf 94569275457580) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 954862088324022324) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 1107970729880502284) (lf 7315742797) (lf 7315742797))) (node (node (lf 13490266249) (lf 139648916652158) (lf 1153035866164822072) (lf 13490266249)) (node (lf 131404458745999) (lf 1008918476381487180) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206733) (lf 7822338316140471222316) (lf 15101206733) (lf 15101206733)) (node (lf 134706416615604) (lf 1062934734277804054) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 114908697043081) (lf 123158389915744) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322663) (lf 7084369465202851627036) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 8265042163909842763828) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 138001997414468) (lf 3293443) (lf 3293443))) (node (node (lf 253979) (lf 954868679756505152) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 864790088797028382) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 8265096220299510841420) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 1130538762775740532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 8560181045397803286550) (lf 10000343173)) (node (lf 128105521160329) (lf 900814493138354220) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044949476249747592) (lf 963880282695057480) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13503584176538450182190) (lf 936833944174329870) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 42334217805837) (lf 954852741669879836) (lf 1044949469739221060) (lf 42334217805837)) (node (lf 12148170899) (lf 819740897712521244) (lf 12148170899) (lf 12148170899)) (node (lf 6241820741) (lf 9371756733043346669614) (lf 6241820741) (lf 6241820741)) (node (lf 140204310323415) (lf 936838887815544859) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46731190509587) (lf 1008900880973979692) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288719529) (lf 7822338307344378200092) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 864791189248278582) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 1130517868967493702) (lf 3195149) (lf 3195149))) (node (node (lf 1843357) (lf 1144024269602144328) (lf 1843357) (lf 1843357)) (node (lf 12953575609) (lf 900825483422728222) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 1130493675550572552) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 7674737322161552801800) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 94567664025635) (lf 8560226089090658467876) (lf 4765048839)) (node (lf 3020251173) (lf 1144009972528431150) (lf 3020251173) (lf 3020251173)) (node (lf 59928551661581) (lf 6715398563727063498796) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927441) (lf 747682760227078164) (lf 16040927441) (lf 16040927441))) (node (node (lf 112711552966797) (lf 109964249595934) (lf 9002947965552190685254) (lf 112711552966797)) (node (lf 99517816152213) (lf 1008898685977493532) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839052823) (lf 900815588220796974) (lf 5839052823) (lf 5839052823)) (node (lf 958569) (lf 891803996086911014) (lf 958569) (lf 958569))) (node (node (lf 117108525670533) (lf 1008901984982138926) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 98967321215006) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 7822320312737077985344) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 1130533262801600592) (lf 3391773) (lf 3391773))) (node (node (lf 10773132750418740527108) (lf 1008922875703066708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 1008918473160097822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 1130534357481406472) (lf 7449927719) (lf 7449927719)) (node (lf 3195219) (lf 8707691942095406694412) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 1044913185855406094) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 94567664025630) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 864786797241565230) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638012073) (lf 891797947766325260) (lf 15638012073) (lf 15638012073))) (node (node (lf 110510650499207) (lf 116557896908835) (lf 1044936275599589432) (lf 110510650499207)) (node (lf 1433647) (lf 954868683783176256) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 864785691690139692) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 738675561106538518) (lf 2007157) (lf 2007157))) (node (node (lf 79174434898054) (lf 98967321337908) (lf 79174434898054) (lf 79174434898054)) (node (lf 34638307581975) (lf 7895990175650529263644) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510256201) (lf 8264961099116549947444) (lf 6510256201) (lf 6510256201)) (node (lf 9445881521099197104318) (lf 936849887965347896) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10134659209) (lf 963877534855512118) (lf 10134659209) (lf 10134659209)) (node (lf 499757) (lf 1144008871808172062) (lf 499757) (lf 499757)) (node (lf 827427) (lf 7896125307828606435400) (lf 827427) (lf 827427)) (node (lf 3326247) (lf 1130537662727225452) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3252619) (lf 9076843000750429503508) (lf 1089541)) (node (lf 8486285992611741450374) (lf 105564391735360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 100066833055798) (lf 7047094345) (lf 7047094345)) (node (lf 15906726061) (lf 698139315632504846) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 774708756574732316) (lf 9003074058645175894072) (lf 2885804043)) (node (lf 1071961176664260750) (lf 123154966773838) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027399313) (lf 963864884029276204) (lf 14027399313) (lf 14027399313)) (node (lf 134705476960436) (lf 1130537656955863062) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1204243) (lf 810742501865848876) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 7527136358968959959068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 7896125296833490157620) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 138004279394372) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1008913531800387648) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 954862082686615582) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1008922871206674510) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 140754334695542) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 7674593222366639472676) (lf 11074183301)) (node (lf 1044936279962468488) (lf 963864887921655852) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99740291179273090748661770) (lf 954875282463555660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718443) (lf 1130533258372415502) (lf 17114718443) (lf 17114718443))) (node (node (lf 112709673787531) (lf 1008895937198424092) (lf 140751447654468) (lf 112709673787531)) (node (lf 16308920467) (lf 85767141703708) (lf 16308920467) (lf 16308920467)) (node (lf 7852433429) (lf 819750794927980590) (lf 7852433429) (lf 7852433429)) (node (lf 1144050111280365782) (lf 1130531060825522212) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10182836931262867980292) (lf 864786790262095907) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526453) (lf 954848888547295260) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 9371810780636921724982) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 1130533262130511942) (lf 3211535) (lf 3211535))) (node (node (lf 1843393) (lf 954875284275494988) (lf 1843393) (lf 1843393)) (node (lf 17248559289) (lf 963875879145439262) (lf 17248559289) (lf 17248559289)) (node (lf 15638241445) (lf 1130504670667014152) (lf 15638241445) (lf 15638241445)) (node (lf 3227975) (lf 9002947931467330224136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 95668451541038) (lf 9076734923155465437220) (lf 13355786375)) (node (lf 3020201997) (lf 98965710815284) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323533) (lf 783720898397323308) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248919761) (lf 891797948303196180) (lf 17248919761) (lf 17248919761))) (node (node (lf 7527046286980976582794) (lf 13086867486) (lf 9076861042636729712710) (lf 7527046286980976582794)) (node (lf 134702591025301) (lf 6715389547731715719196) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 9371846805035894243374) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825528) (lf 1044926383417786406) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1237015) (lf 819754099167117364) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 112161460944926) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 918839882334961728) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 1130538760359821392) (lf 3359007) (lf 3359007))) (node (node (lf 99517413531813) (lf 1144031964036055126) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 123151745400862) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1130538755527983112) (lf 16040927463) (lf 16040927463)) (node (lf 3211609) (lf 1044912086343778316) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 8560027921910960783380) (lf 1335429)) (node (lf 10847144912192639614982) (lf 105562780467230) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416071) (lf 954858789789138990) (lf 5436416071) (lf 5436416071)) (node (lf 7315742763) (lf 1044920335097200652) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454789) (lf 117657408552995) (lf 1107986671322300472) (lf 92918464454789)) (node (lf 7449468967) (lf 918844284810657864) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 9371810775139363586092) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 85222218039318) (lf 958549) (lf 958549))) (node (node (lf 95667109314694) (lf 109962438402120) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 7084360458003596869660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054145634376) (lf 864790089736650804) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17248821441) (lf 1130533261190987832) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416376969) (lf 1144021519950659638) (lf 12416376969) (lf 12416376969)) (node (lf 12953559197) (lf 900815587817930782) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 963880277192065096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 140753327317100) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 6789140491931134230550) (lf 4630585349)) (node (lf 92919941079177) (lf 116559508013140) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 1144014372185554998) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906480301) (lf 747682759824424974) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 810737553593761820) (lf 9076897063737167347768) (lf 13624254603)) (node (lf 167130062766124) (lf 1144030863249358932) (lf 167130062766124) (lf 167130062766124)) (node (lf 102158438002440724053245970) (lf 9371900847131911159852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8523800631) (lf 747687708499165220) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422740499) (lf 900814488306475052) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 963869282075787316) (lf 2056395) (lf 2056395)) (node (lf 3383707) (lf 138004682096708) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 918844288233209928) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 864791188308672542) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 9371954913417183887446) (lf 7315726437) (lf 7315726437)) (node (lf 3440961) (lf 7674674271766769500168) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 85771571191836) (lf 7674674287159932289060) (lf 1543577607)) (node (lf 3154468875) (lf 819750799357165614) (lf 3154468875) (lf 3154468875)) (node (lf 1053954476615417994) (lf 117659019165774) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17114718383) (lf 1130537656418992142) (lf 17114718383) (lf 17114718383))) (node (node (lf 95117487743109) (lf 94568939094046) (lf 140753058463812) (lf 95117487743109)) (node (lf 31339638579221) (lf 1144000075715035164) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184283858) (lf 7379562416274619760686) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144050110474928310) (lf 1130534359360454692) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 117110136283283) (lf 900827139535339566) (lf 117110136283283) (lf 117110136283283)) (node (lf 516147) (lf 7896161312436369653788) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 8265060179407863906358) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 1130537660177088582) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 1144026463994478659) (lf 319523) (lf 319523)) (node (lf 581699) (lf 109956397858846) (lf 581699) (lf 581699)) (node (lf 1099008067021611172) (lf 1130512367248523272) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3457357) (lf 9076861008551869251592) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208417415) (lf 100066498052150) (lf 9076861023945032040484) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 1144013271063314484) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 7379508371979579588652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140753462198480) (lf 1044920335634071572) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 25840603750411) (lf 123156241842206) (lf 9076861048134287851600) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 774704903049543708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 963865983540903982) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 208914994790460) (lf 1071947981182058534) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 47832446984199) (lf 918833290969448500) (lf 47832446984199) (lf 47832446984199)) (node (lf 2056363) (lf 123156577386526) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 9371864829330008408128) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 1130533264412213352) (lf 3490079) (lf 3490079))) (node (node (lf 125906229469349) (lf 774704907478728732) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834057990151) (lf 1144030862041055262) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577847527) (lf 698139315498287116) (lf 16577847527) (lf 16577847527)) (node (lf 3473755) (lf 9003056020057410568204) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 6789068429939049660430) (lf 155653)) (node (lf 125906229436549) (lf 918820095554846748) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 900814494748966956) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 1130493675819008012) (lf 15503777959) (lf 15503777959))) (node (node (lf 145136138895364) (lf 109964250185800) (lf 1044926379994939430) (lf 145136138895364)) (node (lf 130303739076749) (lf 954863186225037366) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806791) (lf 9371756731943835041836) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986896979) (lf 1130534358286712852) (lf 7986896979) (lf 7986896979))) (node (node (lf 9961448981879698046982) (lf 94569275613228) (lf 1153056760107286632) (lf 9961448981879698046982)) (node (lf 1499191) (lf 6641611578635998052380) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8265105211006091182126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563509310) (lf 1130538757541249062) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14429642899) (lf 1008905279020490804) (lf 14429642899) (lf 14429642899)) (node (lf 4362575917) (lf 864785690750451742) (lf 4362575917) (lf 4362575917)) (node (lf 17248821469) (lf 7896161332227578953792) (lf 17248821469) (lf 17248821469)) (node (lf 3309861) (lf 1108013062084804712) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3162479) (lf 8707691946493453205524) (lf 1597575)) (node (lf 100616656707719) (lf 117657408552990) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 900818892795478068) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1130534357749841932) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342585993) (lf 123156242235488) (lf 8707800052675719594040) (lf 11342585993)) (node (lf 131403384971431) (lf 112159850348620) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513254010252525640) (lf 8265042159511796252716) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 134706483601589) (lf 1130517865746268182) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114908697059465) (lf 116561320149076) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 7896017197248293535772) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 900818886755680308) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 140749837656120) (lf 3219847) (lf 3219847))) (node (node (lf 101165137297544) (lf 105558351306816) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592311) (lf 1008901980485435422) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 954875276826361932) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 1130538762373087342) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 9076626829067826954262) (lf 4630683653)) (node (lf 101716168319113) (lf 810742500590780460) (lf 101716168319113) (lf 101716168319113)) (node (lf 114362699792520) (lf 918844286421270600) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826438291535) (lf 137998239301646) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42333143932939) (lf 918823944650850332) (lf 1071965570347876420) (lf 42333143932939)) (node (lf 3691421747) (lf 774704900767727644) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 7822230230848925761582) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421719) (lf 137999715696676) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7748434236364146507923) (lf 94568939372588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 7896107269240841109532) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 9371954894725486215220) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 17181139012) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399822) (lf 963880284506996808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 963870381587218462) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1130484879457419272) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 1044909887320522760) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 11275624592) (lf 7674737337554715590692) (lf 4764852231)) (node (lf 15772016811) (lf 954858788178526254) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 1008923975550238806) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936173) (lf 698140415546802196) (lf 17248936173) (lf 17248936173))) (node (node (lf 95118293049477) (lf 100060054863902) (lf 8560226107782356140102) (lf 95118293049477)) (node (lf 64324987297813) (lf 900812294920405020) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184283796) (lf 8265006131814288850990) (lf 134155184283796) (lf 134155184283796)) (node (lf 974953) (lf 1130504672680280102) (lf 974953) (lf 974953))) (node (node (lf 14295408773) (lf 107214061289518) (lf 14295408773) (lf 14295408773)) (node (lf 1548459) (lf 9371954881531346681884) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 9371954895824997842998) (lf 8523620447) (lf 8523620447)) (node (lf 3277079) (lf 1044949473161969744) (lf 3277079) (lf 3277079))) (node (node (lf 1400995) (lf 123151745400867) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 112155421147166) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1062934733338279944) (lf 7047274535) (lf 7047274535)) (node (lf 3211601) (lf 1153011673955860492) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3162467) (lf 828740401325604878) (lf 286731)) (node (lf 8412526037914533249156) (lf 1008892088102420508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 963864889532268588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 1130504670935449612) (lf 15638257833) (lf 15638257833))) (node (node (lf 145140366778374) (lf 10939924558) (lf 1153055656166457382) (lf 145140366778374)) (node (lf 1062952877763674252) (lf 900825488254632000) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 43435743043599) (lf 8264961094718503436332) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 1130538756333289492) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387275) (lf 107214062026798) (lf 1153056760912593012) (lf 96216999387275)) (node (lf 65424767508503) (lf 7527055294175667142684) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510272585) (lf 7527091336166825705524) (lf 6510272585) (lf 6510272585)) (node (lf 9445881521099734106334) (lf 138001057873976) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145171) (lf 864791194952532022) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 954857684640038942) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 9371954901322555981888) (lf 876645) (lf 876645)) (node (lf 3227943) (lf 1071986464089030764) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3482023) (lf 8560226080294565445652) (lf 1335443)) (node (lf 127005875298439) (lf 95668787085358) (lf 127005875298439) (lf 127005875298439)) (node (lf 7047028805) (lf 1008905283852566580) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 1130538755796418572) (lf 7315497005) (lf 7315497005))) (node (node (lf 7379454313395251101828) (lf 89620666892316) (lf 9003056044246666379320) (lf 7379454313395251101828)) (node (lf 855780147877691534) (lf 1144026465202847820) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432081) (lf 8265060173910305767468) (lf 14027432081) (lf 14027432081)) (node (lf 134706416484532) (lf 1130533258909286422) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 14026940557) (lf 139649252352126) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 819740899323330588) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 9371846808334429126708) (lf 1827027) (lf 1827027)) (node (lf 3318163) (lf 114359611818052) (lf 3318163) (lf 3318163))) (node (node (lf 1286299) (lf 963875879145439267) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 900818886352863262) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 9371900864724097204300) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 140753864188020) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 8707908120375079010326) (lf 11074084997)) (node (lf 828755251310133384) (lf 918828891647868972) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127557309112456) (lf 1008916278968844360) (lf 127557309112456) (lf 127557309112456)) (node (lf 13503516619794991923246) (lf 1044920335231418382) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797121270128132100) (lf 954848888547205148) (lf 1062963868517138500) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 864776894657314844) (lf 16308936883) (lf 16308936883)) (node (lf 6241820693) (lf 7084369475098456277038) (lf 6241820693) (lf 6241820693)) (node (lf 140204310323383) (lf 936838892849070116) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29139004465157) (lf 1008913530458210348) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526455) (lf 7896125283639350624284) (lf 12953526455) (lf 12953526455)) (node (lf 761941) (lf 7822284278442500816950) (lf 761941) (lf 761941)) (node (lf 3244301) (lf 1044943975603830854) (lf 3244301) (lf 3244301))) (node (node (lf 15101075613) (lf 112161125417036) (lf 15101075613) (lf 15101075613)) (node (lf 17248559295) (lf 918839882200645662) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 747682759421771784) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 8560181037701221892104) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 94568939913260) (lf 8707800041680603316260) (lf 9597689991)) (node (lf 3020251149) (lf 864790094165835828) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939109294114947140) (lf 7084333445201925619756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248936145) (lf 1130504671472320532) (lf 17248936145) (lf 17248936145))) (node (node (lf 6346382602072256233604) (lf 112161125400606) (lf 1153035867104346182) (lf 6346382602072256233604)) (node (lf 134702322573477) (lf 1144006674798854172) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986667543) (lf 7822320302841473335342) (lf 7986667543) (lf 7986667543)) (node (lf 7852597305) (lf 1130512369261789222) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136348821) (lf 1008901980485607470) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 100066832859166) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 7896107289032050409536) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 1071971070926241872) (lf 3473693) (lf 3473693))) (node (node (lf 10773348923200854310916) (lf 1008922877850550356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 1144026463994478622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 1098963530357309448) (lf 7986798663) (lf 7986798663)) (node (lf 3277139) (lf 9002839847275296391180) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 9076861011850404134926) (lf 1106053)) (node (lf 10846928735012479320070) (lf 95667175669790) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528773) (lf 900815594260594734) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 1130512367516958732) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11342520455) (lf 116559172468820) (lf 1062950674377506872) (lf 11342520455)) (node (lf 3154468903) (lf 963875883037933632) (lf 3154468903) (lf 3154468903)) (node (lf 61028197523471) (lf 7822284272944942678060) (lf 61028197523471) (lf 61028197523471)) (node (lf 958579) (lf 747682760361295894) (lf 958579) (lf 958579))) (node (node (lf 783705509597364358) (lf 100066833752118) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633159703) (lf 8264925057125391384604) (lf 65424633159703) (lf 65424633159703)) (node (lf 794709) (lf 9371765743541136310324) (lf 794709) (lf 794709)) (node (lf 9408965512754617893054) (lf 1130517868027969592) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416376981) (lf 1008906378532012067) (lf 12416376981) (lf 12416376981)) (node (lf 499741) (lf 810743593928343582) (lf 499741) (lf 499741)) (node (lf 876647) (lf 8265060189303468556360) (lf 876647) (lf 876647)) (node (lf 3391789) (lf 1108015258624950299) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3424633) (lf 1153049057888632852) (lf 872488965)) (node (lf 8486322021408760414342) (lf 109962438246472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416009) (lf 954863187835650102) (lf 5436416009) (lf 5436416009)) (node (lf 130307900154029) (lf 698140415144149006) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5033287691) (lf 878296495806578716) (lf 9076861034940148318264) (lf 5033287691)) (node (lf 1071961176664227982) (lf 139647641436238) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 1008900880974069804) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 1107970730551590934) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 864785690750451747) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 864776895597117468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 8265060178308352278580) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 129752774836292) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020038606868) (lf 1144019869408149568) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 963869282075574302) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1144030862041055310) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 6124958618387998687240) (lf 3350935) (lf 3350935)))) (node (node (node (lf 738671712145571973) (lf 98966985793588) (lf 8781397866791225835556) (lf 738671712145571973)) (node (lf 1044936279962452104) (lf 1008900884195442732) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 963882481718313036) (lf 15772262603) (lf 15772262603)) (node (lf 16040943791) (lf 1071941932995690510) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049483) (lf 1008892084880957468) (lf 1062977062656868420) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 954848888546902044) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045589) (lf 7822239238048180518958) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144050111280365750) (lf 1062939682415673380) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10182981059645083369476) (lf 864786796906020910) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416622761) (lf 963856087936253980) (lf 12416622761) (lf 12416622761)) (node (lf 761885) (lf 900819986267308086) (lf 761885) (lf 761885)) (node (lf 3244303) (lf 1071965573368102982) (lf 3244303) (lf 3244303))) (node (node (lf 123158188490896) (lf 1008918477656555596) (lf 123158188490896) (lf 123158188490896)) (node (lf 1153027620231151800) (lf 1008911876090232862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 85221278515208) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 1153035862943596552) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134610055) (lf 107214061830190) (lf 1153035864822644772) (lf 10134610055)) (node (lf 7315234853) (lf 954862086713409588) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472298815690) (lf 7822203208151649861676) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17248886993) (lf 1130512368053829652) (lf 17248886993) (lf 17248886993))) (node (node (lf 7527046286980775231620) (lf 116559171977246) (lf 1153055658313941062) (lf 7527046286980775231620)) (node (lf 134702859460757) (lf 7084324429206577840156) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 918829986730311726) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089211) (lf 1130531060959739942) (lf 2089211) (lf 2089211))) (node (node (lf 30238650327059) (lf 864790088797028387) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 11274928158) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 7822338327135587500096) (lf 15101321431) (lf 15101321431)) (node (lf 3408159) (lf 140751448268880) (lf 3408159) (lf 3408159))) (node (node (lf 95119098552453) (lf 1144037463741677664) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834058006599) (lf 139646433083422) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 140747891343368) (lf 16577798375) (lf 16577798375)) (node (lf 3359067) (lf 8707754992490189996044) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 6789149498030877360148) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 109960827043870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 963865989043896366) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960523) (lf 1130531059214909452) (lf 7449960523) (lf 7449960523))) (node (node (lf 110510650499205) (lf 117658684096598) (lf 140749836943416) (lf 110510650499205)) (node (lf 7449600047) (lf 109960827093064) (lf 7449600047) (lf 7449600047)) (node (lf 44535523156041) (lf 7527172396562072010796) (lf 44535523156041) (lf 44535523156041)) (node (lf 958517) (lf 137998776172566) (lf 958517) (lf 958517))) (node (node (lf 79724190736521) (lf 109964250382408) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015777091751) (lf 7379508363183486566428) (lf 105015777091751) (lf 105015777091751)) (node (lf 761883) (lf 7822284277342989189172) (lf 761883) (lf 761883)) (node (lf 141304291655872) (lf 1071957876786708536) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1220745) (lf 900825483422728227) (lf 1220745) (lf 1220745)) (node (lf 12685058221) (lf 918829986595848222) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1008916274136858696) (lf 1892581) (lf 1892581)) (node (lf 3309873) (lf 140754334613612) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 7674584207470803320854) (lf 1409392645)) (node (lf 128104447402149) (lf 117659019640918) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 105564391194688) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497500845) (lf 1130494775464869902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624270987) (lf 819744752848519196) (lf 1153055657374416952) (lf 13624270987)) (node (lf 20401471532) (lf 1008923973939626070) (lf 20401471532) (lf 20401471532)) (node (lf 14430150867) (lf 8265105209906579554348) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 1130494776941264932) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 900827139401121836) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558581) (lf 9371810766343270563868) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 1008905279020580916) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 134150821412932) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 109962102161480) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 900819985864507422) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 698134917183275016) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 9002839845076273135624) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 107212853870620) (lf 9002839860469435924516) (lf 2617319431)) (node (lf 11745468587) (lf 864786795630952494) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 123156577386574) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 1107970730014720014) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112709673787525) (lf 107213926793246) (lf 1099008059235991620) (lf 112709673787525)) (node (lf 64324987412501) (lf 774711505353801756) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960574963860) (lf 7527136368864564609070) (lf 120960574963860) (lf 120960574963860)) (node (lf 9372058511608756486326) (lf 1130537657895387172) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10537312389) (lf 918829986595848227) (lf 10537312389) (lf 10537312389)) (node (lf 417835) (lf 8265096193911231774748) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 954863182198456374) (lf 14832803997) (lf 14832803997)) (node (lf 3293461) (lf 1107994370387132486) (lf 3293461) (lf 3293461))) (node (node (lf 352291) (lf 116553870327843) (lf 352291) (lf 352291)) (node (lf 614467) (lf 954873077803057182) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 936833943771676680) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 1153055654153191432) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355901063) (lf 100065222352950) (lf 1153055656032239652) (lf 13355901063)) (node (lf 95119232770189) (lf 864791193677463606) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464460) (lf 7527082324569524437036) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140753462165712) (lf 1130531059751780372) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 43432789794827) (lf 123151745310750) (lf 9076861061328427384936) (lf 43432789794827)) (node (lf 9002857885867424759956) (lf 7822194192156302082076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 1008901980485697582) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914994659388) (lf 1130534359494672422) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10256777031044682629126) (lf 954862087988478004) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056347) (lf 139649252048926) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 954868679756595264) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522847) (lf 1071984265065775208) (lf 3522847) (lf 3522847))) (node (node (lf 125905424130181) (lf 783712106733486108) (lf 125905424130181) (lf 125905424130181)) (node (lf 98530627489893313900199942) (lf 1008923970718318622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 1130484879725854732) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 1153049057351761932) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 6125057700878335901710) (lf 90119)) (node (lf 6641602578041397330052) (lf 85771571281948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789314) (lf 918828893258481708) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 747682759690207244) (lf 1908841) (lf 1908841))) (node (node (lf 1188989884648439812) (lf 112159850332195) (lf 7674737338654227218470) (lf 1188989884648439812)) (node (lf 846771849111306380) (lf 963870385479794742) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523106831) (lf 7084369473998944649260) (lf 44535523106831) (lf 44535523106831)) (node (lf 13651122103080490516530) (lf 1098963531162615828) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 9961593105863866925062) (lf 94569274826796) (lf 9076870070726705397868) (lf 9961593105863866925062)) (node (lf 31339772796951) (lf 6715398554930970476572) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510272597) (lf 9371954891426951331886) (lf 6510272597) (lf 6510272597)) (node (lf 1720444884026638398) (lf 140748629696550) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12282159239) (lf 1008913530995081268) (lf 12282159239) (lf 12282159239)) (node (lf 4362575901) (lf 900814488306286622) (lf 4362575901) (lf 4362575901)) (node (lf 17248821457) (lf 8265096213702441074752) (lf 17248821457) (lf 17248821457)) (node (lf 3326245) (lf 1130538761970434152) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3285391) (lf 9002839851673342902292) (lf 1204363)) (node (lf 127005875314855) (lf 123154966773790) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 918833291304992820) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023324234301610) (lf 1098963530625744908) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490069641) (lf 123154966773827) (lf 9002947957855609290808) (lf 13490069641)) (node (lf 131403384971407) (lf 954875280852942924) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 9371846803936382615596) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 1044920335768289302) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14026940559) (lf 123156577386531) (lf 14026940559) (lf 14026940559)) (node (lf 135801968418983) (lf 8264952078723155656732) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810635) (lf 7822320306140008218676) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 140754334187576) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 954868679756480547) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 1144009971319816222) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 963882476215320652) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 140753461534830) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 1044917583901917206) (lf 4630814725)) (node (lf 128105521160357) (lf 819749699845537836) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249747592) (lf 109962437705800) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438094895) (lf 891797947900542990) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 24740957888517) (lf 918820090991370268) (lf 1098987168514752580) (lf 24740957888517)) (node (lf 92487031301390908245950482) (lf 783712100156686364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 7896017207143898185774) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 891802896575283236) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220629) (lf 107213927071788) (lf 1220629) (lf 1220629)) (node (lf 101717107974313) (lf 8265042150715703230492) (lf 101717107974313) (lf 101717107974313)) (node (lf 794717) (lf 7379562420672666271798) (lf 794717) (lf 794717)) (node (lf 3326217) (lf 17181925444) (lf 3326217) (lf 3326217))) (node (node (lf 1286289) (lf 1008916280780783688) (lf 1286289) (lf 1286289)) (node (lf 4362592313) (lf 1008906378532012062) (lf 4362592313) (lf 4362592313)) (node (lf 7315693605) (lf 698140414741495816) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 1098953083654275080) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617434119) (lf 11275468867) (lf 8560181053094384680996) (lf 2617434119)) (node (lf 15771984011) (lf 963865987433283630) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 1144031964371599446) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960209) (lf 738675560972320788) (lf 16040960209) (lf 16040960209))) (node (node (lf 112710479093893) (lf 105564055535646) (lf 8707800060372300988486) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 918826693429919772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 9371810776238875213870) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 91269867536422) (lf 7986815033) (lf 7986815033))) (node (node (lf 14295670933) (lf 954858784151683107) (lf 14295670933) (lf 14295670933)) (node (lf 1548443) (lf 94569274638366) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 7527172407557188288576) (lf 6510338079) (lf 6510338079)) (node (lf 3293463) (lf 1130531063778312272) (lf 3293463) (lf 3293463))) (node (node (lf 1466531) (lf 123151745400899) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 954875276826345502) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 1130533257969762312) (lf 7986864231) (lf 7986864231)) (node (lf 3244369) (lf 828739301813977100) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3195235) (lf 7674674275065304383502) (lf 286739)) (node (lf 8412526040113556504708) (lf 1144000076923781148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 1008900885806055468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241481) (lf 85221546950668) (lf 15638241481) (lf 15638241481))) (node (node (lf 145140366778372) (lf 9664315459) (lf 891813885987291192) (lf 145140366778372)) (node (lf 8707709974640019669132) (lf 918839886764146752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556239) (lf 9371765739143089799212) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880243) (lf 140747891441684) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387271) (lf 98967321215011) (lf 96216999387271) (lf 96216999387271)) (node (lf 30239992635415) (lf 783712102304301084) (lf 30239992635415) (lf 30239992635415)) (node (lf 794711) (lf 819754093462863924) (lf 794711) (lf 794711)) (node (lf 9445881521099734106302) (lf 891813891691561016) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 963870385950048390) (lf 900827140072210486) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499765) (lf 963864884028997662) (lf 499765) (lf 499765)) (node (lf 942181) (lf 918844280381472840) (lf 942181) (lf 942181)) (node (lf 3260711) (lf 1130534364192292972) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3391859) (lf 8707908119275567382548) (lf 1597587)) (node (lf 6715398561535624495238) (lf 98967321968692) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899512329) (lf 1144013272673927220) (lf 4899512329) (lf 4899512329)) (node (lf 13429720636300764741676) (lf 140747891376140) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1138699) (lf 85766403506204) (lf 9076843020541638803512) (lf 1138699)) (node (lf 1071961176664260774) (lf 116557896908878) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206729) (lf 9371864818334892130348) (lf 15101206729) (lf 15101206729)) (node (lf 1103514964915290292) (lf 1071941933532561430) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14026940553) (lf 783720904101576748) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 918833285265195060) (lf 1827019) (lf 1827019)) (node (lf 3326211) (lf 138002668585028) (lf 3326211) (lf 3326211))) (node (node (lf 1269907) (lf 1008911876090232867) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 918833285130780702) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 9371954907919625748556) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 140754334679156) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 9076861016248450646038) (lf 10000375941)) (node (lf 1044936279962468516) (lf 94567664304172) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302231115) (lf 1144024267790205000) (lf 5302231115) (lf 5302231115)) (node (lf 13503584176538449985582) (lf 1130531059349127182) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 86321394720907) (lf 963859940924637212) (lf 1071971067906097220) (lf 86321394720907)) (node (lf 12282388627) (lf 900805692213149724) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 7379517380278345973806) (lf 7852433477) (lf 7852433477)) (node (lf 140204310192311) (lf 1130517866685792292) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190509573) (lf 1144008871808172067) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416639145) (lf 8265060165114212745244) (lf 12416639145) (lf 12416639145)) (node (lf 6241820701) (lf 7896071254737473241142) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1130531063107223622) (lf 3293453) (lf 3293453))) (node (node (lf 1581201) (lf 112163272900684) (lf 1581201) (lf 1581201)) (node (lf 12953559225) (lf 105558351282206) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 1130494775062216712) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 1153030365385375752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 94567664214060) (lf 8781587017975575740452) (lf 10134560903)) (node (lf 7315234859) (lf 900818891184865332) (lf 7315234859) (lf 7315234859)) (node (lf 100344237589254090412032012) (lf 7379481350381815316524) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248919785) (lf 85222083821588) (lf 17248919785) (lf 17248919785))) (node (node (lf 7526974222789667537028) (lf 112163272884254) (lf 8707908146763358076998) (lf 7526974222789667537028)) (node (lf 101716973625493) (lf 6420241642551826022428) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 7896107279136445759534) (lf 47834326425623) (lf 47834326425623)) (node (lf 958521) (lf 936839992360697894) (lf 958521) (lf 958521))) (node (node (lf 117110136283269) (lf 1008913530592428078) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 105564391079966) (lf 1564827) (lf 1564827)) (node (lf 8523604047) (lf 8265042170506912530496) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 1130534362313244752) (lf 3490077) (lf 3490077))) (node (node (lf 10773348927598900822020) (lf 1144030862041055299) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 116553870327838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1130537656016338952) (lf 7986798631) (lf 7986798631)) (node (lf 3342675) (lf 1153022669072302092) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1153052356020912142) (lf 1138821)) (node (lf 10847144912193109418018) (lf 98965710602270) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259987013) (lf 918829992770109486) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 936833944040112140) (lf 1925227) (lf 1925227))) (node (node (lf 13490004103) (lf 116557896908867) (lf 1071957873766465592) (lf 13490004103)) (node (lf 7449468971) (lf 1008911879311720512) (lf 7449468971) (lf 7449468971)) (node (lf 100948774286038799349235726) (lf 7896071249239915102252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679253) (lf 1130494776001740822) (lf 7852679253) (lf 7852679253))) (node (node (lf 95667176464522) (lf 105564391891008) (lf 95667176464522) (lf 95667176464522)) (node (lf 93694038668630720082395158) (lf 9371729701549977747484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 696393) (lf 7379562419573154644020) (lf 696393) (lf 696393)) (node (lf 17249067233) (lf 1130531062167699512) (lf 17249067233) (lf 17249067233))) (node (node (lf 1237129) (lf 1008913531129298998) (lf 1237129) (lf 1237129)) (node (lf 12953559221) (lf 819750793317302302) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 9371864833728054919240) (lf 843843) (lf 843843)) (node (lf 3178801) (lf 1108015261108060268) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 9076861015148939018260) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 112161461502028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 963870387090407478) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676941) (lf 1130485979371716622) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 783715955829489692) (lf 1153051259327840312) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 963886878154211412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1144008871808450604) (lf 1728595) (lf 1728595)) (node (lf 8523800691) (lf 1130538756467507222) (lf 8523800691) (lf 8523800691))) (node (node (lf 3422724115) (lf 900814488306286627) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 7822284264148849655836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 9371864822732938641460) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 138004547862596) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606860) (lf 918844280247222307) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 1008905279020367902) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 1008923970718318670) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 7674584199774221926408) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 105564055560256) (lf 1153012775078117412) (lf 1105927)) (node (lf 1400875) (lf 1144008873016803372) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1008918477992099916) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 1130534357884059662) (lf 17114718439) (lf 17114718439))) (node (node (lf 112710479093899) (lf 1144003926019784732) (lf 1099005860212703300) (lf 112710479093899)) (node (lf 1482805) (lf 963856087935860764) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 7896026214343152943150) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280234678) (lf 1130533259848810532) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12147925139) (lf 900815587817930787) (lf 12147925139) (lf 12147925139)) (node (lf 12953526441) (lf 1008892084881047580) (lf 12953526441) (lf 12953526441)) (node (lf 15101305045) (lf 7896107283534492270646) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 1130534361642156102) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 1008918479804039244) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1144019866924613662) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 137997836648456) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 1153049057083326472) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 98966986424372) (lf 8707908128071660404772) (lf 11208351879)) (node (lf 7315234829) (lf 963869285968166964) (lf 7315234829) (lf 7315234829)) (node (lf 990906280989769868) (lf 8264925065921484406828) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140753462198504) (lf 936833944576983060) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7527046286980976582788) (lf 116553870237726) (lf 9003056057440805912656) (lf 7527046286980976582788)) (node (lf 134702322458773) (lf 7379472334386467536924) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 8265060175009817395246) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 1062940781927301158) (lf 2056435) (lf 2056435))) (node (node (lf 47832446984211) (lf 864790095440904244) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056371) (lf 116559507521566) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 7896125303430559924288) (lf 17114603743) (lf 17114603743)) (node (lf 3440927) (lf 140754334384208) (lf 3440927) (lf 3440927))) (node (node (lf 125905692598437) (lf 85771570888732) (lf 125905692598437) (lf 125905692598437)) (node (lf 43435608825863) (lf 963886874261880862) (lf 43435608825863) (lf 43435608825863)) (node (lf 15638257863) (lf 140754333794312) (lf 15638257863) (lf 15638257863)) (node (lf 3391835) (lf 8560226075896518934540) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 828743699860488212) (lf 1138823)) (node (lf 100617059377319) (lf 112159850332190) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 1008901985317683246) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 1062934733606715404) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520453) (lf 117657408553027) (lf 7674737348549831868472) (lf 11342520453)) (node (lf 7449468943) (lf 954873081829687368) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412365) (lf 900814488709169196) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852433461) (lf 891797948437413910) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731956877) (lf 112161461657676) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 7527082315773431414812) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 8265006135112823734324) (lf 778315) (lf 778315)) (node (lf 3162371) (lf 1130534360702631992) (lf 3162371) (lf 3162371))) (node (node (lf 1515669) (lf 918839882200645667) (lf 1515669) (lf 1515669)) (node (lf 12685058205) (lf 95662746484766) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1144024264971239496) (lf 1925349) (lf 1925349)) (node (lf 3195187) (lf 1099009161364930670) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 8560027923010472411158) (lf 2483134469)) (node (lf 101716168335497) (lf 123156577779808) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 954868685393788992) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 828747553117241358) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 936857579513495620) (lf 7453250302387237781643)) (node (lf 20401618990) (lf 1144031962760986710) (lf 20401618990) (lf 20401618990)) (node (lf 16309199059) (lf 9371954890327439704108) (lf 16309199059) (lf 16309199059)) (node (lf 65428660084791) (lf 828752501791981604) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10134659219) (lf 918828892922937388) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 7527172387765978988572) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 1144013269854961716) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 138005084799044) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 109964249645128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 918834384642424862) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 1130480481410842632) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 1153022668803866632) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 10939924510) (lf 9076626836764408348708) (lf 4764803079)) (node (lf 11611234443) (lf 900815592649981998) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 139649252048974) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773452463) (lf 1130538755930636302) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293082253) (lf 95668450738206) (lf 1108015258624950340) (lf 95118293082253)) (node (lf 31339638464533) (lf 810740302372831260) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 864786791201767470) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913385) (lf 1130538757407031332) (lf 7986913385) (lf 7986913385))) (node (node (lf 12147990677) (lf 918829992434565166) (lf 12147990677) (lf 12147990677)) (node (lf 11584834534455200006170) (lf 9371900838335818137628) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832738461) (lf 1008906378532208694) (lf 14832738461) (lf 14832738461)) (node (lf 3326229) (lf 1130538759688732742) (lf 3326229) (lf 3326229))) (node (node (lf 417827) (lf 116553870327875) (lf 417827) (lf 417827)) (node (lf 680003) (lf 963880277192015902) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1130517864806744072) (lf 7449944167) (lf 7449944167)) (node (lf 3408207) (lf 6789077436038792790028) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 105564056191040) (lf 828753595465138214) (lf 13356032135)) (node (lf 130303739125925) (lf 900819990696493110) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815628) (lf 810742496161595436) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140753327947984) (lf 1062934734143586324) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 25840603750407) (lf 123158389325854) (lf 1153051262549065832) (lf 25840603750407)) (node (lf 9002839869819446395028) (lf 7895981168451274506268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 7896161322331974303790) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 208914457788476) (lf 1098969578946330662) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10256777044238822162438) (lf 963869287243235380) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 783720896249823262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321425) (lf 963875879145553984) (lf 15101321425) (lf 15101321425)) (node (lf 3178789) (lf 1130534363923857512) (lf 3178789) (lf 3178789))) (node (node (lf 99517413499013) (lf 819740903752515612) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 1144037459110920222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 698140415009931276) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 9003074034455920082956) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 7674584203072756809742) (lf 155655)) (node (lf 8412526040113757855906) (lf 954848892573876252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 94569274916908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1621353597059760200) (lf 1130494775330652172) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1188989884648439812) (lf 112161125957708) (lf 9076861025044543668262) (lf 1188989884648439812)) (node (lf 1062952877763674276) (lf 1008906381753581622) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 819749695416352812) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577896691) (lf 1130537656821645332) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961593105864873598986) (lf 107213927809068) (lf 9076897092324469669996) (lf 9961593105864873598986)) (node (lf 31339772698647) (lf 7084333436405832597532) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167561) (lf 7084369478396991160372) (lf 5839167561) (lf 5839167561)) (node (lf 14093884494345342271550) (lf 140754334040102) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14429642887) (lf 1144013272338382900) (lf 14429642887) (lf 14429642887)) (node (lf 532541) (lf 918828887084204062) (lf 532541) (lf 532541)) (node (lf 1153045214564942032) (lf 9371900858127027437632) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 140753058881640) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3309935) (lf 1153022669609173012) (lf 1335435)) (node (lf 100617059360903) (lf 139647641436190) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 98967321428020) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1130537656284774412) (lf 1941613) (lf 1941613))) (node (node (lf 110512261177481) (lf 123158389719136) (lf 9076734934150581715000) (lf 110512261177481)) (node (lf 131403384938639) (lf 963882480107700300) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724066449) (lf 918828887218683948) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706416615636) (lf 1130531059885998102) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9731940489) (lf 123156577935456) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 9371756723147742019612) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 7896107282434980642868) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 108862053597252) (lf 3260675) (lf 3260675))) (node (node (lf 237595) (lf 954868685058244672) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 819754091852234782) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1008918473160114252) (lf 1990887) (lf 1990887)) (node (lf 3408183) (lf 140754334629998) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 7674737329858134196246) (lf 9463472261)) (node (lf 128104447385737) (lf 864785696119324716) (lf 128104447385737) (lf 128104447385737)) (node (lf 127556839325832) (lf 954873083440300104) (lf 127556839325832) (lf 127556839325832)) (node (lf 13503584176538450182222) (lf 1130512367651176462) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 42333143932933) (lf 85767142006812) (lf 140750776483908) (lf 42333143932933)) (node (lf 12282405043) (lf 810733698323562524) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 8264952088618760306734) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805995245751) (lf 1130512369127571492) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29139004465171) (lf 1008900885470511148) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639157) (lf 9371846795140289593372) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 7527136373262611120182) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 936857584546742342) (lf 3178765) (lf 3178765))) (node (node (lf 1581213) (lf 1144024267454660680) (lf 1581213) (lf 1581213)) (node (lf 1441187619047702584) (lf 1144014369366392862) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 738675560167014408) (lf 7852564549) (lf 7852564549)) (node (lf 3260741) (lf 140746615717896) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 13087604880) (lf 8707755005684329529380) (lf 4764917767)) (node (lf 1417261) (lf 1008901983707070510) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 1144037461929738336) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936169) (lf 1130493676355878932) (lf 17248936169) (lf 17248936169))) (node (node (lf 112711552835717) (lf 105557613084702) (lf 8781587036667273412678) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 92369446354972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667591) (lf 7527172397661583638574) (lf 7986667591) (lf 7986667591)) (node (lf 974905) (lf 137999849914406) (lf 974905) (lf 974905))) (node (node (lf 99516339626117) (lf 954858784151855150) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 95668786282526) (lf 2056381) (lf 2056381)) (node (lf 6376054863) (lf 900825483825446976) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 1062963871671484496) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 123158389325902) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 963882476215304222) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 1071941932593037320) (lf 7449927751) (lf 7449927751)) (node (lf 3162451) (lf 7674674273965792755724) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 548883) (lf 3309923) (lf 891790796243107854) (lf 548883)) (node (lf 1368103) (lf 11275468830) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 819750800967778350) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 137998105083916) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731907719) (lf 13087408206) (lf 936849882932084792) (lf 9731907719)) (node (lf 1062952877763625100) (lf 105562780581952) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61029271330887) (lf 7527136367765052981292) (lf 61029271330887) (lf 61029271330887)) (node (lf 9224480056519836713138) (lf 140754333892628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783705509597364358) (lf 98967322124340) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633258007) (lf 7822203199355556839452) (lf 65424633258007) (lf 65424633258007)) (node (lf 712777) (lf 7896026217641687826484) (lf 712777) (lf 712777)) (node (lf 9445881521099733975230) (lf 1130512370469748792) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1237141) (lf 963870386754863158) (lf 1237141) (lf 1237141)) (node (lf 4094009373) (lf 1008900880973791262) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 7822338331533634011208) (lf 827459) (lf 827459)) (node (lf 3309863) (lf 1099008061853302892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 9003056024455457079316) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 100066833596470) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 900819992307105846) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726093) (lf 140754333827084) (lf 15906726093) (lf 15906726093))) (node (node (lf 1006739467) (lf 92369916755996) (lf 1153049060304551992) (lf 1006739467)) (node (lf 1071952929991475342) (lf 117657408553038) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085524113) (lf 954857684640317484) (lf 123709085524113) (lf 123709085524113)) (node (lf 1103514964915290292) (lf 1130534358420930582) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936828446616682632) (lf 878297596391964716) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 7379562406379015110684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 7822338320538517733428) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 127553751547972) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 1008911876090257472) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 98961281417246) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 963886874261880910) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 140753998405750) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 1153055655092715542) (lf 11074117765)) (node (lf 1044928033423917192) (lf 954857688666898476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214667) (lf 112161460961356) (lf 5302214667) (lf 5302214667)) (node (lf 13503584176538181550126) (lf 1062934733740933134) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95117487743115) (lf 963856087936163868) (lf 1098992666072973380) (lf 95117487743115)) (node (lf 16308953267) (lf 918820090991067164) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 7527091332868290822190) (lf 5704818709) (lf 5704818709)) (node (lf 135805189939383) (lf 1044925283906158628) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801187861) (lf 810743593928343587) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703145) (lf 9371864809538799108124) (lf 106115288703145) (lf 106115288703145)) (node (lf 761933) (lf 8265006136212335362102) (lf 761933) (lf 761933)) (node (lf 3162383) (lf 1062958374113345606) (lf 3162383) (lf 3162383))) (node (node (lf 1843345) (lf 954875276826345539) (lf 1843345) (lf 1843345)) (node (lf 17248559293) (lf 954868679756480542) (lf 17248559293) (lf 17248559293)) (node (lf 16443580645) (lf 828747552714588168) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 8560226073697495678984) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 107213927612460) (lf 9002947946860493013028) (lf 11208302727)) (node (lf 59926403964941) (lf 918833289694380084) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 7527055302971760164908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906709713) (lf 137998641954836) (lf 15906709713) (lf 15906709713))) (node (node (lf 7527046280383705464964) (lf 5235040286) (lf 1153049061244076102) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 6641602571436743295004) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003799) (lf 8265042160611307880494) (lf 65426781003799) (lf 65426781003799)) (node (lf 860217) (lf 1130517866820010022) (lf 860217) (lf 860217))) (node (node (lf 7822230220957683957892) (lf 1144009973803499566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056383) (lf 109962437656606) (lf 2056383) (lf 2056383)) (node (lf 6375989279) (lf 9371846814931498893376) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 1130537660848177232) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414894044026257412) (lf 1008923977362178134) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 117653516173342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1107970729612066824) (lf 6912794663) (lf 6912794663)) (node (lf 3178841) (lf 936825693676273676) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 7674584206371291693076) (lf 1204357)) (node (lf 10847144907794593103878) (lf 100065222246430) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 95668786544686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1130517865075179532) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731907717) (lf 116561319952468) (lf 1098979471933341752) (lf 9731907717)) (node (lf 3154436111) (lf 1144019868133081152) (lf 3154436111) (lf 3154436111)) (node (lf 100949364644900102929465358) (lf 8265006130714777223212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958565) (lf 1130504671606538262) (lf 958565) (lf 958565))) (node (node (lf 95667176464518) (lf 109962437656611) (lf 95667176464518) (lf 95667176464518)) (node (lf 93696104730989123407855654) (lf 6715425576528734748700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794697) (lf 7527136372163099492404) (lf 794697) (lf 794697)) (node (lf 17249067201) (lf 1062950677531951160) (lf 17249067201) (lf 17249067201))) (node (node (lf 1515671) (lf 1144014371850010678) (lf 1515671) (lf 1515671)) (node (lf 12953559213) (lf 864786790262095902) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 954873077803106376) (lf 843811) (lf 843811)) (node (lf 3211569) (lf 1130538762238869612) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 1153055654958497812) (lf 2483101701)) (node (lf 101716168335525) (lf 11275468878) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028745) (lf 1008906383364194358) (lf 7047028745) (lf 7047028745)) (node (lf 15906676909) (lf 738675560569667598) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 878297595318222876) (lf 9003083065844430651448) (lf 11476770955)) (node (lf 4362461229) (lf 1008922874427998292) (lf 4362461229) (lf 4362461229)) (node (lf 5839167571) (lf 8265096202707324796972) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 140754333909014) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570207763) (lf 900814494413422636) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 954862082686828596) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 130852286480452) (lf 3547567) (lf 3547567))) (node (node (lf 10537312397) (lf 918844286085726280) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 1144013269854748702) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1144037459110920270) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 828737102790721544) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 89620667826204) (lf 828752495953510436) (lf 1006706695)) (node (lf 3154485291) (lf 810743600102408238) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 1144026466813460556) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 1098963530759962638) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 11275624478) (lf 1108013059601662020) (lf 112711552835723)) (node (lf 31339638579237) (lf 1008892084880654364) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 8264961095818015064110) (lf 134705007206549) (lf 134705007206549)) (node (lf 1112522164304265398) (lf 1071946881670430756) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14295408787) (lf 900815593925050414) (lf 14295408787) (lf 14295408787)) (node (lf 864792845495992488) (lf 1144000075715428380) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101305037) (lf 8265042165009354391606) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 1098987171132375110) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 1144026466477916236) (lf 303139) (lf 303139)) (node (lf 565315) (lf 918844280247222302) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 891797947497889800) (lf 16443547813) (lf 16443547813)) (node (lf 3293515) (lf 9003074032256896827400) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 107214464483380) (lf 9003074047650059616292) (lf 13355835527)) (node (lf 59926403915789) (lf 1008905282241953844) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697804) (lf 7084360466799689891884) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 130857723298000) (lf 1130517865612050452) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1171471) (lf 117653516083230) (lf 9076843033735778336848) (lf 1171471)) (node (lf 6936804533563976614036) (lf 7527046286976412385308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 954858784151945262) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 1130533259983028262) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 900827139937992756) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 117659019165726) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 8265060184905422045248) (lf 17114587351) (lf 17114587351)) (node (lf 3473695) (lf 1062977065811017832) (lf 3473695) (lf 3473695))) (node (node (lf 99517145063557) (lf 92369446895644) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630687948871) (lf 1008922871206674462) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 698136016963354636) (lf 15638257831) (lf 15638257831)) (node (lf 3440987) (lf 8707800028486463782924) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 7674674278363839266836) (lf 1204359)) (node (lf 96218610196615) (lf 9664315422) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047028807) (lf 819754099502661684) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 1130533258238197772) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 117660831580246) (lf 1153030368606601272) (lf 13490004101)) (node (lf 61026049777679) (lf 1008916277358231624) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 7822320301741961707564) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564565) (lf 1130512368188047382) (lf 7852564565) (lf 7852564565))) (node (node (lf 114908697059469) (lf 112163273637964) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 810733700068573212) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955020955674) (lf 9371810779537410097204) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3187075) (lf 1130537659237564472) (lf 3187075) (lf 3187075))) (node (node (lf 12416360585) (lf 918839888039215168) (lf 12416360585) (lf 12416360585)) (node (lf 12684992669) (lf 954858784151683102) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 8265096218100487585864) (lf 1990885) (lf 1990885)) (node (lf 3309875) (lf 1130537662861443182) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 828744799372115990) (lf 4630618117)) (node (lf 128105521160359) (lf 139649252196478) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 1008911880922333248) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 1130504671069667342) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 900805692213452828) (lf 1044943972181000260) (lf 1155085)) (node (lf 20401618988) (lf 1144037460319125600) (lf 20401618988) (lf 20401618988)) (node (lf 14295916691) (lf 6715425586424339398702) (lf 14295916691) (lf 14295916691)) (node (lf 69826975162455) (lf 1130504672546062372) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12013707411) (lf 918841537910636588) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 900805692616146972) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 8265096207105371308084) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 135250333057092) (lf 3227913) (lf 3227913))) (node (node (lf 10551960965571011592206) (lf 954873085252239432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 100060793061406) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 698136016694919176) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 891787497708224520) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 9664225310) (lf 936838887815807012) (lf 1543626759)) (node (lf 15772000427) (lf 918829991159496750) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 963886879764824148) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 140747891392526) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479126669) (lf 98966985670686) (lf 140753326932036) (lf 112710479126669)) (node (lf 64325255864357) (lf 819747501627588636) (lf 64325255864357) (lf 64325255864357)) (node (lf 134154714497172) (lf 7822284274044454305838) (lf 134154714497172) (lf 134154714497172)) (node (lf 974965) (lf 140748495478820) (lf 974965) (lf 974965))) (node (node (lf 14295474325) (lf 918841538044854318) (lf 14295474325) (lf 14295474325)) (node (lf 1564861) (lf 8265105201110486532124) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 8265096208204882935862) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 140750777180230) (lf 3162391) (lf 3162391))) (node (node (lf 1351843) (lf 116561319460942) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1008916274136809502) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1044920334828765192) (lf 7986815079) (lf 7986815079)) (node (lf 3457359) (lf 7305649320498383061004) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 105562780491840) (lf 891803990382641190) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 918834389206007862) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 7822230229749414133804) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 1130533258775068692) (lf 1990771) (lf 1990771))) (node (node (lf 43432789794823) (lf 139648916504606) (lf 9076897090125446414440) (lf 43432789794823)) (node (lf 9002857884217955877012) (lf 8264916049926136627228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 8265096203806836424750) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711431637323710524) (lf 1130537658029604902) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10256777044239291965446) (lf 1008905279020367907) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548349) (lf 810742494416699422) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 1008911876090347584) (lf 17248821471) (lf 17248821471)) (node (lf 3195173) (lf 1099005862830047336) (lf 3195173) (lf 3195173))) (node (node (lf 125906229502117) (lf 864776900026302492) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 783720904437121068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1130485979237498892) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 9076861010750892507148) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p38448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c2cc8685105a20bc41f8835109a1fdc1f5864b0c8e0a6c2b8870288bb135c35343eb9d9215bc82f83ed07d6132422e851ea50714241f6905ea4134824834528183b217bc10c527f8bee46b2939c1d9060e08649398786a413418c02e927720b249fc82881e10bee08fc119831f241149fe83185ef03b2017404587430ffe1e3c10b829924fb41b43339072a4f30a5c10b527780ba0f6437386ed011641cc838906f0e8a1d0c2f986870f661ffc3ea878f24ee414493c832b207613a41ff85e724f7199c836527987b21b5c90e84e520da179c1ff527787b207642f7821907fe0c0c27286d6a4eb0a4408c5209a0e248249375273906e1cec04552718fa649b410b526f87b217ac27383fea4db1ffc3c7526b8a5a11ca934c5ad0cbd499e8e58812a4cb0a6410b52638b5a1a9a930c3d70b8e13341f645018c22112227fc4ff0a56140292fc07d2319497625d84fca4b7066c80b5259899e0fb292bc04d036e485292ac3132485494e2f584f107fd494640c8089249f1ffc3a143358bfe01c4205433386660da419a5225808e046c912524d8b9e184a925c05f015e004207ac1d701e9490e0ec9242a4931e2c3a9c8310ea5491e0ec8217248b47d404452438bc6019410c440587be1012920c1d902660c1c10c923f82fa1e3491ec8250ec548ee03b8408860307dc0b682fd86020d8417e52398352158c1da8703223607028b8c07d22e148de0af855b09b948d61c3839118ed48ce2938521077e1c3a358c1df009e0812355c6b10b3e1aaa918c0b501d548be34386a8a45b0ef4196522b8b6600ba87ad22b21ea48ac85050f58dda43d27fcc7b3103509de37786ed1ff107ae0eb803d04ee07aa915c6ef0dd24292914c6872439489e05a810ea44b02d407752238de61c6a36cc6870d591b5636a85a70db148860f082358c0208d290fc3b923051ec6428835d0f7e1ec23d4c8350f5148762fc87090da5486e143828f04ba03b290cc6d30da20cac27d5217864213ea90ac0b501d9484e0d781ab01d9484625e868ea41f02d4088520d83c60974017520b87fa48268f1808aa40f01748f3520586120862901c0210b6948062f783fd87b20ff28ffc6e90dde42e28fec3d900d20ffa8fdc2c706f947e61b28377050947de0f085fd0b6947d608b873aa3a710748e951f3852e29828f8c69b0d3229ca8f7c0870eff1dfc8f6c8390e7947ae40b879990621e628f4c607042e478608b88128f2b20dc3ca51d3a3a6478404351e787b20ff48f2c08723c71f348f0c8370e75469e00f91a6a3bf10d420d8dd8a3bb096c15551db9e3e0b7474351d9829e475e34c8e86a3ab16d437a868b0a79474e1ec81d90f0e1f3410c86bb07fd4746008877d106e1c728e7c1d722d607ba419c385078d1cc63988832a39b0f5c1f551cb906e1f328e4c5290a7611d2617c309185d471e0eb81eaa38b0f5c2de842707d503d616e85bf008207b2078c0f1002a03d28e1c55908e9470637985770d9a1c3a8dfc1a9076204040e151bd872218ac37e51bb900a201c3dd51b987761c428dbc1a709a206ca8dac1df0096175c177824304151c8e00887230e4146ce2bd87052363212440051af87821c4a8d6c1e1063a08fc11951ab8b7e07aa3adc3bf0e191cae395875aa35315e40e951a7804a04428d2c2cf06f9468e2ac8478a1ef0b1c19750a7a1ee428437190a6a1ef1bbc37390f6a2db06ac8b647138de61c4a3abc8390ead208e41b8822a3430e540e94e559caa394c29e47c98ffe1f228cfc8390efd467634386d6a33710e43c2c5f5233104fe09f837c8e5f1cbc3c2475d8e5e1d7205ec1af017902ee05d8110a2db14f41b381bc8ee345b43b8440787be101a8ccc3df0811465e2fd91958c060ab28c6c3df2319461e8c38770a32718fc15851918e661dda39cc7390ee1463e37982350bfa1804389518d8c0610228c5c601046546260f08234a30f212c400518582ae058c017518384b60ac28c0c55909b545fe1ef840ca2fb0f7c8bdc603081945e60f08603046945de3e2874b90621d2a3acc8250eb1207e418881ea2eb1a1c353517390721f0a8b8c60304651f7e3b488028e671ccc3ef4793907e1e4a39cc739100215ea8b7c83d100545b6425883aa2d71f243ff8782a2d30e5c8a351678f8620e43f8470d8de61c328b2c7c3107220528b1c1af022145861d483b319b1457e34d838d0df545763d188351081456e12d82aca2b3096c31d81f5050d455e2cd86d2a2ab1cd44225153817e189c8a351518bf21b4a8a7c8491075453641e913f871644fa8a5c33706e20ad28a4c1e303ca0df28a3c25b051545161a08d2aa287115429e514180e6044289fc5530d361bea89ec3a3224944ee89383c6a2731edc3b4c83f0ed144de0f8839b050944d63db87a1907e1e82899c3e107c614f2898c883110200ba897c1450d221372896c2c72257096c1cd837ca253069c2a981b2a24f20f43db512585860c62405c5530df51ef63be8117906e1e1a08ac115003a045a39bc7370f791c7e38f880b0b3104f609e802ea24712ec26e483d907e20f2890c06b0221447e3da911d90961dc288dc84f0ef3201c3bc48499096212288cc0bf0515445e1cd8286a22b1664409883710151db6424884b0f691cd639a876ca227069c2a38385036544460d48565074e0702887c45308e5443631283770a79) (ReplayFast.packedGroup 6 0x1ecc3c847518a461d422c5c5f90b1541460ec829923d140ee8f08606a02f41640d08002a00f0784195918a9f6b499c3034ecd88964662414c1e1063e180411744c983c2132240dc3d70b7a49623c3c03901111d8e1ec928e87db0f5c1f6421983b208623a1c1d90bc64a1a324c1d90b2e0a7c938458b8e121b4211ac07903c20cac11a44098ba645d2001cfb500061024272876320c641642c58649207613dc9554649800613943b1906322e2414495b84371d9a000c2f181d90e861ffc3c79243042e4954181829920e241b4374906f245241ca2c5d0591f6a10240018605049e000c21b808b00064aac272876320c601f400184370e8a1ecc3c39179052220a440d860300061ba483790730d0e4874369906d0e021774324858b0c0d1e1e956800282f7016422e817b24f51d8e001843707b2178402e876307fd10267da901720b245ec204440d83c24ad2204d2b7000610dc8b89051081a10243c3440d8006178c1ef9007257210328b8c00303c245c4956c31f25571b8c838517ba02e0f7c0018605049e01f48bd501780063ed421b860520c611242f0805d20b24ab4828824f03b2312427484e7207641c419092bb202e00d404487450e861ecc3ff881b0f1e085c14c906d0bf24aaa956c05d0006178421b92bb202e00d404487630e8a49bc3d9907110364ab295dc05d000617841ec843703261d8c947903aa0b3000c3779058a573180c2fd905120da49960ec9264a00f000c03e807720a24acc80352b780b64adc0f09050a56f016c02c905120764ad618e9170a567178c3af52b180ee45fa957c5bd0bba181a264c60109914ab6300831f2557467430385bb20dd41a603e917c9ff31d147fc8606a0bf3fe43a247638006108c4174409906e1cec0454003a0d21d8c2fa83df0006103c82f84091f694aa68fa8082a0bf000c216905ea0d713d483552a7810609d4952c74305761ffc3cd52a38bea4a6e1ef929aa5430f7c03d84f7081549060329240a53f156426e529d80120412204c07108114a6e2078408a367158c8d95299876e0cc240ec83910391d3e41b874ea52f09d42e1846925054a563ca82baa4fb046493cc291057549de0128118a47f0c4c278923f25011d8e3b190628f571e443d988288ec7000c209905e8e83212c3d5835c82f71d8c4128740800741a4001817b00ee401c0388fb500fa414402a808b0e861ffc3c7875f0bd249f2390c1d9052e022c8fa821282f7000c8348721034205ea902c1330f9b133c021815282f741a40bd80028ebf076493c417b8e42065c0bd90510e42015481d8fb520c617bc1ec84e907fe1f3441b873b1d99117601a808882f71c8402a807900ea418c81d8fb5200e13a422e8035026605ec0424721a0c649dc037806d00aa41442f7905920760f6490245978bce124c1fe417b8e7620dc3af87450f661f5439e88390e420f641ff817b07f6165c07d8010a4ef416483192771f69003618392808007000c7da9069001a4a161ef85f5087a1022271c1e122e1137e26f852309c5492e03492848ea3148427c400da0d2000c7da81a1001908ce2f7806903b20f64057829724961cb439487210f661ffc41c87d50f1e1d441ff821b02ee040a006c00d04654a4e1fe87d1820a1d4c3e8423384664a4a948c5330a5a13e2119d05920c60f6403382332521481618384e9240a0ffa92dc371055508ce831929500ce0f640f085f70466417c181925aa52b019c82c83d904824a4682881d90bde0c1c9488218a4b713a4946925aa527065481d47958f2a1e1a948c7910f661f54947c4e907fd4a3602184cf02660fb40be87c1251720dc3af52898b221624943c30704314a1693791ed011b076404652838c2e18b293dc13302f904f6026813ca4db16a42d5802ea4130f641899253240b4a048f6d26d0fa546b602e8088a0d713cc29e4ecd833a022401a90169d970a440894ec9836e01340764003a0d20034001482fa3c6022a416c05d24dd0ca6192832906f90036006906b0b86417a406c839101a16623fbc1e104651f0e39e80848d0b4984323c17f010918560e78c6689af076402d808d8bda4812045c08b00020232264c31f04650bce1eb803907d9000e8348003001b19b48394003a0d24824001905100b60bcc82c808b0e7a20e43e184c920be0f5c01c83ed099e003480b90710626064c81d400d87ae0032264c05b03b21cf43a188390ffe1f0c3c782190b2a17b4838905f001b00e41f69261099e003483782f1202d0bce02d808b0e7a20e43e187430ffe1e3c02d86e720e641c42648303060e0bcc27b903a8993076410c85e924f5000e2fa81e1000641648d6823f207608cc02c8303063e022c838873b09d620dc3af817d026611760ce90168007000c835429b8ed21dca001c1e100060a6c8b843eb84c60df2179c5f50dae1a1c82f800f20dd0a6e2fa8611233105fe8f687c2827306e40b7400f80724982006c03907da4984262906f0b9e1b62001c30303c217d41ef86e70dda41c4837832b064a0ca42e78687207616d402c808b0e7a1d1439d88390f6620dc40687c310521d7c0018595001a05f4941803920bd00363438ecd1d9604cc80b845d22fe13cc27a853d0c460df417986a880071854838906f0d0e173c2fa8ecd1d9645fc27284f309ea05fc0be800d000604cc09d8139202e117429e862120da)) (q (ReplayFast.packedGroup 6 0x17dc86e90790462172c02291cd0542116c0779215073e0a1a43dd20921b921b61198fff209a21b443d9087047a0904987487b881e4c4c83c887b21e210f486e90fb0bc64bea43dc065016a01ac27485ef07fe1f543c892f090db08cc7ff847d00d6011c05a904d0dde43ec8848241210e0194183886d0f1a1e3c91e87d30cce44142f4887b0ce643e4765919921e13b2e274841907fd21ee2d485ab0bea00bc878813109d205f2436cecb042508ce119901310da4374980806b007e21ec9888271262b41e4989c243048e4c3e98790b2a62306840cd90b3206a133c9869079048e4c3e37790faa61b172c8e3916b07d94c0603580bf0156012c86e9079051209c4601887b884a10ac20990f9260243ea436c0bf015221b4878843b21ba43e423b8465146921b682680a907e213a427f8a3a846721ec826819b206a04cc01d819b206a11f404a80a9013e103c057805f1f2e3e5443690790dde43ec21e930b21e208cc843530b8bee174497ec7f70462082c831820890f721ec98151d186d60a2a43dc1a10076413409980af00be42cc4369079009621ec055807100de43c497e908690f742cc8268239048e421c19990fb060e178c43d486d807602fc0f381d704e20b74144886d03d347440f4528580e24a12984c04b04094c1e02183d702664144902530580e21e12981c19b20694c068cd90f0a5ff0ce4199830718694bf62f781a1032a066c859904d258e40d297dc0450b7e181c40a9173233e47348e3845b04ce489297cc19520991d0e2f19209102a204c8b981170f7e40d40cf819121661d0c82652f783424bd637790b2a3c3178c8f0447d834242ca23bc4770a4a11f2886c5ef00d20a64241910ca5bf010c96f52f38bde01a408b92f19d96085a977c6390ced4bb615385fd231141be153906ea4e349c48db476380ce1d8a93fc3b707a51f8e01f846509461f8c3f09173239649fa3e8c0630b2e0a743e852eb858e0bda974c60104614b9e13185b48213198c2c341078212001408352d5a3964b52972c29d0c954b8e14e8a60a5674acc8db51778b8602bc01f8275019645dc8e652e188c6471296fc4cf07d14b762fd917e8e8701943a152db8fd21d9a96cc55509b5463e030918ea3c3478491f458b8d0e162a96bc55708e54b564099208a5a705640a151b7807e46da968c5c707d94b3e10c91ed07fd4b362de882a8e4b1c94082513d852e44f2965c5f30c254b260219260a58f13a492052c5899e494a961ccf902ee3342960c24100de02aa95fc1e10bfa1fdc01782cd02851d4e2c491cc8e4b1d4c39252bd8ab24aee26d92b98a6611d295bc4cf15394ad62748d98a5671f943e252ad815e1c8a955c071080d4a86038883ea51f28dc24f8a3c902304cc408528988aa02f2943cec51d8e14f28a5c3bd229521ee0ec887b04321ca43c7528188ca473293fd1cd0b120ff2938d165241147868f09208a4a748242de8043102a45cc1f652498bc20ff291fc061256548662f18216a41316f430351d3a3da4962135c26b05b21e728dbc465238944368869200a3570ef419740cd819a00ba8c7d2670bde0a5c886513d820a492410b510d8faa1e4410b506f8bfa08c2828c7590021212e301840a907f17d420548398bda474a41bc547236d20d630092189063016c923482b8bc64142412c5b90c0d19262f38648902301a491f480f83c2463a403c6f72219201602b92b28fff016c3af47fd80ca4a223fdc06924111fe61ec9252801b01a400647f583ae46aa0d9c1a70365070e0d481c283df075c0f741e983ae07a20f6c1d703d906d60d381b487cf0f5c1f343e987ae0fa21f7c3d707dd1fce19d913c838306a40e041bf835206fa10dc1d90435084e0ec821287ff0f641ff421783b2085a10ac1d904290fee1ec83fa8f7f10ac837477b8f7e1dea3b7c7bf0edd1f9e40387e68fb7201c40247b3900e1f6a396c7b30e591d163d9874488a31ffc22847298ffe1ca23e9c7ff0fa51d963ff87648e9b1ffc3a647d990561f623d1c8350f451f5e41f87d68f3b20fc3ce47e990961fa23d2c84b0f491e7e412879e8fcb20c43f247af90721eba393c8390e4d1d2641c87488f5b20dc3d6471d906e1c722ccc8110b311fb640785988a3f1ff428f47eb8ff2147a3f4c7f30a3d1f9e3fd851e8faf1fd428f44b98fda12e23d7c7e909711eb63f384b88f3f1fac25c44518fae11421aec7af06b91e763d6835c858b1e7c16247278f3a0b12008c72700211c9639280108e3b1c7400847298e520042396c72d0021499e2f78069090a0ff22cbc0630b2d49660349280866b0f7c19a482d884220b291dc3df2475484637a921083d717140f5520180d248028dfc56f237d46e637991b8828706b40a1468f8dea1a3a385c6f30e151c3e379870e8e231bcc388423183c208c2117c1e1045d11661f08458837b06ac0de420d83be0832105c1df0415081e0ef82068413077c104422d83c208b2312c6f70c49102e1ef840a85a70794169420583be0812405c3931015401e03c9006a3d317fc95051c180f249fa8c5c3bf238145e603e9178a00b018c0349004a2f70dc41b5832ea2e31ae44fe512d945e1ae451f428f897613e2144c28906c60a3a82cc51f06ba41643fd481b8856206a839c5ff233141c60389198a0df010c40d506d8bf64662831c3bd2259416640387ae8f23) (q (ReplayFast.packedGroup 6 0x1c829aec18f26994d6e0b98722a6b34374006842d1fb14d5e39d9355822e20129a9c74501154d4601a842d05414d3e0278208a69b40d499590fb2212421c0068fd9006a404c02b92a9247d4d2e33490f8a6574cac00453498b920b8c041877f03d90b5e02882d6a68f08ec10553458d120b4a09cc04d02714d0e11890630fed4d0603c831d0fed4cf602885d705ea082a884c00d1fb2404c02b910926794cfe2df9314a21300347ec90dd085e00e4043924f103248242f090f122121814004866b001a112c03e80090bfa466299ec009266743ec995c66722110fee0068fd9083a0f14043873b239613a41fd53298f320aea98fc5e1084600dc2df813ca6171cec8e58762a46316fc2ee8905262944160198057010d21ee02d831a80134c2c92788192462441400490fb0bba21ea206c23708194c2e918800d01163f62932c0330bba04f2928c0890e7a467c98a5231801a3f64004843721f53ed622d91cc9d97047490748238c0e1e4e40c848fa49e022a244c5bd027b494430341078bba120c7da4009801a3f6408390f108424374882810721e2179c0068fd900ba00247c98039240e021c244848f09061cf439d90f922e6467c08b91cb06360ffc843813d20f2172c98a864f87da47342a484b708de1f643f5413d80ea3e5c7ca8593002a04940884107801244140068fd91f2e3e5403b932121f2041c000805900b64134843843301161cf48b990dd027a41e42c9804f00a23ffc98f9034827b4c8487c800d1fb210cc0f0807707be4cc43278fff206a02d409e4107801201dc95181068e4f09c415d4107a20a00347ec8107206a00d4041873b022e0c6c843873d22e6002499090f900ee3e5c7ca90dd263e3ffc3279079009e164a327c00d1fb200d4326c5cb0541041e004932121f200347ec932904f24414004932121f201dc0068fd9010e1cf439d873f22e6045c3cc831b210e19340838ffe8c9b1934028907926624372326cf971f2a437499890790b2708ec9854107801201dc05a810702310c6e2f49264820f013400482910576099c082c1b7023a48c2004d105001a3f648098057053a002485983c50b26045c8e5874f0162421c2fb823f0c9a041405680af1ffe041c878807d09c608c418d82b104b6193c0db804d01e603ac22d812b21f24ca404384a30fca1cfa327d013001242cc0068fd9220a164c08b80b1210e08fc8e58057020e43c427183030bee01f48e0904d251640d4099817d09ca45fa326c487092643e4878807d2335164e00490b3078a00347ec80570b1b1cec04143c5801a3f640188037006a41e481a82d7848a174415ec2ed041500260068fd9001209e601c90dc801300347ec910500ae4cfc39d91cb020e002487841079d96165a058c5e90ffd002e16f9332801344147c9829d001a3f649958057267e1cf439d88230e7e1e6499e874f020e041400580090162467c15d82bd0b260e0c1e285710e06213442787930f3a1de413c82d7038207b4182858d0e4d164e32685930c9d4cf68828487267a10e487c532b801a3f64882829d00ae00cc057933f0e761d3c082848709264cf499590f8a67f00340418fd8a67b00347ec8057220a124c878878500fa020c843873b0bd2045c3ff533ba49e020a99cc07b0f094cde22d93358b964732990c5f526414c9e2f48033264d4cce2e481eca663172c940532f82ca0bea229c4530c494cb61638330a65710e48785329801a3f6421490dca64f0a7c9235325a3ea085a991c5f70ba2184a98fc00d1fb2479c98f90f0a64310e491d531fa33643e498ec46525bd4c6e3018230a3cf179c02e80330906479a8f2c05723ca165a98cc41b0c0d3ed67da83fca62f47348b28606a5e701ac08d80b525e54c5601e8271238d4c4e02182dd03d94c46032830704314bde2eb820a83d30b1c1de8330801b07a4052800ca44f1364119c52109f907a697b922700e207a483c804b0466082c97dc59b233108ce913807125f64bdc0f49079009608cc00691990c0617ec84391050cee0a640948c1326024c0e2cd8208a6030e6c8a352fba50a489a119d22700e2103c119842b21b94be60c18142a5ef07a498a5227a1e20034090812d024e404c87c8fff00c610642429226a5e3174410452278fc64372482d19f102a181a0f4c00d02424be400681272026017c0eb81e7001a3ffc144803d04e202bc0cd90350266028c0d090b305ba24140f4486d808a172c15082dd0f961cbc0f6478d84e24c3223ec0690bde4992150c4cf07d908ce3c290fa801b065482682331ffe011c150901300be0034878807125ee43ec21e92c1107e02ac84384e504920a5c859830704261e3491e927b2605003682682a1202608cc7ff804707e213fc436800d210e01bc96080ab21f608f497a400d80be17bc91387d50f22003423e522789d20ffc765c41321b921b6207904d09d2404c02f886d21f617841ff87cf22e643743df930290db41342749013087e43e43a1c485155d0a861198fff008e4134035886d0156103c150908700ca1d0c87884e90bde0ffc3ea8791244e0a4410b4743881e10f486e874321f50a8603582331ffe011c43680b503c20a8487883df0c06138c0178231077a0b340d08330854301ac436906f220a08cc7ff80470156103c05a904d1f2e3e5403384e90bce0ffc3e787d322e6206443d90fb2616) (ReplayFast.packedGroup 6 0x11ec1ef93f104e6171449f93f31c1a384402293fd1c32178420a93ff920a1fd29fec5290a7611ec139893f27f74fcc706846327f319a470a53f388d2119c9f98f2aa7ef19a479753f580ba49429f9c66b1e854fc62d083df27e209d449f846908ce3cac7608f2710de082411c823b1ba63cbc21184b112754fc67068e111c02170c1048239047636ec70c8039085e01749f7c5e102794fb67108e1d0b720d941bb828b035a0db40d78e05055a0a649f582731c02077c0178e0d07be3844034841510554fae0d681af125e24b401753e984e638029f3ce0d009636ec2178822a7cb03240da53e3843a4f861a68250a7bf05941a981a2a7bb18bc31a85b4a7b70f8c1ef84faa7b3151489d86fc8f731ea43dc53d783c6078415553d58ac6069c2a387d6a7a712ec26d53c185ea4f029e8c26105614f3e1f0847288df150c23753cd8896110c2fa917ea1bb0ebc86e53cb8c12100422053c981ca06f29e3c5330a5a13f29e2c5630aca2f529e1c21d055d4e762cd85a50c7a19da82cc54f20b24e729e0c5d704194efe10f824a85670d34111824a855f0acc1b582aea10f113484353bd8e2a4eee32c93b4a75b1b349d64d0986820cfc68453b982be136a9dbc21d22f745ec15653b587821c42117c601045d4ece2a2915ea763130c0a153af8a4613f29d6c18906614eae1da85710e094ea62ea8208a69b05149a653a785e21aa23d8c6b905861ec4381519381ee464a9d2c07904594e8e2ea8206a7432124878539f85860cf417250dd8ac643729cec62b0a9e1bfa8dec54f23790d6e1ad826905c94e6e350915c88df11342375399844e48b29cbc7290fd94e5636286cb272718dc31885b4a7230ea49b1c56926c54e3e348880aa71b0ea4381538b908e441a9c4c38d0d421bea9c3c1f105920bda859c56b076a1adc8599106a70303649c0538584b60f04158538383e20bda9c0c0cf005d4dfe0f8824aa6fb14b423c537b8fce21129bcc6b302e20cca9bbc57121e14dd626e853308f111ae3d9846aa6e711342355371858645761c6915d0df54dbe3d48774a6db17f4117536b8cb20f04156936980ea0ac29b3c4bf02854d9641e86faa6c71adc3815361850a1754105535f8726154c31386fca6bb057417d5359897613ea9a6c69105f54d2e03a802ea66718e4070828aa323464424b532b876a1c0c88d81c2a61f17fc202530b817e189c14552f58c8a1c128aed15d05cd4bb642692d1907a457a967c371050d4a8635c86990ada0ebc381914f101549de2a591e38d321bea884c56d21e1441e34c880aa1f7453c37d50f98d821c0a878c3af21bb1ae438150b3a29e1c0a843c46f0fb21daa83cc5ff20e11ece3d98844a0df18ac8de80c920b3210c3ec846ea09b05c43598330a06b08741554fd98ba2081a7cbc05b084217bc04491e307fd163e2e59314891f1744154c04b041109e621e92a08377015c041413985524c4a089c045001645ac93040cd809a05bc0d581bb0a7900269958008801b17bc10b4009801a3f6487d811320f2002402c805b00ba413484390f1081a4bd2004d0fb04f243c47cb9035022641e400485fb027201dc94d800d1fb200d4247924f10321cec08b873d019a1bbc8598237210e07642f192190c0e0a442c78197209a04cc39180ad02313e5e87d819d25e909e60068fd904f200347ec90fb08461784247873b23961d8c87d85e1001a3f64211848f0e76472c1ff84e5022e04e48268f97210e496490c830305223ffe039927703193e5e0899079019a08dc987448f801a02247ec430d806e47bc99f4113801a3f6408990f100ba4c7c87d411383ce033409c8009001a01dc1868fff016a093c1538112861b43ec00485fb027201dc94d800d1fb200dc0f380cd267e094c127878325da493c18e808700b24132154c48f0f0503369ac800d1fb2002409c8721210e016c1869079006e021c39e919f019a3ffc98a85cb21b90336066813920b201dc05a8113823a044a0dcc5e3027f16fc30340cda6b200347ec800902721c84843805b061a41e401b80870e76045c39e919f22e6416403b83df1f2e3e5414882a9054a085c2c49315238e07b47ff90dd04ce0b5405a9351239a0fb481a845b098a013407980ef037204fc0665059a1e200249998139061a41e40048721210e00347ec805b263d3e4e03b906c861b00240068fd9061a3e4c207906d21e2108c20e934b21f53e4e7c99035267a441c0068fd9001204e4390908700b600347ec90dd202700e43424f9380124374999800d1fb2002409c8721210e016c3f5c03508ba05fc40d44d380b6191a240c4d525a111fe2728303259d113e2dd8606861b00347ec813900ee43c418690fb0846002439090870bde01cc82683fba616022a1e2d17300b6076401c85bd0e460fb48e6844f0a92125c39987ea86234c2c044430d801204e4390908700ee43c42f78073209a00347ec805b0be2174418690b30c26103c939430d802617441048267027201cc826820b05aa00242f88721210e01dc87885ef001a3f6402d8f93078a0b5c1779035220e04cc3098669081e43e404483fb0e7a1cec39f848108fe1d5c08b879902a6054492c8217057e134c2638385061a0c4414990588e4301d48374139a69a067439040cd809a04e40b7914901991c868599359001a3f6480980572212421c9ae904d060e)))) (q (q (ReplayFast.packedGroup 6 0x4f48c48e910e7e1e64932867e9d23022c018853b0a6214a429b840f0106017402c92871d220624425487ba4764a1a09ec5db0c0617dc7628ecf00ba16e4211813c8cff046471b445f8b8a117c637836506ee0a2c01e83ef11b6185c9f481af03d61e0440f87990c5a4994233887b1bb619fc6df487b88be0d941bb828b007a0fbc46d861727d217140f58781103e18b4233879924ca1e0c15d82bf053221ec92781af27e2046472453f1835e04641e1803d006206ac9f881d30b0a397a9f8c4b1010601748c68e4490f706bc71c8eed0cff0494087445f98de0d941bb828b007a0fbc46d93e90a5214c429d8537100e00c47008dbb0b8a471c3be811727e2117c43d8e0488bf185c70085c50062471c3c0881f0c5a467c40a8783249e1df40eb80190036500470c85f71c1a25141eb845f0e3e19fc30785b488bf179c708932108bd50062ee84370c0d4fc61b28377051606bca028bfe98df0d941bb828b007a0fbc46d93e918de38042e286170062471c3c0881f0c5a25149f38df7053a02745ff53e7835e5002637c5290a7600f423d836506ee0a2c1f788db0c2e4fa40d78c6f0b8a07ac3c0881f0f324a5c316894524ca50047205265853a0aea637c1af1d8211a46378c05053a02640878e36995b025c52548dba7d214ec2948e211dae236c23d8f3708d2301246dc5c51c4207ac3c087830e961f2446d49078232395246dce21006214ec294847b1e6e11a46378b87239a236c04e8de691b714ec29885290a6e105c214842f01963d4c7b58f7b01f24c8472a43ef807a0d941bb828b0a7606ac294853700a211ec1f78f371c423a04234827515ee30140fb8c7b1167053c26d8ca887df14a429d847b007a012c018836506ee0a2c1f788db1c1a36ec2e188b31c0a08c42ed85f727ce386246dc1af04ea236c2348c6f120e0464a01490798de14c41b682310c021c4c6568645194d236e13a8dd311b63b9411886030bee3c9c797805d084616e493248db85322ffa1f7c051009600c40fb88db04ea0fbc6e989071dca4fb614c85e900b624ee15d8795042d241e11d8f2f0bba10dc3c9882487df09d40d584690b864a5c6378af718f6208414c87c9239a0fbc0a78e691b8208ec2178e7891b7012c0188e0d1b76170c4598e05047638642ee93e6916706bc14c85e900b6085c3c7924f0232117e0dd8df6807b0d941bb828b0a7606b41b68529035e117c01e81df03ce2364017847b07be22cc46d827527e238847068e111c0a4fb415682991c32091c3088dbb082e256246dc3df0a5214ec23d837703560db470e8f8b1e663d3c46d82ad1dea0a644af80c9116d236e2f3803f047208ec6f18f77082e017424448b386ca0ddc145803d035e06b40ef802f0a5214ec23d845f06da24fc4598e1d1f163ccc232886f1ece236c9f581250561236e14e81251c9d22ce1b28377051614a429d81af035a00f423d81df005e079c22f836d27e20ab446d403d88be0d941bb828b035a0db40d7940727d224fc01e82b1055a078401788b3128a049443748b3a7d206ac4598e1d1da6031c483403da7d206b40d793eb2812236c7c58ed3053200f477a81e1005e241e49d89071eed236e9f581af023206b40d7940303c2236c0175409a7d606bc7109405853a04646fb53e9a80a4fa470e54078a7614a423d540584e209d47695403a8060a7414b8ef8a80714ec29885290a6e38e414c8e54a7eb06bc08c53f39dca0a5c72048d9835a06bc9fa445f88be0d941bb828b27e614ec0d68529035e236413982751c02077c017847b1c1a0f7c2d08e110412500c4a28e15139a12142088df71372458c280c0a70a01500e13a83df1c223834294853b08f638141bb836d28060aac6fb82970c56257aa01c0690bde24bc6dd8039082e491e0d781190522491a9fac20903be168401748d986ca0ddc14593f308be14a429d847b11b2458c49f8125128949d61d383c6927f06b40d7893d127e00ba4a2c94508ce118c70649459c2a11a479549438242458a46cc377035a0db40d782ab27d6236c017894311b249d449e48db928a24fc46d9275820239042348df6925f048c8b147dd824a458a22fc36506ee0a2c9f981ad035e117c0178f3306ca0ddc1458ef503be3b4c70e8271120616ac29d85290b1e11ec3be893d022e11947b3886b0fba3d3c8cc919b014e093a3eec1af0bde01a43ee445f86ca0ddc14593f31dea387431f81af07be3ccc7a7803f0bde01a422f8ed304e2172c8e3892f0ef9117e77a83df1e9e01a42f78f33007e16840d78209041a117c7bb82471bc6105c043873b125f045c3eec75f092f085c93a8e4e88bf3bd41ef8f4f00d217bc799803f06ee06940d5836d082a16f49fa94030f921f4c1f691cd236e0ff41ff854908be12dc2b387d70fba125c07b8297055622dc064892ea80701a42f781af0f1e206491f82172632393c1488f672803048c08753f59e660f7c7a784150c0a3bd4034803f1bc6094417682ef010e39f47c7873d22e612029f9c53b035a14a40d781e1005e0f7c2d0847b27e638747998f4f007e4fd47698209047208ec6f18f77085e01749fec5e109114fd6799803f04e224fc2328f67127646b63348f76920f3ccc2e58271007e0f7c7a789070482378c20b93f4927721bc1ef8f4f1e6610543fa893b120e1e0c053924f235a378a9f9c5290a76) (q (ReplayFast.packedGroup 6 0x10247ce526d80ba0ffa915c2f502dd473e30e91f6a2fb3d6c2048f56983f13a44e148b3835a06bc4e089c3005d206e27e917e8cff07f41424599835a06bc2d8922a88f706b40d7926c840f1cbc2cc413d8612307a01ec40f1166473c8e64005807a00c41b28377051614ec29480051c3a11ec799813d1bc6012c02493e91da639f4103881b013632b47b3843f0cfe3dda656c4651495206e7a7881b1c9e24bc7b384650822326a40dcf4f1036104c0968a4890373d3c7b38411090a3272103c00506ca0ddc145803d1e6604f46f1804b27d214a429d847b1c3a081c836809b0876292c2328f66840f001401e813d1bc6012473e804b1da64fa47998e1d00623e2c2c782070f021e6440d8f77084e3d9c932892f1c9d206e002803d027a378c0258ed31e6600c49f480491cfa4a8c103c4cf261904f6002836506ee0a2c01e8f331c3a00c440d8ed300a239f409e8f77085e081c65689451f1532b69fa82a722fa3bd24a2c5dd2589081e002836506ee0a2c01e8f330062387440d8ed300a204f47bb842f1cfa393c02b87ea827b3ccc09e840f082e1e147a7413d9e66206c76985d11cfa020409e873d0e7645cc3ab8117040e25147a784971dea08ec2fb86131f3219cc2214497835e17bc3ff8496928b39f479981ab0a5214dc26d92df099e11947b38439193e03245a042078ba2001c02d8ef50476081c16a87cc9037163c3c1924f128a3ddc40d8f4f00ba105c04349458b1e1e0c927842f220a021c9188e4f00b63e2c9fa82a71de9206e2c787830f92493c95191052662393c9908f6683d70164041413d811606ec2108433086e393c7a78f6726423dda002c03d06ca0ddc145853b0a5204f4002881b04ea07ac23d8cad01364cec7489315128a292a98ac43f08763cbc98a8f26a67709d42348a4a995b14dc294804909b614ec23d804b103609d4656846919524cec9a9906d1ce14cee0d58af706ca0dcc0a78c7b2653068417b4cad84ea3a44994894519594ca68368f2727ee4c562e285e1083e4cea0f5c36506ee0a2c01e813d000a206c98a932920da375c9f884691d2217140f5919f102a19a46ef85e1083e181a9f8c005027a00f41b283770516206c98a932920da375c13a803126a63a440f587810e964fbc3ee8dbea7df02bc06553538a7614a4209847b19354cee48281eaa653103c01e813d000a0d941bb828b10364c543ee8dbf103a374a98ac27506ca0ddc145853b0a5211e46ed8467149604bc98a8f2308954c5664d8f930832375a791c6671be530163348dde903700c429d85291b76012c024847b1c1a4fa47008df90cfe386433489451bf23834294853709b6133c654467f8fea1e0c3e4881a800b04f401e8031000a19fc70885fb1e4638642dc9315180a1e0c8cc924f081e022a98ac03100a238346fc842f10363fe69a987ca9e4704f400286671c5919fe002813d007a00c47fc8e190cfe10749fc467f80620174043873d22e6467c33f8e010b8a301233fc0510cfd30169f491c71c011e6e02e81af02320a9c70285ef248d001609e803d00620d941bb828b000a30143cd805d1e463fe472593f5054e3bc42f79247082e3cba7fcc05d0b72108c9f74f239e463cbc20b881c9e4716e421185e11ff244123cdc0310f3609d47a58f230e7a1e5c15d829127ea06ec7224f238b7245cc7938469085e47323cdc53b0a5217ec8cc840f08f61e6c3ee93148f3709d4791829105764414927879aa62b09d472084690962292a791c057103a3cbc7918297243247d48824f2380ae3cbc77285b90462494476082370dde3c22602c945180a14ec2948479000a09d4040813d007a00c41b28377051606bc525812f1e463d8c7a38f93081e04641538eed22fb016c2f192469e4709d40408f230896326a791c40f086a3e4c7a54c058a7614a423c800504ea02041b2837705160fc44a28f23083a3012791c3f101023d8c2118c05888a326a002c13d007a00c460285c5262a1e0c927917d22ee171498a8783249e1e043a5827500624ca42078083000a015c06584671e454ca62e293150f021d2c13a9251000a2514065517d8cd204f28bbc05d01053c8e7248f931e8d301609e8275007a0d941bb828b0a7614a4602917703ee091423d93fb1e4522ce0d58af70a5214dc4594f2398f60d941b6866707a6323c1a08f22980b09d409e836506ee0a2c29d852908f64fec60251778cce3b7a46dc1af054e046240ec46922ed117e27e917c87df20843e491cc827b0ddc1f78291007a0d94145813d0062117c40e8dbb009638349f48e010b86236a953d19f0f2d207613a82bb0f2e20748cf929703d63a466e9804b1d81117e29d85291c42379c13a847b1e6e11a4656413d86ee0db41f782ad05620a4401e803108be4fa409e85c511b7471c43dd3290f01117e1bb836d07de0ab4158803d00a20a44018845f11b64a9c43d4c6f85764cec3cd487b9c1a105c43d48db91b6021a22fc45f0116236e39e873f22e61e6415d82750cff38346fc85c326a1117e02e840f10f619fc22f8f5290f7103c22f8e108cff09d415d8797103a4a5c793845f8c0648ea09ec0310a7614c4294853727d204f415d879b249e022c041840f00ba21ea1f7c03d06ca0ddc14583ef27d2236c637845f1b8e19fc9f68eb88cff0fbc637845f1b8e0d941bb828b007a236c9f48031035e) (ReplayFast.packedGroup 6 0x12c23a802f0b221e6c3f1c2ab10e63dcca0186611f423bc471c8ee50836121403187e29f4317bc14b8e41082249c47254f7392be258c2328943890a3902439ce051bee1f76242829712c51e6e4a180848b230f7c0428e111e4e1194444812107be3ba41bb836d0556391414b895e823302140d681af02323d1c1ef85910e93077c025802e8b2316447768e15010a0ddc1b2836d050a405c13881210556392414b8bff01324faa08cceed010a16443a48e15000a17bc03481af02323924057913d09263dac3c6c6631ee51d261bb836d02420aaa2c8d1631dda38540428377035a0d941b681af0556392414b887310e200bc0258285202e09c452040858f1a3e843ee80850b2200143368f728b2349e4a0785911f421e343ee8085000a1d2424d93a708ca38443cd8906a74f3c9c24186611e6d241e4838e108e9349e43ee87491c2210743c680051f42021490385e7274d1d267d0878d0fba02142c8846524f23c9c20e8749000950361388ede8b23164493c527d86a6092a93cc7dd1f421e34a0680848b231f742c8841d08523c9a3e1c6611ea516463ee85910f863842483c4831c411f0e02e940f1c1a021c39e873f22e61f948e689b50b123884903879b890a1e6c6fb45919f421e343ee8085000a00cc2c88c731e4e1d2633092788b231e347d087dd010a001429d85310a5214dc2c8928723ce3e722c8c59100661e340028fa10fba021429d852908ea49f43e1823b1dd2016c043873d0e761d2408b93ef0636241a96fcf3725be390293ec05d0f1a16440198fa10fba0214002808723ce1cf439f87490f324fbc93e89078476241a93ec53b0f1a14a423a81af146a49f409752df8e423b92483c6610a760ddc298836d0a5214dc0d782ad120d49e68f38f36a4a3017432349b58906128a2c8c08b0e76045c39e827100661e340028fa10fba02144da927923ce16447cec6611dad16468f383d922e6099c019853b035614c4294853708ea198479b91cd0b1216442e392071f3a12149fc8e551d02491c77c823b24a149e68b9827104ce14ec0d585291d8a11d4793866107ae47347a985910b8e0c6c7ab8ee927f208ec738925195ca030492849b58f1a3e843ee80850a7614a402e805b1dd23b1411d84750f87110c62140858a7606b40d58529035e38646ef8f631e9600cc20e83d900ba49e404282711d9e077c23a84451e5e2cf44da89b9018200bc0288e790f8649468b9872302920fa2042ce191bbe3d8c7a5927900ba1074019853b035a06ac29481af24a23b3c0ef8475088a3cbc59e8c9b137200bc02881fd1cf234840a7808502fe0fa2928d27900ba107401981af23ce021c9288f7b0e7a16243a493ef1c96491c08c82a71de149e62328f2e8fbb3e843c692df1bbe1f7479781af035a0f7c0f0802f006238647b18c731d9e014473c8465085249e2639c42918e53e1e3318f86a5bf4a8c96f5409885a10cc79552df835e06b41ef87dd03c200bc3c68005281a19b4716808b0e7a50248b98f731e863b7c232805125be3a32a06d29b00094c760c481a2a53719b46f947dd8fba4a8c3ee80050cc24a6c6e5878d0fba0ddc1b682ad1bce0a646ed8dbb0a7614a423a8dd308ca30543088ce6a5371f74002929b1c0a016c98e940f010e1cec08b831b274f19847105331810e47d418d531da5361e3470a84291c194a6e3ee92a325351c9e3938ec0a553016c954831aa5371e343ee80050cc200cc1ef81ad035e30640ef802f00a24a6c02d80870e7a1cec8b9811706363dac79b931d1d014a6e60c81af035a0f7c0ef802f00a23bb47728e6908ca49e6045873d22e64b7a60cc03318323bb47728eb918e7163c8b59330983300cc02d80870e7a1cec8cf811706363b5c2c78f368fbb1e347d08e191bbe3d8c7788f2f00b600cc2328429010e1cf439d9173022e47342c487ff042e4e9c725478d9f425014a0a8e191ef6377c019940d0f1a1f74778805b06361e243c7919f249e021c20791951c96306423d80511e5e163c76747dd87be06b40d781e10c0600bc0288f2f1d9e163c3c1924f18321f747254c19a53644123c6cfa1282a377ca0694050f1a465470c8e4b1ef63cbc60c918d1de1306602b842d264d1e3673c85290a6e136c70c840f1e5e133c3c68ecf0356022c39e873f22e61e6496f8c19019212c45034c19835e06b41ef81df005e3dec93c93f51c960a7463981f318311e36019878ca81b3e84a0a940506ee0db47a5940d1f4250546ef94051ef638640d784210fa2046472554158cde0012a09ce051df23ba43e88e38a8230ab49fa540f806600e4706540d8fba0ac2a05c5e7240d502639e919f0b1e3d0aa03c4a722c51ef63de8216a80b19940025401884210b479353fb806e00cc70053f980a24f027d7c1170ffe392a7d0cfaf1f424fde21b84311bb53ebe7d084371f5e00129f8c0c9148146561bb836d035e04648ca923aa7d31cf404153a785224fd29a9cf27262a3b022d6c5ad0c794cee01c8488a63f3804708931580ba4c7a7d7c6711be51f4605784930fa13e867d08faea61b379c3318df29f5f001437786e90dc614a429b8f091e763ebc79f4fa1800a1bbc37486e31f4214a429b8dcf1bd637bc7d7c5d308121a1c9d384da9f43001404580390dc61ba42de873d249e45cc40c83ed255e13147d086631f5e10247d54fa19f42))) (q (ReplayFast.packedGroup 6 0xdb41338285047224143c68f271dca19941568f3727ce0a643ca8e40920b19941ef8f4b1de20ddc1b682ad1ef64f9c14c8e4b0f2b124c4b1478d87be0ddc1b68665055a4f9ca018959082a3ba47228f53247e1e5493240a7835e06b4050802f07be0014042803d1c2238343328e210cde179c70c84150b7a181c40991cb0ec606546fe40a1800a021401e837706ca06ac1b681df03c20a143328671055a4f9ca0193eb116a25740648e2c8133026401e808506ee0d9405081df050a240c2c880a704e224bc0f08e0506da4f5c6fb82971211029e0d588af0b56077c70080c9123a218c2539199014e2462050c36506ee0214050804b050a026401e878d009204b44828df904e228a2482c5370a52012426d804b120a164421584cf013e311a482c36503560dcc6048adb029e4ca4600478d8092012c04085290a6e3a44732812d09b6133c51c40a1835a06bc050802e814f105476240a1807a0214096886681330264a02803c8133026401e8085014224bc04c8f7b06ee0db41588e4b053a02647bd8e19007a02141bb836527ce4c6c1188e4b1e9611ec249804b050a3b3c1388c7081433dec1bb836d1de20ab414c812d14550266a0a803d807a02643c6800481371784904403d810a029c0f081ad035e028401e82410472026c1ef887b813a00ba04dc09b1e5e3b3c7a58465007e09c42e591c7082245ac8e6409b8a7614c4294853711b2026c8db92710f961784397933f250d026e7938ec10bc24cfc2df8904807b00f443d809b11b3106c2138f26813721ec01e80a7013217f41188291014218fc107809b1e4e4b7c2f08063015e1214949409b835e06b405381e1013600bc050853b0a52021423a8465111202944dc409b90f600f4053853b0a52021423a80990e4202841bb836500960a1404d8465236e1f143e587e50e5e128c99f8e37090a3b1243dc0a7010a078404c85fd035a06bc1ef802f013e466204dc04b035616449d38c02807b0014053853b0a5202140f084750132198439080a106ee06b41b281af1e5e119401f809b07be00bc0258049050a3b3c73c82710b9600f407ac4251935026e7258f2f035a06bc7a58411090a27346c68aa3013600ba050c099000a02843308e188143029c04c80a10e4237dc04281e11c1a06b40d7842701ea012c01783df1c2212144de8873814a223a07ac1e11c1a109c6fb81ad035e03d401783df1c221c9e242892081eb38340248df901ea132471485df258903d60248df91c020d941b98e0905ee0b74611809b1459028604280a703c23834120823d047238647048e01013a01142de8427035a06ac0d7802f07be38442f09319102a45cc8cf83ed03da03d426282d502de37e204cc085014e06b40d589cb0e4e08f411c88730132380470c8e211c1a382402285bf084e4abc40a9173233e0fb40f680f5098a0b546fc804902dd026604280a713961c9c11c887306ca0ddc142853b0a5211d4050887b0132164408c84271369026629d8085014e14a40f0847513961c9c1b2837704720a1443980a1000a236404c8907149921ee7a58ecf1ef63cbc241827108ca329a050c1e1035a06bc1ef8603005e02848cc48739c2a3cac7b58f63202e10ac91847279396021405381e1035a06bc43987271c2a3d8c49f83df263600bc148804b202e21ec99f493f93961c9c7b18f6b010a3cac70a81af1e8e10543e8893f1c911c9e04280a706ee0db40d78727009611ec4b04727810a029c4e588730a7614a40f08475000a0ddc1b2828511b2012460a860326360a444a28727195a026c8cc47279e5e3b0439392a7267d251670c8e0d084e251260ac53b0a5211d46038907920e30542328cad0136326c20884271e95305679384831e6d23660d681af005e16842d7863c90e7099c46c8c1510e5236602588d8982b164460a84271ee738641388ece982b07842c881ad035e305408c83df005e01244a282711d9e3b5c2ee9270928b386471089451bf130562c881ad035e0fc44da8e011c32388448385cb12423114083802f00c6026c8b18df6936b09c42328ecf1dae4acc4da49cb810a029c1bb836d035e09042fb896184620ac449fc121022121ce70a8271202d16467b98e0c814f029c8b180a70242021208cc53b0a6214a429b8e1104e24a1a053c873023200140538591280619843cd87e3267e1e0c3e491b727e51f8e72582971de11e6e75c82971c6d1646053836d06ee0aac1b28873050a06ac2c8892d116a03248e4895c8b2304641b6837705561e6c042853b035a14a40d784750b221f8c01740a786da0ddc155879b023202147088e051bee0a5c1ef81ad035e1f8c23d802f2332242405388708fc714ec29484750fc6297c5308a2b0936028452e47e38136026460b8c13093630523cdc119010a0ddc0d6836d035e1f8c3cd82ab127e38146fb8485052e305c4b08a61013200ba49fc36d06ee1e6c155853b0fc60d94439828502320214294841908ea505c232893f139609c464d809b1959272e75c90051c6e17bc24280af052e4a4a49fc1ad035e00bc49f89cb04e250662428e36a82f3b047208ee504e2121414b8c70a823104479753a78142026c93cc9f7146a03245144fa186ee0db4a0847e38f361f8a7b9c2711d811f8e1bb80050a7614a423a811906da1f8a439c119010a001429d8377035a0db429481af03be) (q (ReplayFast.packedGroup 6 0x106c70e804f005e0f7c7a787271c9d165620d8e1d009e1264294853b08e60474909441b817e16547278deb1be631cc49f8de30b2a393c24c80bf1bf23ddc002803300b6021c39d91cb022e1cf410781d90a7614a405f8479035601dc0398f4f1d52106c1ec85ef24b20ffc122817702ea2dc456080c30e4537e649f8de30066016c043873d22e646dc7994df39dea01d401e4c739da631cc7994deb927e33ce6dd8de298e724fc6f18c71806631ca49fc5951c9e02fc03580048e9306b40d787488b2b02fc2ca8de3127e12147a78071000924fe49f8ef501ee126429d8529017e11e41bb836503560db414582ab052e2c3467980c918e124fe2ca8de3017e01bc002459581ee126429d8529017e11e41bb8365035602042ca803d051604bc03e893f1e9d16562ca8dbb88523cca67cc0130009165605780571dea16547548033220a32b639d82970205165677a803300ae10cc882873d0e7645cc656811704320c0c2ca4cad8b124a0479945958e76472c02b81ad24ce3d3c03d818d09ee002404681971e2d040e0ec874f022e085c10981030b2a05cc38e4ca1852e297a49fc485127d32262b881c298df01dc9fa4489a7ee12247954c159ed60c6c7764c059ea6300675680991df1272e2a983930df926d60bb86c11d6525de8df8963a23e0f1a4b0c93b090e12147a9495f80fa4c6a4aec5530df925162438e20927f281452680c9154524ee29d85310a5214dc7248e5509063912432c1ab03a5218649d8663007a01541b281ab06da074c1e183d306a206740d08a2d014238b40d589f710ca218401980830e7a1cfc3cc893f146a18e451480c10e46051c746493f81920afa49dc6630a6214a42c3492f941e14ec1bb853106da14a429b82b1146e28ac0808e491caa500c241807d1c89241e1a883d2920b0f0c0e9478d86ca0ddc145803d00fa01dc02a86650f1a500c0198c6e91674c7c70c4795883a479a3c6c03d00aa38142c58e2088373bd47548f4f1e2e3d9c2f7841d24e5028601e80551b7602846df807508361e346f182751e46372c2c58de68f1b4a6c20d47818cc2379a2c5c299252a0c6a20dc03d014236fc03b8dd700ea372c2f78dbb1bbe162c6ed841b24e2374a2c5c03d014236fc6dd858b05221e022c5cdbf00ea377c2c582511b7e162c03a8dcb00aa01dc6eb85ef042e1e2c3cc878d1bc61e248cf933f1b8e175400987950e87099c3a147959b7e01d46e5805500ee375c2f7893a8b1701d46e5805500ee375c2f782170f161e643c68de30026162a3c0c125022902866dd803d002602846eb807d1b960a5c3c087951bbe48fc3c587990f1a378c2c5c58b05751e5601e80a11bae01f403d836d01ee0ddc1558dcb052e1e0448281d91b8a36ec057805500260d943ca858b0b9a2ffc14288b3041524166e28dcb06da0dcc6e788b7865a0c1c60748b385aa14a429b82d705de370426e8deb09a204cc01d896710f741440a947958f0200f40508dd700fa372c14b836d01ee0ddc1558dbb06ca0a2c6f1827517fd1e0601e80a11bae01f46e5829706da03dc1bb82ab1b760d943c087950516378c13a8a41025e19cc6f947958f0200f40508dd700fa372c14b836d01ee0ddc15586610cde379c6ed812f090e29823c6c27505751e0601e80a11bae01f46e58ddf247e1e248b98251033a37043df8dd28e870d4c106458b84ce1e32050c3f101ee00f429885370142372c03c8dc509f613a42c58ddb025e1d0a2c5c03d0142372c03c8dc509d214c429b83f109f636ec1bb83650b160a746f386650516378c13a8b8d020232c22c5c03d0142372c03c8dc50a6214dc1f884fb01ee0ddc1b6858b05621e042748dbb06ee0d941458de304ea294433484b11bbe107c650478d84e24ea46e3478186ee03dc1b685998cca0ac22c5c03d00f2371427485310a6e0fc427d858b1bce124c67c458b807a01e46e284e90a6214dc1f884fb14ca19a46ef841f096233b2050c03d0bde36ec05780550ebe44f43c7848509261f4c6ed8de701420ffc93784e51bde19a46ef86e91bd6162c6f940a1883e301204cc4e91f2d021601a819d1bf100f6042803d0152026201ec005010a02641b28377007a0a140f9847b03ea077c2cc80a10c6616d41ef8243048e08e40f881ab0a620db41b98537032a066c8c080a7065a13ec4df88c111d225dc4c688b3029e05dc731403d810a00f404c81ad035e1e040ef804b048e00bc1ef81ad035e04b405391308f03021401e8099035a06bc3c08591025a21ac437887a8f031e3401f8085007a028445b890508b6163c13887810e964fbc3ca49058a7614c429485370856104c767919b250d22de0d68537035e04b48988a49009216441389181256e39923cac085007a24bc72081a1032a066c01e85370142460421584130f2a133c45b80a71c9641b48ca48b7810a00f404c836d06e60904196919b1d3a04647868ee9060e32223cace791c624c84738478d810a00f47068e010f1a38340d0819b1c1221b46fc478d8856104c70c919b1c2102860428099013a0282053c78d0856029a3c6cf27083e3cba053c4131e950286002803d0cde029c0d781ad014200bc0028085007a02643c686650ce21e5411c940d025a21ba3cac37703560db415693e7280622dc9f580c912bd1e360d781ad014200bc1ef8005010a00f404c837706ca) (ReplayFast.packedGroup 6 0x31cc243873b26aa3be23a1ce491d4238547768c73006602bc65641098042001430e85d5004617ec2da807700f601f402a81091c7238cc6fb85e30066021c39d924f022e206492a86071cb616ec3438e5682130154639873f0f3200142ea80130e8600140d585310a520afc1e1810903a531ce043910501091e3601e8013000a1754104826706da01dc1bb807d05560204639940314561e340974c73807a01dc0028665025e2182393c04f0e4d307e3368ede8fd70ddc1b6882926d213223a4d29d02f903360668f628e4f17541418208812306ac0d7803d0122484a276c127011e00f224bc013008e00f2248c05f24f5122e238921288f70a7c2498175a5862e72066d4111e95024631c80ea800b11ec0488f67000a378c21d8f4f087e3ddc2f0840f019a1f048e587631d521bbc0cc8f16819b11ec0488f67000a378c21f8f771e6605d476985cb008a103c1508e7d033e31ca002c0051e9e017479981751da6011423d840f019910e62e7917482ff0a840bf845c800b3ccc0ba8ed3008a11ec2078005019b022421c8e7d02ea3b4c23d8f330b960114207837b0a7606b40d585310a6e1cf48b9919f07da07b426282d502de033467c4005887239f41ef805500b63bd420d804d000910e60ba8ed308f63ccc2e58045081e0f167fc82a082eb05d4009804f000905d6799847b081e02447b381751eee10fc21c8de31e9e00e402e83c509164cf411d84910111122e0488f6708f605d47bb843f1bc610e47a7805d1e6600e42078e7d091608ec22e84919dea1cec3a48117092d122e0ba8f77078a14dc29484db0ba2082c1778f170dce45d47ca43c581223d9c23d81751eee10fc6f184391e9e01747998039081e1a147c741759bd605d46f191b518e505d679985bd03be11ec20781ad035606bc01c81751e9e0f7c01780550fd639f4044873d22e60fb400784c524563e3a0bac5e11e6600e42de847b081e122c0ba9105240e493c2498819183e3e2a0bac0bf08f601742f08f3300720f5c2078091034a393c0439207007a1cf439d924f00e601d408b91cb10323aa477a926d255e490c276856702ea0f12245c05d1e6600e423d840f01223d9c0d581af1c3a122c727811f01da501c22d8075239a045477a87c105221c9a245cf3308f6103c04881a500ba00e404392070e7a1cec248848b22e6472c327926c9bd71ba47c74c738dde3c5a2c6c0af052e040e081858c88f711ec7994727822e085a2cac033220a02bc081873a88f711ec393806f1bc600e403a8e4f00fa3d3c2ca805501223d9c043873b2396165c7c58c730bc246b2639c47b0e4e01f47a780751c9e16540378de300720154043873b2396165c7c5924f1032307e0488f670cd248247bb47278b2a11ec3938de30072307c77a8de30e923d3a60fcef50e4e378c01c859508f601540488f6706ee0db403b807b1c9e0aac7548297010e297439d812b020602bc70e474980aa17bc04c8ea900e6393c92287fe8e4f3bd42ca847b06ee14c41b6853700d601c40368e4f05563d3c75484fb052e13a467645958b2a10b46f141bb852e0c1c0dd91f50425165623d807108263d3a23dc00501223d9c09585951eee3ccc2de87491e9e41b47c5847b0062011c6f1842f0e4e473422d8dba8e4f3ccc8b98815255d11ee2ca8f770e923d3c8368f8b0bba0f7c79985bd035a06ac0d7847b01d6106c017923b04ce3bd40ef8e4f1da6018414f80450e4d1d262ca8f771e6610546dd8f3308b60fc42ca8f7706ee0d940d585310a6e06bc6398de3008e03ac0ca82871d5213ec60f874898e716f401c8c73239936ee1bb8365035606bc07680f1009e0a1a639c03924a1165600280911ece16548cd8f4f0256458c72784930cd23e2a2cac0911ece16546f1919b1e9e00f4799841702562a6a2cac595000a24fe0948047015516561bb8365035606bc123803d050e04a402380ea883706b40d781e100fa00ba048c0911da63ccc2e58045093214a429d84730b2a393c20d8e1d035606bc49f8de30852015c04387dd0e7a099c8b980f3009a4d4473e493f86ee0d940d581af008e0a1c07947dd8b9601143ded1ef238d1c9e3de91c68b2b024420d8e1d09320ddc1b28287023a14ec0d5852908e603c2048c41b1c3a126429d81ad0a5206bc0ef804f0b2a3bd43938091005e3ccc23983df24263d3c03485ef0fba046c6f18039248d1f7620d8e1d035e013c0d6809103be00bc1ef8f4f0b2a3bd41bb836d1c9e0aac3ee4091812231cc7544091927e3d3c39385951dea0ddc1b681711b76393c24282ab012247ca6ddc06b1bc6165477a893f1e9e17bc02a872708363874045873b022e085c1488cf3823a0452639c93f1e9e1c9c2ca8ef500e6463c727409186ee0db407b8485052e01fc155809119d124fe02a87270b2a3bd420d8e1d009e126429d81ab0a5206bc03880771bc6393c7998473007203cc1338297254a021a393ccf30e4e01c449f47278836387402781df035a06bc639802e8b2b16543938de300de1d24639c3df127f3ccc2088f4e8e4f36ec2cac59500aa01d4037807d1c9e378c7a784850e4e24fc7278de31e9e3ccc01c91e51f16199c7cc493f9e9e121424c844918891c9e11d8f770bc2482a2cac41b1c3a013c0ef8499035a06bc01783df1e9e16547278485137a1c9c11c823b08891c9e0d781ad03be))))) (q (q (q (ReplayFast.packedGroup 6 0x467c2de83ed098a001490485df0f7e399474481ed05aa1a7474285d30db11ab630e86870ba647da0dcc08b00060fec027804d00321634083924f10321ab40dc924f10321cf48b983df000a3b940f58e690c3a17ec24092091dfa177c2e98f010d0e16d20dcd24f103206e2356cec11d72193e2de858f8bc6181a1fdc58d020e0f7c0d681af08360fec22d858f0c9e021c39e873b22e6045c8e28ec11dca077c402802f00ee3902327c1ad035e015402d802f03be3ae22c7c0030b1a0fec08383df083602040f3824f0c9e021c02b858f010d193e22d873d249e45cc40c91c503723b922c7c1ad035e015402d802f1c72047443143fb820e0f7c20d858d000606ac0d780f32426099c1fd87f50f06493c043805b00ae047471c43fb800a06bc0d580f305060f7c20d8eb900b6178c043873b249e045c40c8805243248241fd458d820e0f7c0018081000a06960188039006e00d420d81a487f739041488c6e834b3b0473685d50e4e0a0c10682ed04a1041e0018005020e06940188039006a4d4c73685d5050608349e082ed1e761bac78441a5834a0fec002858d00ba021c39e91730b1e116c2c883108b1f0174043873d233e00140d581af01e6099c14187f50cca405a2c6c005035606bc7a384710916047c0798e4504ce0a0c02b8ec5010e1dfc3fa41a587f6069439e808700aa017402b858d023a39120d2c0bf000a14ec0d585310a5214dc0d79173233e163c8e2845b01e6099c14187f5034a4a1a2c7c005035606bc9a98f27050617840759207023a250a2c6c1af00ba016c02b8ee91c8a0a9c08743fb809e013405f83fb089f1cf404543fba6a6467c8b980050b7a0fb426281a51ce23b1424081ed1eae0b542e9808b0d5a493c34388191eb6177c90441a5834a01742f08087240e1cec92791cb1032113c1ff41078006041c1fd8f531e4e159e3c992ae87f702fc0d2805d0bc2481c043873d0e76493c8b991cb10320ffc1fd8f37089f159c2f085bd26324734226864e87f700142498483255e4c541fd804f26a50fee18881ab035e390407680f3023e0a0c80b431188e23caa083c005035606bc0008031007200d479b8f2726a639b414193c101e63cec23885bb020e3caa058c11f22c5026602d80130062491a042d357010d000e01e80550162000c03a8073010a163404c83fb1c0a3ba474980330bc20c421fdc03d000601d404280b10b1a0264a07803d00aa021c39d811724320a6401e807500e6301204cc03d00aa38647788f7b00664cc2042c0050c3a00f4001807300ea02c402a86650cc60fec2c78f5f010a0a440868421007a0154058800300ea01cc7af873f1c32381404c85e124321a1c08b8e251026113a39fc03d01620154040853b035614a401980870e7e1e6423a84451532280406482ba8b1f00f40018075016200840118081000a06ac9ee85b50baa18dc222858d049e22cc5718c030192310a1fdc0050cca17e41fd8f4b1c223ba474e8f471eb600cc21a924524a90fee04c803307f610847788ea50ff63e0a1fdc423010e1cec8e583fb1d263a8441c8eb287f7176c3b140999c3237f47028e2908461fea042c0050cc600f4001807300ea02c402a8f5f013200cc70c8dfd1c0a108c2f09273010a382204cc03d0162000c03a8073000a198c7af83fb1de2026475243fb8b4e0014331861d007a0154298836d08461784043924f1032197c303870f0b761a1c7d540038162000c1fd8f4b007a0154009858f000a198c7af458f9c2239147a9878d264e163ca09478d885e3c9a2c7c29d000a1754882873f0f320aec1338209046e1bbc78643fb816200f402a858f084617843c6807907f600cc04392070e76472c3f187631c651f8e01e8079000a121424987e31d42199475647e38bc21d8a1fdc5e108460fec6fe478d884600f402a80050f1a00cc6fb8e050c92463c71086651c291e3601e842300aa001429d85310a5214dc043873b022e1e3471c831b1caa198c72f478d884600f402a80870e76045c2f08423240e1214002923f28261994776459588b616462de91cc8b1f00147258e1908421f447c38f7a800702c401e805527f61634043873d233e000c7a581190fea3b12001c03d00aa4fec058858d010e1cec8e5858f0bc2481c00193150619000e04080050cca4c54a0c80028b1f00f402a93fb01621634043873d233e3b3c70c858f1e5d163621084371e950c3671b85971dad042624992068207199400240b1807a0204002807d00ee02c41278103025e21844974103810200f403e80b1049e0db403b837705560154002866502063bc475c8e0502123b92081c03d00aa040c7bd8ed71c423cdc084c42f0619040e9fd91f9007a015418d878f249e021c2c6829f17fe16442178f72816300f403b807d00f6015404080050f1a09440848665020602c47298e4b1c724b3472040b198e61cec9278117103207ac40280b11ef507ae7788ef9255e3b92081d40f0b1a040c2178ee51d3220143c7924f03d5040e081858d9c9610bc7204109810200f403e878d04a20db403b8377055601ec02a812f0212163472584351c91163608184351d42385477680330b19040e70c8ea51de21f8c01980af0205042603b807b00fa01540848e191d4a392c77887e30b29042602a807d00f601dc3a18109280629846568e391ca637dc01992a8995b) (ReplayFast.packedGroup 6 0x45c8e685890cda085c78241bb9d323b9479b8f090bd249ca09cc1bb02723cac60a8039248906ee0d581af1dae3cdc01b87dd010e099c39e80f322e64cda09cc1ab035e04e413380f308b606ec18d878b0f1e1f9492784a3010e121c01c8e4083773ae477280370c8e4cd209cc58b1d721f747724033820e0264002800301020ddc1b6803d004604e4019841b00ee06ec155812f0cc2500c60c8a61128a37da019c099020e00f409c8055000a000c0408e110066021c39d8117061a01d4774831186361f0a186c37706da391409786611ea6258415892e283770264083803d0272472402a8023000602041bb836d083601ec03b82ab025e503c043873d08ba0c347028dfd1bee06ec704430d86e60db4196830d1dca3a4c71c83d708ca02bc4428a1d26b629fa186c3c5061a3a641888e3288bb00f400282450cc224ba1e2cf091c7a0c462328ca0861b0db41b98339060e06ec1968e4108ca29fa09cc05500463d1c70a841b00f601dc0198eed1d421d0c72481bb1e21041e0018139020e00cc002866d1c5904e6083803700723b0400280030132041c01c81ab035e0a0c0bf80f301d60c44772918f023a3902083c05d013200140d581af020e0f1409c84710916047c07982670506021c39d91cb061a1f7472085971e6d04e61e2810700ba0fc404c8003000a04e40bf845f010e1cec8e5830d08ba24ec4b085971ed5117602e80870e7a45cc0d581af240e11742f3826701e6116c99a8f3688bf01d4765417f84761c9a09cc37706da0ab4679813907e2481c49d896102fe3bb2227c0232405041e00280030cc20174043873b022e00f40028003089e041c03c845f0bce19b47d2445f80ba021c39d91cb240e0ffc22f84e91d59117e24984e91c65113e02e80870e76472c08b803d00ea01cc09c83ff089e0c6c2748e92889f00f403a8073180104e62f385ef1df10426002866f0005041e1f894132806003204cc013007a013c0268031000600141bb836d013204242fb83c5020e113c1588231047e04e402e845f0902163404481eb0e76472c186458d9e6e47947204481802600f402680311d024794718445f9e36479471e41eba3de07aa09ccf271ce23b1409c8f0c88bb1cf439d919f23960ff42c485e7238e3b5a227c0131d9600f21fdc48328150f160018661000904261e28099000a000c33080131dca3ba420b80311df23e842f381091c710f1604c80050006041c3378661041e00c40098fa102fe3914724910d1ca505fe02d820f010e1cec08b91cb063630549338f52820f19bc083841708523d1a083cf27083a3caa04cc013007a000c00280990cde016c2fa804f009a00c400c8013003600142e69409020e05fc043873b022e0c6c3308e8082ff502402d845d0e7a1cec8b9811706364d4402780050b963e72083d40900b600147368ec108ba4aa49a4873b1e6e3cec08b861d0b6a1a1c79f85ed0ffe491c72040998006004c01e804f0132041c018817f034a022c39e9173233e0f14784864d1d790f16009803d009e001460f800503d619b47a141398b9604e20f5c5cb2625069629b8013000a14c40f5417f80060264083817f0bea06920f5c23f238219843f5845e834b004c01e804f009a399473685cb0062000c00281ab01161cf48b9919f266a471c22d82670cc203c4009803d06ee0db408e82b10c2208c20bfc0130f09041e04c8013007a013c02680311dca39a475c85cb0789026600992a30007000c21b8003085a3cba042c12b0915000e0428f2f007205fc77881a51e96000c2f7805b010e02647d7873a800702140bf8ef100b6000c79780390102001408380871d9e1cf42ea8727050608348b9825105da0bbc73c84811efd0696042817f1de2016c0018f2f007200140d581af034a004c03b81071c96021c767873d0e760a0c8b9811701e61d7c22d8752834b0f7c0428003035a06bc0d28ecf0373077c027802e834b000c0bf80851de2016c7978039010e1cf48b985cb020e01341508e7882ff02140018f2f02fe0f7c20d804d009e39e476785cb01161cf48b9935082ff3cbc01c8005035606bc7a5805d02fe3b3c141804f01e603ac22d8471010e3d8c39e9173239a04742c48e4b090a481a0bfc05d1e5e041c0268e790b96017401c817e820f3cbc058c5cb007206ac0d780870fba1cf413391731f6a03ca042c0030102001408383df034a06e404280b1000a199479540b18006041c04283df0162106c02786ac8163000c08381b9010a02c4772844f00b6021ca0181ea8163015403e8077010e3b949ab8e40810b06e40838003000a06ac0d783fb0162004c02a8077010a11c433280f304ce0a0c04387dd0f3607aa042c0851dd902c61fd81b9000a02c43328eed00b6178c0819247010b021472440b187f616f40dc8003089e500c0588057010e07ae39d924f022e206490c81ea816338e4058848980b620aa227c08101ee458c058811f0bba3bb402d848887f7000c08383df083601340dc80050f261b6473a92af0cca3a02058c53b0a6214a429b8e5501623daa0dcc107000616341fd8013009a013c0dc844f11b61ab43c992af1d021b667fc87be8d5b3b042df8f370bba208a227c04f009a0f7c002844f1d8239b472085bf00ae021c39e924f233e20640f6860705c6177c2ee8f3b1e7e1ab479b444f809e01347fc844f0f26)) (q (ReplayFast.packedGroup 6 0x38061cd837105d20a126fec0bf037537e619f8bc49b7f0dc41b183771b7d37de1b8836305f137ce0fc80a904a537ae0aa802e9bcf0b2c4a5c2f905f601441044947928e252c2da4de38ade279a6edc54f0aa62d326ebc2c9005d373e1cd912b22920b2c2da4dcb8ab2212c26c4dc7a23a070a600c6cb180137161568cad056137061e086f30d961b146dfd14925ce0df267cc3a707462f1267bc04f25e133ce41e820c99d301dc2234cad80ea1fda650c1f1049d31ce165837c98df167c2cd86d6851b0a3417f4c1f86fa452412f85b48d171a2c2da4c1988961104038917e982b07f41444c0582d606f2600c6c50b692b8e10e80a904a125861d1913a928b1cdc1e349439016051449fc69109bd24ee32c892f8c2219da485c56b0385236e1d381c291b30e7c074828a88a7196c22943e983e20fa417b48b384be1892411c611104521ee0bb886d8ad60702430c39b03e20fa417f484b8a6611ca41cc1f904a50a361b8828c904702a4402c1f104a51ffe12d82868ff7194c32b85b482eb10540ba40838bde020a3fcc5e310491fae1c393d88fcb016c044435b87120d6a3f1c42724e1041e21391e0819b041c06647c3877e4eb2159c09305651ebe25d93b888df127423747ad8ae24caa3cfc39d26b90a8602182a08f370f743d6478d87ba1e7a3c5c3dd0f5d12e61ee84b8858b0774162445187b6114236cc38f0db1191e2b886468b1b0ebc2c641bb872606ea053c071014d1e060229334801b01a4006477f8a964e22007c42d001d1d7e2e893468ea7019c3fc47438dc647fa0d2c5d50349123e123848e8e7f01f4425473d876a447442485710c8e0704359817109f91b662a893e48d5b15441e3913927c905a60b481bc8c9b15c441d911d1092070c324c29d2755191e1da87028bdb0e4c2a98769107a06cc9a6880a8b330874916458d8ad243e22a4c575077e1c3a276c5570952161a24bc571223a21240e0830b0e05122e38b91b889030dac1af828688e302bc01d887a88bf46c4381445d877a40d220dc44d0a92147a1f4c37106c207c414343c5855a0ac405a934a86230e6c96782f8841b0e1c93b41bb8aa606d20dcc3c10cb21c320d2c04f050608320bfc5d3239d05d601c93fc8273047492b410380b64862053c43b127d02862ea82810411020e3b191ed262101560d681af0371001681d8216800700141bb836d000601540538dbf0206376c09c8dd3084a05fc6e582ab052e02840418ce88143121c3c04083800601540538dbf02fe372c14b836d06ee0aac0dd8dd707be04e40508005035a0dcc0d783110106077c3938245005e01ec2018dc5065a05d2041c00300aa06ec6eb836d014e0ddc0bf82ab1b7e372c14b8311034a020c03d84031b8a305c5ce82b32585020e1b683770556020c0ce824a834b374c294853703490c466df8dcb052e0db41bb82ab0142374c2948537009a06966e084db099e33da0bfc00300aa040c6ed8139014200140dd8dd71ba610941ef841b02fe01346e38dc110da06946e741bb8272015400181031bb6029c6df80a1000a121420c918f1b9605fc6e38dd31bb610641f885310a6e110c622823f1b9e21b46e0818f1b8a13ec95a413980aa000c0818ddb014e36fc6ef84310272375c24280630bc20ff496a8dd28273000c02a81031bb6377c21880a71b7e0f7c09c841b1b9647846e941399bb6377c21880131ba6112c8f0918d1b95040e00280a706ee0db42cc80050cde04e40018055014e36fc0508ddf0206379c14e85dd0376375c1ef841b009a374c6e0830d88564b120ddc3f1083e124c2238ce88273000c02a80a71b7e00146e580611b9619946e98de7023219bc6ef41198b7a10ac41540a7800601540508005014e004c08c811f091504660018055014e01dc6eb80751b9600146ed8419221a4c32053c00300aa0284907800300aa0474050409986aa092a048c0911e8e1094793409188261064795405589da001424b8091012a015401e809900e2029c0498a328133015401e80710a6214dc03684fb06da01bc1bb806b0556001433094030132091c5154099807a01c4035836d00de0ddc1559403013229745328a6107e6046202ac49700a904260ca84fc80ab0154002410791b23d1c20a8f2a816301a4324409986ee0d945208a2b048e0a12042c0450b96471a041c1ad035e2424485802e80ab06ac0d780eb006718e4076400380665004019809900060204002837706da0f7c20d8085007a01ec03b82ab0cc2500c084812f125e2984058805508663daa02ac081025e0db41bb82ab007a01541b9831b0f1e493c041832d14b2041c2438ea1060e3c42083ce33060e38f2041c03d00aa09149fd808281633bb471c84871df102160199409000a02640424033800a000c33781070132000c0028033027206ec0bf8ec51e4e02c402a80571d9639120ddc107027200cc04c8005000606ac0d78ee900b606ec39382831e4e091407980391e1a116c043873d0e7645cc08b83e9239a023426285c722f906ee09c81071dd2016c00280031d8a00dc043873b022e0c4209cc03303763b2c1ef8099083604e402d80571c7104e61ef8099083606bc0d681bb005e077c0198003000a198409c41bb8066000c00283df0132106c0d581af00aa01ec03b8661280604e43938283048a03cc22d81bb0072021c39e873b22e6) (q (ReplayFast.packedGroup 6 0x38629b7d36f14554dd631587eaa0b318ac1c89058a6df0adc5144e699092447412d83bd1cd14da6915829b10f505be00f801302dd4d961d483a717f94d7603c84fa8d634e8c3588476a63712d4281495d87261da441e81bb12ba02fc98d535ba29e1bf29abc15f03794d561128250a6a7175c354532b8d364caa3d7c55b0f5d07ae01c81eaa6a330dc615833b187d005600a801302214d3e105801f0b3e0b4a9a6c5770e211a2e899868b0a794d2e169837ca69315dc9da534786960f4a99fc35303ee027412553378d1a0b4a18cc3ad06314cd60d381a915ad49c60c0927082d3156c1cf80e302d149461de9250a6571a6469f5329870e1bf21adc7a106b61e7218ac293062947562ff91d4a64f0eb41da8d6291b318e446c52698b4e49a273cc3bd043a0ed42b885991cf20cba3dcc2c30746481c3dc8316a00b009c0109004a63f07d41444f118c1e3c42949c39725254c6e3138288a6331a2435453138d9a4972986d1530f6d491e1dc8397248d4c2e9858d1d067e3442985c341067a353a97ac2cf065d4bbe10e83bd1dad0b9616182e4a5cf08741de915aa23f0ea488f52e38342093a168c6f505a20df296fd11d109239a296ac381254d4b3631386910dfd4b1691591550efd4ade1c992b6a58707cc04e8252a56f213442891f312894ad60ef81e104994ace02380eca5530b3419842198bc60862894c83b0ece0e2c89482db10154a9e1d492a586820f1a951c7b510924d8a137c26f0e814a7635b80f70f594a6e34386d2a52b0ee4949c35507a53ace1df8eb2a50317d42da517b8c22112a1a4c3bd043a0d249408779109e191c9d586b30c7e45ea940c349076a15c464481c101ee05c4939c45d06e21662744ce890b3147ce1c991f2a4e30b342cc526f81ee1172396c14702961cb2933c227055549962e8820aa4af39c441d913ea4a344744248e7106e239a2923c25b22a621343b98e68a48b44fc8a79362a48717441445237894a11da918d14d0ee53e767ce913e995b17dc656522b871615340a781b2a433154c0a7939aa4171edc903c3a3078d454e1c985530ed220f48a94e69876a39a243dc3ad10f5480e2cd86a8a3ff20ec8af51538376454c37e51f98aa647d69769376a3e71da441e912905c2202a18cc1770ad60c649b781c0a3df173c35451e787720f4a791c55307263c8c0dd51e585160a1c8f0c04f25ed4726013801901d947161f184d8a373013c02682f69e6f46d479b8d62a36b1ae435d8db8a3633dfc3da51ad85f6014417c4f97836e3e5a077c01d002603ba748c1f71d21468e2b883b50381125e1da8496a32b066c8ca4c89876a32228cacfb500960bda8c9c40f0f0146362008448a2fb17442e782fca2d70ea42b683c70eda43c2890c2ad055e0984890513d8c7e03dc157513189764602101c20305f9447e7428704a20b4d943b950f983c60784156505184c20442826c5770e2540ee1ce8c0502d63e5a81ac2b1055a01d4907500582224f5a7dac2f71f1e08227d7c221055d0fae37b83ea9f5712ec7d2c55909b13d1e4248f47075a06a488e884919120c3c07b874104aa0ac27d0cf9900f20aaa187c3af0ae2191c18781c09f3b20ec2b693a098e71bd46394f9985620aac2fe87f69c5b15741ce8e2c9d331a1c8ab86a682cf0e740b38e9893a7274c4ea802e9f2f3e3c9a782f69f2b20f493b4e718ae20ed488e88491ce13e3e17b85d705f53e2e137879c9f0f0be42ea894a9eff21243234e9382c23a4a7bdd12710153dde2ff86d29ee718043694f6b8e6a213a774c3bb1dd13c8e3b78f229ecf148426d4f638a6a149c26d4f57a2720f1a7a9c06b00de0aaa7a7c18527313d2e1b882eb050d3b3e1cd81fd1d9d39e635981711cf13d1e31f93aa9e7f0e4c8944e75876a15c473a93aa9e6f1adc6b04f338a6e14c427d4ed7876a3b5a793c2c706593bf605f8efc9cc70e4c2a98e629e47211c37f403380660a1278dc19504953c5e35382f89e23182c2da4f0d8d721eb2784c5f30da53c161c991290ede4e2a087c06b01560054087458d8ad60ed42c681771ce93c060a281a29dfb1cd40dd4e558726395276bc25b0556456c07b863f1dae322277cc3b91dd13bd60ff83109de30ac415585fd1ddb01bc3fb4ee98e2e0f4a772c19b05ed3b7e129824d00de488276bd11b27553b4e26886fa9d9f038c1424c058ab63012762c54f08ce1bf2760c22f22f208b403c84fe9d7b15649ba4eb9870e1bea759c6cd0e253ab607b93c29d531acc3234ea582ca0bf2750c1f10511197632e91ae9d3b18e41444e9983ee0bda749c1f705f93a460b082f69d1b15b497a4e89832a4f8a742c94510a13a0627184fe9cfb061c20184fe9cf3191c73ad11b038139c6323904d038139b60f28dd69ca70ea47294e69a756464c6444e6588d2423a731c6fd22aa06ea72fc52126f9396e1b482f69caf18e490a4e55907a1da41cd85530bda06ec37e83712615394e41d88471c9f125c4a24e4b80d602aa724c60504a13916348879e9c8307c41264e3d897648da71cc0bf234538de1d881c29c6706b4164912a9c53154c1c98e29036538c60fe816105f938b60b393c89c5345544054e25894a4bba710c6910df5387603c82309c331a9c17d4e15867e30da708c55908e52b8e3088ae29c1b447c0e1441b896e106a704c4d524a538161d283a71745) (ReplayFast.packedGroup 6 0x3df42f4819b1cf6490427284eb066a3e12109cef31e2a3a9c183837506de0cb42078379055608547be8213033639ec10b85e92482139419a42178a5e14d47c4858519ae13f42858cd4842b1bdc379948a84273d947268f7d090e3342058c2470472090c10a80b1022e3c547798213032a3a9a109c6f70de6019498883070636176c109948f1ef908560588117048608e437b836f0de60dd4a3e881522e6065419694890bc648fc10b86f50a5e1bcc29a8e971c6a01ac10a8eb51d463a7c27d80690db60c6c2fc8eae9d471bdc29c837b0a5e149c0ef83df0bfe47542ea85d71d363aac75894931d4610ec91d42158a5e14d43598309249613f410a8e9f05324b74757421780ca4c4492a821706363c7479082912929522611c81950162472c74a9489290a1d8c7755489832a08e474a82431dc60dd41b7832d0a5e14d4a4485ff1e0613f4275830b01523552a44c3df0dee1bd40ef85b50bae5222a45c5fb0cbd02c640987c1048608e4123947d1e2a3bcca458f4d2496091c11c8243102651f477987c129163d342f780691f0a525c10b878f0fa647f427280b10bf25262058cef306f20dbc1568f7d016244347268f6502460452a4cc6f50de61b42a4bc2471f0a08e477986f70de60a4414c8f7d292b17e432f54938b82133423183e6a917091c11c8ef30dee0de429c837b0a5e0dbc293853503be0f7c798948b1f0a47542db85d50bae07d426c8f791f02133493083e7007e116c2318e1b1eca489421d82ab1c9a0a5c675548b848e08e412183df1e2a1bdc37a836f06ea077c359832f291616d42eb86e11f01523e148865ea9173bcc184837906de17ec1568f7d053202a4666547da8fa193ea458ee30c9e3c2aa45c3df0dee14e437a837b0a5e149c0ef948b23aa16d42fd948f29231b947a0548fa55e1b947d1548d9f1a4abc79a548b8baa175ca4385e329131bac77f5487904a520e3758f90a8fb51f4a4194858bc2178c7755483904a482479a94818cc63d12a3fc6ef0dc63c82a3ed47d0dde3c3aa3ed47d0dde3c72a3ec5e1255e181c2dc8ee71e6a44347a286711e5951ee7a68f31082e37822ddc5bd0b763cf2a3cc061052e0012a3bc06f009608e405547ab890e1eaa95cc55925721382002c5e3000951d625586390cf151ce3b4883d106e202a3fec33f240d172601c85c307d907be02085c903dd0546099804102a21d5439581170f061ff40f6546b84e61ef28f0c2ef23c14b96a3592e51f9951c61b9836d065951bea378421086643aaa37cfd308323f32a34d46921d61094863546d85ba0b7c81b52e5885a431a3d5c29d0bd2085c3d592e4a8d7104c2108fc6a8d30fc420c9468819709d40655297806e021a8fec5ef23f90fbe234803f07de4a5aa34d0d1082643aaa33c27301093a16742938ca8cb155426c54638a66149426c54618ae64d62a2fc52b0b0d117e2b1845ea8bb1554891428d873607c4146545b9e7e0a6c0e0532f858e0d1c99754598bea1012a2bc3b526c54a961c092a4a77304048c852718ab64ee2571c34d15c505d602e8174a2ef00dc8bb50f9869a49c2749c3531d25114e13184529bb715146ed4e8d87663a321b2c3770006189c1b2828a878b43e41e247b1875e1ec297fc17125fd4a361eb928c9eaf0e147ab42d1835a0b4277ac5cf1de919361d2864ca8ab0e4437d5453871e06d2a28c5630aca2deaa27c01d002603caa26c51315a53d5e7ab81b4a5f3055497c5155a2aa46f2a25c3710bd944662f681bb06e24462419c3a71065504ea098a12a893502430954479d420a240ff8612a88b007400980eaa30f461c2bd54438c0616d2a20d00709f1099613286248817166c205543f8a66149426e445f88be15eaa1ec563271950ee1b4835f05f150ce0ef9432a8730ea48d9543786e20b1c6e24c05873a3012967c0ed03fa4b3c8dc52d3897e4b4a908c2cb24211ab61c786ac9c630e6c0fe8e311e960bdaa1ac385036950ce0f18286a863175431e542f82e213fa97cc4c325f12cf628b8b3ca85b145c584542b83123c9a7fbc27304e23fda8c4c60b2311498e2e992630c7950a62e785d105f1509e9fa8a8ca84b295453482b7152d508e286851317e93d2e1cd8f4a8b5b167c2d6540983be502239cc5650e7206faa10c1f700a5507e43882b710d5507605493dea8372f2c5c186d91595506606d802ea82f0b1c1df832ca5a70b2496954158baa0aa297cc2c925f1504e52c887b14c9504635282f8a4231a8c90842f589b60bd426c4c1f8736307aa07c4c10d8613f2a06c909056e240a732ce652145502e28b850d168550260f0824a9bd70da41af82fe809301246f55407877e1b1497a540580e2012c0555187a30e0702706c3a71c19500e50e80c913e950060258e4aa7fb4e9c50c53fb86e20d8c17f4311873607fc2e7828706220dc40ce82fea7ef14342898d82a5971744965407380e601d479353f594be0adc52553f390f629ea9f5c55b02d6136a9f3c51714b94dbe9b78a309baf45246eb837c9c830d4c72053e58fb615ea9ecc5130a2e2a729e4c5a70b361a9a78bc1df03ca3c5a93ec1f124f93c5e2d985a31e2d4f06106838722754eb641e91bca74f284415b8a12a74715941d393a18af6461c0e1539b92c6070a9c5c33f17014e2628b85131ad12d9e2868a3a96cb2d9c15b8b64a6fb0bec3438e199f1e)))) (q (q (ReplayFast.packedGroup 6 0x17442098f308b2f00d4025840f015604b40988205840a10942098f48840b3ca420c8f2c8263103c7fc8597006a012c038940507be0de429c81df0262029c09180bd005e081497c92aa840b00d41bc8367040a082c2ea828a826304c475180b11e613fe609880b1086e3cc23a9c6e50dba3c2c9988f3c8bd71b747cf45978262375203cc2ad00f104c62158130846f0f7c01a83790a720d9c0ef80a7017a0a2c01792f9040904c6058840f085a378403892fb006a02c42168de1081e01c4025940507be077c936820b1de601242128f648093076416a83d706f214e409181291c9a386c05e8061005e01240988e7b099e11c2058c1df0ba24a0203cc299181d00d601a8237081e497c11b8079006a08ec0588dd9086e3d3211bc753006a08ec03c82371e9a17ac7a485971d9a159c7aa4ecd8cd63d824acc18f1ce51e1e02c8786846f00d411d82370b2e077c93685d70ea620bc01c8f811ff24982417c6ef0dd23c7a3a9c079006a08dc11d81df1e523c2c798926d0bae20ba2f5c079006a077c3a985d724da3ca40ef80350ea6175c936807912b23d4411d8f4d0b2e1bdc2f5845b08ca18f41418e128bd716f401c85ea92b300d411d807903be1d4c2eb926d093202c437b85390dea149c3138473088a3ca423189b923ee19da3a9c035047602c43a987938932180c03e8ecc8ea7256431387530b2e01e401a823704763c3c3c98f4c9d5700e4970495992b21d4c2cb8035046e3aac2ea8f190f271e4ca434eab92b201e401a823703be3aac936c6f70dea0f7ca21495980f200d411d86f70dea077c7a68f7907be180c93647538b2e01e401a823704761bdc37a81df0bb61d4c4ac8f4d1ef20f7c936c5d50b69256601a823b046e01e42cb85db03be1d4c37b86f50bba25642ea85b507be3d543318f6092b3520c78c47538ea63c2c798882f8dd63cf23a9c5890072118c2f5cff92399165e03c8035046e08ec05886f70dea077c6f08dd11bb20f7c30185b50bae1bac6f643fd8cd637d203cc035046e08ec05880791bc21bbc6e84079884200d411d882f00ba3cc401c808900ba1cec8e589591f0a17ac3a983fd1d4e01e49368f7d0b2e120c7268f651f1219c47bc85c307de3b2c70d526d8dee1bcc2fe865f054e39342428f651d3719ac7c449598dee1bd437986011a121b4c272821d24da179c32f8f7c905f108c2f0805d006a08dc417933b1e1520be0ba84230bc220bc93684e5006a108c4ac8e9b2922525637a86f30c020cac36d495989ca1bd4379875312b23d02684c6f50de6256630086d0806b02c468480351b9a3b9c2179255290a482440a9173006a02c46e68ee712b24cc40078efea4ab0f7c37b853906f614bc29381df0dc63c0c8ea85d71eef1ba477f458f8dea1bcc7bb4035816200d4684858f23db1ba46f6458fa662256201ac0350f1e493c68489592662016c3c381938dd23cf201acd09086e256437a91ed00b634242c78819249e1e1c02d89591a122064927831b02060a44a4a92551d36064c04380351cdd525679c86f70de652547a0458f8b76163a998c6f523d9417e303905f0fc947b617793529a1325641228f311a1202c46f0835300723bcc02d86f526a61a147c0518f9de61bdc1bc836f0de60aac726865f231e37c62fd8f4c9a13256412280b11bc210b479849999de6016c9988f7c92b302c4128860b12b1264635b8fb0931b34246a2833d1a2925660ef85d1250237c44ac899101621bdc37a85b5131a3ca401c899923a710a47a489c98ce63d824ccc6f50de6474c7758f5d09ae1e3c92787e4931b266401c841723da52641ba836f065e1bcc30889c90d722632a4ccf030bde20c47d882990cce3e8a8f6c6f50de6474e36881890da539268e991fc93331bd43798ee70bde26647a086d10da61394181924124b247b493649999dce17bc1b783750d66135c184832f0f1e1f4c379899900ba1adc7a283ff083a19cc7964df19c92256405881df1bc217443058dd5250237646e686f70dea16d4a4c8df1248211fe2f780690dea1bcc368847f0da552666e6836f06ea1acc184832f293218444c654999bb210446ee94978ce637d2940c6f70dea0f7c940548b8dee14e41bd852f0a4e3d0479483df23a952262fa825092b33c2c058825101623744a448f0f082e077c2e8860b1dc61bdc1bc86f506de16d4a4582ad1e3a0a644ac548b8cce3c924acc61112b1522637b86f503be0f7c7248f150ba24a02724c0b11c911e1e2178786a8fb108c2178f28932302c4128860b1321492e7a284171be926460ef837506de0cb405882510ba2084c37b86f50b6a0944297853507be140c1ba836f065a1844925947d132237c47ae84171e812646379899106120c4c74b547d9b9a3bac20b8ee69323266435b8990a49714bc29a83df0a060dd41b7832d0de626344e189c90d823c8478183071d6949069208dd508423ca2920c413085a3762109c6f50de63c22058c239048602c42078195042641e41ba836f065a14bc3798535247f13ec36a4eab9d563c3a109c213048651fa755c6eb1eb13a8e21584311e59334679286e51f610cd620f842b1e51084e0ca8212842f175c3534213848e08e477982431e2a3a9c1098f4d0bde066c9638e7a8427091c11c8ef30162103c121819504260a6414b8f7d1f263932109cef31e2a3a9c20782131f26) (q (ReplayFast.packedGroup 6 0x5d472e8131006a026c796800d1cde4cf41768f310bc216ec15e8e0f0c0e204c8e580630272390a031c063090a492215ec0bf05da00d404d800d1cde01440ba8131057a099c13a93a91e690af61bc83671e8a0af416b8c030cc60a2a15ec3f1088100360ba809b1e5a0fc4098803503be003479a87270baa383c1ec82bd088a520479c84830fa228dc0908e4287b3520416bc2d71e5900360a281750136397409880350dee1bd437981df0c4e0bb479885e10b72181c40986951236310c3158c030cee1af400691f71e820f6477346bd826200d429385350bae07fc270882d1e790f668e5811707b2076492c91fd0d7a1b0438f862918ad1a561f8817508820bb604d8175026200d40ef85d1057a3cb437b86f5123616d42f882d79e72120c62242bd9e5a1bdc37a86091e8a16d43338f390906248204dc1751cba04c401a86f70dea077c16b809b0ba21a5404d85d1057a05140ba8131006a077c1768f630dea1a9a176c1450dee1bd4293853509c23dbc48b84d51246171a04dc2d7057a010c0a281751cba04c401a85270a6a0bb42eb84e10ec6178404d8e091edd026e970916501351d8e7b28f8108c6135462842ed85ae170c15e804302ea04c437a87630bc2181c9298815098a13548b992e105d91d8e16b85c30c4e0af402181751cba0fc409880350dee0de437a83671eca118c621891f239a11143e087c50096207c104826725063df48fb828b231e4bcc77942d7857a05d409886f505ae3da42ea87631eca178492984c509aa0bb63538f6e85af30d415e81451ec605d41f88131006a0b5c3028441099e311a16bc2bd028a3d8c0ba8e5d07e204c401a82d7189e1354623892308820bb401a86f70dea077c39385d50b8e386a16bc03508ca314426a8f910f2a19847c042178dea085a15ec0350a4e14d416b933d09b20af2627c0351f221c9c713469588c6310c48f85c78c1216d215ec03505ae4cf40ba8e5d07e204c415e8f6f189e171c70b8695088a245a34ac035267a3dbc3b18f6908d21a6462845c7806a4cf40ba8f6f0b8e397409881df0e4e3da434a85d1122e1bdc37a86090b6a1a6449149178d32311a34ac3f107b23d9422285e1188e245c62186070d2a18a488a4c4f857a0b5c0cf8175006a4cf47b786ed1e251d8e3368f74857b00d416b933d0ec6118c23282bd05da1c9c3368e2e85db174409880350dee1bd40ef8f9105da16d42fb85f11dee44347c642ed899a248a15ec46508c600d499e82bd05da382c71386eb1c350bb601a933d0e4e3c64a418f78857b00d499e817507e204c415e82ed0baa3e44220882c8ec705d472e80350ec631423cacf9f0906313a3b1c03502ea397448f813118860fc437b86f50a5e14d40ef84410ba216d42f984f90a12314a16bc1751cba00d473b87631ec60b5c628933123ad1d8e01a846308ca39fc3938dfa85af05d472e8e7705ae1bd435381751cee0fc409880350dee1bd41b3837503be3a1c17d882d0416006c025804f0b6a370c2228dfb0f2a17c474142d7806a0d9c29383750a6a17542eb8f8f1cfe3a1c270846318a21a8461241998dce3a2a0bacc3518be064c29a852709b2317c16b83f1026200d40ba8eaf1e3e311c223819f0dd2178474387bf0f82472c3b181991d613c7e26684cf1bda067c7434eaf905e317e16b83f1026200d429785270a6a3cc461a84d91f02133462384471d5e3c7c0c884fb1d4e13a462f4f1f9e2a3e041b383751cf60bec1708c289dff066c73d4eaf8b8e04c40cf8e7b05421f1c3ac81991d4e1a6c902400da396045c37b86f50de6246c62685b50c0217e47738f39240219140064c358bae3aba617c6f50de6180418f86d2905b311c3508c2289273c5435983f10a5e0dbc1ba85351d4e140c19884f1061630d219ac32f185d0af602882bc85af124c2588eff0dbe0cd477f86b30ba23abc373882d0f9e45cc0988f3d1e3e474c16b91df899e3a1a8e9c5c90cde3fe277fc1311dfe0fc437a852f0de614d47a085f3106a11fc7734eff8a6a149c2e88eaf09b20fc409886f70dea14bc37981df23a617cc41a85b523be11fc77f51df899a225a8e9c6731f613fe67c886df00113abe01a86f5267a3d8c3534e959f3e4cf47414e2b9e8200242348e2a8927124c01a85d10cd204c437b83790dea0dbc0ef8673123616d42fb82ad08f63c1a249c6690ce63e9a23dc29918250cd633794970ba20fc401a86f706f21bd4297836f0a6a012c21f848f0cd204a4a0080ab00da51dc15a844f0be611ea094c37906ce04a2098c493066a04c471a8673249504c62498131066a37648e98f289cbb00d429c852708ea1c9c2394e3f9c6a37642198f489c6b108420c8ddc866b0cd4249813128f522dea3e8dd9082a37522cbd1df1bba108c7a4412982520a2a249c36f0b2e01ac036806f004604c437b83790dea0dd40ef808f0926391c7758e9f066a3d342e885b5055617cc14b83371eba0c4c52c4493883e124a19ac1310669124e2cb836f00d614bc036806f026200d41bc853505563fe445b85f30be211ee28181a106de0dd419b847b1d2a3abc71a82970926305a23dc47b1c7638fc97d8e5c88f711ec7718f031df613c4185829d19a911ee23d8f1d1f464bee27892fe916f0dbc1bc82ab1c9a3bcc14b81a11d4e3bcc1b78375116e3c527fcc59700461bdc37a81df0b6a) (ReplayFast.packedGroup 6 0xfc05880010262003479a8f79007216f401a8ef700af178c82f4035801a077c37a86f7007e0f7c0318f8d0bf616d42eb8f9100023cd401c8131006a1c8472880570d09018e006803f0162021a006c063007e02c41ef80010092126472e8131006a1bd40ef87270baa04e49c9926d0bf600342328e1b1c46381c2de8488801b077c01f85d50162003416b8f3080c70004040803f0162012424c844b0092126472e8131006a310a01fc0010102012424c8e5d001a04c401a8f29007e11140318f510e4e384c2328c4280c70034794803f009212640008081088a3974098803508c6310a01fc001001a3ca401c8049026200fc7a885c308c647343e2881f00c6099c94181031ea9018e0068f29009200fc7a88463000200e409885c3239a1f0408b85d107ae00d437b86f503be3f64978801b0b6a17cc2fb82371eba3bac7ac84d705de3c3a000c0490932397400681310dee0de437a836703be00042e880b11e523764247803f1ea20a2c23181031eaa018c04d80a68207199c7b0403f801a02c43368f6080030034000803f1bb1029e2438e46807f003401a813100923ca47a6803f1ea2029c7098463093239740938a34814f16f41f7881d014e3d543908e46807f003479480490932397409880350e4e04e47098267007e11948db87c522e61d2c40a93ef1c8e029c39092af1ea9029ea4287e28003000405383df0092126472e86f503be30d437486e31f223ea409c85ff2725029e00083df0092126472e8131006a1bdc1bc86f506de077c7bc8f311bc21c9c2ea8e1b24da16d42328ef30bf63df4156829919ce029452f400187be012409886f70dea077c053810300023cc47be85fb0b6a175c7c094930f8e1d640ca819b03423a9c73d8f1505c24812000c00103421bbc785400183be000493685d70092118c24c8e5d026200d4293853509b21ba47cf87211cb2207471381270336477c55240018092189c1ef849902621bdc37a81df0cee17ec2da85d71eee178c2fd85b90dee1bcc303881522e64b84000948f0009040e05383df0dee1bd40ef8de11bd217ec2da85d723d9029e31380878c7e012424c8676809300340ba80490c4e021c08f81031e9a029c6f041038162376421f848f0cd204a40818f54823f021c0ba800d023e085c7a642378bb617c42f985f71eaa3d7477586170d02076438f4217801a2722091cf0f06de0dd42f985f71eba0cd4775411f8162021c0918f7d1e6200e40ba80490b8604c401a837906de0fbc70d899912be01f4158811f241d048e04380b11d3605d2043c08702ea048c0068217014e0ff46f44123810e05d4091800d042f3b347aa4123810e05d402485b902464cc410b86e91f3d085e37b86f30bf6197c1488217026249540c9c05b0009048e1ef81750dee1bd40ef81230bb616d42eb882e824701242dc81310c0e206492781310115040e025863f026200d41bc836f28ee392c7758e47056a0a7c52e40a7806a0af2043c1750092189c01a80a7010e012c038843b280a048c094823708160822043c175014e177402485b90262077c0438dd50c0e204c08b81031dce49b42eb819282070a640814217806a14bc29a860309c601f4206831f1035021e0ba8049026216e41f780a7006a4abc40a8813103245cc08b924f042e021c6de80390f0e16446ff82ed05220a644af8e0685db0124313803503be040c703926d200e175c71586df1c4d085e0988605255e205c3cc881522e605d405385dd009218fc2dc80350a4e1bcc29a83e70b92494c10b8dc3267a13643138c470c5619d425682b907861c6a043c131255e20548b98035010e1efc2668dc3267a37b210bc2910532257c6e6408782624abc40c924f102e1e6440a917302ea029c024863f006a1bcc01c8591010e085a15dcc450c7e191492f82ad1825085e51f862b146e191415d408786f20dbc08f87e5010e0ac402b895f1c75029e024800d02623ca49578815103245cc92780a71bb2172426281310f0e3a7c10b8f5925922562053c00d1e5204c401a80a70f7e4cf473940a79e523d64964819b1ce5012600680491ea219c47b04049826200d437b86f503be0f7c05880a71e623de439385d51c3649b42da803f1de6176c2fd8f7d053220c46f0804b00e210eca0280490415029e1ef86f70dea077c05385fb0b6a17543358f9a857b10ec0969404814f0bb415e8131006a029c7c68139094a12ac51940a7826200d49578815103245cc92783d9090a00e401f8de5014e387a242c3d9026200d424282090bae49847c844858262012c0458de487b304c401a93a9027200c42ca42ed801a077c79a85d505af1d4ca4542bd87be04c437b853906f614bc29381df057a523495785d524da47543278fa3266217aa15ec81522e604c401a82bd1f1a1c9c711803f0f7e498474a42bd87be1bdc29c86f506f614bc29381df057a17fc8ea93930bae1ba47c842bd9026045c15e83df006a0de437a83670a5e0dbc29a81df12be180c271807d24da4e4c100917f05160f140c584fc857b00d41bc836706de0ab415e867105163bdc05382990206379215ec131006a3c1c14c8103182610ec6fa4175801a3d240588f65023600347a480b11eca0f7c37b853906f614bc29381df0bae47549988f710dca3c4a09cc6f72861046e3748f6e813701ac08d920e80c736344e685c6801b))) (q (ReplayFast.packedGroup 6 0xa340538611039e219a053c0a7051b008c17741ef803623020c9d14f0419029e1ef84ad088100a62b984fa804700a428b80230a1e27ba011c4e5004606540cd80a682eb0ee48ee40a78a2e14541ef89eb014e27ba040c5730b0d008e1ef80810272008c33992e48273108421b842d217d020601181390ce6020209cc3df25c902061ef80810163104c20f8fc281230e5477440819f7e01a62158fca80c315941d69186803702c400d802980520f7c0348061012216142098f5e80d300a41ef82050b0a104c7b0406187be0f841f1848528d216042be853c80530f7c1f083e303261264a3485830afe0814048853c80370f7c00d802900d202c40408425004610c485f824120fe51a4333866d2186430430b8061201e048428b88a68103008c1ef9469217a10ac8718249048e090484e9017210a01142e5813921ce17a433690e501021df408b9311032a411a09cc3df217a10ac871866728d101a6058802307be51a420c8413083e43241238241202e420403481390cce433209cc1390cda432a09cc2730b15008e01183df0271018603087aa8053006c1ef80b1081e16a42d08029084a10ac209861321c500a61ef840f0b52168401490bd083e184c8644029881e16a42d083df083210c40144139805a3efc20c8fc0805b10942098fc88053184c85f4023885a04e200dc1ef125205d40f789eb00360a344ea401b803607bc2a985af0b5216842d88023139646f48af8627128e229c4c2812b1d41008e0ba81ef13d60e4c2d785a90b4216c442288470e6a1cdc36c88a7128e073447e89b124ea1ff41a08995130a0e6c997401b83de05d44f583930b5e16a42d0802d0046006c2d880290d221aa4405816506a6211442388a70e6a1cdc0e684ab1362274c3fe86d9132a251c15ec2c707364e0a15ad1550db108561a3942a83df145c05841758162144410a92c509320e4c2d785a90b4200b4011801b0b6200a44538985025612ac4e989e7089a05d4313862b128e4c044b681ef107649da0f7d11d237e23f20bac55308d6272a058c17503de02c4244429f89620fba058c17501620f7c25782bc816302c414f889681630854058429f856a07bc18f89f3053e00b4011801b00520bb429385290ab2274c05883d5109a07bc2a985af0b5216842d890f1132a102c4b683fd1076211439a88fd0db239a44a3440b9d1a279a1fec5af0b5216842d891bd22be251c8318984863f0a7c0f783df07c60ff43b982ed0a420c7c4f784f927b61b340b8899511fa0eb40e042ed87c60bb218fc4e503de229c0ba8023096202949e6428d87c6460416b828c853f07bc15a8de311f907be14f85530b2a0c7c0f7817510061da441e81bb139602fc3139236863f02c418f880307ab1da441e81bb08d2272a18fc29f0aa616520f7c29f0aa6135c0588803063e07ba146c559238902c614f81930726154c1f084d30b2202c40dd876b0ed21dbc3ec8803108e15ec4e5851d0ac2189c23684d71c2249dc4ef40b1817e164414f85a107c216c4058828d139a470c353840b13bd0a3614f819309a6164405f80b10726154c2b0857b100620f44e592770c4e11dc0f7c3fd13a102c614f819309a6154c2ca829f0326134c06180c9018e02fc2c883930aa6069c40088030ed220f479f880b139649dc8af81450d221704349862708c218a40f7888f10de21dc14680b083df20f44e5880b0b821da479f829f0b22064c26981750aa6069c280892101630f7c85e8f2b1e5a16bc2d485a107aa16c42b087e9026e07bc80b80b12102076403485ef272d07be09b81d703de1df438e83f90f3514061ef85008b2305d425885908b2b15ec2b2856111e1164614f819309a60e4c2a9888f0ac215ec4018769107a3cfc4059277028a1a4426f889689af15ec2b288ec89ab144c44b419389aa16142c0819289ab43447968f2b0909134e0ba848987be229c25882bc88171a64867429f82ea12641ef84430816029414f43d987520f1a14fc5b10b420ad43538499053e225c444869907b2438479e8f3b0909102e24c83df0816110c05288a6853f155c14f44858afe160c899440b881612641ef84430a1a029444f440b89320f7c221840b053e14840ca93da881b0e4c3b4883d1d8a06ea205c49907be110c439849d014a22221fec769107a250c79f43ef87be0af6052844282eb0bbc4e2855302ea0af42bd856511d10af61c988030ed220f479f880b028a1a4426f82bc82eb0bbc4e28499137a12744dc81750a2626fa176c2ed09b10f6623284631cc50c7e3b4883d1e7e135440542ef839e220a15ac3e30aaa0ad4176c4db05af1a440a28e28857b49dc4df42b587c6519214fc3e1279e11d411bc627042f02fc7314215899a133c71441939e863d142be913282eb0f841f1855909b2384423a86910c4e02fc791413987be10cc21090bc8263011c22541298b8a51aa08fc05d006e1ef2081d409122902c60f085b5089e006c97e40a789763d9c9ac409b8b8a0202043c04507d9020613991c680c713a475b40499e4a1bbc7c4403f8dde3c6201ac3932276272a006cf5509ce3e8a000c03f001a02c400080810f260122006c00d007e02c40008049026200d42dc80631dce016c0c9882b0522085479c4063809200340988001007e02c401a8eab22e620543fc9254806b3cc477980390b86118c26991cc801b) (q (ReplayFast.packedGroup 6 0x519a044c00106ce149c29a819f244a13840de808904e6086613a8e02811300041ba836705fe2bdc65491d918f5018e006823f001e199c339925f06f20dbc15886f3040a2dbc6268c1309aa3112006c00f001a199c33985f500c619b4926930500930de41b782ad00020d9c14380490112086421684251bb90866601821904e611ec77b42198a6a149c26c80011d76133414c8cea811300041bc8367050e37a47b680890866300a031c00106f20d9c1b782490cda0ab414382191bd23db40448433126e018a10cc2190002405c777832b1ed1086600082191b9a37246f2832b853209cc49680628433000421982191dee3b5414c85e900b64c9494b421980c6000449b895704e60a6475d40638c1e4a02024c0011dce3cd46ea8ec31e7209cc9f6400d801e199c007804900c6020c124837906de0ab400d85350a5e13e437b86f50de619cc305860f1c6a16d44e089c71376255c322800c810714d429784f900020de41b3836f0cce19b433982ad050e020c7778f031df6106424184e71b31020e04180890532304c60b83f3183502260008ed904e63e32041cc0718060fcc605406380020de41b3836f1d8e3bac03186670cda0ab47aa82871ea20a641398bfe80c7000476382491bb200dc02d866d1ea2171413991c70efa045c18d86671ea9012629785350426485c031400f801e012435e8f6080c71bd437985f30da1003e0318f89001e1bcc04184e501123c1c11f8d0913223132044c01b00c63e2404186f70dea1bcc0448fa70be2086430785b5138e139437a86f30da2264210cc01b00c63e240448fa70be2020c27280491ec2000477086f70dea1bcc48c8c4d249a16d47d685b71e8a08643c4925906061b0436d8fb08113022431f820f06f20dbc190c2ad08f5022600d863f041e018c7c486f706f21bd41b782ad0532255c788408380c63e240248f61001e02240418fa70bce0cac3ea8791064211f478343218a5e14d4190432ba3fa0ffc783806723823ada041c01b0112018c7c480491ec2003c0008ee10dee1bd429785350be2020c48c924d0b6a3eb42db8f4504321f3c8fe8f070643470461785028433011409fd173233e021c35081ec810700040418ee08113018c7c480491ec2003c0008ee11892020e11f82491e0e37d48fe80370faa1d143f24063811201247b0841f001e1bcc6178f0701061b54181832100c63922041c0491ec2107c2f084e5010647f2044c6e31f61020e0008ee10fa6206409f406d825603c2024c0491f6214bc1b783750a6a3d140368eb709fa13ac39f8f07066e0c4c6aa842b085a3e2413c8df480db01247d886e326723e22024c00f0dea1bcc2ff91e91d6e01247c48c2f04261b4478384e500ca01b4181800f00023b847a285cb251a0674747406da0e601c46fa842d1e8901262ff804920e237d2024d1e91d6e003c0008ee1006e016421b80890e76045c617858f1e0e0c0c10c400f801e3c9402482130dc9003e0368df5001e3e2404181e106563d8493680011dc23c9401b86eb1f5a3d1421785d31f361cfc0c48eb700b204a2007c08303c20cac7b0926d1e4a0004770806d1bea00dc2e78fad1e8a002c3c187c9001d0cae00d808303c201b479280011dc21bdc1bc86f506ce0dd41958f890bee16d42e785cd28523eb49258f9b050e0b7c1398c7886570fc404186f50a5e0dbc37983750a6a0cac41a83308657020c1958cd081070c0c0008ee100da37d41b783751e0e0cbc19691e91ec249643c7924f22ed01b679283790a5e0dbc1ba8535010601ac037807100da39841558f071ec23adc1968297060e1a547d8850309e23352041c0831e0e497c37a852f0de614d4274883509f113a67b086bd09d23c94a4a86e58dce3ec2274cf611e4a000477083670a5e0dd429a8eb709f613a40cd8e8f05ee0b7469340839e4a065475b86e51ec21af404146e586de0dd4107832d0b1e3adc10780011e4a14bc29a8fb109fa13ac41f824d25fd1af62098f448d2b000437a86f3181e3c2476f433586de0dd435983348d0b12ec26c407380360ef412d82c720c638cc0d78365237200bc03992668b930dc41b182f687fb006c0689418853f006c2ea91ce83df006c02a803c814f48ac5c5402382ba4e0a00dc0a707fa006c0118513137e0a7c00d87af004607ba26ace8d223646fa1f1c34703d10a7e14f80a70b910a7e05383fd0036145c4e1401b814e006c1f1829f03a649c405384d507f9193e24c93e48c0b0e143fe45eb824a4e122e4c50d07f90bb688e884922220bb49c645c7870a0f622e0c3bf0e2116ee2bb93588b5f0edc2d745b98772456a00dc1cd003516c606e82848b5f0d0c99645a987a2094a266c0011d86133476d451d86f214722d0d14f23790f561ca83d48b2b09cc7f145918b7a011498b458ba6b64eaa2bfc0f70afb02fc097451d80020a1a288c8b728f514061c782750369135e000837906ce0a1a269c2c71f6912be12d83e187820f82244c49d0af512161ca83511dd111b632c93c2851b3c6c196401b80360a32235c3430121118672d83d28817000497e43fd914e008c14f89c487df0d0434d838722be0d668ae884706b2251206fc0df18090f8632c82b087bf449c93a431f87520c7a1eac34324fd0c7e1c092a3254d0c66161833d0d760c62177d13903650bb60b886b309fd0a360e3885a814f) (ReplayFast.packedGroup 6 0x51fa01fd25f001f002c041800f086e10ac6ea400f80160024041800f0dde000475f8dd11dc63c2c2f1805b0232018c78e8663007d021e19d920681070024005819506de0dd4196947f00af14bc37985350b1e48fa024c4db0d55002e0058057009101e600d94091e210176a0681028093003c00480790c1e1bd404191ef00f21734333867300ba497c024405d80020de41b382870dea14bc37985352482012441a805d1e1e3b1c79481131eb101760008ff90492372476d8ec300ba404a03cc01b0dee1bd403c408380361bdc37a836706ea50a403cc079250216d42fb85f30ce638fc3058083024501e62d5944880af002c00480010dea0d9c297836f06ea14d40ca819b05ee015c023812725820cb410984fd04f2021c8f78078810f14d429784fd00020dd41b382f7010e022474b8ee31e422044787408986de0dd419680890dce3ad2044c0891e063d742f792c681130c2c2758d0e810f0664735405780020dd4004836705ee003c1bc85270a6a0a14336800d00ae136c04385cf00f231e463f83e51e7a13447374079800201e2043c5350a4e136c000837506ce0bdc37a86af0ce6021c03cc0791d7e3b6c1708e66810f31e44989281040901e68ed82df05c639aa02bc5270a6a14bc29c916d06f20d9c000828506ea002417b800f001a015c63d8af709b64b1465440578ce611e2005c009001e00041b383750016015c95a824d00de01e404382f700360004768837906ce0dd429a8195014602747538143005e022470d828504e2290a044c0ad1cf6000476881d7016a393402f93071e61021e0cd800a80f3002c0008ed1010e3c5202bc00b00023b4478a8f3100ae01e40438c2280f301e4005405780ae104c7a64057801600047688f1500f2015c043c2dd1dfd01e6000836706ea3b9202bc6f506de1bcc1ba925f010e3bcc78a836f06ea3e14197813c801700047688f1506ce0dd46f08253006e01e417c8f8105be002c611877d022e015c92f851080af378478a8ef300b6023418d8f851efa0224335805680f300041298de11e2a03d403c8f650866497c7798089066a3e1207ac0011da237841298f151e9a51ec02e891901ea3cc40f58e7b02363e140c784928237006c0008ed1006e1bdc37a86010b6a174c0948f7881eb3c541bc836f1de60cd47c2847f0bf20c847be407986de0dd403c925f01120cba03cc00104a63c5427180891de63e14184800104a60de41b7820f0cd601e47be40898dea0dbc3798375010f47a42ff832d0da50026004800f07a216149114085a75a1eda02bc5971eca378420e8f4c8073154c7ab400d8002003410c8ed4801b09cc1388e1e8013003400080391da23d9479885cb0012099c02b8de108521f7408f805b1e9a497c77940578002099c76885cb008a471c3c187c9033e39ec21282a08013003401c8f311eca109400680391e62000476885cb008a002437b86f50a4e14d402b863d08b61e043e5872f03da0b5435484d905aa1bd4357869b1f01015e00680011da2172c02285d31f0249843e5872f0d3607b201cc009001e000437b8039202e3cb402285cb0cc63db42ee80571d464abc2c8881508b6467c31e81ed0ba61a6c7b740578002405c796804504ce1fd48cf88151d464aba01cc1a1001e002404484270072015c3318de880af00046e480450b7a1bdc2ee92af0b22205422d9173233e021c04281ed04ce18f42e9869d1bd900e6007800d0012022402b81e1084e16f400085390a5e149c29a803901ea198c76c92af07f62054943917324da0bcc2e984cc81eb003c0068057262a109c331856724be3d5202bc42700020de41b786f3049e015c75d8dcd189a4c543318eeb05763bea02bc4270b7a00041bc836f0cc60ab460982991db237a402280568113000476185bf0342375421a803700ae4c541958ee68013003400083790a720d9c29386f3050e11cc0048f2d1d863cc479a81d70b8a09cc07a8ca5193624e4601862908ce383c044824f1baa30bc01b8f410fea177c35a8206811308f404440f59d463cc2044d2251dce51e472140098a4e14e4239800d0002002404485d901ea04fc08d801b027e000437b86f508c6109c03189b70cee3b6c2da85f90dba3b7209fc01b00020de41b382870dee1bd47688f6504e6118c64d893d082219dc6f885b481eb006c293853908e600041bc8367050e1bdc37a85db0b6a03d47688f6504e6118c49e40f583c2178c7518eef08c626da044c00d0012149c29c847300020de41b3828701ea02242ef85e31d4604fc2318c9b04e63b746178eba827f3dc46178eee81eb00041bc8367050e00347688f6504e6118c07a40899d46170c0008063202e118c0008607262e205402191731cce0f9c17884c50d55018e2e1804504e64ffa004c0011ed23b547bc80450b96109c0318009241220548b9919f010e07b426282d50d5500262ef85e3001230bc77b406380363de400086f70dea17647c880630bb6178c2da81e11ded018e0008ed50b960114904813f10290036007800106f20d9c00685f7047e30bc336924d0cce19cc143806301123fe400082491db61b7c76e424984e6300a044c5270a7211cc1248f2d1e6a0f5c912808908ce383a1ebce350657497c794424980361bd437b81e10b6a16dc61784251ed23dbc7b886811eda000480b81d707ae185c2f2871f0efa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e2118027078e07143db8875114613ae41e93b289d30e9c1d188e0804f108c1e387b7107a009c498913f1161009e1e387b7107a009c45c93b311a1009e1e387b70ed2154c2808034803300640ef802710d621e4075885708fe0e8c249803489cf196415644d1828a5172266d3c11191120e1e4803d10fa0ce41a68353033a07144c58975117a0b0c90c84df134d108e1c0838312610f3e45d88b911a2233418c84228793079495a940908c2065405483cf07921664a0f43c991020f2428b88a2879321e419f83a310d606540ef81c910ba139c42b83c902ee226c26688870952120a266c6ad10d5120e2b985ab0b66155c276866d0e2a11e436993c6879f118401e887c879340e41388fdc853b46c42e3409982ee410a01ec09906a21334a04809903be00f41af81e51dc909a682d82732161026613488d701322172134c03d077609a44958099115109a601e81cd0ae206a41db83bb0b5616cc0ef86d3079221d443c826910d50266051809885330a7414c900884d31ae41c4833d0f6209a482e43cd8d36237a1b3c69b12f10ba62528472807b00f41b381cd0b4616cc354847f00123eb41e882e910c50d9e01e836703ca077c1a8839985ee059478b403d8732120c0f1802103ca0f3401e4399890613a426883950b4616cc354829f072a24c41cc88b103be0f3c71490bb20f60514a3644d189061344274c1e30042079401ec37d0356139c01e44d1879e0e6424184d109ce077c13a8594892709d424944e78032009c09380ea892709cc7f044838926078c0f2837d039a120a270c69b0d3225ea268c0032292124c2668399072a168c2d983cf0d5213440ef80a310d611fc791827120f513460518856892707840ef8493099b07344314493879a092a04cc1e103be0262241c0190042009c0d580eb007911fe34d887488fb243c0a788ae80670e5c00c81e303be009c019943288f707840f291aa88c3028ca044435867610be4ae920a8847072445543d3874e0ea447f43758ad24e344ae884c85d70b0c90c42e98c224ad215cc5ab03c216cc0f2832d06660efc368429f8d3624c2141c69b121d08b62b285710ade36da0f9c35f065907ae2928624836f04fc3ad41998d920b8a08fc3bd04b60ac40d5839f06fa0b34167829f01a6038c0174119813a07cc125407d8cb21c4a02acabf0d722a1a026c1cd05220f0c133819906ca04641dc8e3304b60e541b991b9023e0f4c02682fb05ee07c433380551ea601f40ef8073245207ac1168ee9036e30e435d8c64845b14c429b84f8836f48a40db86b916d507ae0018def1f063d6c21185e1104a47ac15c41b78c7e14c429b8e7502e2140c51d89b5145d066608c83b91c66096c1ca914918e606640db911703fe013c089811e836f0ee41ca83d3009a066414182fd04b631cc2e9811b0cc606dc765411b8562046c15541998232418c1dc825b072a31cc8a49301226e0a142ea82e9045a07ac0fe85d50772164c2dc861d0be20662116c22d09c616e20f5c3b9072a096c142913703fa046489582e903d6418c7cc810b06ea07440ca80ab229203dc17593010baa31cc1e98ee90226389433881170b72180427f90f5085e10d42308471943e127450e44619e1a143455e44359502127453f442f944a2afc54391b50f590dd608c83b9072a096c14281fd226e418c1748f99225607ac08582eb260201341e9837509c619c42248719005a137c9ec8a9e86eb0ee41ca930107a6198c2dc42e9872a0ee498083d30cc606de90f80750b71013612d8119072a0ee40268e0106ca0df2026c3b904b60e5408c804d1c66047c1e9866b036d01f603b807d055506de12d8375222e0e541dc811905d20df429481b70a7611ca0dbc3b904b60dd488b839502320ba41be81af036e0734967402d827200b4213c0b11f7d0dd61dc811904b60e540268e33023e198c1e94119872a0dd437a800105f2046428e85d30d4e0e541ba800105ee0ee41bc8119050a46e41e98159080d04660e6839506ea000417b82f906f214e437a852707720f4c21381b7007e03c415882ab023219ac2394427872a0dd400082f7028a0be400486f5038e059435394290ba637cc0068c091e0a2b6a203c00106f214741428663023d0fee16380730dea000428e811905f10fc600e801301d90f9e0bb833d0d760eb489243d792c607021e2c2c727310cd611c8eec86570594a2e4321858e0d1c17d42bb85761d9a185c6c90d86020a184d3630eda171a14fc25b053d0bce12d9183053f0aac8a3829f05090bbe1c282ef0b8d0bc688e911085c715dc38542df8ed220f479f912f0df50aee88e91be85434ee48df427984fa0a041be4249813e0254017423d80ee101a116c61d0bf6020a103c84d109e1da43bc8206843320ec422911d0e6a081e0e182059e7e11c40dd41ed86ea0d9c00082f70d5d06160c0818507f9006e00d8c1e83d7006c736419f8036375a0ccc01b1b9d05fe00d8dbe827f006c600413d80364e52091c01b1b81047e00d83c480ab006c02a411b8036473a08cc01b02fd045e00d93928227006c3fd410580364612081c01b27b903d600d9380816b006c95f408d80364832044c01b23ed020e00d85b4805f006c0174063848a4b2a02dc39508c100fe0268104801f4ba4198822c801721247464009801e002c004803f0dea14bc3798535106a) (ReplayFast.packedGroup 6 0xa361a98e9082ff0de40bf42198aee0c2c38741e3859e1a3a0efc25b11b100ce0708e9c80431474019802081d30a6480a82972111008628e81e303be03a4a198289222e0e7c05f82190a9a086405f802083ab0d047ab40218a6a0082074c0e90a3a0754146835f0742078c0ef8285017e189c31c82bf110e0e1c2a786fd108e1cdc1e3833906820e6443a42bf83c6077c2978e6300410a3631381e303be18e4146852f00420a0c15f89691cc602fc142839b043214a446e42bf83be078c29783a500420e140d3862703c2077c4e580351076211419c873507923cfc10c82d905ba1d04149829520aa198c829428d910e000c2d585a303c2078c2d981e503be0afc1be801b073e08640108871074a00d4431843506720a3443c42bf8de6002423e8863070e153c30886fd256a211c108c3391289075628e81d5017e189c73188bd01ba21f20eac51d03c6077c142851d073e22f43138e6301d20e6c4ba89cb108a1cd479f8639133e030c2d181470076254c2d986a90d3621f442a81e103aa077c48a82bf08c2028c1278797069a19b4391898b0422422a074c51d01d20f4c43e88e503c2078c0ef858f0ace0a122c7c1df03c614bc45e823711ca0784a19856786be3b5c14f89b28a9b22f429ac55303761dbc423915e87a71474019c1cd038e00ca074c51d03c2077c0748535053e0f4c2a6833908c2235c2b3892b0b2e4adc241454d870a077c1e3895d0f6d14d60ef81e30a5e00821b3c11d050903a60748366886b0e1421a436786ce18e4a19835f200911ee0ce84de86cf077c010829f03c2078c8e48289050a189c1af82ad0cc20d9c19c92e312560ea401a4367a56a218a074c38703c6077c1cf828501d250cc313829f06ce40141de847b06720e642c8447b83c249d41e787b713ae20f423d4367853e189c1b388ff07520f1c3db883d11d611ee2a7932886cf0a7c313833911fe14d423d884d107a0d9a29ac29f11fe158c0e488f888f70ce49c686b308f60cfc470436783ca077c37c93290d22153c17c83668a5f0e7c2d8451d8032240a1e7c3cf24e913a63248c8889cf15447ab429f83c2078c14f44d1833a136a23fc54d029e0d04177447d87520e944b744238cca0aba1e6c3850aa206ca10cc21912e90a7e1e084e68433008421184c50506260410c86ed050626040108423098a08641e683a7053d086642981d51c52144441d911d11be0e9c2b281c32222017c099821888470a0c23e8423130111f6141802108fa144c29488f288fb4b144f4432b8d221342184d3af0b0d0a0e184802105060ce423e834709d211fc195869109c30e14281447f86120a0c010847d068e13a419c8385078e1edc41e81cf0a6911f619c85a30b661aa428e84e1070a11f428183a711e511f61c28503258a0e9c46f42838b4616cc29786a9061200842c7829f050638a40a2945d08fe4b1423e846110e911fe1a0897a850714bc141846108fd0a7e2a9838503be0f1c28180351eae1edc13a895d053d16461a0833f12e1163e1d383a90b1e133447f452f87320d7c2974309861200842c884cd03be073c2cb888b10e246fc42e459792ba1dca2c8c309099a16440e788708b230adc0e7886a8b1f0e9c1d288dc8acf243c48183c987360f22297c39b039e4014a0f43c983ca077c1bac2f905ae0bda197c03504ea3d5a184c02106ea14bc1d485b30b561b440f081e506120ce41a08333065e05c41af839911be25f49b1911b23450e660f281df07310c2629783a9070a077c2a983090a060bbc348869b028a0f244be430987520c22297c5b30b561b442b381e103ca077c19c8341065e14bc4c34567870a159c3db927511fd159e2a981df0ed220f479f880b22be0514348898707930d1c17e437580420dd44f889970c0a1ed488e887b11fd0dd61d483750b8e1ed44249363131e44244f043758672077c19f898f12261adc1ba83c88a6b441c44945278aea149a266c57527790f3e3da82e7a23a212424142b9867600ae1c389610df5008615c88bb07460cfc2668021057222ec19f83870b4616cc455802b0d5222e434d82c30a522344a2e814505ce1e8404cc7b70ff900ae01083cf057222ec0ef816505fa1a442b388d10976163c2a79181118500861e782b911760cfc2d58021005616cc46686d70d76063404c88aa879f0ae445d83870a6a1ff43db883d0b2222e434d8511079d163e19f83a3070e1ff426687b728ba20f471045358a6a23442a2858e8acf0e1c2b385108a6b168c2d9858f0a96153c29a88c911861aa42cac1652261163e2c7859186a622ba2c7c2b911760e1c45c915f0acf211c29cc7370ff914d62a588c90a3b0674a2e42b991560ae446681890a6a22e4294851d11a114d60f081e503be0d1c793852f86be0e62294c54507bf0e1c1a083df22bd0ae645582b9068e22e434d850d11a20ce41c3831f24ea23543db8575107a1bec2a788c30a4f1c5427642b989ca0ae40b8856b074e0e1c29388b906820f5a293c5270a122322293c1e503be059417b835f073622c445782b708c2401445a451d839e215a288c5451d71140e7bd83c689e30e140134483991244f49d5401987920d4c00c85a30b661aa200cc48307920ce41a6835309d20062211c51312f5009e2b28547078e3d5c3da87bb017e44743ed81c30af603dc24c812e8033009c0e481cf0031)) (q (ReplayFast.packedGroup 6 0xd4402642378736096c0f89137046e1ffa2d7c56f155d072e0e58aba8297058c34d805f227e38a4422813302961cd40be81bb255a1d8228fc773109a191c8d186b302e216ba1eec5530ac6144c2bd8ab509320ff21edc55903ca4aea170c767100220ec0dd8ec50af5058e2d982e10db616cc30a88e70dca2404170816307b61bac36a43db8b66058c1708547034e0f741ed873711de158428f46eb8c0a147447146158b661baa2f3c0a3025d16ce38782e10aca058c2a381a707ba0f6c30a83930a3e1f9c2d9877b0ede211440181b510161bf42bd80bf1d8a20dc31385e70932273c4d48e5f0e2e27749dd91bf12cd1856170856502c6151c0d383dd07b61f9c4228615271e137a30ac2e10aca051430a45e782c60b842a385650bcd1c3e17085650dca058c2a381a707ba0f6c1c986150a3e1f9c2d981450ede211440181b510161bf42bd80bf1d8a1a4441b86270932276475e89ec8df3029401346e587ba0f6c170816327aa213437c87732756158c2a388030af6322424386e5039a223237cc6e50dd7073442f46e58dca0b842b181630a8e0f741ed93d5100615ec3b9884d11ce4eac644848713451b96170816307ba0f6c9ea87b7109a0e141d4943d0dce0f1a30ac163034e0f741ed86148d5f0e140bb856b07ad176e161833d24310b862ed88fb13ca176c35789af02c60e4c2a981a707ba0f6c2b787e90fae1d9c3da883b0ee650d479f91bf017e25ac75c92750dfa0b84313850113064c044a446d18dbe1bea357c5db0da1058e2ed81630d5e234a36ec09d21f2024c01746c1894e4af20b1c5450d82231c36086dd0932127424f8859118a22fc052850d119e144c46584bb2302110c0b18157080600bc0f2845523851b762b0857b10021b041ee83db0fd206a445646c18dba144c36040e581aa039401746dd8f5e0714286889c86b30e1c2a283590a211b6e28688f68b5712942d546d58a2623d2368c1cd11491b060e288948d7b1b3403e46af838a22922fcc65925cd176e2fc85da8d0b4eac2438c888c2b3cfc2a992da865720f43b48f3f0656202a2fcc685039e223430a856f0bf11a762b9925c8d2b041426d468b8b3a1162342c1cf10bd1a063b48dfc8c930b1c1a387c287fb0ff43488dcb28c6189c10b91c28c3b0cfc9e046178d221bf43138dca8c2b07240e788588c0f0e1c93a45f98aa6179a2f7c6df0c8d179e1c381a907ba0f6c3f487b51076179693a86ed1d71178e36684fe8bc302940d145df88aa04122edc1d1039e21fa2ecc773237d17160fa860f04a516f6351808282d730140b5839d207609ec17b45b584b60d841668287228e013c01744e9a23a212427445b387b60f743eb45b1877a4eda2d5c55902be49c401092bb097e12f408180d50492168e304844a87fb1564714880b028a211477e92ba8617151497690dc85e70ea41c38545078e1b9c37690fb28790b9e2bd85630aca0a7e2898bf8850718e48b4405180a2499213cc3c122b5006600c82f28433006410c41b7803206da124c0190491061600c8184841300641854073803201ca0f2c01907f9078600c868a827f006409f413d803204f208bc019022d044e00c8112820b006408241038032040a07ac01901e9020e00c8082805f0064017403d84f20822010c2e90a66460200cc03d0042006202ec735036900f601e81c510c500f646b803d122a078445782830aa6249c0e98021120601740f282b704ea2424994829f10760b9c49541e58042240c15a891d0956398c313847680bb24541d385530042240c1c381a903c2079405f8127036a398c7ab876706724474888817104da01749168741060a244a01ec03d0043099c01045998aaa12b42c34591909244742b885910381165e87d94568b27447442491a30b234de4323458f83ea1ffa2b3c4e32881102e9b6822f0e150c9e33d861d0cf9012e037804b0bae102a191c32706460df22a6c13300be1c72281c05f015e1c921fdc2cd27610dfe2a7844d0a3d0bce0d680f506c9047e1de93d704b60aac11382f30a6a15341b2837d06fe047c8c183fb08ba159c2c78ac116d21a6c1a0850307520f845bd458f877a4f5c12d82ab044e0bcc29a854d06ca0df41bf811f23060fec31f845d074e12bc2c78c2d121a244456e85710e0a39d47388553109e1d9c41d81b30ef208340998c8900be081a2c7c3a70d360d0493a85030f6a49445754567877a4f5c12d82ab044e0bcc29a854d06ca0df41cb811f23060fec22e8b6d18422b8492b83e1188115361de918304b60f849eb82ab044e0bcc29a80f5035a0df41cb80e1023e18fc22e854d15c22b945758ae70752153c2b68705109e1f6c24481cf15d1153612d845d077a4f5c8c1863f0556089c29a80bf01c20bcc07a81ad06fa0e5c1f0827f0aa606ec4ae8767109a200c2c7854d0ace315a2c7c58f0ada49445b9458f98ba15bc5bd45678a9a317424486148a9b494438283a916d914d61de86f523061bdc12d82ab011218dc26b42f3877a0d8416682cf01ea0bca1fdc39b07f514762bb851c87330e041cc42e98ab20ba20f6c6f503d909e6000827881631084058451d83124c4a23ec0010b2502062aa808088c30e5c8f3407d878201f21e9c5550d090f262e7922e82ff0dac0bf439986761ee2188c39d1f2d0b660b08e30857f0da4a1b42998b9a0c4214bc5cd1de9) (q (ReplayFast.packedGroup 6 0x212e291884a90cf200c4ae89f687d30e6c1f4486395561274559485f8bfe17cc224485d84120b8a42dc4bb09f201ec92e485987520e8c5e348578a262d4242ac5170a262d02410c513140d1d362898a728c5b1d34410862c90a73eac16b913090a318e423b483f9436127c50f48358a2e286a418c517153520be28b8a008d7b15dc35e482d8a2e2f62415c5470a822cd2412c4fd09f2061c83648238a8e150c59e481f8a2e2a2a40ec60f0ced206e0279214902f29ac54892c513fd1d8e3b9911d0f6a1d8a40ac8151571038e2bc80e303a5205650692c514f1204e5008a9d258a29b23fac35f23a11f1676481a28f5327d450a92c514411a863d480d7005d038e3d780e30aee0e7c3508eb30d9a462c0c4866327b208cc27e8e7d09861fd43e246a18d424f64406881186a6208a406c51314711fee2b28561143d1f0e52d91bf151d08be0d1807f06a608ba350c5450f861a823fcc3a725491fd61cf80d3011a056c0de46a18d4228623f6c56527411f9e335918a8fcb144c66f47e383e2445a3eec56517c51f5634d86991a351f4e32886248fa3144c55684d514c51f3e2898a828f93144c55247c78752200472788088f8b034c14546a19442285c3508a1481c71ebc9ec87af0f721d4407187c38a262a442948a728ea3144c55c40e38f721d4420180e30a46148439e87b50f851d463e286b31cfa1d4407147c58f72191c42887370f87144c1798a9081c70e7c0ae92f901c508ce29182328f832a5c1068ab88f7b189404147b98a26288231dc513152118ce31d863301051ea63d4802e8f672a843d68a1a889f1b3c363844e8f63499422347ab8932112a3d4c08d25111a3e260868e8f43144c6d5479ba1ba35223c8c25b226e1e5c76787908f3306241f1479786a607c404993be810f0e04043479590121cdc9524183830e060a071c1bd01a7034c07147938a26368a3c8c0d3005d1e1e2898bce8d430cec350802a8307060c0174023873e008a3c1c3b7268d177e0898229055d0ba6113914a804348dc1748021288a177a071c0e3005d1e0628b8bdc8efb05f43bad23d00211dae8d88604885f0cfc2174763870e47cc93a475f822e19d23adc38b03691d661f8920e8ea7183c36e93e28e97453c3bf47298e2e4eea392c5650e511c7e38f87248e8b15142bd916f23791cee3b491188e5b44fc3b891be8e5315845f7454d8dea46920b1c1630a99140e0b18502840f058c103420582c60812393c1630e5900460b180108e3b058c38e472582c61fb2391c16310191c7e0b187288e33058c391470fa23a46fc6d246eb888217fc60c46178c7248da1a1c6170df508de1a182368dcb15bc6da46db90923aa2237c7b308dd16d608b85b4862b1dcc3ba879d0f520c52327c563093a16be22691bf020219148c8416982d2288a1bac39b03e20b1c1ba430585ae0be2160c5450c9d075605f81d483571274322943882d316bc0d58abb039228241c982c102d2133453283b103a22a4c1828773223a1da441e87b50376272c1e380bf0c4e47cc51d8ea114e90c160b484cd0db629920d5c2c1060a299412d81ab02d21c5c54983e1074e1b561c380f71b8e147a182c3050da91b6e8df8aae860b06ac38b816883570b040b486f3060a06ac1cf86db14ca0f0412d837d04b60f0432c81b922b640d43468601022e451a36dc305038e1b565498aaf070e0ec42d9d1bf065f447428f43058af20b040b481d307764a4c51d42c18b5e0c142d98a51065e2a4c1c183a70582147e3da883b078e1bb428842c194a20cbc54983a70a8a147c532816914761b54136852914ea19641c18305035244743a081c3058203dc9e18a85067e00ac1a98e448dab05a432c8545074e4ca43f5883b067e44745428ead0385193e8de916f0911147e1978a93056e2942197c1c7060b2824528851f152616bc2a983a702d20adc5328659071e06a430a911d1476070c0e080f707c24f0c12a8a850e820c14197451f94a216bc0b48aaf0e2e147c53a8a09056a2a9c2a9838f0c2a44748df8a65099a19640dc8abb0daa0eb454286cb0d8a040c89f86790c9e211236acaaf223a46fc53281a9038603dc1f0825506c61d0477482c306962a1228fc48502d32af40b48a6509aa2aba187c3b503524474424830f0e8108de1ca82c70bda147a0b4cabd02d2294436a8a75072208dc2b881c7152628ec1a085c7079e087454246d5846e15c40e38a931476171c54281cb858e0d1473c4169957a1b6c53a838d046e0e7c12d857103be2a9c2a781cb15261b545428e5306761dfc37e911f079e2ad4313863f02d20a1c3af81c90e3619d236ad2ef1475072e36a81ca8db708dc1cf81ab0ae2013454985c707ba2a122e3c38721e21db43fe43dd84b60ef48318ed718e6135c1148116846f28241ee8a93070a15c41da86db14a2096c11b8a75256e1c1431f86e522a647cc1af85c725be1ed2372c3b50ee61edc64483c701ee0cec15883bd15091b6e50483dd15260e141da81a90c2a28ec88e8849090608745428e53061e272c1368740846f08dc51d43dd94120ee444c8393248e29441ee8a750c2a44747a3814ba346052c64446158aa61d9c41d850113950f7630a8351072a491c52882b5154e0ee41ee88011006512c96f46d58a8a0ee42b8825b03be4b7c553880109122aba30ac1d1157516ce0e48aba809b) (ReplayFast.packedGroup 6 0x43401745fd876e16d656882b5171116a62bb820900f909961328b3a85c30e4c2a182e08b2315dc394458fa5be47fa26bc69b20b1122e26a8aa289131c5c8c544718ac21f7c1d744618ac2158c5f94457a4be50ba101c6a502da080a076c0ed09f100463c68010880f281436c8a4c87af4fc44fd43cb941a032452a43b78ac20eba0d5c54303550ece1d686ae807b175401e43af8a86122218ec31d1d810b7631b881c84730e6c9c3402386a6008a0b5c37102d5012e11c804a82a30b740a8437d874e21621aac01f02d10cd612d845c86530e9c1eb42ed8ac60bb2039c39b00e50c961d283a9074e2e92169c76d21b90b4620687b6854f0a9c6b8849f1ac90a9e250849d1acd0a0e36c8c9084cb1b6464c422581ba30120bad1bd1909039e2b085651799038e1d8887c819b202c063813702a61a4c04ac75d0971022607a913680df0ad4526405b951a1274547404f88ae0992026c38d246900961c981b4803f038c1cb805b004a013494a81c70f06013c230801e809f0ee412d88af1f32004c1f8888c804b038c02d83b904b60e5c38b8025050618e406b84d7050e40d4333804f069601bc0ba920f111e28fc76b8a0e80df096c2c7404f8506096c1dc90350cce19ac07380d703060e5c31c828709ae013402791a7241e0a9c7a985b50416167c44e86a0809f199c33586570506039c06b8183072e096c31c828709ae077c02683b902ea0cd4168820b012a138c2cf889d06fa111490e925d019a204a012c0e300b6013438b83b904b60e5c0378025069606240e3854d01a6045c8b484d710360a1c05f837d02ea4d4c192804f0976489a027c8150f524b7c3b381bb10410096071805b00de1c5c02683b904b60e5c01280f7234e0054203837d05a64d1499b859f0b4e013c1aa81c7103619b4338822521ea11c492391710f59013e12d83cb1b890096071805b00de013438b83b904b60e5c90f81750ca6195c331866b0cce229c8b484d7050e013c19a809506aa0094044868d0d12089487a8471248e281411ac49d1405089643190a6812b4d3c7cc406f800622941b2405b81c60e5c3e8809506a20594774806f00b607c445a420193f61354502406f81c602543e8816500de0e5c1a88ee9116901be1a8839707d219b4037409581c60e5c04a87830a8a08941d780e3072e1e0c3fd81150fa2071c2a284bb0aee0eec2458ee91136203c94988ad033a065c03f86370c1a080433e84df23c21264433857a844b025407187d1038e151425d8397076615dc2458ee90caa22b40cb863726b2466411284990cfa228c2e78fa507e108963fd85450af62004401911d107a17f445b91bf1061025607187fb0fa2071c2a283970e2e0ecc39d8645076e0d2c0c48225065215ec24c80950c7244c47d5819b23ca4f2c225860d0469025607187fb038e151438b873b065215ec112864503120d2c1d9839708e220fc2c8895f09fe1b1c36792e9022e004c04a87b1243516461da859123fd0ca64008803223a20f443885fd227e20fa112c0e3072e19140c4834b076e1f4438b8545076612ec45d80a90c22088c11285c50b5207bc11a80010a9a0ca435492268c8b038c38b854507660ebe1d784990c8a22d241fca5709aa29c239dca790e7648c45064645917602a4308917908910ebe3fd857b1002200c88e883d0e7617f445b83af08be135435c8a80876721bc41893e70c8a13541d9883f117122ee05486110b6922e68d98a270fda29a45138101156518ce41e8632916f4ecc52b45fda76628521d7c3af0bf91cee39d8a6880df20140f88e4103360bdc163806e8fa31f4407183971dd20d5440648b5945628dc51f84d5141d22c697c824890532ab45408a050bb629c218ec95f10520c7427f473b956646fc5134633a6be1cea2fec3b314b101be0378195110d11862308077002a3b2c446446188c2065c1cb8783009a0ee412d84ff00ae469c458401f88c20ee412d8397243e05d42fe93410c6601343c18f9909c613fc00f88b1a66e3ccc1be48af802a1d64026888c915b194445448ab8ca2020a44dc39703423ba2198c33109fd22063078082840322041448201113522a61dd82188d43096c90e82d309fa14dc1be45b586aa09422c7c2270b6a07bc1be42d184b6456410f811305a21a821e5c20b0cc60a1a069c2290795022612d821f0b1e034c16880889037096c1cb881a914f0ee412d839706fa198c26b48a58c4e36ea2dac2cf045216d22f1c1890bc5228e2e69242913f10042f984fe913b1484935489b86e2050c04648998aee3aca44bc59f22ad0f2e367833286631304369427b83e2172489b423586e2097c19886c70105078e26081e281db08d427d4025838e0f2c1cb92c30b52201490980ed04f600949a5407f880601fa44ac43909fd0fee92f9079066507d62918521046641e427d418b83160fea0f1c6c703c504a60fa824e806f00dc094480f8aee203c8bc935c903745a440d82868c671bd431984d683d7097c0f54893a67213e2447c07500d60942446c25b072e4d848b4488ba8e61dca444c1f11bee44da443d179244213fa441c67b064e197a440c28b0baa0a1243fc43708563f0243ac39310e921f608087ec90f319c49e5811690ef144c6c34875a8e62132439c577277521c650289fb237e27d2437c51715411f463dc87d10ea121ae53191bf1559)))) (q (q (ReplayFast.packedGroup 6 0x3f626a8d6681f320dc32f87e50af208bc38d825f10a224ac1818595070e0ec42b285451242249c42b89150386444427480f901fa06cc0da82b7026649ec01d89410ee92146428892d89764faa428c92111d2245212fc39b06aa12ac31c933304be51d2117c7e50cbe20dc324822f10a224ae2ca876c92530adc28b8c9c8edb15141c383b10aca249c0e191bf2222215c3b687b70a261da44ed8858924f0e1c1d8832e9247144c527422f8c924be41ce855d1c5a1ebc0e2815d022a06f406a80e503064f6497c822e8edb0adc3b6492189aa0adc48fc513197124562898db2906f197c3f28595106e21461aa84ab10a120de42991bf0ee644743b4883d0c7607144808393101620dc30a8c9290a7144c6bd422f8492100c1178e7c8cbf197c3f2485190a20d5232fc85302d22f4415b8b770cbe2e32429c595122a214a48ec5131715214e48e8acb10a61e1a48ec1c51431245648a84ab10a2246e28982b71715246615b8b88922b007c9d345418a8e150456949139666135459d47979076211488e873503821e5c79f48ed8a2636ba3f2c8ed039a1f945c9856519820e9c2a283870a3e0bcc289911d199244440e189130a1a3312489c05f19860e1c4a7851d197e1ff419f81730f6e00ac3b48691040a38f458148ed94ae1f963f281cd11c21f9452088ed12260ad428681690b2a297a489c1c713f51f9648d85650a8a1f941d382f3070e147c289911d2222070c0b880f70a1a145c489891502ca46a448e8919123e1784052831d0672009c588491f8a2e0e1c2a2942d12aa333442c887da2721ff218ed2d302ca178405284b110220c7443e491d82ca0d1c2f08ced0c9233c248cc54505e615941c38513074e147c88e91110386245448c891d056a31b463480a5067e009a48ecb0515da0cfc9ba4915870e2c3c680896519fa216432487690132334a489c5170a1a0e1c1d3851f223a44440b88913038a0d549b7941d14b9244e28981c514c51f9648d85650a1a145c3f2891319b2059497c859519b6245458382b505c231ac88e8355102212c4052891d068e06242f0491d99963b041d681c1038605c407b887d80fe21f248dc545172e0bcc1c38ba512362474562850d174219244298b9517361ff43dd87db076e2e7248ec15d0ab614349e98ba09237144c5cf485980be21640d949199232165458888f319d9246602f83871616333c4ad87fd02e61edc3b48204921f159488e8849092e44440e193ab1eae0bbc0b98487121d245e3b386e71efd24560e28a5a922714346704911867e0294278490f8076140a486d237259a4ae21a7c34f1dd124262d39202920751544058aee9203144c59a416d82da4baa47fc1f9282123f6599849f165d23ee1a18b3482eb05d46a348f9a1e22caa47bc4a507f90566424861482834b4c0ac8141253d23d615b8af88cbf07c401945f18a1a144c5ac425f8cfa097c2f8865e91e7129c1fe48f189422cfa477c25d251123b62898a628cab1da441e85010ca923ae15b8c7c91d3151417948e7867e28ba472c5170a263682471c50d02d12386286835491bf4a7c55548dd907a0d0a46cc4ab10a30384428487f8d961b14081847684df154c30a803504de3d5a34ac5590d2906160c2815703c91ac625586b0831b060495440178c4e38e2009c017002606322fdc8d910fe17ea46cc425086210cc7e148d78a9e0f7a46ad32b2175234e06c8c1491a3003c1964079810601e49aa48c5918a362a467c84d28ad2336a278694859b042c9e841f386c207ca0abc2cd02ae4d9a465c5151ad923265a68b5509362d122d7c5710b5d231e0f28476918b13546bf48c3856e2c4a460c4a72799223e3488e928dcb15ac3724239868230aa0aac2b304ba22e208dc36906e20b2c08d408986a602240aa82388db702fc44746af8db61aba172c33b05c9046610e90f9066a0d3408c48bf811e00ba08cc10d02160464017408984b6022245ec71927d122e60aa8161005d1e5e0b88f0081131e5c04448b7869a49ca182c341273507fe0ff83051f1d22be0aa802e915b325c0648b3887670cfc1d948a783b607743a048a58d360e342cb4727896e4dec93b45a18b424d8a0c9c3a903264d8a25cc727097122762aa84dc91374c3430343dd87360f7216fc39305bd2226313803485af07c489b888905ae1722274c4e90ecd152609f8548847b08f420242bb85761b62447c551286922362c290a08ed71ae43b5487d81ea04ba438cf4b23c917ee864842d1f9d08f611e85fa884f04e421345fb8bf621be92f82ae90cf426c7f68465215109f613e85c885ff174417f48598266081241fc3390c0d20c634d834109c11c7e0b8869c8cab151499443f98b3619540db43f787ee0fe438f481d96160adc57b481b84c200ba141c2831665204e2b091bb075d203e290807c8ff721ec64247dd8de60f04719825b07360f849b5810b003203d433f819e81c7127407147d184c21a823d8c37106c60bea3d4ca470db227fa368c49d161909b630a83871ca60c3c13689ca85e70e1c1d482f30a3e1edc424883d0da250f23c6c5610fb91e0e1d483a717d50b4e16987fc829744fc41d911d029513ae27588028edb2be43028c868ebb0e0c1c08a428e77200c1db47298cae3eba357c849223a468c24181711d011a861de91fa8d1327d40648a1080df01bc50246458216) (q (ReplayFast.packedGroup 6 0xd1c03f850d02d215dc03e86c901de044401f8439057e0bfc17c403f807e0abc07b807705464e8a088c513187900fe01f8dc481df14340b485790e3615dc03e86c90d86196427184c909f6148c29981bd01de040c088867308e5044608186010ced02ee27187f70bee112203fc51316e900fe82882ae801b04e42bc880f23ce071c1dc800d0f522d9c97c811102ca05840c7803f0cbe02ec03f93d88177138c27f8e991ee6167c6f3403f831e05942a28579101e00fc05d807500ee13fc74c81ef05ce195c8a882a5066214c463942e7855a0dc437c8f870ced07bea2884990cd615ec156880110060dc488e88490bda28fc2418ac08177059445c91630176098463981ed055a19ac8a88663046611e42fe41ed89c6109c3fb4111801a04e41dc81c716ce1ea4a288545034607b425d84df0d4a1a8c08981111f420abc2e482f50acd04460c380f7022207bc13082ac83df12ec0c3817109c61fdc2b385f70a4207bc151c4990892185a0f7c7390af62b0416f880283db068c0b88139038e1ea4a28800d145e27dc3dc8a39075a03e40e041398f52003400ad451145e28c42e38a3e801b07b40e382c70af2203c8f38015028a05940c788bf07c648b41bd86f506f21bdc00482290272020c34885d30872112c25280f11c52003456d4015858e3d3c1de832125d6068c7c78fb503de062400a83eb05461a8c2ef8202854705a49e4917f0546111c28242a38ce6110c30941ed858e0ef42bc880f0f5221940e9815d0f3e0c4481d8f8f1f6a07b435381bd26fa38b435092f50b5a0a8c29f85790e3619e424c82e71002200c3dc883d24a21f0245fc2c71e9e1f4445c47a98af2203c77c857903a605743d448518aca118240dd4290c251f460d787d0901f0e748d04175875a05d23d4c65907820e743d4881b06223e3c81d81bd22ea203a40dc371057e40d460293c88f5319641e0832105fa1ec41f08dc5002a4c0a2feca290bfa1f22285c8e714611416285850515391e8629084dc84cb09946bc47258f522a32387c5131925180625293d88abf0e4c35c8f4724721eb43b388588a5b19642ac8577235e1b0c364810308a60824352912288eb158423a86bd177d0346130810b08aa034405e44758abe1c92213c60109fd0be61e087090d861c3a06dc52d0a42036c23a4139858e1a8400082f8816315647d2946308e612f40814069884e04e405880688f27465c958470f82fe371237cc37106c619fea14894a85eb148417a465f90363e62319c37111fe05fa2dec38f0a8e06ca101d1ad040616f230bc579251e28ca198c33109f5122e2a28851166d0b4612d839b0cfd037e7b5885880df038430b401f803e037c0e68168803f037c16881cd0fca122c0e3801f0a86038c03745fd856a2082245c1cd003e071c4fa82b514210b4606f81cd0fca0b4406f84850bfa122c55545fd8b2a144c3a884d5155916ce2898b4886ab145c64f434f90b20702168c2d101bd0c7604b88be85a3073450e85130b2a2882108c395069d037e06687e501be0b44108831d0a86038c28b8d991022316218ec54301c616ca108c3a502d20adc5c681c515aa08441db8bee85a303343f280df17a2150c0718d7c81bf03340b480df0fca2f9c6ba83b1038a2d2c1c2870f0a3d033606685fd0fca18cc32f86f906aa150c07183b105a219240c483470a2e0c740b285e105e6367218ec2f312290b462a185650a2e1e4c18e87a11aa6084430282d10af51e861c280a51022009c19f8c30863b15945958b3f067e0e1c28f8329223a05c40e180f706391e4e28b851310ae356c4888d968df346a41c3854301c60adc37c82f30c9232d237ccaf90762321c19f85170df232723b6c513195d197e0ae865f1116071415b89228c6703342fe87e501be18cc3b6879306aa0ec41c3851f223a0ec42b281c3222246fc07b8171063a145c6c640eda2f203b23c9c3870fca0ec428f911d237e0adc653476d8fca1e4c3b687a10a26246a3d0c8110a2631423b6c6490eda1f923c9c7a109aa1e4a48dc5171b1d18ce0ae888b038a1f222fec0df0bfa151406687e5125a18cc3f2891b01c6234c1d8856516660b8428b911d1ace070c0e080f702e20c7248dc0e311b923b628b8b2e91bb2ccc15a8c9091a7007c4ff82b5148d18ce97c8b31151a145c6b280a5096235c426a91bf1af21dcc88e85770ed220f40dd89cb0c2a02fc3138c8f073618cc145812f11a6065c046807726b1222e25d855b09b517f606f87e5019a17f42b2888b0a262cd4170911d237e35ea445c5131ae5197e0e283548bfb071431d40cd8fca033432f888b0bfa0e9428b88dd04220edc416881116e508461cd838710062024108863291bb2b344088ac08bfb0adc1c3854505e62e443248b810ffa1eec3ed85fc9117037c3f280cd1116059432f8545074a2b3c1798beb0c922ef419f893f09c1222e48d85130a2e2f6c4088b74906f0adc5c3465f838a007c9fe40cd81be2f2c50c8787098a07145658393034e150c5e680e7089a0edc17087e910061da441e81b5019a06ca2d9c2b7196103e61c9888a81bf03e432f87e501be05a441b85b290a30bcc5b04837838a12ac1d88387065e46fc1fe8b528b670ec41c385b311d9037e07c865f0fca05a425580df166e151c1c985131b0635f412fd1bf11ba1dca06fc16901be4fda117c2b71499) (ReplayFast.packedGroup 6 0x18402d81cd017a0d42030c06100b600fc0e281cd0aca05940b98af304420bb48988b33075e2cc2176c80110061abc41e8b3b237a14b4598417380b607342b2803f0a8e05cc1a882b5024e0d4415fc38f0a8e0bb20b9c54700b60b540e68565007e059426284bb07260afc15a832d02e615ec24c82050df61bf4348862709ba4a7c290899d054e1b7c06f8d7900fa1b2417342059076211488e8735040905ce1c984c502e6200215fc3930976151c2b284c5190a0eb48988c8f19220b841d78173900605cc060c76903c9018601f805b038a07342b2816506a6028c0df806101822ca411083ad034605c40e08773107a44c48de8b30818300fc02d81cd038a0d4c05181bf00c215942a38311056a0304093c57b09320afa060c2b5071e07340b284c505aa2004401911d0ed220f40da81b30df61bf405f80c501821a443138127075a351c2558ebc862300fc02d81cd038a0d4c05181bf00c215940b281a302e20ad4188832d876a0eb46a8852d1a8d0c460e08175a23a18520b9c8011006447441e82df038215640ba40618aca05946428af306a20eb42a381a302e207040308773081a05ca178c3a70aca079428f42bf87fa14346ba42218a1a2cda093c1c30382017c09981530eaa1c744c48177135504862a283a70aca18540f282f081a705943b78847127e144205ed2f902ca0b1c1a383bd1e9e06243cc80d309be068c36386a5024e025c090817f010600bc1588621017908160e081e5a23a06a40e188a710b106fe1a982c7043a43e47a7933f005e042c130845c82e744c4647405b91c600fc3d78579120a016c471416784760ab202dc57903a6151401f817300b615940b2857b02ce20ec49f945482cf0afc0068353007e05940b3913110c505ce02d800d0aca2004401911d107a05cc0b4887b037e29ec2a281e4837f0d4c0df41e5801a0d4c01f8165072a0afc0b394550d224cbc544417380b615e40e98545007e12ec401883d100200341a98165057e059c8de94550d22237a0b3c3b9072a212488e92df090608840b3405b91c615142b281730af60b540068353007e05940b081e50a5a0afc02d41e58a8a131428b8a55148a4ddc35c884f24721de40b881a301522bd449a839303c905ce00683530aca200488e884902e605a410281bf858e0ef410e90f91e9e0cb499f802f02e2098493781be840b21ec18882bf28ae32320b9c00d05aa00fc0b08173057e291a0b9c4c5148a200c3b48801109244742b283ad21ba07040e1894d1602017c0b9820481ab0e741a980d500024baa0b3c6330d461ec206ac353073a0b1c87c87d11e9e059c017403f807e07143dc803f038a035447140e59556218c3a240d5801a0d4c0728565007e03549ec87c90c2202a43d5874486f3083454141bd8f363602072c3eb007d035697c815d073a38b42ae81bd01aa03940c1837887d7071449143798126068a1a8c50d19290c3e5e581cd14390a8e1d386d9122e1ab20edc5650a8e1f1c2bd83a7121e076c1874161877a0a8a01fc03f123a00fc2a2816106a227e458081cd05e62bca1aac3af15ed0d460b0803f0a8a0d441aa82f319710d562a2803f02c20d441d3856510ea03e417c81c3100615ec48f93ab090e1db21a8c923039a1c3a0b0c03f0a8a058449182bf0e1e0e9c1c9856503de029401383390f2e0d2637686fa86231fec64a42ff8f2e272a17cc3930ed220f476981b285db200c3b4883d0a021bf201fc03f289a00fc2a282b50a2628845f281cd179e0bb417ac2f317f10bb625594230a2e2f6c05282ec807f0bd401f854510420734480851305e62d7217ac03f0aca215441080a510ae17c416085b309620bb6324857700fa1b0c42f810305cf15dc03e88730cb20b9a103d25f05d9079606f86b3076a15948d18c8902e2017c0b984ff040e497c24140dfa4721eb406f864683bb191c8d184830d66115a01fc1dd071e151415a851305ea46a401f81e505e623920f2c3a70aca029401383390f2e0be201fc2d510ee35cc9c493f7014a4be4429803f0ee61de441e884f0bde202a01fd389094e26948d18c8910b203dc3b3812f109207948848483044e00fa17ac2d5039a0ee400687511122157c1a487ce83bb151428982b505aa0e3c2b281a905ea0e9c30a911d0382070c07b83e104aa1d040ee88590ed21dbc3db8847078e0be6376880a85eb0afc32c8d7315224e249fb84ab0c9215dc439807d0d861b2408182e7927619dc30682f8857f0e541a88ef8854b21648d142a3843a085211ac8b905ed05862898afa801b003403f800d02c2071c31d400d854605940b0850d02d20b9c26f8691001a0a9415f85650a8a515441d884510921f6c2bd816505ea2814898823485eb126415a83fd14fe43742c8886285cf234c8988a8c857f27d415a859514390a9615181650a8a27e41c9850d09be05a434885950df6292c52688450fb60eda151c54502c20b543dc863b001a208447187cf0772144c44885910abe1d420f7c51306a900361a88395001a0b1c8ca416b901651545614161801a04e44068c0503420c440b582c706d23bc47a98eca82730f0c8d4411194520ad451a40ef8a262f0201fc5131a9500560bb8328801b00341a88347007e005443988e2807f00341a8857903a600fc03fc7af11c500fe00683510af21c6c1e086590a8a074c407819d032e))) (q (ReplayFast.packedGroup 6 0x4b52103c385074e145c1ec8d950a1a0d0496a82071b21122e006848b0a2e31e2245c5171a560a8c69044278162109c1354475801a2bbc58e82c1163d109e41184270aca2cf41f5857b076e23c2213c00d0a6109ae1cc826b09b90f2e5bf82b5175909ae230800d04d615ec416849d093e2f5a135c80310121da439b820f04d60d6696a8b9084d71da4a1a9113034e1b641358bea841f2dfc36c8bac8163029c00684ab041e11d41e580a50896168c058860d0d221aa425e9181028a23cc213834106b1109e006842715dd0f2e1e5848b0a5200343f28517056e1322245c5170a7d0f2e255800d079623cc1b443cb8a8a122c29e83cb0af6144441643cb8ac20f2a29ec8030ed250d405f85e716c911d600680a70956083c02680d10cb20abc23a855d0a7a151c0a187690ede1edc42385e48abb02941769069088514f600685290a63145c58d4475895603442a2836902861da43b787b71006211c23a857b11e611e6416849f22be2eaa23ac56108ea021c5d743698a8a2b1c34d850d057211e2107c3690a6214f419284ab001a083c052844b0c221574278855f09aa0d04613455f86820adc641455d814a0e1419280270fc9083e107855d09aa24a22aec5170ab9083e2a3856508b61f942af850d0a2e083c96a455f8a2e33c22aec2b7194914f629883690a7a150629487e48a7b14f458082b7162914fe57a82b7161114f626a88f48a630da4282c50509560294225861116c9141628b85048a23127c282cb99056e2e12280c00d084e2dfa245cac3079f0adc5624369814e0da41e788f30a8e159425580d102861da4401857b070a1edc93a87670522116c006850d0a2e076c8a243cf814e03441e784830a1a122a1e7c0a7001a0da4286851715ea2d1c58d8b4307064b541a082078f6a081c1e7436981a212ac0a78547070a050c3b788470685050e2a39113286a051405f85e7025e023c04b8195005e055c25f814306d20dc47cc414f95b2003456380d109ba120c0a744dd8a2e2b3226bc51719b1129e23886d885db029425384430de612ec2bb8483080606bc17640278682009a264c8f318f1128e28b8b468907029425391310886100c082447995aa147456443118ed20c42236d017025e028c98443998a8e150c567414f863e2b52053c00d014e20ac2898b3519260e646b9814f0ed2200c1db8d7a873300341cc44578762040424f87ec873312ac68d83991ad2029409780bf0eb61dbc42393b28733103c9c441efa37e0edc66d41219a2e0edc68c40a7814e0e640908457070a0e9c1a08027014a07ba22ec763237d115e00684558a2631fa090c5290241083e3da87bb03b64f92090c3990a260e142a383a70aca003409082050ed2240c3db86ed24e9076e1c283a70aca447442481db03861c14243820e884f0adc3f243998a520e62107c3a70aca444410781c287d70e9c3ca4399801a144c59043518706202439b8add116e1ff458b420f80be128c3f0874f25161d220eac6b3041e0e62053c1d5289a0d441f580a70a262f941db8bec87d70d442898b8b17ca2fe41d483d986821ab21e5c91917390ee61db8ad083ab15041a881d50a262e2c1dc82b7173d0ee6a1186bd0d360ae45e041d586a212ac2a0944d053e0ea42898b75014607540974355814a15f4a294351801a0cbe2898bb0829f1b642de8d73029e345a196d0dd1651029e401832d0ed2029a196c80310121da439b922b010e0adc5e08b7508da2e7a188c57d28690c3e1418d7085db156429e84550d2909ae1c483a904d60f6215fc3cb15550aa622684d682731b4458540bd85520bf2030c17f0c49016e4018769056e506a01fca4d056e2a3a006c2d5001a143400f400d80b600fc0b2800d00c2071405e8ac30a8a0bcc56c8ad10ac20b04567852d0a1a2b5205ec03f00c204e40df80bd00b60ad45b8820389560ff209cc0bd001a00fc030805b02ca04e40b0c1610a1a2f0a0b0c3850a8e0e8c302833f0d5a1edc7ab883d017e14345f384ab121a1e0209cc03f097602f400683850a8e016c09c83a30c0a0cfc16986ad0f6e1eec16f87db0fd614842ac862717d61e3403e85170af61b245eb849905cd04e62a38165056a0bcc5de852d178d02f6006803f00c2016c0b28b89024e02f406941278ac20e142a3938b1702034c903802b09761eec348929f0fb60ebc5c340d38a1a2e32030c8e300c224b401f40618272003602d803f001a07340e28b8315960ad45e585950a1a2f42006c8e3001a016c4fa81c7143100360068161007e12ec02d81650a8e01842ac852d05be213450b90dd144d0186030805b056a0c3a030ca1100b700fc02d806101a6049c1018347017a0e0c1d381c502ca147c88e911102e21784a05420380c2016c0e280d304062b7c2a2803f02ca0cfc49f802a840700fc02d8061024e0e0c1d3817302e20cbc888412781a601841d3805b007e07142b28165070e151428f82f3223a2c040e183c10cb203dc15782b106e20d8c131812715e20d1c0df822904063ed2093c03f00b6071406980610a8a0bcc5808af9070e15941d3851f223a44440b287fd02ee1eec57e87db0a5a0d52069c2d5007e01841c28547074e1314093911101a60bc20b9c0a327bd049e1c2832e80c300fc02d81c5039a018405e8221007e016c0e680610a8a02f42b28173056a0afc0934173807e) (q (ReplayFast.packedGroup 6 0xeb46a5418180b6003409340258a8e069c00683b519121dcc88e8769107a00940c0922b192644a47c586fc83030be468d416b9b0e4b1468f41278a26346a07cc05b014e2864101878681c7159468d87e501f238da069cba9258a2f3a058c3b507623392053d1a900b62b2c2b28af3014e2cc4160846c814f016c00685451596159458c80b100b62ccc006801115e615142558b1907122b2c0538b07237e1dcc41e80d2814f042c0868901020a44c405340d38efe23ea02dc57903a6038c008805b01a6159407b83a7038644743da87730a8e4e8c0068127254a31ec24e8c7c824f0e9c3b4800d0db24a9424c8d2d184a127c051917b1a41034e2b280f7074e070c3b98769222605142a3911d0f6a50d405f93a301a64a940068c7d093e31e4360845481a70e9c2b280f703860b6c3b9405b81c6016c0698501024e2df40b0c3a51061049e071805b01a6076c15b83ca81a7049c0b08b8717120edc4048737010e05ac5c086bd01a505860938547040e0a7c043816115c60ad45b84161977a129c5df4127801a083c3ef83d880b71414071854700220034085810d00b605845bf8b890a260fbc2868b8b028a2e3435e812682c312ac2a3818102c20a7e96887b682c312ac0c0829f020a0d548988160853f021ca1186bd258a2f020c0c00d0a260ff45d8405b8a8e0034230805b16fe2e240b587b70f761da43ed9113286a48ac2bd8145017e2e2c24f86c1170905ae006835916fd016e230810d0216151c00682d303021edc3dd8769107a1f6c88994350af6051405f805b0d8211e202dc769222620f41c28547034e0a7c8f983a900b605aa0c0c4ab061604140c0835582ae0f6a0c0c37d2549055e0c0815686174b5414f42db8a8e1952169c547001a0a9e1798bb681c7038c00882a70aca03dc1d381c3223a20043da800d05a60edc9528b1e85a700349528b1c854f038c568856105a5038e8d4801101ee038c141c565074e070c88e826f870e147a071c0e3001a053e1b4944c81c72b0c1e7814f2899029e05288c0802315e400881d280bb0324522405b85b609ba013cd1701c61f92008c0a70022016c2b28027001a013402e8803024320f412f93b318ed01762a381210af6126415380a5276604bc42280bf00b9097e3b4883d0db24ecc68b40a78022080c0534139827233648df8771276504e62a3845709ad03162ac850d0d3635ac71484bb028a012494f401180b615940088027014e003458c8af316660e2406282c116610316599856509561514062825f160d031625585450cb20abc2ae80b191fa13ac2bd405b804e2b2c00880a70162080c02d40b1979a039c5c18659055e0ad45e584ab0aba04e424f8bc88023009c058801104ca016c18580c506aa33746b884e905050d5626a84a719b503165838b310c9e2cca02dcb83172e2f2c5e6805b076d00462138547077206a40588027278a029c262800d04ca0ed406280111266323c63b83b7093a11341c5850d1002200c3f6845f0fd244743b480ff01f61ad48d181b3027612e2062c3b9004e02c413284270a8e4f140538d7105061d9c3b4850d1092200c6be93ab037a15ec25d873d0c7e0ef424c82a727a202940978521119900461c783b50a8e06a41aa857b0fda117c8d98801100603fc07d848d223a229c3b493d52346514c34184ef02760314008446d91ba35c21aac54709320884153876706a909961328d7908e23602213c3b90162009c9e280a716622cec59983b50a8606a426283b7093a113440087ed08be1fa488e884901fe1a0c8d184ef02761e2c3b090dd02f90ee6058802715960d465c18bcb0db21da440183b717990c46315846f237902c60538203016103f607e8cd8861731ac26a8c908163029c01380b10616244c583430b8ab22b2c5ea8b970a8e14345e884bb179a3a3416f884c8163029c10180b085e30c2c0a54221a23a212434241398a8e00342bd88030ed2514c05f827108d902c605380d1004e23b42418220804f02c4013835102720c4429482f0862315042a383b9194e115c8df8c9b0ee60294258831087730adc2a0413986a2009c058881d0a86159409c80e311e904e609c874515d90d4601380b106a20ee400683cb074a0adc5bf8b890f2a0eda1e5cb7d094e2e721dcc0b1004e076a1a8cac3159e2b1402d83b885e3151c00687e501c623aa0edc8371735050e6738d9509aa3632098c54301c5009e05880a7001a009c0268659055e0f049e88143014a12c4097944f01e604c49e686110a3a02ea0a1c4c50a8a076c10382f1074e159432c83c127a20fac2bd849902861da43db92a485e3159400682a305e215ec1db84a11a450bc64008803223a1da417891108547145c69042078a8a003415182070b6a0edc9688802840f145c5eb41db801a0da42b2852908e9009e10384b1014a04bc05f840f01620034026839903b60e9c013854507d60d441db82f316ad0d462a282f3169d0b4e5618acf05822b42151c3cb158d076e00683990aca0a441698547286a1d9c3b488030af6076c1db8c7d054634f20edcd350a1a076a169c00d163e2bbc58e8b2707060edc169850d06a22c5c0c48b2287330e6413594350ed21edc40183d9084e0edc96a8bf2884f1e0c95243d9975a0edc5d7426b958e2b3c56c83d915a1081e058826b084e122c10385171936329464e83d99026) (ReplayFast.packedGroup 6 0x7c2be402786fa20c200fc10d0216029408293cd09be112c0c493d3079208ca005c1cd029e0334058800d018a151c286801f0016346403780268017007c00680c5001602c43f280cd0762053c05284f1067e038c09888d9024104c60378d310a3a342a071c01f0fca04c469c8d0d0a26147469b40cd839a02c406680c5001602c4071850d003e0cba071c14f070a0034037850d003e2ecc1ec851d101214e45d340b1818a038c0a78565014a151c0e684b101620ec40a3d13f027320ec422911d0e6a070c2bf875a8163053c052800d01fa01bc66e80b119b503f61d380fc81c7073400680c5029e038c0378161179a02c45e540e3829e00340378b9d173602c60a383b68017073400580c502ba02c40a78547001a04e42b2814f014a151c1c280e309e1057600580b1029e031400680a501fa2364286815d19ca35e40988d8082bb057426a89a101c905764a880e48273143400f88d9035503f61a084f0801707340a78547001603340ae82a68017003446c814f10a203f45ea8b9717962f3400582e081fb0c9441840cd82ba2ea2062c517001a033407e825b029e151c0e687dd07c203dc09c8565018a34541c283a72736038e2898205069103162b2838b0a2606046b38d69227e031441e80e2830315941d3830482732f245d581db0a1a0e8c5ee86bd1775033607e81cd030215940a785170a8e07bc09c87e50762080c27280cd131a34541c9883306524f0413780c181821eda09cc14f0a2e06040e685290272359a0f7c1ef0406192428e85131a49080e286801f1a4d07be28985291ad2143428e8d6a8303073428b818102ba2eaa0c0c517179206045cc40798b8a01e20d5c0271a31051e8a6880281fb073407e4143a2a61cea07ec517001a03f40a78547028635bc5f08385074e159429485131a5608141cd8eb90dda226a0a1c1ab029e151c0a1814703de1dac86e86b9133621d406fc39301bd07be1798d44828f053c2a38147028506ae0a78547001a050c2b18009077a04647348ed701b220041148227028e15ec00c93430546127469140fd839a145c07e8d6f17c214a40ae8d2a828f14340a3899b01c9051e2a382f282870bcc5e440fd8a2e00340a788d922c206ac07e81430a1a007c0a387e50c9e348a0a3c76b0a8e14341c28563034e0d0496a8f5705de0ca49cd87b50186031c0a3805f24f6229c3ba41ab97922f645cc81ab17ad053e0e2814e83030e940ed414f801a07340c0814f15962ccc0f788011006447441e91bf160e1f749d98b1883b74a9489393b2829f060400681db04b61f741f080f70506053a0edc1db001a15040ae88d90a522c740988b1e83b706042898ad302ba0da20c0c1cd001a06045998b3b1596135458381db100207be1db8b3100de23b20edc8491cd20cb20c0c54503b6060400682f3164e204457541db85aa0604006852900de09aa0c0c54505e6128a0aec50d003d03861a3807281b318e401980d901c24c020a5c55305f104461b8887081db15bc15040e787020b9206ac15d01a9036646c86b081630e9c05840d781b20b42053c5650dc901fe2d283f880571f94663401f85aa007a010c0d711dd00461d58314801b00340108011038e00ac03f8a110aca029c521913f108a1cd43ed83af080d01fe010802b1496145c01580a700fe008447b8a4881cb47e40a540a7804200440e381cd13f10086008807f014e0084015818101ce00342868169097603942c884890aee03b445d811081cb159407282b514de22141784181804201fc47b80e68043029c008802b0042071c2b28a0305822812010c02b00fe039c00881c7004218d431781db0e2e06020edc07f01ce12941c88545068621143ed883b005600440e380210c6a029c2b2800d0af614340b48fab263221242b28a0d0442191c47c81890d660d2c94c41819152238a073c07f001a00ac073851714da0ad434d850d153238a40b481452261039e0158011038e20ba05dcff7202d029e053802b0022071c05d86110152112c2529403143e0c4450e40bb8056283a053c02b106901fe00881c7001a00440158513144229cc2a2915f0a1a20ec0b4911d00fe20542c8886a80ff159441d8845223a21243ed8c89275615ec2438aac80b74a1427f402b839a0042012c07501750046008802500fe0094015863a809b174c354402b809a009402d802b014e0fac07340a7804a00ac053404d804a00ac0268a4a81cf0edc52640a7801a290a02dc02b004a2842015c00d01ce0094015856500b602143fc405b858229c2015c02501ce029c0068a150a86016c1a082b70d36284c01586bd142d04862898d2e81cf029c00887af004a1f24026c04d004a039c00840f98c36192c228882681cf144c54885ab103d0136008804d0f5e029a026c04d004a0034294874c814f0094471405b91d2289a026c011004a144c51085ab106900960e28011804a016c07380a7002203dc0068351009a11b40908773100607bc071c7731006070c1db83ad1a8e143435e8d74809b016c053802506a2004407b800d04ca32243b9911d0ed2200418783b704be323a012c57903a6029c10180f900b6039c05381a7002203dc006804d004a038c9628c931af6337c1d891bf04ae44743bc912906b90096006805b014e004407b804d004a05ac2a387d503024b1437d883b0a1a44746c181c30d7a))))) (q (q (q (ReplayFast.packedGroup 6 0xf84092801f0a1e2f7a002c0010f4a1a6c1a0838119f22f1435d82c3273e1bc43f98741062e16fc287817905260012103c001039e2bfc0008ad707be23646ed417b835605ae9e080c08263000409881cf1a8104c6000816b039e2ed40008385040e12ac69d8d33089a04c40bd8d3e840f00042b583a702f64cac40584e1107621140d5911d0e6a028c0e1857f037505ee1c28553074e15ac262820510161bb4060c3a70aa60e14419832901821ed20b5c001039e2c920a1c1cf028600041d4831f10622d7a0a1c001075235044bf8b250d6e15a49b18193109a213c3b48779176a0e4c2a983a9069e1eb2045c22d11b5016602c808a81eb072401b408b8e8642ac37390fe80b31a4436f87430dda42b201bc001016205a401b8339033a065c0d08059028605ac04582071c7a083c1c3936501e9022e000840f0c220d5c181808b1c7a4cac81b904f02f63f6a107c001119636120a1c00102d601640588169040e38f499591010dc6050a103c0b1011605a20b5c0b102d203bc02c887302d6034a02cc037033a02c40b4888b00b105462bb83c100fa0ab4131820880b31c6c01b833901de01640a8415f80022a7a0a8c00101a60e1c67c80f581ea0f1a02cc0b102d21af40a7403781de02c40b481b1006e06540cd815f00b206ac3d780010d564cac81b904f0dde4404247824120f60544845405982be0162101c0010405057e0008037032a02c40b4871b02be4c2c0d586cd01520fec27f415f816205a43d780010e3600dc07780b102d21aac995815f091e19b433382691132325c65b8cf92781057e00080370d564cac0cd9025016205a438d857701de42ac0af8709216e1774855830d212d03d63db883d01e900de0b0803680b3000405881690116016201bc0b102d200dc045800100b1080e35588d480b338f446a4037800202c40b4803700b219cc0458e3d26563eec8528433153d022e3d786aa80b300dc05881690e36016404586ab0ab612ec024415f80fa053a045c0010346062471e932b1f7642ac81284371ada34a46cf8d5709960ae202cc00102be1aac9958fbb215610dc04540378e3603bc0588169006e062402c866d0ce61824173814e80b302c4077871b006e01640b4415b800228f202cc0010f5e1aac99590ab088e13dc37190b8806f000420781a302b6057c355932b1f76410402c808b215619b430892f1216200dc82d408b8116493c40c87430e1242dc2ee9209212d07be0008c3e82d700040b58ab083bf00045bc41db8002319a0ded23b10dd06ae0008239187d06060008c4a82d70004702875d144a299c0b08976829f000454a814f14a505860008a7706822a520aec0011ada0d04694414f856e299a077c1c701dd051e34c869b1851050e0008a77157e289455b874b0c8d03d600080f514ed0486459808281df072400080ef14ee2a5451281df11ae2aa208fc00119c623145e940ef80022a5453b8341070228945338001074a03ba058c1c7000204840e480b1023e035451e4139877a089c92d8f4e8243072409041318ad606a42a587268243000453b81c70272000409085ab026104e6069813900022aa4543869b0a9e0ae209cc001016228f457181318a1e2a7a093c659078208741a685b1280e0ab436582610ea605fa058c1c9000202c453341218002142455b40b18162071c08f40b18162071c00080d301fa0b1c15b8a53004628f208fc0d300020e1c5128a87002b15ac19f801481fb000453b40f58efe2ada058c1c90002289400080b11c0a0e34533834101df25dc55840df80023cda069c001152903160008db68163071c00081c9152901ce1ee837b01c101be9f98a18801b03dc25740018002238400640258ab64d5a008c87b02ee06a41c0833b05860042005ce550ee500060e6802500de01cc006800b0002031425886bd01624fda037c06f004b0314052800d001601cc32c84b1004a09e2037c14f018a0294037800d00160e9c27883390aca1b5408f407380e6053c037800d0016096c06280d301be0e6c408933301c606f407781431af103be28690dd0aca351c6a686af05c1037e03980d3018a12c4037814f014a151c07789731a0e347c35c851301bd03be2b2854701de0ed40a340ef9aa244fc1d6813881a7053c037800d018a02942a383a701fa13c419f80d310220bcc61c40d385e6344a039c14f00de0034005825b018a02941de8119000201cc06984b10161034e0b581270a8e163a058c3bd04b602940ab801f016101ce2a380fd05e630b2037c1cd001a002c037807317521f74006800b00e601bc5d4839b029e2f540698bb921ba038e8a9884c81a704645b6407380de0034005814f01a60cbc1cd800101de4c3430240018736096c1a3807300020d9c29a40d380de003400580c5029e038c06987dd174e23cc30291bb07b1034e071800d0a3a034c2868bb281c7053c0068547054e0e6c069930d0c0a0bcc5e340d381ae055c1a386450a6a01ca037c14f05aa01bc069806f179a053c89f88450fb6031447983b7179503369a4865b043101be005800d00de144c16a825b018a029432c84b107c209e4066802584b60f8432c83c1004a184449d82dd089218c42d48792819b12c435e801f0a1a2fd2037c14f0a260b542a382f500de009a058c12f0556089c07a406f829e003400580c5014a06c425888d90732) (q (ReplayFast.packedGroup 6 0x3f42ed8455097603f434d85530bb6115419e9371056a05148c0848281cb0844272823707560c2c250918b053e156c07280fc8423074c11b83ab061605a4108829f063214a407e4319853e0f542c6849e8423074c18c80fd0422056a2adc1d3046e0f5218cc16907560c2c18c849f227e20ec88e82dd237e056c093849c846f074c1858237075603f42508717053e153629480e4846f153424f83ab06161c5c11b829e8a9b0eac185830309421c5c2a98393053e01548fa82a5854a4dda275c07725b90e46275838e84d3062436382cf24ba09a2073c38707220d52043c0e7226a021a2a3c1c701e912962528545815245ea0eac3c100fa196412d81d50559150e1a9927d100a01d48c4442384b6049409584230fea0aaa2a0c56d05b914fe2848168801f003ca0b453d9212493229cc33501f20ad417c45138bea4e72280c60b110102161c18085078d11962678500889f0dec19284610bb6101a101c71b0405102e95987c4866f1704205407b80f60cdc227930e83fb2db46088c3b09aa31020b6c39b03fa05b2196d093214611947f4432389720b2c1d883ae857b0d1c98e423986464e9210cc32b0f6d058635b815587523a120a7c4b3148d048e19681cf13f1033e0aa81f104320af406782b3115d035601183bd067214e406a86bd0cb2049c0028349059a03e40ef82c70fba15ac7a783351172185488e81c3038203dc0b883e1265a0d8c1bb8f8f024503561a083bd067203540df82c70a26076c0ef8e7100e6185419a40d5867208e40b0830f01aa046410e85930c2a053a29cc1c500450b1639582c482c30d041db414f86820e2a01bc03703a5008e0698023067e127a011c02302c103561a0836880470b1c0ad81d3004603540a74535871e0d5415a8324854b213442787ad0ed220f43bc91070549050e15383b50732050c0724531897212f41e345298aa62292197c34901f2077c19783b303dd147e9e083048a33023c05182308a2f101439f94888a270cfc2388511837e03e2286c5c7062d141616591bf05c90b8e17184048a0310ac3df916708f100060008e048473000411c44f780022322278c0011bf113ae00088ac80ab000402a44e980024d4226ec0012655135e00093648997000499a44c980024c9a25ec001261512e60008cf8895f000470a44a780023582251c0011325128600088a0893f0004543449d8002299a245c00118e912260008ba2890f00046d3448380022aa223cc0010a3111d60008cd688e30004596446f80023562236c0011aad11860008d4e88bf00046b144578002367a22ac001156d11460008da8889300045fb44278002357a203c0011b090fe60008cfe87df000465d43eb80022fea1f3c00116bd0f760008d8887b700046dc43d980022f7a1e7c00115ad0f2e0008be8877300045e243b780022ed21d7c00117a50eae0008a24873300044d6438f800235da1c6c0011ad90e2e0008c80871300046994381800234fa1bdc0011a390da60008d4286cf0004529435d8002322a1adc001171d0d660008cb286af000465543558002325a1a8c001196d0d3e00089248693000463143438002307219ac00118190cbe0008c36865b000457f432580022ce218bc00116c50c560008b44862300045a6430f80022c92186c00116b50c2e0008a0a860b000463042f98002315217ac00113c50bce0008b5485e300046d842e780023572172c0011afd0b860008c5a85bb000455842db800233d216cc00116250b4e0008d0285a3000467d42cb8002338a164c00117e10b060008d3a854f00046c542a380022ff2150c0011b590a7e0008abe85270004682428d800232f2141c0011b3509e60008d9284df0004694426b800233ba12fc001194509361da8571065621343b9864703821acc38f406b80d633a2122c3bd04be0d9412d92e704ca044c2a682450502198410e834d049909161a6824484d31aac3474245866a4b9c12f85f904ca044c167828904d2042c74480f7043a0ef412286670cd2184412392f51f261acca3787b284d3097c14492e704ca044c1678335043a09a4122922d02324502134c25f25ce099408982cf066a08741a6922d04a2028c8a042658c6e4c7a12fc25f01ba05ea12fc3350eb2047419a4039875200e212bc71523150906364865c8453044c0bf82b0844f1bd437b808282ab07c41cd913702aa4baa10cc39b06a64b0c16c828d0c160b2c08b420f8fc6395c89b417b81de008c164879082b300040028b390002338c5e980011afe1cb468e4143800249146c541318002335c15b8c8a81f3000457440b38ad2069c2a98615056a447442491a31912191c9d586bf09de1fa4059848d01f1007e24687e8800b000400281cf1a822d7c1a0801e800b00140e78131028605640bd8207800233e4418417b800233e41a0933507062b5c596869b07ce0b0c1ad87a682b3050c0ac817b00020d0489f88470e6e20cc0938b7882f700040938ae882b305640bcc0011c0a20c20acc0011185050e0008bb5164a0e9c2b583b31a220adc015812702f504c60e78005000204c40a1831f16c5050e0009365106104c600093651a862c940ac9362800b04c400280010682073c5af801fa27e211c39b883317f500160988143040e073c0008341227e211c39b88331082142439887a31076069c5c78bf717fa00144188e0504b6) (ReplayFast.packedGroup 6 0xf3c2b7850c810b0bb42388085061e008c06d851105b1021604282ed08e2036c16c86bd07ce008a06dc0fd056e0c92042c0fd064a0d04176847101fa0c9416a8023000a062418b83a907060f1c04287b50f6e0c4488e8849107a12ac3bf830d0976055c1e7873d01164eac32382b701ee18fc35982d905d2036a1f3c2d501fa001419242ed81fa0c9419f83cf00460e8c1c187fd27821ed43db830d223a212441e887b26ee46f41f38317062215dc17682f30ade0adc19481c305b205c407b865910de4d62258c42b082643b2228c55120dd085e10b82d6857300b42c282b908421142256cfd3082e43aa228cfcd086e43ba043c087071d048608b8120871312c4256802286cb3f1c2098fcc85873f542158fc685733f5420f8fcc84f33fbc2158ff484ab1a6c1b442258a9219442e041e7825e008a07ac33d0051021e1b2827908de021c19f83a3070e0f1c01193c10f6e1144112831112ba07c417c4087867e0e8c1c383890d360b0c1e388310572021c3da83110a36079c3a082550a5e03d213cc51504f20c4428b88310711145e1b282790622097c17c4515874e0f2a1b2ca4b039e0d5a142c71b01d1035e3b9911d1caa1ed441f403d858e0e6c1b2825b01ae4c041de803d0509143e0e880228a0f112451044a18c7e24ba224c1cf0891127e8728413219512261ad82b70911003e1df82c7001d127625781ee89370a3415a82a08163126c54880230ae605a42ba8a970162286224dc0230ae614fa241c7f5230502c6a2b914f004615cc0b4852b016227fc405913f0d2229ac0b2889c86cf1a44a2e8146835b06bc0d6824884df09bc506857106cd0a76291823320f200a2137c29d152e2a4439e826e853b0e14419829d0f6e3e5455c447994620a7451f446d88da106420990ce88db43141ec90e884e302ec20c8270885b29645348a612542298a0b0c56902c1103e207847887db103c1f643ff881e0ffa059c42d016510ae21580b288af126c05944558a2a02ca214c429016510ce21980b28897143c05944458a0e02ca210c4210165107e20f80b2883b10740594419883202ca20bc4170165105620a80b28827104c0594411882202ca1fac3f5016510de21b80b2886310c40594275a32e09d2217c33f22d5053e0a78354819f0d3406741518cb205421b0c3a728b50cde9da8336800b0f0c00240f5878603d2088c361022105ee0e2817a848315dc1204425838a151a102c55304090fce1c9885885bf154c16f401b844e006a0f0c22703c10f962aa93d287b3109405943d58a96154c18643bb8a0a0eba0bcc17900550eae0a584068723497425d88928497497c125438d8a7622ca1bac3af03760a6c2824349838a0c2e0e48022804f28644fa802714290bae835805885bb180c2fb802c854b17ec22580b2853f4aac28b419f8f62067a141c4671cc909e60e2802284eb41a495882aa84e70fcc059427184e23f7c1398ff284e309c413a9066842328fc51c81931461036e06880db005d057667b802c81cb0cb47f284631fcd00b6222802d016501a603480b281a70f94059402384f205741088649053e150407280d30756008c1c3860702aa1ed4359911d0f320b748df849c84f3015413c84550f5e084213cc0e501a6127c1d1802327810846108826b816205a20afc1170fe905762a38054802f15642a983930ed220f416f81b5139614cc00b40b382ba02cc1a4838c82bb07440e6815e81670574185826b01660e1452e83a510620adc5368a491466097c0f8842f0549086631586d90192421a077c219106502ce059815d01de073c55040ef899a0572059c26b01de29241d480b3153615b438188490c2a0e42059c6b301de09ac1d4815d14922a6c50d856d056e06a452e828305d6154c30a80b304da44744248169054a32248d187050ae603dc24681710c7e452c3f4925f2635097e1a2837481df09e416a826b075203bc12f427984d6286c1dd827905490eee0ae826b14da0724175834706ea28ca1c8c2eb050707240ae427982ba1dac185426f9076441a135c1cf02bb05740af425f90620baa0aec26b054a0cfc1d1815d04be0e1c3fe93c10f6e115c3b4883d237a09e425581c505d6138401a81bb1e7e1a4431380bf028a3af2135c3c307b20e9c137826b01aa4f040e2828305d615bc1c8426f87760576004815d04d607141ec82eb074e20c4137839b01c20224257889a82bb0a0c1c383a502ba0f54152833f08d905761d283c3070e0574236c97707b10f561418347038a0e6c16382eb0bda17641ec43bb856e097a1cac39522021b8c88543958dd21b7c8814391906203021b3c38702a90d260e881cf15150cf6291945e861315cc18443199b8a4dba18ac68914390c2e0e482eb862a073c50042a9889a03b2152c46d039e29f2042c3a9010908de53d8a9113fe0bac5354229895614e20c0c4b1039a00240c08119038a038400281ee830312ac24c8181039a06fc114418189620602114c1c5000a0b941c7835506f60e4415441818302143c1a441c78e5208a20bcc49d038e0b2c0bc81c505b1071e0e6849c82b70b242448e8d054503f60e680e5838e0156250830b0756039424f80fd05aa154c1c9815b053e0154152415b83a60eec0e980fd072a08dc48340fd861608dc0e9821101ca0eac24f80fd063247e414f83bb2526056a18cc367093e))) (q (ReplayFast.packedGroup 6 0x19c4259812b033e10142d386a909661c6c23d8090833f1fd409482510e3602442bb84bb0e2608240f584d082af0e2492f84b30b7205e409283d101d1052616d80d307f1029e1e181c502920212048c02300ab0b7402a812707120b44048825d038a08d4053820d00d208f411c40a785a2049c02a81c5010a024412e8295014e12ac11583a7046a1e5c1ea825901ce19a40cf83c1026a478c0ab4235825a049a106c0a3053e01a20cfc3890ce651643868c6f0be6184c051818c824f0b4412c805505ae0b640cf835f06c60e741068659055a0ac413a8677195a184411d811d04e2049c1a8419f838a0b5c10686590cee0f0416683d5010a015416882dd01220b6414a80a704b2039c379822b046a1da441e85ed1e7e1bec1b88373028a1a449b582ad05620bf40cf81f7195908d625c865901221dcc3db81c3106603dc24e83e1055e0dc411d821f04690836042805505a20b7404882d904b2039c11c822b05e21da43b787b7108e1ff4106842685e30b7402a82d901463cfc0dd8145017e179c7ff81a284730c8c0428295093a08e216ec1cd038a0b64168805506a60cba16cc2d905a10b5e16882d705b311ac12e42d7839a0b6402a862705ad0b6602a8295014e0b64313849d01460714042822b09720bfa16cc1cd0672189c02a825d05af0714042822b097200d2168c1c5039a021402a800f000a11841d7840707ba4da41bd42c589d6144c95842c18d320c1214ac5070a120faa12cc25905820a5407e8055038a0b143ee8323010a052411c849d0146204406d4259852a03f402a81c5058a1f7419180850292029c11c833905a108e61c9822b04b208e2168c0fd064639543b987b70776181c24e80a3100a07c43cb866d222e4e3c6fb42c180aa0a5407e81c5058a1f74042838902560b0416b832e858b001422742c185820c8c19c81750a3d0b06203844507b90a5607e825c850719a4096806884e7008c12ec1c5001d09664bb823084734f041fc4231a7820bc202ac02300aa079e0e2808480ab097412c81b1001e08c402a8149875e08e427884b909c1015697c81b100aa154c1c981490d324414172856f0362003c23083ad0a0a070c3ee865907820b3407b831d220e14d442284ab0e6a37f40f341498362003c27284b90d32083430e8e291076128c1738149029a44742b781c30382017c07d877c84bb08c412c81b100aa003c16a8449080e109c19f80c10ade0bc212cc485046108e634c8506846303f41188425001d08c62128207810a08c4103844e846312f41bd838109724f02015c02b056e0e2a115c4070a120f72111c49f07b21064860413d896204f420f90c083ff423c0598fb88303060486741ef895a43420eacfdb016643820c6c365084202cc8634185830a3f0421090bc830b02cc2098fc8830302cc7e8417586a600120b8c03508d2139a0b6c585054905ae0b58411083a3f1a0b5cfcd0852431a09fc1af005d04f625890d281cb0cb414180e482070e141c1812281b7036c86884331f8d036e1ec80b31fa5033e0ef82e103b613541a1408d8fce226203cc4171f79006e00d8359001e031403c8085059218541168849271a1acc30a911d234605c41f182b705a101e604282f505821534164401b801e135c04288310582097c170400f820605d4000816b0606021409a800f0912006c15a848a80370adc1ac8831237e1dcc06d840d052a0aa2007c0790046040c0ba8001010a003c00281ab0a3a006626e84e0801f0efc16383470036003c87b86cb0031003e1a383bf011a1b2c115818d001d02361df8e1d00324cb200dc39b03fd006609e86c5058e0efc09f801b0ca20e32007c39b068e0b1c379800f0462006411c85a704ba023445c816d1c3101e601180cf069a008c0518103000a22642bb82690ca201e20bac0230d7a040c00281bf0fba14e40b5c023020602140ba86bd000a0b540df81df074e029c06a816a82eb2364081800108b602141c28303091205d41ac848b0aa620c48df87730ed220f406d8f3f0376202c37e82590c3200ec06586970c5905d60818001077e021415b81790c2a0d1c324911d05a612ac485886d01ee05c499694170d9614640f380bf03761dbc4238343041a088c0c283f882af0ad41a8413585b60adc04341278a120fba08cc60f1071040e011800b80160dec1d78085227e20ec88e8505024e07ba005c00b0fba0d541a382c71e9e19241ee8085077e060432c82cd01f2211439a8535037602fc284840702ae21fc18e88c721ee484416e810281f3272c88391bd0c4e101c1c78157118d002e042800b05c9036e1c981a70ed220f43ce8f3f0376202c883803b026a054c34982c480170ebc16583b10c920f74080800b06aa0b2c1d783b102ea242a005c3470016242a06cc273092902267068832810b022402a8085024600cc06780f881130c3c07e832506820c3c07e832501120b641e783a705e60e1c4bb408980660f3c07e832500aa0214091811901b2376c1ef403381fa0c9402a8085024611c406d871b00660c3c00283170aee075416c403381fa015406d832508e20bcc1e780f901460cfc0428123011207c440883530a860b6401984f704a60404339900c81b7036c16c831785e603f4192838708e20f3c186c3a705db0cfc4bb40db81fa0c9402a80f9010a048c044800510e603f4192847105e6) (q (ReplayFast.packedGroup 6 0x20c0cd81cf02da199c336862527fa5094299873d0ece3cfc100408d811a143c546408d81da0c2c5018a1d011a29bc3b58a7f146a072c12f93f481db0c2c50183c3011a29bc50e80231556133452f8aa3237e035ca13408d804602340e48a02811b2874287808d1519039e35b8a3e81b328d40698a388133008c06c81690a1e291c0e481230206026452780e714aa49dc962884714861cdc32486051489039e508876b08fe291452180e71482193493b40e79422072c514409981b205a42878a47004607240918103013229541268a108133008c28e8a450656026206ec3a30c39036606c850f148d036601180d914860e1c0738575142215ac1d380dd148a07241a381230a120814527880b0d2228a475281f90e2a0892073ca5514224e444278779109a1da40c983a90d6e15a406c886900460724091855303820fcc3d640dd80460ecc0e4812281b3008c0e48123142202361d3883080bb008c0e88a4714962934226849900ba0afc2b6808d148a28442d783d7077a1b7410e826122420aac31f80f72322236a046c02303a200fc523405d80220c5201fc103085d00ce540810114b1009602e89fc802b28bc5168a3f23f227da008c013002213340114011804a072403c8013004a15d4254871507121264019863f0e221c2c2e0835f06d6004401f808d002a1f0c54789ff0ee61ddc2a883930ed21ccc0da80d9017e05a40cc86c302bd005604680250aea1c54019863f0e161704388835f002612a403c836b002206a42a78015150227f42b7844d237e1dcc3b4883d0fae0f3425a814525b20de200ac387004a15d438a871100260e8400a8169061a039c5024015870e005206cc56b0202113406c408d804a15d438a80330c7e1c2c2e0871106be004c254807906d60e8400889fb14b629641c280dd079a05140468a5928260f9430e8a6281bb21f452c403f80f2009425480130932037401f80ef13f503763e1829b0e4900fe081803f056e048a01fc013045e0aec1868a4480232a8c5468a5f140629fc8df8773146a1da49fa8a8d037602fc132828b226e18c45378209002205a2019c013004a00cc12b81690712112a019c49900260094254803300f203740768121055200fa090c0250932004c25480dd01df2984520844d08a103b60098025095203742a880ed14b6298452c83a707be187419f80c081db009424c8013095203741d882a9151e2a0407381690ad600440bb887b14e228dc1b0877306a605143b486db04f5039e30e833f01de2ab206ecaa3151a297c53f91bf070a023688e87b50ff901e60e880248067280c4fd82a91409009601180138026073425984ab004a02342598033056a079a019c4b3039a009400984ab093200cc1ae825d01b900ce01281cd029e004c259848b074a0d6407382ed06b5004e0e684b30956009424c801300f204a40e280330a6a03b4090876b024904a61ab8091871e0f2c150809108dd04962a7828d04320312090c55106b6086416440ed8aa20b9c10c835c81bb0a341ab835906b616bc245409184da0714188408d85b60d5c15b838e80f304b403c93e3038a0094259822880f304940e28025096612ac33493c30a71004e32c8389024a04b4157925f01ba12cc2558025024a0e2409683e10cb20abc03c808d038a14d410f809107820b34082925f043a03b41bb836306e2068c090800500260bdc23e820c8243098c32c93490b52060c33981fb04a503b604881c5032e14d42dd8174811b0f841b18659055e3ba438b823f0ce901e60e28538804b0e240958079051204b4076925f004a01a41c4932280f304b40ab838901da497c01284b30cca19c431b8631011a02440db83370a5614842688078821b42bc84d8415213d03b609680ec818315bc06040ed804a12cc2118343096612ac17c82e1089a153c1a78389093204940e280850996077c8df856f020203b43b987770ed21f5c3998f3f0376125401d813701860fd438c88bd0f120c6c7d9410b8992135c1d7408d89660094067812b011a04b409283890846497c0854079893a01e2085c389090603763378068811b0e24046925f0505023625980250846033a031c1ab0405009604684b30712009409582650cca3a8407e81c500c60a24096866b0506497c211926926a613740ea408d89660e24012812b04ca199475080fd038a018c144812d0cd20a0c92f842304a249a49a9847a80c7018c048407f88ea0b9c26a845e80c7196432881590aee12ec1048824804b055c03184b3004a1c6c0968389031901e684f807921350096259809100fe03741cf802480ff17ac259809102ae018c095826500fe0d4c0b2827a80ff02440ac8577051e4d6436486c3245e063ca1f812080c712cc1c4925f025204b4031937f04a24c8415780e902f1018e0ab8339025a04a41c4925f04ce12cc255808700c60e6c65081f1068a19bca2c82890ffe120405f80dd0a9e4d3419180851eae047a031c15702520e2492f84b30956018c1228179011a01fc0cf408d8712497c202923b011a0a12031c157025a04a41c4925f0966042c0bc81eb021a1014171934d0d86045c3af80630901043604885f5033219d4127815905020694012410ba4be05ec157810b021a081c91d81051212137a0f5c4b30712497c0cfc1250509055e25980fc825304b41c4925f0ce6328412881570252) (ReplayFast.packedGroup 6 0x2142a981b3028a06ec05f84cb077a07a401e86b309a60d8c158863f01121ed403f4089845a154c1c384d7223a2124453808b03821c1c1f9844507b5021e00f801b0ece447404291bf0ede211c3b487b7070e21242a980870526181c32386e10df5021e3b487b700ff007c26b838701aa0f1a00fc349010a021c05380c501161dcc41e89cb0c4e008c03f801f02160e1c044911d01be047430a853126020242062c087021601fc053801f0692021411680f701be032c062849705cd037e01180130ece20ec30a81bb139602fc31385e709d24c0419a40cb81f603fc1a480850aa606a41c3911d1092229c0e080c5092e191c9d586430c8212343f484ef0d0604ec0be87610e321e2c391814d0d3e38a2062c33f08bd02261a480850aa608b40d48291070e1ed43db8737223a229c3b4883d23e6022c0e081bb1e7e272c40581e5007602bc0998163098e140c3a3837f0195007e053822d0352021c1c3810b018a037c173845f094e0d2419483c702aa447c04284ef0f6a154c00f808881bf0e1c116832902ee0f6c06f8154818b021c053810b070e0f1c3da911d011603dc3db8769109201fc0118013069202140dd80bf0bce04bc05281dd03b5029e053808680ff021c03f80a785920a8c1dc8387085d01fe043807f0046031414982b7051a0714042845d237e035c1b4407f845a021c2e3807e810f0d2404282e5054e11847ce808706f502461ad835d051a1dac076408786920214094849d014e021c15a81210046004c085871b0736024423082e5054e047c07191088123154c7ab803502e2119c86840878046024404340a7825212741a480850726008c009810b05aa04ac1e387b7002e052c05380c1046104ae23082a7075e4ddc4268017075504a6011801306920214085871b0252118415383af1e1a4ddc07b884d0d02179a094c39302520b24151842f077104a61a980230146154c1c98013045a1e5c37e86270cfa049630880da8243126c1ad835d0ed614d2077c3590c56121a076c34901090266261802880f702648de808c80a315cc01b81890c1a184444f866d0cce014427f93c7066613f44af84c102fe1ef2028c6670cda00dc0c4889f0c2218340e486c70872020c0278051005214cc2618625116609241b8836b06c6098c0d1867f02de2342028c66d0cce013c1c48611039e072420192850346160c45c910f00a2102c144809923e202ec249907721b63ff46388fd680f318343368667009e0782031d09721561194812405581da060201bc063006e01ec02a851d00f21c6a02ac07900a901ee01b858500c500de031801300f6008c01b83d280f700dc0c4802300f6068409083fb01dd0456879841f220103be8f890f30826438203dc07b00c600dc07782b923321b3c1ca40efa336063203dc0630692062403d8145033a05bc1e28077022a462c0c6925f0cd203a45348a6314263c14100407b806e062415e81a3069a0d9c0ea4077858610dc05990d880c7062403b8063061203d483c80da80c7043403b918b006e0d240e980ef00f606840cd80a300c6068419082fd0736123ca0a867c81df01dc07781a101b503be25d8037031201ec1fd819b0f424d6203dc07701b5015601180550e3501de03b807b01de0612086c1d101f903be03b807b086610641ec8fbe80f701ec07e807b00ee178c38d407b831201dc01b9461039e04848f8846c80ef062403b81a107f501de15283490312497c03d8333069a0d2c9e382330cce1e142fa86130cda226403b82e908e61c6c0e783f111464dba03dd25f0d9e48ec8cc807b0d9a03bc0e881cf06921acc9f0810d0672040a086d3e1027222d2081ca0f08f227da03dc4f30d9e466491d84f50d9a1acc92f807b01df03f438d407b8b060724333803703c6062433682af07a603bc041807b100d03be0e881cf0392183c9b78a0f053205bc0d1833904de07f2076c43307b23f1203dc1d1006e078c0c480830c26188c1a682b3034603b40b74037831200dc03d85730b0a040c34e80ef26b21b1c83c91ef0549040e01b807b0b0a04340c486ab279204940cd9071020600a427f839b0812088c4258122824b1aac1a3803700f616140c48129054904360e7807b806e008c08686ab0c9201ea086c51d00f7073438d4037824a04341a3834b006e04341a681a1068e462c29e8909002619ec0958883064e00b4836859f059e0ef492f807a821b043409280230d564f240c48013025a1e64199851924be05ac0f7412da2ea10e42e9867c821b0494096925f004606249ac852109fe1b1c25d81cd021a059426d410da3de043403480a3035504b6092818903e60ccc36386cf2316008c009812b058e05cc916881b110504ae8f7804d0cf904960c48573024a04ac2aa808124ba4d6436386cf24be466400e812d03460594354859d28e2002483584a908b104b625d819d25b104ae09583470d5504ae09285730312068c0e4812900d20a9492f858106661b3c8cc801d02de3c9c1b6836f20d645d42ce84ed08b104a644a925f08720cca092c1890ae606841fd84ff0d8e51840e7829d0b0e066c8ba84390d56174c1638e19027a12a41cd8123811a18ac04c4121868e073c0cd832105fa0d7ca3b821482070d1c16380ef03120af497581cf28ee4df419940ef8ae60d1c0c4816526b20fec15e40ed828a07242b981f903e2)))) (q (q (ReplayFast.packedGroup 6 0x1fc19380c50106082431e80c30d1a00541cd937c818b01ac0cd8087000a065403f84090baa0bf404a80a9007213940a38a2d00c651b483d40878976021a04ac06b032a013404a81f500450256009806b032a013401b803520e20cc2009c06b032a0014026801324ba01fc27f866d0129004e9e5806b032a00142ff808f00264f24376846c802b005450740c183fe0f642198fb680d70a94336812500720134152866d00a6023403586610b9a0014086834901b6182406081170c622174061850b0149030e0c486c700fd0306078926310ce49e43769000800b043401c8349067206840cb80c1014e030c33685cd0c2201fc35980c5022e040c002936e818b01fc3598339017e040a061c1a1054903060d082a5034219b406d40bf809a503a053c89f231902968968102813303c405b91168027026420c80128133423c209909c812b17fc04a409784ee3faa04ad3c900b1000604c800080a30144000409184ae0002047d4610001022e07a800081130894000402980520002043d2d90001021696b800081030cf4000407f8612000203ec88d000101de2cc800080eb133400040738a4e0002035c081000101a61e9800080a713b4000404d8ae6000201ec555000100e60e78000806b1c54000402d8aea0002015c4a90001008e2c38000803f1614000401b8b06000200cc5810001005e2ab800080270f64846400f8002161403b400d8bea06f2005c06b241d00262238068800b0f04066400181da008c0098009024e0ff400581b1001200140008023039a14d41d7846106f60eb489f82e5107615bc88e8505001a070a005c0050aa60e4c0d881a70046004c0048127098a000416a81cd07320ebc230838f075a14d43ee82e507760b2c1ba856f089a1dcc3bb8101018e030c1028769081a1f5c399880b13963cfc24a86970d2618a409b815307ee0252004c00501fa007a002c0fd000a00041aa8009054e0ebc011801300160d24042814306f60d1c1638f4f24a220ec07c400b8002047c004c0fd04e500160008023039a0d241cc83af010a002c15380050a9a0dea002c023039a0d2400582a7075e01cc08f40018046004c1e1801900020d240428553000a003c15183df00120da407b80d70115001600080050046004c1e1801f024e0d24042801702ca0d4c1f48627042d005e1e180230026007c09384b9069202141c384bd0a6213843db86910ed23cfc0a284de800b008c00983490786007c09384c5093a02142a982e103be0f7c0604001802e000400c83c30046001400f871b09ae0a3415081db01aa18ac0df834d216a09542d6804d217500161e182730046000400b801b069214e400281750046004c0938165014600ac0fb94210b9204741f0402b8046004c0938165014619641e082cd01e6179c1628645005a12fc30584db09be14848ce807c803712e4000801b01da00041e08659209a1b0c12080230026049c1668017036214e4051802b006a00e40a885a9038e05fc03a8105287e222431240398046004c30782a4806b48bc1e485d30ced00ae0b98183111e138200dc3c10cb2413436180230026049c16683c3067212bc25e80a302ca05cc08c8183038e07dc08e8052802f006c1e180230026049c0e2800f000200ac00b81650a5a00d4197401780360f0c0118013024e071400784b9097a005a01ac0230026049c25280a302ca14b411e80350d4600b433684530a0100d61a980230026049c0b280d106021ec49b58141005d00ae1e1800f0cb20f040118013024e21cc0dc867b000a0cbc0ba85f30dae05943438ea50f62059a00dc00100320f0c011801f03b606fc571803706920012000c01900020a3415b8292800300041e180230026049c262801b0692021401582d5007204d424482b506ba0cfc01a80c101dd00e60118013024e0d2400d8001002e0cfc0984017810a0e1c1e380170f6d00ae1a48085000220c4015401b878609ca00cc34907861c0438d80230026006433e86270cf618fc1c3801f075202142a980351396162c06a914f02b5006600c83c30e02007c1c383a900360fac18f816127220edc19c80d5069221340428e550911006e00c83c30e02007c1d48023002600e406a834900361354004929d05a500e62b883c30e020e1c38d83a90046004c88f863f0cf2189c01a80ec80330f0c380871b00320f0c380801f0752008c009803703121844304860d09fe071435986c7010a006c041856d0e06213441e89cb0c4e19e432980ce80330f0c380801f00464a1401b86110c1a071404283c30e02007c0c48019097600e426d84df057a48bc11940398786154c0a2816503560bba00cc3c30e02007c0c48019034605141608e2880330f0c380801f07520ce41a380188013007c01e82a3010a135c0118009007200da004c03d0546007c00d808509ae008c00280090073029409780bf037600e43b3884901aa056a004c347054615b42a984d70046002403f812f017e06ec3b3876f1092211c0ad87051d720ef411e80e1037e18fc348815d1bee0ac203fc0230146077a01ec0850aa6007c00d838709ae008c1168087037606cc05f8145025e06840518097014a023c0ca8037000a0b54163803d11a20d7c1b584d305f60a2c99986910c4e1bfc41d8843040a44743ec84c5237e052414982db04424dca01ec01f004600dc00282d5070e) (q (ReplayFast.packedGroup 6 0x182000c005032a06840cd803909ca0004003803709c6002c009901d207e41f400c831320f2426200cc065280a415c0eb813300e202ac0238fe5006249ec3b087650e321e3c057900b021e3e4c14890950bd2086a009c10d033600140438007006e115400d400b807200040388005000e02ac023819b0856004c00c801f2066001c0cd8005006e002c043810d099e006e61e833f18650066043800308ee0362009d2850001002e0009285000e10ac1ec819b0342139403e8024800f00040388005032a06840cd83490072139421e809f0876000c00c8013000e407c810902308c6002c801801b0052041c33b808d2036008442580b48017002c00dd2370119004e00c80010876000c21e81a10072004c805800b246e0394046401380320684000843d212210ec001819b203a065481f81331e1606b404f8401000a0d2401c804d09ca017c01786e90dc6426c0319099003613cc835803b0606062c24882490ec202b400980b90e320394442403b806a4a6a017d01d010e139401d80411fca415c014827f21221ba4371806321324bdc088937c803300040d6809f087a00140ca819b09ca006401786ef1e624114099803f21060764183806524f61d8437686e721b2435486b801b09e641ac0218719007601047f89061017222c497b40438036066c056824925f2012201fc4e503360654000843d0876000c00c802f000a06b437790450266100403881ed0606062c12480ad007e4044248805f0ec21bb486a804b20c2075c0208718807f10ec21e87210ced00be3779028803300040cd80870dde0062014c0eb01e202e4042401989ca0654002843d013e10ec0018007033640ac8168463003240648c980450f961cbc04d4019833613940ca8005087a027c21d8003000e1bb481785d70dda1b9c81791752061001e26784650086103c3f891730eae0fb42db85cb0b86412c0279074800300140ca819b09ca006404f80010882007c014802f007e133c2328043081e1fc48b9875707da16dc2e5800720924194027c04f2409001e02184cf081e1fc48b983ed0b9616dc2c487ef23961d5c23283ff000e019c3e6903d009f0b54105403f8dde40ca017c0190002110400f90d90dde00a600c80010882007c0d0819b09ca0096857902708ca426a000c1950002006412480290a6e14cc29184ff009a17cc21f8079004500660ca8005007200dc00c80290a46013427f8025004617cc1988011141d009627f85f3009a014a00cc019003e00942188068804b009420c83d9217d009603590c880330174209842b21dd001600c802b000600640548195009a212c00284fa803301fc00f80a9006e024c04e8195009a0064307860b0cde19a48cc8001066200bc027885c8033066c0548087004a1aac03f801f006e06540d0803900b2015c00c91f10229006600c80a90126027401f805b027e41aa02dc533000900fe2618004804b01fc00f819b0152021c0ca81a106920254012805b007e426c37790d8807f007c01f846901320fa4036405da18e107c86c403fa1fa10ac86f4025812a01fc00f819b015202740438037012606540d08349021a00e4337808b01e2025c0088099057e009402e80c913fe00fc50240999fda1bbc7fd409788aa141a04ac0390119022e31b827d03e20e6c1078e4105ee046c443405b848e0bf421c805a80ff066c05481a10692043401c808d00fe0234043803707b2022c35591f1012a425a045c003002e0fa4078808a80ff066c04380a9006e0684086803900fe423c04ac45515060cfc548408b87b210c486984671fe101fe05183490152034c503845b000601fc0788a4f01760324247827880ff028c054803715060d24001808b051201fc959408b8486091c0f88a7301160cec2878a90811710ac850407f816e0d24503800301320a1c5398397086a2a42035c41321c501a620f842b2179005e03580170bea01a43098037000601fc3f1927d04b645e203fc0170bea01a4309806b00fe0d4c060933903464fe4376805480ff0d4c125406ba50a005a034c0690342066c8be40698c1e17442e780170bea00dc034889700d600e40ce819727f637ac03f866705320c62035c0370c1e138c2e785d1287637dc8be860f0072063c03f8667052e0ab49b74069806a036a00bc04d002e01a4035859b22fa065c029808a80d701a400a8003009a01ac01a80230102022c29284f9032e10e410487b10fa501ae01c8069002e4be400a8003009a01ac04a85f3042610e436983310c2613040c38e9310c200bc11180130245025601c8069002a000c02684ff09f24a440cb81950102130433386a70f62189442581850a02023422b8a3680d701343048331032a110a034c017009a063c04584ff0be6014e01a8330802f00540c4834700a2022a00ac015009a021c034818f02ca0f2492e4015810e066c1524013802e06bc8a14005809a41e4084400380d60654001866d250a022a001c01300d6066c043800500720d2404a80a90882014c00186370c6a174c2ea80f105fa47c493c8096800700d400d86270006066c043822701421aac00a80830c3e0baa00ac0a9007201341348014814300d4054809f0336021c02680bd0982042436380a0817b021c43c86a70179028620486d305fa1a34050937c80a701ac0cd8087000a02540548013032a00e41a4804d00a6) (ReplayFast.packedGroup 4 0x286403a87c2800f0434000826b13fe023450c83930a9e0ed4859852928ae165c2d08a9114d6213c3488a4702ca1de41cd832100dd0016002800104d627da002c00300e60e2408683fd0421000e01c80070003000c0028001001e0022002c0010012000c339818d000600e400483490056466c1f885f50cde001401b810d0016511c01c8669001a4c8492f867327fa0044a1280e9085a0802005c009000600e4339800523e21aac0ea4009800a000c01c80090002043400b86ab23e20152004c001054900160438165007a12ec26c8003009a00141e48390800b0014043808f03220022002c08702ca00f425d84d91212000c01b804d20e2466400c82a5003a061c42d802b00ae48bc345906a80070e2400281970002029c001800b017e00d41c4867d0cf21834455400b821a0e240028015067200e41a4800b068e205440b83a923e21384009400b8712001419c803900060d24086801b06a608dc4148815004e0df42b780130942002a00dc10d069200e400283390149004e9e08a06800b0e24086801b002a00e40028611147228bc06e8a30800b006c30883890c12000c00a8051018618340098525000a00e404888b4803700041c482a48033006421b80b31e5d00666ef842b1ba5004e026802280170e1488f4007889605a2002c0830226))) (q (ReplayFast.packedGroup 2 0x48cc30686ea8013283c004800b806a28fa004c56b03521dec002808d000209ac0018009141a281420d800a8013000c1c48081000e1dcc004800b157200f416f400b805a01dc51c400999e61dca003c005011a00041358003021a27fc05881a7000e2a5c01a807714322a442b584b700121dec1bf8a8e8013) (q (ReplayFast.packedGroup 1 0x2342a7800104d60434467883d00f6039c4fb810307be0ce472a8a2c8013002c0048007141e28fc001856b11b621ec1c4802d004601d400080330112) (ReplayFast.packedGroup 0 0x3000200e40b440038072000c1c48545141e001c0048701000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38448 : (runProg 6 (evenMask 217) (s38448,get4 s38448 0) p38448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h62 h64 h76 h79 h80 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s38448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R Z7035 u64 64),(R u1 Z3 1)⟩,⟨Z928,(R Z4758 u8 8),Z928,Z928⟩,⟨Z1799,(R Z5314 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6046,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z141,(R Z4010 u8 8),(R Z7589 u98 98),Z141⟩,⟨Z1139,(R (R Z4841 u8 8) u103 103),Z1139,Z1139⟩,⟨Z1982,Z5438,Z1982,Z1982⟩,⟨(R u49 Z2895 49),Z6218,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z320,(R Z4251 u79 79),(R Z7841 u64 64),Z320⟩,⟨Z1359,Z5101,Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z5571,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3211,Z6442,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z541 76),Z4450,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1501 29),(R Z5210 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2476 80),(R Z5731 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3491,Z6664,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3816,Z7242,(R u65 Z26 65)⟩,⟨Z969,(R (R Z4777 u8 8) u79 79),Z969,Z969⟩,⟨(R u44 Z1827 44),(R Z5341 u20 20),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2719 113),Z6086,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z183,(R Z4029 u8 8),Z7706,Z183⟩,⟨Z1186,(R Z4867 u8 8),Z1186,Z1186⟩,⟨Z2041,Z5467,Z2041,Z2041⟩,⟨(R u62 Z2965 62),Z6262,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4284 u20 20) u103 103),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1396,Z5120,Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z5608,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,Z6528,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4521 u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1553,(R Z5229 u79 79),Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z5773,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3564,Z6694,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,Z7350,(R u1 Z43 1)⟩,⟨Z1025,(R Z4799 u8 8),Z1025,Z1025⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5372 u20 20),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2801,(R Z6130 u98 98),Z2801,Z2801⟩⟩,⟨⟨Z255,Z4152,(R Z7736 u98 98),Z255⟩,⟨Z1254,(R (R Z5057 u20 20) u79 79),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5510,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,(R Z6362 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R Z4337 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1426 60),Z5150,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),Z5638,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3355,(R Z6564 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R Z747 u16 16),Z4566,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5251 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z5962,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3632,(R Z6840 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3985 u8 8) u20 20),(R Z7525 u98 98),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R (R Z4818 u8 8) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1934,(R Z5398 u20 20),Z1934,Z1934⟩,⟨(R u120 Z2867 120),(R Z6168 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z289,(R Z4206 u79 79),(R (R Z7767 u64 64) u98 98),Z289⟩,⟨Z1323,(R Z5077 u20 20),Z1323,Z1323⟩,⟨(R Z2187 u98 98),Z5536,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z3056 60),(R Z6400 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4390 u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1485 93),Z5182,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2384 45),Z5693,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3424,(R Z6600 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4626 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5276 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6008,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3689,Z6956,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R Z7106 u64 64),(R u1 Z12 1)⟩,⟨Z932,(R Z4762 u8 8),Z932,Z932⟩,⟨(R Z1814 u103 103),(R Z5320 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2660 120),Z6058,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4016 u8 8),(R Z7629 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1144 u88 88),(R Z4848 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1989,Z5447,Z1989,Z1989⟩,⟨(R u113 Z2928 113),Z6226,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4258 u20 20),(R Z7848 u64 64),(R Z325 u8 8)⟩,⟨Z1369,Z5105,Z1369,Z1369⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5588,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3242,(R Z6494 u98 98),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z548 76),Z4469,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1505 29),(R (R Z5214 u79 79) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z5738,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,(R Z6672 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R Z7251 u98 98),(R u65 Z30 65)⟩,⟨Z980,(R (R Z4784 u8 8) u20 20),Z980,Z980⟩,⟨Z1831,(R Z5345 u20 20),Z1831,Z1831⟩,⟨(R u62 Z2742 62),Z6094,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4046 u8 8),(R Z7711 u64 64),(R u76 Z187 76)⟩,⟨Z1194,(R Z4871 u8 8),Z1194,Z1194⟩,⟨(R u120 Z2070 120),Z5474,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6274,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z392,(R Z4296 u20 20),Z392,Z392⟩,⟨Z1404,Z5127,Z1404,Z1404⟩,⟨(R u109 Z2317 109),Z5612,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,(R Z6536 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4527,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),(R Z5236 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z5797,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,Z6704,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7364,(R u65 Z63 65)⟩,⟨Z1035,(R Z4803 u8 8),Z1035,Z1035⟩,⟨(R Z1869 u108 108),(R Z5376 u20 20),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2809 u56 56),Z6138,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z267,Z4162,(R Z7742 u98 98),Z267⟩,⟨(R u93 Z1286 93),(R Z5061 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2147 44),Z5520,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3042,Z6369,Z3042,Z3042⟩⟩,⟨⟨Z466,Z4351,Z466,Z466⟩,⟨Z1444,Z5158,Z1444,Z1444⟩,⟨(R u45 Z2334 45),(R Z5655 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z6572,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4588,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u80 Z1638 80),(R Z5258 u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),Z5976,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,Z6848,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3989 u8 8),Z7540,(R u1 Z104 1)⟩,⟨(R u24 Z1096 24),(R Z4825 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1943,Z5419,Z1943,Z1943⟩,⟨(R u120 Z2872 120),Z6182,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z293,(R Z4216 u79 79),Z7773,Z293⟩,⟨Z1341,(R Z5083 u20 20),Z1341,Z1341⟩,⟨(R u44 Z2198 44),(R Z5543 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6414,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z503,Z4402,Z503,Z503⟩,⟨(R u93 Z1489 93),(R (R Z5195 u20 20) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z5710,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3452,Z6612,Z3452,Z3452⟩⟩,⟨⟨(R Z904 u20 20),Z4654,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1734,(R Z5280 u79 79),Z1734,Z1734⟩,⟨(R u49 Z2588 49),Z6016,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3699,Z6987,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7131 u98 98),(R u1 Z18 1)⟩,⟨Z953,(R (R Z4769 u8 8) u79 79),Z953,Z953⟩,⟨Z1819,(R Z5329 u20 20),Z1819,Z1819⟩,⟨(R u120 Z2673 120),Z6066,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z174,(R Z4021 u8 8),(R Z7691 u98 98),Z174⟩,⟨Z1148,(R Z4852 u8 8),Z1148,Z1148⟩,⟨Z1995,(R Z5456 u103 103),Z1995,Z1995⟩,⟨Z2946,Z6238,Z2946,Z2946⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4263 u20 20),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1377,Z5109,Z1377,Z1377⟩,⟨(R u44 Z2253 44),Z5593,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3261,Z6502,Z3261,Z3261⟩⟩,⟨⟨(R u76 Z593 76),Z4492,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5221 u79 79),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2494 49),Z5755,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3506,Z6680,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7281,Z35⟩,⟨Z985,(R (R Z4788 u8 8) u20 20),Z985,Z985⟩,⟨(R u44 Z1835 44),(R (R Z5355 u20 20) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2764 120),Z6102,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4130,Z7724,(R u1 Z206 1)⟩,⟨(R Z1198 u88 88),(R (R Z4878 u8 8) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2075 120),(R Z5482 u103 103),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6284,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z406,Z4318,Z406,Z406⟩,⟨Z1409,Z5139,Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z5619,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,(R Z6548 u98 98),Z3333,Z3333⟩⟩,⟨⟨Z671,Z4536,Z671,Z671⟩,⟨(R u29 Z1567 29),(R Z5240 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R Z5818 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,(R Z6712 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,Z7493,(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),(R Z4807 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1894,(R Z5383 u20 20),Z1894,Z1894⟩,⟨(R u120 Z2815 120),Z6152,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z277,Z4170,(R (R Z7747 u64 64) u98 98),Z277⟩,⟨(R u93 Z1299 93),(R (R Z5065 u79 79) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2152 44),(R Z5524 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3046 u124 124),Z6380,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z480 u12 12),Z4377,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1451 76),(R Z5165 u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2338 45),Z5662,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3384,Z6584,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4596,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1651 80),(R Z5262 u79 79),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2552 113),Z5988,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3645,Z6860,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3994 u8 8),Z7544,(R u65 Z118 65)⟩,⟨(R u24 Z1107 24),(R (R Z4830 u8 8) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1966,(R Z5423 u103 103),Z1966,Z1966⟩,⟨(R u120 Z2880 120),Z6198,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z297,(R (R Z4224 u79 79) u103 103),Z7789,Z297⟩,⟨Z1349,Z5090,Z1349,Z1349⟩,⟨Z2209,Z5550,Z2209,Z2209⟩,⟨(R (R u60 Z3074 60) u64 64),Z6426,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z512,Z4422,Z512,Z512⟩,⟨(R u93 Z1493 93),(R (R Z5199 u20 20) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),(R Z5717 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3460,Z6624,Z3460,Z3460⟩⟩,⟨⟨Z920,Z4690,Z920,Z920⟩,⟨Z1765,(R (R Z5287 u79 79) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6024,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3726,(R Z6995 u98 98),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,Z7209,(R u65 Z22 65)⟩,⟨(R Z960 u20 20),(R (R Z4773 u8 8) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1823 44),(R Z5333 u20 20),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2688 49),Z6078,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z179,(R Z4025 u8 8),(R Z7695 u98 98),Z179⟩,⟨(R u24 Z1155 24),(R Z4859 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2030,Z5463,Z2030,Z2030⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z6254 u98 98),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4274 u20 20),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1383,Z5116,Z1383,Z1383⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5600 u103 103),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u120 Z3310 120),Z6516,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4512,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1529 93),(R Z5225 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R Z5762 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,(R Z6686 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,Z7309,(R u1 Z39 1)⟩,⟨Z1018,(R (R Z4792 u8 8) u20 20),Z1018,Z1018⟩,⟨Z1850,(R Z5362 u20 20),Z1850,Z1850⟩,⟨(R u120 Z2776 120),Z6118,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4138,Z7730,(R u65 Z227 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z4888 u8 8),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2107,Z5493,Z2107,Z2107⟩,⟨(R u60 Z3006 60),Z6350,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4331,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R Z5626 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3341,(R Z6556 u98 98),Z3341,Z3341⟩⟩,⟨⟨Z714,Z4556,Z714,Z714⟩,⟨(R u93 Z1581 93),(R Z5247 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z5856,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3616,Z6831,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3979 u8 8),Z7514,(R u1 Z90 1)⟩,⟨(R u29 Z1056 29),(R Z4814 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1920 u103 103),(R (R Z5391 u20 20) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2822 120),Z6160,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z285,(R Z4194 u79 79),(R (R Z7758 u64 64) u98 98),Z285⟩,⟨Z1310,(R Z5072 u79 79),Z1310,Z1310⟩,⟨(R (R Z2183 u98 98) u108 108),Z5532,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R Z3050 u124 124),Z6388,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z495,Z4384,Z495,Z495⟩,⟨(R u29 Z1473 29),Z5172,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z5675,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3417,Z6592,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4619,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5269 u79 79) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2574 u98 98),Z5996,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3675,Z6876,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4002 u8 8),Z7559,(R u65 Z128 65)⟩,⟨Z1120,(R Z4837 u8 8),Z1120,Z1120⟩,⟨Z1974,Z5433,Z1974,Z1974⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6210,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z314,(R Z4234 u79 79),Z7810,Z314⟩,⟨Z1355,(R Z5094 u103 103),Z1355,Z1355⟩,⟨(R Z2236 u108 108),(R Z5560 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6434,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z532,Z4434,Z532,Z532⟩,⟨(R u93 Z1497 93),(R (R Z5203 u20 20) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z5724,Z2435,Z2435⟩,⟨Z3465,Z6656,Z3465,Z3465⟩⟩,⟨⟨Z924,(R Z4753 u8 8),Z924,Z924⟩,⟨Z1783,(R Z5297 u79 79),Z1783,Z1783⟩,⟨(R u113 Z2612 113),Z6034,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3738,Z7024,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7042,(R u1 Z5 1)⟩,⟨Z929,(R Z4759 u8 8),Z929,Z929⟩,⟨Z1800,(R Z5317 u20 20),Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z6048,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4012 u8 8),(R Z7591 u98 98),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1140,(R Z4842 u8 8),Z1140,Z1140⟩,⟨Z1983,Z5442,Z1983,Z1983⟩,⟨(R u49 Z2907 49),Z6220,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4254 u20 20),(R Z7842 u64 64),(R Z321 u8 8)⟩,⟨Z1360,Z5102,Z1360,Z1360⟩,⟨Z2241,Z5572,Z2241,Z2241⟩,⟨(R (R Z3234 u61 61) u64 64),Z6444,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4451,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1502 29),(R Z5211 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2477 80),Z5732,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3495,Z6666,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,Z7243,(R u65 Z27 65)⟩,⟨Z970,(R (R Z4778 u8 8) u79 79),Z970,Z970⟩,⟨Z1828,(R Z5342 u20 20),Z1828,Z1828⟩,⟨(R u113 Z2726 113),Z6088,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u76 Z184 76),(R Z4030 u8 8),Z7707,(R u76 Z184 76)⟩,⟨Z1187,(R (R Z4868 u8 8) u103 103),Z1187,Z1187⟩,⟨(R (R Z2053 u8 8) u56 56),Z5468,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2982,Z6264,Z2982,Z2982⟩⟩,⟨⟨Z386,(R Z4288 u20 20),Z386,Z386⟩,⟨Z1400,Z5121,Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R Z5609 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,(R Z6530 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4523 u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1554 29),(R Z5230 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R Z5789 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3566,Z6696,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,Z7351,(R u1 Z44 1)⟩,⟨Z1029,(R Z4800 u8 8),Z1029,Z1029⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5373 u20 20),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2804,(R Z6132 u98 98),Z2804,Z2804⟩⟩,⟨⟨Z256,Z4154,(R Z7737 u98 98),Z256⟩,⟨(R u29 Z1255 29),(R Z5058 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5514,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3037,(R Z6364 u98 98),Z3037,Z3037⟩⟩,⟨⟨Z455,(R Z4338 u103 103),Z455,Z455⟩,⟨Z1440,Z5151,Z1440,Z1440⟩,⟨(R u45 Z2331 45),Z5646,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3357,(R (R Z6566 u64 64) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R Z748 u16 16),Z4568,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,(R Z5252 u79 79),Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z5964,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,(R Z6842 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3986 u8 8) u20 20),Z7531,(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R Z4819 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R Z5403 u20 20),Z1936,Z1936⟩,⟨(R u120 Z2868 120),Z6170,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z290,(R Z4207 u79 79),Z7770,Z290⟩,⟨Z1327,(R Z5078 u20 20),Z1327,Z1327⟩,⟨(R (R Z2188 u98 98) u108 108),Z5537,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6408,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4392 u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1486 93),Z5186,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z5701,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3427,Z6606,Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4629 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5277 u79 79) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6010,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3690,(R Z6958 u64 64),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3765,(R Z7118 u98 98),(R u1 Z13 1)⟩,⟨Z933,(R Z4763 u8 8),Z933,Z933⟩,⟨Z1815,(R Z5321 u20 20),Z1815,Z1815⟩,⟨(R u120 Z2661 120),Z6060,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4018 u8 8) u103 103),(R Z7631 u64 64),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1145 u88 88),(R Z4849 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1990,Z5449,Z1990,Z1990⟩,⟨(R u113 Z2933 113),Z6228,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z329,(R Z4260 u20 20),(R Z7852 u64 64),Z329⟩,⟨Z1370,Z5106,Z1370,Z1370⟩,⟨(R u44 Z2247 44),Z5589,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3258,(R Z6496 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z554,Z4470,Z554,Z554⟩,⟨(R u29 Z1506 29),(R Z5215 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),Z5746,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3501,Z6674,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7266,(R u65 Z31 65)⟩,⟨Z982,(R (R Z4785 u8 8) u20 20),Z982,Z982⟩,⟨(R u44 Z1832 44),(R Z5347 u20 20),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 Z2754 62),Z6096,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z190,(R Z4122 u79 79),Z7720,Z190⟩,⟨(R Z1195 u88 88),(R Z4875 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2072 120),Z5476,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6276,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4310 u20 20),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1406,(R Z5130 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z5616,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3326,(R Z6538 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4529,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5237 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z5801,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,(R Z6706 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7383,(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),(R Z4804 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5377 u20 20),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2810 u56 56),Z6146,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4163,(R Z7743 u98 98),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5062 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2149 44),Z5521,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3043,Z6370,Z3043,Z3043⟩⟩,⟨⟨Z476,Z4352,Z476,Z476⟩,⟨(R u76 Z1445 76),Z5159,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5656,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3375,Z6578,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z819 80),(R Z4590 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1642 80),(R Z5259 u79 79),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2532 49),Z5978,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,Z6850,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3990 u8 8),Z7541,(R u65 Z115 65)⟩,⟨(R u24 Z1098 24),(R Z4827 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1945,Z5420,Z1945,Z1945⟩,⟨(R u120 Z2874 120),Z6192,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z294,(R Z4218 u79 79),(R Z7775 u64 64),Z294⟩,⟨Z1342,(R Z5087 u20 20),Z1342,Z1342⟩,⟨(R u44 Z2199 44),Z5544,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 Z3067 60),Z6416,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z504,Z4403,Z504,Z504⟩,⟨(R u93 Z1490 93),(R (R Z5196 u20 20) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z5711,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,Z6614,Z3455,Z3455⟩⟩,⟨⟨(R Z906 u20 20),Z4656,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1735,(R Z5284 u79 79),Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z6018,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3703,Z6989,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,Z7165,(R u65 Z19 65)⟩,⟨(R Z957 u20 20),(R (R Z4770 u8 8) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 Z1820 44),(R Z5330 u20 20),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2678 u124 124),Z6068,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4022 u8 8),(R Z7692 u98 98),(R u76 Z175 76)⟩,⟨(R u24 Z1149 24),(R Z4853 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1996,Z5457,Z1996,Z1996⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6242,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4266 u20 20),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1380,Z5110,Z1380,Z1380⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5597,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3263,Z6504,Z3263,Z3263⟩⟩,⟨⟨(R u76 Z594 76),Z4493,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5222 u79 79),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2495 49),Z5756,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3528,Z6681,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7282 u64 64),(R u1 Z36 1)⟩,⟨Z986,(R (R Z4789 u8 8) u20 20),Z986,Z986⟩,⟨(R u44 Z1836 44),(R Z5356 u20 20),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2770,Z6106,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z207 1),Z4132,Z7725,(R u1 Z207 1)⟩,⟨(R Z1199 u88 88),(R (R Z4882 u8 8) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2076 120),(R Z5483 u103 103),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2999,Z6286,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),Z4325,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,(R Z5140 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z5620,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R Z6550 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R Z694 u16 16),Z4550,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5241 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),(R Z5822 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,Z6735,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3923,Z7497,(R Z87 u98 98)⟩,⟨(R Z1041 u88 88),(R Z4808 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5384 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2817 120),Z6154,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z281,Z4171,(R Z7754 u98 98),Z281⟩,⟨Z1304,(R Z5066 u79 79),Z1304,Z1304⟩,⟨Z2155,Z5525,Z2155,Z2155⟩,⟨(R Z3047 u124 124),Z6382,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4378,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1453 76),(R Z5166 u103 103),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5664 u103 103),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3385,Z6586,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R Z827 u79 79) 80),Z4602,(R u80 (R Z827 u79 79) 80),(R u80 (R Z827 u79 79) 80)⟩,⟨(R Z1654 u88 88),(R Z5263 u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),(R Z5990 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,(R Z6862 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3996 u8 8),(R Z7545 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1108 24),(R Z4831 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1971 u98 98),Z5424,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u120 Z2883 120),Z6200,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z298,(R Z4226 u79 79),(R Z7795 u64 64),Z298⟩,⟨Z1352,Z5091,Z1352,Z1352⟩,⟨Z2229,(R Z5551 u103 103),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6428,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z524,Z4425,Z524,Z524⟩,⟨(R u93 Z1494 93),(R (R (R Z5200 u20 20) u79 79) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z5718,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3462,(R Z6626 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z921,Z4708,Z921,Z921⟩,⟨Z1770,(R (R Z5291 u79 79) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R Z6026 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3733,Z7004,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,Z7216,(R u65 Z23 65)⟩,⟨Z962,(R (R Z4774 u8 8) u79 79),Z962,Z962⟩,⟨Z1824,(R Z5334 u20 20),Z1824,Z1824⟩,⟨(R u49 Z2693 49),Z6080,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z180,(R Z4026 u8 8),(R (R Z7696 u64 64) u98 98),Z180⟩,⟨(R u24 Z1157 24),(R (R Z4860 u8 8) u103 103),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2031,Z5464,Z2031,Z2031⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z6256 u98 98),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z380,(R Z4276 u20 20),Z380,Z380⟩,⟨Z1391,Z5117,Z1391,Z1391⟩,⟨(R u45 Z2301 45),Z5601,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3313 u124 124) u126 126),Z6518,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4513,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1531 93),(R Z5226 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z5763 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3550,(R Z6688 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z7312,(R u1 Z40 1)⟩,⟨Z1019,(R (R Z4793 u8 8) u20 20),Z1019,Z1019⟩,⟨Z1851,(R (R Z5365 u20 20) u103 103),Z1851,Z1851⟩,⟨Z2779,Z6120,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),Z4142,(R Z7731 u64 64),(R u65 Z233 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z4889 u8 8),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2110 109),Z5494,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),Z6352,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4332,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1414,Z5147,Z1414,Z1414⟩,⟨(R u109 Z2326 109),(R Z5627 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R Z6558 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z715,(R Z4558 u103 103),Z715,Z715⟩,⟨(R u93 Z1583 93),(R Z5248 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z5954,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,Z6836,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3980 u8 8),Z7519,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R Z4815 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R (R Z5392 u20 20) u103 103),Z1924,Z1924⟩,⟨Z2828,Z6162,Z2828,Z2828⟩⟩,⟨⟨Z286,(R Z4196 u79 79),(R Z7760 u98 98),Z286⟩,⟨Z1317,(R Z5073 u20 20),Z1317,Z1317⟩,⟨(R (R Z2184 u98 98) u108 108),Z5533,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3051,Z6392,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z496 76),Z4385,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1477 29),Z5173,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R Z5680 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3418,Z6594,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4621 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5270 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z5998,Z2575,Z2575⟩,⟨Z3677,(R Z6882 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4003 u8 8),(R Z7565 u64 64),(R u65 Z129 65)⟩,⟨Z1127,(R Z4838 u8 8),Z1127,Z1127⟩,⟨(R Z1975 u98 98),Z5434,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6212,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z315,(R Z4235 u79 79),Z7835,Z315⟩,⟨Z1356,Z5095,Z1356,Z1356⟩,⟨(R Z2237 u108 108),(R Z5561 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6436,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4442,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z5207 u20 20) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5725 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3467,Z6658,Z3467,Z3467⟩⟩,⟨⟨Z925,(R Z4754 u8 8),Z925,Z925⟩,⟨Z1787,(R Z5298 u79 79),Z1787,Z1787⟩,⟨(R u113 Z2613 113),Z6036,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3739,(R Z7026 u64 64),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,Z7082,(R u1 Z8 1)⟩,⟨Z930,(R (R Z4760 u8 8) u103 103),Z930,Z930⟩,⟨(R Z1812 u103 103),(R Z5318 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z6050,Z2628,Z2628⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R Z4013 u8 8),Z7597,(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1142 u88 88),(R Z4843 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1984,Z5443,Z1984,Z1984⟩,⟨(R Z2916 u61 61),Z6222,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4255 u20 20),Z7844,(R Z323 u8 8)⟩,⟨Z1363,Z5103,Z1363,Z1363⟩,⟨(R u44 Z2243 44),Z5580,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6446 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4452,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1503 29),(R Z5212 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2481 80),Z5733,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3496,Z6668,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7245,(R u65 Z28 65)⟩,⟨Z971,(R (R Z4779 u8 8) u79 79),Z971,Z971⟩,⟨(R u44 Z1829 44),(R Z5343 u20 20),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2731,Z6090,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z185 76),(R Z4031 u8 8),Z7709,(R u76 Z185 76)⟩,⟨Z1190,(R Z4869 u8 8),Z1190,Z1190⟩,⟨(R u120 Z2068 120),Z5472,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2992,Z6270,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z388 80),(R Z4293 u20 20),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1401,Z5122,Z1401,Z1401⟩,⟨(R u109 Z2315 109),Z5610,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,(R Z6532 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z618,Z4525,Z618,Z618⟩,⟨(R u29 Z1555 29),(R Z5234 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z5790 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,(R Z6698 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R Z7356 u98 98),(R u1 Z45 1)⟩,⟨Z1030,(R Z4801 u8 8),Z1030,Z1030⟩,⟨(R Z1867 u98 98),(R (R Z5374 u20 20) u103 103),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2807,Z6134,Z2807,Z2807⟩⟩,⟨⟨Z264,Z4155,(R Z7738 u98 98),Z264⟩,⟨Z1278,(R Z5059 u79 79),Z1278,Z1278⟩,⟨Z2136,Z5515,Z2136,Z2136⟩,⟨Z3038,Z6366,Z3038,Z3038⟩⟩,⟨⟨Z459,(R Z4340 u103 103),Z459,Z459⟩,⟨Z1441,Z5152,Z1441,Z1441⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5653,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3359,(R (R Z6568 u64 64) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4572,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u24 Z1611 24),(R Z5253 u79 79),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2529 49),Z5966,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,(R Z6845 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3987 u8 8) u20 20),Z7533,(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),(R Z4820 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1937,(R Z5407 u20 20),Z1937,Z1937⟩,⟨(R u120 Z2869 120),Z6178,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z291,(R Z4210 u79 79),Z7771,Z291⟩,⟨Z1329,(R Z5079 u20 20),Z1329,Z1329⟩,⟨Z2189,Z5541,Z2189,Z2189⟩,⟨(R u60 Z3061 60),(R Z6410 u98 98),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4393,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1487 93),(R (R Z5193 u20 20) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),Z5708,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3428,Z6608,Z3428,Z3428⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4631 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R Z5278 u79 79),Z1723,Z1723⟩,⟨(R u49 Z2586 49),Z6012,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3691,(R Z6982 u98 98),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3767,Z7120,(R u1 Z15 1)⟩,⟨Z934,(R Z4767 u8 8),Z934,Z934⟩,⟨(R Z1817 u103 103),(R Z5322 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2666 120),(R Z6062 u98 98),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4019 u8 8) u103 103),(R Z7688 u98 98),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1146,(R Z4850 u8 8),Z1146,Z1146⟩,⟨Z1993,Z5453,Z1993,Z1993⟩,⟨(R u113 Z2934 113),(R Z6230 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z332,(R Z4261 u20 20),Z332,Z332⟩,⟨Z1374,(R Z5107 u103 103),Z1374,Z1374⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z5590 u103 103),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3259,Z6498,Z3259,Z3259⟩⟩,⟨⟨(R Z564 u79 79),Z4476,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5216 u79 79),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2492 49),(R Z5753 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3503,Z6676,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z7278,(R u65 Z32 65)⟩,⟨Z983,(R (R Z4786 u8 8) u20 20),Z983,Z983⟩,⟨(R u44 Z1833 44),(R Z5351 u20 20),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2757 u56 56),(R Z6098 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z194,(R Z4123 u79 79),Z7721,Z194⟩,⟨(R Z1196 u88 88),(R (R Z4876 u8 8) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 Z2073 120),Z5480,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2996 u124 124),Z6278,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z397 80),Z4314,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R Z5617 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3327,(R Z6540 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4533,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5238 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z5810,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R Z6708 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,Z7390,(R u65 Z66 65)⟩,⟨(R Z1037 u88 88),(R (R Z4805 u8 8) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5381 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2811 u56 56),Z6148,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z275,Z4166,(R Z7744 u98 98),Z275⟩,⟨(R u93 Z1292 93),(R Z5063 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),Z5522,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3044,Z6372,Z3044,Z3044⟩⟩,⟨⟨Z477,Z4365,Z477,Z477⟩,⟨(R u76 Z1447 76),Z5160,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2336 45),Z5657,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3378,Z6580,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4592 u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u80 Z1644 80),(R (R Z5260 u79 79) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2549 113),Z5980,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,(R Z6855 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3991 u8 8),Z7542,(R u65 Z116 65)⟩,⟨(R u24 Z1099 24),(R Z4828 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1946,Z5421,Z1946,Z1946⟩,⟨(R u120 Z2877 120),(R Z6194 u98 98),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z295,(R Z4220 u79 79),Z7782,Z295⟩,⟨Z1347,Z5088,Z1347,Z1347⟩,⟨Z2204,Z5545,Z2204,Z2204⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6418,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z505,Z4404,Z505,Z505⟩,⟨(R u93 Z1491 93),(R (R Z5197 u20 20) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2396 45),Z5712,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3456,Z6616,Z3456,Z3456⟩⟩,⟨⟨(R Z907 u20 20),Z4671,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1736,(R (R Z5285 u79 79) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z6020,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3706,(R Z6991 u64 64),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R Z7169 u64 64),(R u65 Z20 65)⟩,⟨(R Z958 u20 20),(R (R Z4771 u8 8) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1821,(R Z5331 u20 20),Z1821,Z1821⟩,⟨Z2681,Z6070,Z2681,Z2681⟩⟩,⟨⟨(R u76 Z176 76),(R Z4023 u8 8),(R Z7693 u98 98),(R u76 Z176 76)⟩,⟨(R u24 Z1152 24),(R Z4854 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1999,Z5458,Z1999,Z1999⟩,⟨(R u62 Z2952 62),Z6244,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4270 u20 20),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1381,Z5114,Z1381,Z1381⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5598,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u120 Z3298 120),Z6512,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4496,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5223 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),Z5760,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3545,Z6682,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7285,(R u1 Z37 1)⟩,⟨Z988,(R (R Z4790 u8 8) u20 20),Z988,Z988⟩,⟨Z1837,(R Z5357 u20 20),Z1837,Z1837⟩,⟨(R u120 Z2772 120),Z6108,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4134,(R Z7726 u64 64),(R u65 Z221 65)⟩,⟨Z1200,(R Z4883 u8 8),Z1200,Z1200⟩,⟨Z2083,(R Z5487 u103 103),Z2083,Z2083⟩,⟨(R u60 Z3000 60),Z6288,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4329,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z5624,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R Z6552 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z695 u16 16),Z4553,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5242 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),(R Z5823 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,Z6798,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3931,(R Z7500 u64 64),Z88⟩,⟨Z1042,(R Z4812 u8 8),Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R Z5385 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2818 120),Z6156,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z282,Z4186,(R Z7756 u98 98),Z282⟩,⟨Z1307,(R Z5067 u79 79),Z1307,Z1307⟩,⟨Z2156,Z5526,Z2156,Z2156⟩,⟨(R Z3048 u124 124),Z6384,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4381,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1456 76),(R Z5167 u103 103),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2356 109),Z5666,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3412,Z6588,Z3412,Z3412⟩⟩,⟨⟨Z830,Z4604,Z830,Z830⟩,⟨Z1659,(R Z5267 u79 79),Z1659,Z1659⟩,⟨(R u113 Z2555 113),(R Z5992 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3651,(R Z6873 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3998 u8 8),Z7552,(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),(R Z4832 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1972 u98 98),Z5426,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6202,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z299,(R Z4227 u79 79),Z7805,Z299⟩,⟨Z1353,Z5092,Z1353,Z1353⟩,⟨Z2232,Z5554,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6430,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z528,Z4426,Z528,Z528⟩,⟨(R u93 Z1495 93),(R (R Z5201 u20 20) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z5719,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3463,(R Z6628 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z922,(R (R Z4751 u8 8) u79 79),Z922,Z922⟩,⟨Z1772,(R Z5292 u79 79),Z1772,Z1772⟩,⟨(R u113 Z2604 113),(R Z6028 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3735,Z7010,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R Z7238 u98 98),(R u65 Z24 65)⟩,⟨Z967,(R (R Z4775 u8 8) u79 79),Z967,Z967⟩,⟨Z1825,(R Z5335 u20 20),Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z6082,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4027 u8 8),Z7697,(R u76 Z181 76)⟩,⟨(R u24 Z1158 24),(R Z4861 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2032,(R Z5465 u103 103),Z2032,Z2032⟩,⟨(R u60 Z2962 60),Z6258,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4278 u20 20),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1394,Z5118,Z1394,Z1394⟩,⟨(R u45 Z2303 45),Z5603,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3317,Z6520,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4517,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z5767 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3555,Z6690,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,Z7314,(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4794 u8 8) u20 20),Z1023,Z1023⟩,⟨Z1854,(R Z5366 u20 20),Z1854,Z1854⟩,⟨(R Z2785 u126 126),Z6126,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z244,Z4146,(R Z7733 u98 98),Z244⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z4893 u8 8),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2115 109),Z5502,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3015,Z6358,Z3015,Z3015⟩⟩,⟨⟨(R u65 Z434 65),Z4334,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),Z5148,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2328 109),(R Z5631 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,(R Z6560 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z722,(R Z4560 u103 103),Z722,Z722⟩,⟨(R u93 Z1590 93),(R Z5249 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z5956,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,(R Z6838 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3982 u8 8) u79 79),Z7520,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R Z4816 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,(R (R Z5396 u20 20) u103 103),Z1930,Z1930⟩,⟨Z2831,Z6164,Z2831,Z2831⟩⟩,⟨⟨Z287,(R Z4198 u79 79),(R Z7761 u98 98),Z287⟩,⟨Z1321,(R Z5075 u20 20),Z1321,Z1321⟩,⟨(R Z2185 u108 108),(R Z5534 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3054 60),Z6396,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z497 76),Z4386,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5177,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2364 109),(R Z5682 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3420,Z6596,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4623 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5271 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6000,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3682,Z6921,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4006 u8 8),(R Z7578 u98 98),(R u65 Z130 65)⟩,⟨Z1128,(R Z4839 u8 8),Z1128,Z1128⟩,⟨(R Z1976 u98 98),(R Z5435 u103 103),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6214,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z317,(R Z4236 u79 79),(R Z7836 u64 64),Z317⟩,⟨Z1357,Z5096,Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z5566,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6438,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4446,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),(R Z5208 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2470 80),(R Z5726 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3488,Z6660,Z3488,Z3488⟩⟩,⟨⟨Z926,(R Z4756 u8 8),Z926,Z926⟩,⟨Z1788,(R Z5306 u79 79),Z1788,Z1788⟩,⟨(R u113 Z2614 113),Z6038,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3741,Z7028,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,Z7087,(R u1 Z9 1)⟩,⟨Z931,(R Z4761 u8 8),Z931,Z931⟩,⟨(R Z1813 u103 103),(R (R Z5319 u20 20) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6052,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z4014 u8 8),Z7625,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1143 u88 88),(R Z4844 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,(R Z5446 u103 103),Z1987,Z1987⟩,⟨(R u113 Z2921 113),Z6224,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4256 u20 20),Z7846,(R Z324 u8 8)⟩,⟨Z1368,Z5104,Z1368,Z1368⟩,⟨(R u44 Z2244 44),Z5587,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3237 u61 61),(R Z6448 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u76 Z547 76),Z4466,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5213 u79 79),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2482 u108 108),Z5737,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3498,(R Z6670 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R Z7247 u64 64),(R u65 Z29 65)⟩,⟨Z979,(R (R Z4783 u8 8) u79 79),Z979,Z979⟩,⟨Z1830,(R (R Z5344 u20 20) u103 103),Z1830,Z1830⟩,⟨Z2734,Z6092,Z2734,Z2734⟩⟩,⟨⟨Z186,(R Z4032 u8 8),Z7710,Z186⟩,⟨Z1193,(R Z4870 u8 8),Z1193,Z1193⟩,⟨Z2069,(R Z5473 u103 103),Z2069,Z2069⟩,⟨(R (R Z2993 u124 124) u126 126),Z6272,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4294 u20 20),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1403,Z5126,Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z5611,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,(R Z6534 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4526,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R Z5235 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z5791 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3574,(R Z6700 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,Z7362,(R u65 Z62 65)⟩,⟨Z1031,(R Z4802 u8 8),Z1031,Z1031⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5375 u20 20),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2808 u56 56),Z6136,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z265,(R Z4159 u103 103),(R (R Z7740 u64 64) u98 98),Z265⟩,⟨(R u93 Z1281 93),(R Z5060 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,Z5516,Z2146,Z2146⟩,⟨Z3041,Z6368,Z3041,Z3041⟩⟩,⟨⟨Z465,Z4350,Z465,Z465⟩,⟨(R u76 Z1442 76),Z5156,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2333 45),Z5654,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3372,Z6570,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4586,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5257 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z5974,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3637,(R (R Z6847 u64 64) u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3988 u8 8) u20 20),Z7534,(R u1 Z103 1)⟩,⟨Z1095,(R Z4821 u8 8),Z1095,Z1095⟩,⟨Z1940,(R Z5411 u20 20),Z1940,Z1940⟩,⟨(R u120 Z2871 120),Z6180,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z292,(R Z4211 u79 79),Z7772,Z292⟩,⟨Z1330,(R (R Z5080 u20 20) u103 103),Z1330,Z1330⟩,⟨(R u44 Z2197 44),Z5542,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z6412 u98 98),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z502,Z4395,Z502,Z502⟩,⟨(R u93 Z1488 93),(R (R Z5194 u20 20) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2393 45),(R Z5709 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3451,Z6610,Z3451,Z3451⟩⟩,⟨⟨Z883,(R Z4632 u103 103),Z883,Z883⟩,⟨Z1733,(R Z5279 u79 79),Z1733,Z1733⟩,⟨(R u49 Z2587 49),Z6014,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3697,Z6984,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3773,(R Z7128 u98 98),(R u1 Z16 1)⟩,⟨Z936,(R (R (R Z4768 u8 8) u20 20) u79 79),Z936,Z936⟩,⟨Z1818,(R Z5328 u20 20),Z1818,Z1818⟩,⟨(R u120 Z2667 120),(R Z6064 u98 98),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4020 u8 8) u103 103),(R Z7689 u98 98),(R u76 Z172 76)⟩,⟨(R Z1147 u88 88),(R (R Z4851 u8 8) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1994,Z5455,Z1994,Z1994⟩,⟨Z2942,(R Z6232 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z347 u79 79),(R Z4262 u20 20),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1376,Z5108,Z1376,Z1376⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5592,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3260,Z6500,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4490,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1508 29),(R Z5217 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),Z5754,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3505,Z6678,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,Z7280,(R u65 Z34 65)⟩,⟨Z984,(R (R Z4787 u8 8) u20 20),Z984,Z984⟩,⟨Z1834,(R Z5353 u20 20),Z1834,Z1834⟩,⟨(R u120 Z2763 120),(R Z6100 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4126 u20 20),(R Z7722 u64 64),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R (R Z4877 u8 8) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2074,(R Z5481 u103 103),Z2074,Z2074⟩,⟨(R Z2997 u126 126),Z6280,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z402 u88 88),Z4316,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1408,Z5138,Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z5618,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,(R Z6546 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4535,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R Z5817 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,(R Z6710 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R Z7396 u64 64),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),(R Z4806 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1886 45),(R (R Z5382 u20 20) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2812 u56 56),Z6150,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z276,Z4167,(R Z7745 u98 98),Z276⟩,⟨(R u93 Z1293 93),(R Z5064 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),Z5523,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3045,Z6378,Z3045,Z3045⟩⟩,⟨⟨Z478,Z4369,Z478,Z478⟩,⟨Z1450,Z5164,Z1450,Z1450⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5658,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3382,Z6582,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4595,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1648 80),(R Z5261 u79 79),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2550 113),Z5986,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,Z6857,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3992 u8 8),Z7543,(R u65 Z117 65)⟩,⟨Z1105,(R Z4829 u8 8),Z1105,Z1105⟩,⟨Z1948,Z5422,Z1948,Z1948⟩,⟨(R u120 Z2878 120),(R Z6196 u98 98),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z296,(R (R Z4223 u79 79) u103 103),(R Z7786 u64 64),Z296⟩,⟨Z1348,Z5089,Z1348,Z1348⟩,⟨Z2205,Z5546,Z2205,Z2205⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6420,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z510,Z4418,Z510,Z510⟩,⟨(R u93 Z1492 93),(R (R Z5198 u20 20) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2397 45),Z5716,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3458,Z6620,Z3458,Z3458⟩⟩,⟨⟨Z908,Z4676,Z908,Z908⟩,⟨Z1737,(R (R Z5286 u79 79) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2591 49),Z6022,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3725,(R Z6993 u98 98),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,Z7207,(R u65 Z21 65)⟩,⟨(R Z959 u20 20),(R (R Z4772 u8 8) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1822,(R (R Z5332 u20 20) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z6072,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4024 u8 8),(R Z7694 u98 98),(R u76 Z178 76)⟩,⟨(R u24 Z1154 24),(R Z4858 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2001,Z5459,Z2001,Z2001⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6252,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4273 u20 20),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1382,Z5115,Z1382,Z1382⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5599,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u120 Z3299 120),Z6514,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4510,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5224 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),(R Z5761 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3546,Z6684,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7291 u64 64),(R u1 Z38 1)⟩,⟨Z1017,(R (R (R Z4791 u8 8) u20 20) u103 103),Z1017,Z1017⟩,⟨(R u44 Z1838 44),(R Z5358 u20 20),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2773 120),Z6114,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4136,Z7727,(R u65 Z226 65)⟩,⟨(R u24 Z1203 24),(R Z4884 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2084 45),Z5489,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3005 60),(R Z6292 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u1 Z415 1),Z4330,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨(R u109 Z2324 109),(R Z5625 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R Z6554 u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z708 80),Z4554,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),(R Z5246 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R Z5831 u103 103),Z2522,Z2522⟩,⟨Z3615,(R Z6829 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3978 u8 8),(R Z7512 u98 98),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R Z4813 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R Z5389 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2820 120),Z6158,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z283,(R (R Z4190 u20 20) u79 79),(R Z7757 u98 98),Z283⟩,⟨Z1309,(R Z5068 u79 79),Z1309,Z1309⟩,⟨Z2181,Z5527,Z2181,Z2181⟩,⟨(R Z3049 u124 124),Z6386,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4382,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1461 u124 124),(R Z5171 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2357 109),Z5667,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3413,Z6590,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4618,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5268 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z5994,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3668,Z6875,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4000 u8 8),Z7558,(R u65 Z127 65)⟩,⟨Z1114,(R Z4833 u8 8),Z1114,Z1114⟩,⟨(R Z1973 u98 98),Z5432,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6204,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z300,(R Z4231 u79 79),Z7806,Z300⟩,⟨Z1354,Z5093,Z1354,Z1354⟩,⟨Z2235,(R Z5559 u103 103),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6432,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z531,Z4432,Z531,Z531⟩,⟨(R u93 Z1496 93),(R (R Z5202 u20 20) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z5720,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3464,Z6654,Z3464,Z3464⟩⟩,⟨⟨Z923,(R (R Z4752 u8 8) u20 20),Z923,Z923⟩,⟨Z1782,(R Z5293 u79 79),Z1782,Z1782⟩,⟨(R u113 Z2605 113),Z6030,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3737,Z7011,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,Z7240,(R u65 Z25 65)⟩,⟨Z968,(R (R (R Z4776 u8 8) u79 79) u103 103),Z968,Z968⟩,⟨(R u44 Z1826 44),(R Z5340 u20 20),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2713 113),Z6084,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4028 u8 8),(R Z7704 u64 64),(R u76 Z182 76)⟩,⟨Z1167,(R Z4863 u8 8),Z1167,Z1167⟩,⟨Z2035,Z5466,Z2035,Z2035⟩,⟨(R u62 Z2963 62),Z6260,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z383,(R Z4280 u20 20),Z383,Z383⟩,⟨Z1395,(R Z5119 u103 103),Z1395,Z1395⟩,⟨(R (R u45 Z2312 45) u61 61),Z5607,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3318,Z6524,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z605 76),Z4518,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1534 93),(R Z5228 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),Z5769,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3560,Z6692,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7343 u98 98),(R u1 Z42 1)⟩,⟨Z1024,(R (R Z4798 u8 8) u20 20),Z1024,Z1024⟩,⟨Z1863,(R Z5368 u20 20),Z1863,Z1863⟩,⟨Z2787,Z6128,Z2787,Z2787⟩⟩,⟨⟨Z247,Z4151,(R Z7735 u98 98),Z247⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z4897 u8 8),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2116 109),Z5509,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3016,Z6360,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z440 65),Z4336,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1420 60),(R Z5149 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,Z5633,Z2329,Z2329⟩,⟨Z3353,(R Z6562 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R Z746 u16 16),Z4564,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5250 u79 79) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z5958,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R Z6839 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3983 u8 8) u79 79),(R Z7523 u98 98),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R Z4817 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1931,(R Z5397 u20 20),Z1931,Z1931⟩,⟨(R Z2839 u103 103),(R Z6166 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z288,(R Z4202 u79 79),(R (R Z7762 u64 64) u98 98),Z288⟩,⟨Z1322,(R Z5076 u20 20),Z1322,Z1322⟩,⟨(R (R Z2186 u98 98) u108 108),Z5535,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6398 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u76 Z498 76),Z4388,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1484 93),Z5178,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z5688,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,(R Z6598 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4624 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5272 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6006,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3684,Z6950,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,(R Z4007 u8 8),(R Z7588 u98 98),Z139⟩,⟨Z1138,(R Z4840 u8 8),Z1138,Z1138⟩,⟨Z1978,Z5436,Z1978,Z1978⟩,⟨Z2893,Z6216,Z2893,Z2893⟩⟩,⟨⟨Z318,(R Z4250 u79 79),Z7840,Z318⟩,⟨Z1358,Z5097,Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z5567,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6440,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z537 u12 12),Z4449,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1500,(R Z5209 u79 79),Z1500,Z1500⟩,⟨(R u80 Z2471 80),(R Z5727 u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3489,Z6662,Z3489,Z3489⟩⟩,⟨⟨Z927,(R Z4757 u8 8),Z927,Z927⟩,⟨Z1789,(R Z5313 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6040,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,Z7029,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38448 ok38448)
