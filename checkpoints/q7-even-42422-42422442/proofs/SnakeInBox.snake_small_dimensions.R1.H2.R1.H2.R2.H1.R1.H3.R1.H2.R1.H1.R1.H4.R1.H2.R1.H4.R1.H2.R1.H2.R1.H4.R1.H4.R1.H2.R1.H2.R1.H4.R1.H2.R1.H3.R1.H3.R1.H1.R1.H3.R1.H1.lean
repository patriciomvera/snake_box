import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 1099008059235991608) (lf 57349)) (node (lf 100617059360903) (lf 878301994572759086) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 7822230227550390878248) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 936857584546742342) (lf 7986798631) (lf 7986798631))) (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884109) (lf 117661972848724) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 698134917183275016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909417) (lf 140753998405750) (lf 909417) (lf 909417))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574692) (lf 136350717116456) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798001593970114710) (lf 1062934733740933134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 891794094777892884) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020038606868) (lf 864777994370547742) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 138553498501216) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 1130537657895387172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106302) (lf 7674737337554715590692) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1204359) (lf 3244337) (lf 1153035867104346182) (lf 1204359)) (node (lf 31338833174537) (lf 954862082686738484) (lf 31338833174537) (lf 31338833174537)) (node (lf 15637995717) (lf 9150593959243499175976) (lf 15637995717) (lf 15637995717)) (node (lf 136904835915945) (lf 114359611883600) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1384585) (lf 3285391) (lf 1384585) (lf 1384585)) (node (lf 131403384971431) (lf 1117015863829921888) (lf 131403384971431) (lf 131403384971431)) (node (lf 999913480043151502) (lf 85221278679048) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68727329415221) (lf 7305658325498614562824) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117108525670547) (lf 1753283) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 105564793733166) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 85222083985428) (lf 1810587) (lf 1810587)) (node (lf 66527500640313) (lf 738672808166719510) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819095695) (lf 1144003926154002462) (lf 12819095695) (lf 12819095695)) (node (lf 16980091053) (lf 9150341751067296202780) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 1130531060959739942) (lf 843843) (lf 843843)) (node (lf 9482770506747171569856) (lf 1153049058962374692) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 1153051260938453072) (lf 4630618117)) (node (lf 128104447385737) (lf 1008906383028650038) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679563) (lf 7822338316140471222316) (lf 1679563) (lf 1679563)) (node (lf 68726792478797) (lf 130852286480472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362444841) (lf 98966515908636) (lf 4362444841) (lf 4362444841)) (node (lf 14430134419) (lf 666609718919331852) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205941) (lf 1153049057083326472) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1252017190627065862) (lf 17047249022) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 66524816023605) (lf 139650057355316) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820749) (lf 1130511268676403222) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 8560181045397803286550) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 1008898686447255592) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 7822338307344378200092) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 127553751547960) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 1153035864956862502) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 1135014321366990912) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 9372062977818008420398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1071986461069115419) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25840603750411) (lf 10603749406) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412517) (lf 112160789856286) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364932) (lf 1071941932861472780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113039213253971786519593014) (lf 7674584203072756809742) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 118209782145159) (lf 1116999920441557020) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 116561923440716) (lf 1548459) (lf 1548459)) (node (lf 9298167940976408625308) (lf 90170355810340) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345131228) (lf 747687704002871332) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229502117) (lf 117659287445548) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 9150368773764572102686) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1130517868833275972) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 936857579513495608) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 90119) (lf 3195173) (lf 140753863868472) (lf 90119)) (node (lf 8486322024707362447522) (lf 117659421663278) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 179227241013314) (lf 9371765736944066543656) (lf 179227241013314) (lf 179227241013314)) (node (lf 15638257863) (lf 1044943975603830854) (lf 15638257863) (lf 15638257863))) (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674252) (lf 1135023667417153620) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730823) (lf 698140414741495816) (lf 16040730823) (lf 16040730823)) (node (lf 893009) (lf 1153003977105915912) (lf 893009) (lf 893009))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 98967589650476) (lf 1499191) (lf 1499191)) (node (lf 189124053770324) (lf 1107970730014720014) (lf 189124053770324) (lf 189124053770324)) (node (lf 9150697582724241866934) (lf 140747420925972) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14832345237) (lf 954852741804097566) (lf 14832345237) (lf 14832345237)) (node (lf 8389107765) (lf 139654889193596) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323098192) (lf 140754334023716) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304359002361) (lf 1153030367264423972) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335435) (lf 3391797) (lf 9003056051943247773766) (lf 1335435)) (node (lf 2751766537) (lf 1116991674574110772) (lf 2751766537) (lf 2751766537)) (node (lf 15637995657) (lf 7527082324569524437036) (lf 15637995657) (lf 15637995657)) (node (lf 15638241449) (lf 1062963871671484496) (lf 15638241449) (lf 15638241449))) (node (node (lf 2885804043) (lf 3162487) (lf 2885804043) (lf 2885804043)) (node (lf 131403384938639) (lf 1135043453861691459) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 1062934733338279944) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329169461) (lf 9002758780282980319240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295474325) (lf 15033983072) (lf 14295474325) (lf 14295474325)) (node (lf 855784546461073558) (lf 123156980039726) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826971) (lf 1130531059751780372) (lf 1826971) (lf 1826971)) (node (lf 13872496543862660726840) (lf 7305658333195195957270) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1581215) (lf 783718705078321192) (lf 1581215) (lf 1581215)) (node (lf 4362592287) (lf 7527046286976412385308) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 882796790993584166) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 140753326932056) (lf 9463472261)) (node (lf 127554691580040) (lf 1135007169977540662) (lf 127554691580040) (lf 127554691580040)) (node (lf 1663115) (lf 9150539918246993887276) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 138005219033176) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369129474180087848) (lf 116558702215196) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 64327135158341) (lf 747682759690207244) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 666609716570521612) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256632915856606773254) (lf 878296495806578716) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11511308769138242404392) (lf 14362787894) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6241755165) (lf 85222218203158) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 1153035863883120662) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1144006675268616232) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 7822176178857304195102) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 130852286480440) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 8781695105466144456742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 954875284275494988) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 9150449851752004452406) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 1130537662727225452) (lf 8523735087) (lf 8523735087))) (node (node (lf 1215997190170861578) (lf 11274838056) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 64325255864341) (lf 136350046027806) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 140747891376140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775538359) (lf 1153052356020912142) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237129) (lf 1144021518205829148) (lf 1237129) (lf 1237129)) (node (lf 1564843) (lf 138552156323916) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 891802896575283236) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 1153012775078117412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526037914533249156) (lf 1116987276527599660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 9150404802561591132190) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1130531062973005892) (lf 15906676901) (lf 15906676901)) (node (lf 3211543) (lf 1098987168514752568) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 8707800059272789360708) (lf 548883)) (node (lf 1384489) (lf 1135002774548742190) (lf 1384489) (lf 1384489)) (node (lf 1761479) (lf 9150503887250951602216) (lf 1761479) (lf 1761479)) (node (lf 16040911015) (lf 1071965573368102982) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188972292462395396) (lf 3514795) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3154468879) (lf 123159664394307) (lf 3154468879) (lf 3154468879)) (node (lf 16040730767) (lf 85221278416904) (lf 16040730767) (lf 16040730767)) (node (lf 16577896691) (lf 7674584199774221926408) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 13690830915) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424767508503) (lf 116559775957036) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 747682760227078164) (lf 761931) (lf 761931)) (node (lf 66528440393817) (lf 1153030366190682132) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 121506572181645) (lf 117660831694878) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 6715326497336932417564) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 1130511269750145062) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969537) (lf 8781587017975575740452) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 1062963868517204048) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1144013269854871604) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638077577) (lf 7822239236948668891180) (lf 15638077577) (lf 15638077577)) (node (lf 16040960235) (lf 1098992668690514000) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3342711) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1144050657881211000) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206733) (lf 1098963530357309448) (lf 15101206733) (lf 15101206733)) (node (lf 136905641320629) (lf 1044909887320424456) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99516339626117) (lf 16644595832) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220062870) (lf 100067638165556) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056395) (lf 1098963531162615828) (lf 2056395) (lf 2056395)) (node (lf 141303956300009) (lf 1153012774138593302) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1843357) (lf 810740296400142376) (lf 1843357) (lf 1843357)) (node (lf 8523341879) (lf 9371720694350722990108) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 107762541953080) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 1044926379994841126) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 9076897092324469669996) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1144021519950659638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 9298276000423524368428) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590605) (lf 1062977065811017832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 138548935098396) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 891797947766325260) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618382004) (lf 882782498684698636) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429708439) (lf 878300893853155356) (lf 14429708439) (lf 14429708439)) (node (lf 499739) (lf 139650191573046) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 1062934734277804054) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 9003056025554968707094) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 810742501865848876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 6420241643651337650206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 135247849521179) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 1153052357631524902) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 1117004870861127756) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629957) (lf 963886881375420480) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 1099009161364930670) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480967) (lf 11543273516) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025196665124454420) (lf 95668786282536) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116164759) (lf 85221681070094) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440087) (lf 738671706507608084) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 253979) (lf 878296495940796446) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 136353669906516) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 90170356072484) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902398014) (lf 90165859516452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88858040197222780681601030) (lf 1144008874291871788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940565910645915652) (lf 9371900839435329765406) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 1130534361507938372) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1098992666072973368) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 140750642413636) (lf 1204357)) (node (lf 57727112241189) (lf 819754092724666420) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430036103) (lf 9298113868637915480104) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 1130538759688732742) (lf 1908841) (lf 1908841))) (node (node (lf 1122439) (lf 3211625) (lf 1122439) (lf 1122439)) (node (lf 7449468943) (lf 136353804738680) (lf 7449468943) (lf 7449468943)) (node (lf 14966907023) (lf 891797947497889800) (lf 14966907023) (lf 14966907023)) (node (lf 16577880243) (lf 9002749773083725561864) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 14227767363) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 138550008840236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 882790749048438804) (lf 1827037) (lf 1827037)) (node (lf 66528440164409) (lf 9003056024455457079316) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10551960965571011592206) (lf 1116999920575774750) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 6715371533333206204444) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 1130517866820010022) (lf 942181) (lf 942181)) (node (lf 141304224555201) (lf 1044925280483475492) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 9003056057440805912656) (lf 2483101701)) (node (lf 57728185999369) (lf 954863187500105782) (lf 57728185999369) (lf 57728185999369)) (node (lf 127556637982856) (lf 7822284272944942678060) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943787) (lf 127553751547992) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957888523) (lf 3187075) (lf 24740957888523) (lf 24740957888523)) (node (lf 385069) (lf 86871887822876) (lf 385069) (lf 385069)) (node (lf 14430150867) (lf 140747891343368) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028069) (lf 891787498916200456) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7822230220957683957892) (lf 16913031292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558569) (lf 14362771508) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 747682760361295894) (lf 6510321749) (lf 6510321749)) (node (lf 140754200477928) (lf 1062931982679736342) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 303139) (lf 918841537642201128) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 9297942725255005323292) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 114359611818040) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1153029267886997542) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 117660831973440) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 7822239238048180518958) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 1130537662458789992) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918828892453707914) (lf 10940022812) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308953267) (lf 95668115193886) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 1044920335097200652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 1062926485121859596) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 954852741669879836) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 123158187999296) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 1107970730551590934) (lf 14832803997) (lf 14832803997)) (node (lf 141304224653533) (lf 747687701855387684) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125905692598437) (lf 918841537910636588) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 6715398556030482104350) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 891820488761327684) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 936856480001851448) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3293529) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125901) (lf 1144026463994478659) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 1117010369560117332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 140754334629998) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 112161460944936) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 85221681332238) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421687) (lf 8560027921910960783380) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269899) (lf 810734798842003486) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 16644751480) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 1062939682415673380) (lf 1826975) (lf 1826975)) (node (lf 141304358953151) (lf 1107975676205924388) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 96218610196615) (lf 810743594935025710) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758931077) (lf 9150359772062875484200) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 1130538759554515012) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 135247849783352) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 1108015258624950328) (lf 90117)) (node (lf 127005875364007) (lf 918829992434565166) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311429) (lf 9150395800859894513704) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 1130517868967493702) (lf 6912794663) (lf 6912794663))) (node (node (lf 13355901063) (lf 3539291) (lf 13355901063) (lf 13355901063)) (node (lf 846771849111306380) (lf 1117009266760155220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027415751) (lf 698136016694919176) (lf 14027415751) (lf 14027415751)) (node (lf 909393) (lf 1153002877594271752) (lf 909393) (lf 909393))) (node (node (lf 14161191059) (lf 12214362166) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675319574676) (lf 138549740404776) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526963769429) (lf 1071941932995690510) (lf 66526963769429) (lf 66526963769429)) (node (lf 135805189939383) (lf 81369766494228) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606860) (lf 918823944785068062) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 139653010145376) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 1107975678689460260) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099733975230) (lf 891802892078989348) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335431) (lf 3309873) (lf 1044943972181147718) (lf 1335431)) (node (lf 57728185999399) (lf 117659824316468) (lf 57728185999399) (lf 57728185999399)) (node (lf 13356277897) (lf 9298275998224501112872) (lf 13356277897) (lf 13356277897)) (node (lf 15638257833) (lf 138002668650576) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 1135030262339436640) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071971074081079438) (lf 137997836812296) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68727597867093) (lf 747672310840082440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136283283) (lf 15033172003) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 112161863598126) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 81372115566612) (lf 1827027) (lf 1827027)) (node (lf 13872496543863466164312) (lf 8560027923010472411158) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140077751713934) (lf 1144021518340046878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091037) (lf 9371702679952213475356) (lf 16980091037) (lf 16980091037)) (node (lf 876611) (lf 1062940781927301158) (lf 876611) (lf 876611)) (node (lf 1157564759124213952) (lf 9076861023945032040484) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 140753058463832) (lf 2483200005)) (node (lf 92919873962120) (lf 1116992774085738550) (lf 92919873962120) (lf 92919873962120)) (node (lf 15772262603) (lf 9298077842039919706156) (lf 15772262603) (lf 15772262603)) (node (lf 8389501005) (lf 138004682096728) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 368681) (lf 100066027552796) (lf 368681) (lf 368681)) (node (lf 16309182611) (lf 698140415009931276) (lf 16309182611) (lf 16309182611)) (node (lf 136905641074869) (lf 9076861008551869251592) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252030385236402194) (lf 734173611149213724) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 66524816023593) (lf 105565330604086) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369941) (lf 891797948437413910) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 8707754997987748134934) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 1116985077504344104) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 9298077833243826683932) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 138004279394360) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 1044926379995103270) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 3020251173) (lf 1144019866924638272) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939109294114897932) (lf 9150539922645040398388) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413527748780) (lf 1071986464089030764) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 25840603750407) (lf 13087522846) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987412501) (lf 116558836432926) (lf 64324987412501) (lf 64324987412501)) (node (lf 990909030104334484) (lf 1130534357749841932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798705064518622167094) (lf 1153012773601722382) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 7896026205551422750854) (lf 1135014318951071772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 14362968140) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 137999715598372) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 8560036937906308562980) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229436549) (lf 117660831809580) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 9297942726354516951070) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 107762542116932) (lf 15638241445) (lf 15638241445)) (node (lf 3195157) (lf 108857557303352) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 891820484265033796) (lf 155655)) (node (lf 8486285992611741450374) (lf 117660831825966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 179225160597510) (lf 9150449844055423057960) (lf 179225160597510) (lf 179225160597510)) (node (lf 15638257831) (lf 1130531063107223622) (lf 15638257831) (lf 15638257831))) (node (node (lf 1188972292462395396) (lf 3440993) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8707709974640019669132) (lf 1144030864524427348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027382927) (lf 738675560167014408) (lf 14027382927) (lf 14027382927)) (node (lf 860241) (lf 6125057697579801018376) (lf 860241) (lf 860241))) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 100067101294636) (lf 31339772796951) (lf 31339772796951)) (node (lf 189124053827673) (lf 140747891392526) (lf 189124053827673) (lf 189124053827673)) (node (lf 9372058511608756486326) (lf 891794095985967124) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14832345229) (lf 954849988058832926) (lf 14832345229) (lf 14832345229)) (node (lf 4094009373) (lf 6198817663272125448220) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 91269867438118) (lf 15101321425) (lf 15101321425)) (node (lf 141304359002337) (lf 936838888352776228) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597579) (lf 3424565) (lf 9076861042636729712710) (lf 1597579)) (node (lf 7046766629) (lf 1135006073083625524) (lf 7046766629) (lf 7046766629)) (node (lf 15638077637) (lf 9150395803058917769260) (lf 15638077637) (lf 15638077637)) (node (lf 16712016041) (lf 1130533262801600592) (lf 16712016041) (lf 16712016041))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 1135043458626453624) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 1130533257969762312) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 1153012773199069192) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12147925125) (lf 16643981347) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220161190) (lf 136351119769646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 1062934734143586324) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 7674593214670058078230) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1843359) (lf 878297596123529256) (lf 1843359) (lf 1843359)) (node (lf 8523358271) (lf 7822194192156302082076) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 1130538757541249062) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 891803990382542886) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 140753863868504) (lf 10000343173)) (node (lf 127554691563656) (lf 1135014320695902262) (lf 127554691563656) (lf 127554691563656)) (node (lf 15772246155) (lf 9298113870836938735660) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 17181139032) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 14362574876) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 85221546852364) (lf 46734814781461) (lf 46734814781461)) (node (lf 134705544077493) (lf 7674584201973245181964) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282159251) (lf 783715955829489692) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242388008) (lf 123157516910646) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8389369885) (lf 137998776336406) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 1044917583902081046) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 29140078370853) (lf 1144021519011135528) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 963862689837547550) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 138004682096696) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 9003056034351061729318) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3490125) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964941) (lf 117661435002947) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 7822338321638029361206) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 1108015261108060268) (lf 17114718443) (lf 17114718443))) (node (node (lf 1215997190170861574) (lf 13087604776) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 64324987297813) (lf 138549069316126) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 698140415144149006) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672231) (lf 6051207677487115059220) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1220745) (lf 756694358199435294) (lf 1220745) (lf 1220745)) (node (lf 1564827) (lf 139651667968076) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 1130512369127571492) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 882795691481956388) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113556504708) (lf 1135001675037114412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565911115702338) (lf 7527136360068471586846) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845)) (node (lf 3227927) (lf 140750776483896) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 8781587035567761784900) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1135002771931029550) (lf 2751782949) (lf 2751782949)) (node (lf 1892551) (lf 9298077839840896450600) (lf 1892551) (lf 1892551)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959))) (node (node (lf 145138219294726) (lf 3539297) (lf 145138219294726) (lf 145138219294726)) (node (lf 7449468971) (lf 123159665205344) (lf 7449468971) (lf 7449468971)) (node (lf 16040681671) (lf 137997836550152) (lf 16040681671) (lf 16040681671)) (node (lf 16443662547) (lf 738665111585325064) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 13691805772) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258007) (lf 14362705964) (lf 65424633258007) (lf 65424633258007)) (node (lf 778323) (lf 1130494775867523092) (lf 778323) (lf 778323)) (node (lf 66528440393785) (lf 1044916484390453268) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8117414155484147122316) (lf 1008895937332641822) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 7526983236581629083676) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 891803996086911014) (lf 17248821457) (lf 17248821457)) (node (lf 141304358772929) (lf 9002947946860493013028) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1089541) (lf 3211577) (lf 1098992666073038928) (lf 1089541)) (node (lf 3825541129) (lf 1144021519816441908) (lf 3825541129) (lf 3825541129)) (node (lf 127557309087940) (lf 9150404810258172526636) (lf 127557309087940) (lf 127557309087940)) (node (lf 15906726091) (lf 1130537660848177232) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 1144052854756982908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843409) (lf 1130537656016338952) (lf 1843409) (lf 1843409)) (node (lf 139104664576213) (lf 1062924286098341896) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670533) (lf 16912449571) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 105565196386356) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 1130537656821645332) (lf 1663131) (lf 1663131)) (node (lf 141303956283625) (lf 936831191234314262) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15101075613) (lf 819747502097350696) (lf 15101075613) (lf 15101075613)) (node (lf 4228243487) (lf 6715398554930970476572) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 138001863180344) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 1062940778772758566) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 1153055660864077932) (lf 11074117765)) (node (lf 11745468587) (lf 918839882200670272) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 9372062976718496792620) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 1130533264412213352) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774704907278172292) (lf 3506559) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12148170899) (lf 139648446742556) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610133) (lf 936833944040112140) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150688575524852891828) (lf 1153029266142167052) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282159239) (lf 819744752848519196) (lf 12282159239) (lf 12282159239)) (node (lf 1007677) (lf 112163071557696) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 1130534358420930582) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719085) (lf 9076861016248450646038) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044026257412) (lf 819749693805658147) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17248559295) (lf 6715389548831227346974) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 135250333057080) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 9076897053841562697766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3178841) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 1135019264605519939) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 9298113881832055013440) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 1108016360619688046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745222791) (lf 13087637548) (lf 11745222791) (lf 11745222791)) (node (lf 99517816152213) (lf 98967321215016) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 882790748645785614) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440055) (lf 7305649324896429572116) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1286299) (lf 783715955963707422) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 138552693194836) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 137999715860516) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 1044925280483213348) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811084653856798556166) (lf 1144008871808360492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 9372062969021915398174) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1098986071620747332) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 140751447654456) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 9076861041537218084932) (lf 1335429)) (node (lf 3825541159) (lf 864790088998453300) (lf 3825541159) (lf 3825541159)) (node (lf 15503909063) (lf 1117010366607327272) (lf 15503909063) (lf 15503909063)) (node (lf 8121032745) (lf 140750777180230) (lf 8121032745) (lf 8121032745))) (node (node (lf 11342520453) (lf 3260777) (lf 11342520453) (lf 11342520453)) (node (lf 25841409253391) (lf 138552827412547) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040648847) (lf 1130512367248523272) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 1153011673687425032) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925139) (lf 14228676692) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730988573316399126) (lf 139649520484396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810643) (lf 1130511268542185492) (lf 1810643) (lf 1810643)) (node (lf 66528306077785) (lf 9076861015148939018260) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10551960982613777399830) (lf 1134996726899245086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 7084306414808068325404) (lf 12685058205) (lf 12685058205)) (node (lf 827459) (lf 91269867700262) (lf 827459) (lf 827459)) (node (lf 141303956119745) (lf 140748494929956) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 8781713142954398154832) (lf 4630585349)) (node (lf 92919941079177) (lf 954863182198366262) (lf 92919941079177) (lf 92919941079177)) (node (lf 127557309087880) (lf 963875884916801580) (lf 127557309087880) (lf 127557309087880)) (node (lf 9224444023324234301610) (lf 138004279394392) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362461225) (lf 92369446043676) (lf 4362461225) (lf 4362461225)) (node (lf 16309199059) (lf 140754333794312) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028053) (lf 1153030365385375752) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 123157382692916) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321741) (lf 1130494776001740822) (lf 6510321741) (lf 6510321741)) (node (lf 140754200461544) (lf 1098960780235571222) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 319523) (lf 954855485616750627) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 9371729701549977747484) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 138002668585016) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 891803991590617126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 1008911876090257472) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 963870387492798510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 1108013062084804712) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7527046286980775231620) (lf 10469531676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 98966650126366) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632852) (lf 1130531059214909452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827109511283) (lf 1098955282677694476) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 118209782145171) (lf 954870333855924252) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 136352327729216) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 1130538756467507222) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653501) (lf 7231871364596804927524) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517145063557) (lf 954857689941966892) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 7527055295275178770462) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 891820486613844036) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 1044942872669356088) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3342681) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 1144026468625399884) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1135024768069632084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976937) (lf 1108019659154571380) (lf 7449976937) (lf 7449976937))) (node (node (lf 1543675923) (lf 12080930868) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 116559507521576) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 137998239465486) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 7305658332095684329492) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286173) (lf 819744752982736926) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 16913186940) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 1130533259848810532) (lf 17114587295) (lf 17114587295)) (node (lf 141304358887647) (lf 140748494667812) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127005338443943) (lf 819750793317302307) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369674949) (lf 9297933724652820332584) (lf 15369674949) (lf 15369674949)) (node (lf 7449927751) (lf 140750642962500) (lf 7449927751) (lf 7449927751)) (node (lf 3522845) (lf 17180590136) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 140753326932024) (lf 155653)) (node (lf 127005338427527) (lf 918841538044854318) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 963870387090145320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 108862053744710) (lf 16040927463) (lf 16040927463))) (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674276) (lf 1135023665269669972) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027415695) (lf 698139315229851656) (lf 14027415695) (lf 14027415695)) (node (lf 7315726417) (lf 6124994647185017716744) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 139649252048936) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549304248956297300) (lf 1130534357884059662) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 9372063017957968363734) (lf 1044916484390191124) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 85837127663780156267462668) (lf 918821190502998046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 138555109113976) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1130538757407031332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099197104318) (lf 8560181053094384680996) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597575) (lf 3162419) (lf 1098987168514900038) (lf 1597575)) (node (lf 57727112241161) (lf 117660831875124) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638077639) (lf 9372062974519473537064) (lf 15638077639) (lf 15638077639)) (node (lf 16712016101) (lf 1044949473161969744) (lf 16712016101) (lf 16712016101))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 1144037461594194016) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065159822) (lf 1044920334828765192) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727597867061) (lf 8560036922513145774088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312389) (lf 15033720928) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 116559910174766) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 137998642118676) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466164280) (lf 8707601875600417259542) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1302685) (lf 774711505823563816) (lf 1302685) (lf 1302685)) (node (lf 1564735) (lf 6715389547731715719196) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 1130533259983028262) (lf 942147) (lf 942147)) (node (lf 1157564758855778496) (lf 9076897052742051069988) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 1099008059235991640) (lf 4630683653)) (node (lf 127554691580068) (lf 1116992771199623222) (lf 127554691580068) (lf 127554691580068)) (node (lf 13758980235) (lf 9371864818334892130348) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 138005084799064) (lf 8389500973) (lf 8389500973))) (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 532525) (lf 105563585773596) (lf 532525) (lf 532525)) (node (lf 8929188018558074372242) (lf 738675560435449868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 1153051256106614792) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252030384766599174) (lf 878288799225069596) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 11511308769138242404404) (lf 112162400469046) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6241820701) (lf 1130512368188047382) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 1153030366324899862) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 1134999476013858856) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 9298113862040845713436) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 129752774836280) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 1062940778773020710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 3020251149) (lf 954875282128011340) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871749) (lf 9372062981116543303732) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1130534364192292972) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879698046982) (lf 11274616867) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638464533) (lf 14362591262) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 1098963530625744908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672243) (lf 140747018272782) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237141) (lf 1144003926019784732) (lf 1237141) (lf 1237141)) (node (lf 2056381) (lf 123158993305676) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 882795697320525860) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345000124) (lf 8707610890496253411364) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412526040113757855906) (lf 1008900885470511148) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663171) (lf 9371729702649489375262) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 138001863344196) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 1044943972181000248) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 1153030369411907652) (lf 548871)) (node (lf 8486322021408760414342) (lf 1008901984982138926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1468229558381068294) (lf 7822338313941447966760) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16577847527) (lf 1062958374113345606) (lf 16577847527) (lf 16577847527))) (node (node (lf 145136138895364) (lf 3473761) (lf 145136138895364) (lf 145136138895364)) (node (lf 1062952877763625100) (lf 1144030862041055299) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845521) (lf 747682759421771784) (lf 16040845521) (lf 16040845521)) (node (lf 1657385143260479568) (lf 738665109437841416) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46731190509587) (lf 13087801408) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772698647) (lf 105564659515436) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248956297300) (lf 738675560972320788) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2039929) (lf 8560181044298291658772) (lf 2039929) (lf 2039929))) (node (node (lf 14832607389) (lf 954870333990141982) (lf 14832607389) (lf 14832607389)) (node (lf 8389107757) (lf 6346391615862070296604) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 137999849816102) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002305) (lf 8560226089090658467876) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1153055658313941062) (lf 1335443)) (node (lf 31338833158153) (lf 1135006070465912884) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027366537) (lf 9297969755648862617644) (lf 14027366537) (lf 14027366537)) (node (lf 1117020816129425576) (lf 1071971070926241872) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3277175) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 1144050655733727352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223437) (lf 1071941932593037320) (lf 6510223437) (lf 6510223437)) (node (lf 139104933028083) (lf 882780298319167496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408773) (lf 16644333688) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161174) (lf 138550143057966) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056403) (lf 1130533258775068692) (lf 2056403) (lf 2056403)) (node (lf 141303956300021) (lf 8560036930209727168534) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 15101075615) (lf 810740295393411107) (lf 15101075615) (lf 15101075615)) (node (lf 4228309039) (lf 963864888726618140) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 140748629696550) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 936839987327336486) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 9076861061328427384936) (lf 11074084997)) (node (lf 1400875) (lf 1144014371850010678) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9371900847131911159852) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 17180876888) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 123155772080156) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 882790748511567884) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513108) (lf 1153011673955860492) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642899) (lf 878297595318222876) (lf 14429642899) (lf 14429642899)) (node (lf 516157) (lf 136351656640566) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 1044920335768289302) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675216444) (lf 1062931982679998486) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88253503491431971867082756) (lf 783720904101576748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9371810785588483047582) (lf 9150341752166807830558) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 134150821412920) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 1153049059096592422) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 2617434119) (lf 2617434119)) (node (lf 3020201997) (lf 117661435977804) (lf 3020201997) (lf 3020201997)) (node (lf 130306960662733) (lf 1144031965311123510) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203773485231) (lf 1130538762238869612) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671480971) (lf 11543085091) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337380) (lf 139648580960286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 738675560569667598) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672215) (lf 6124994653782087483412) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10067542152) (lf 878294296917508126) (lf 10067542152) (lf 10067542152)) (node (lf 2056383) (lf 14363033684) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 936838892849070116) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 891802890870915108) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368103) (lf 1135014320024813612) (lf 1368103) (lf 1368103)) (node (lf 11953868503918561476612) (lf 963875883977277470) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813)) (node (lf 3277079) (lf 114355115524152) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 9002947964452679057476) (lf 1106053)) (node (lf 31338833174565) (lf 1144009973803499566) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630343) (lf 9371864816135868874792) (lf 1630343) (lf 1630343)) (node (lf 16577781927) (lf 1098987171132375110) (lf 16577781927) (lf 16577781927))) (node (node (lf 145138219294724) (lf 3162467) (lf 145138219294724) (lf 145138219294724)) (node (lf 3154436111) (lf 136353804476536) (lf 3154436111) (lf 3154436111)) (node (lf 13624729743) (lf 882790748243132424) (lf 13624729743) (lf 13624729743)) (node (lf 16443662515) (lf 8560027915313891016712) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931262867980292) (lf 14227767331) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 123156845821996) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 85222083723284) (lf 778315) (lf 778315)) (node (lf 66528440295513) (lf 1098959680724205588) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302559) (lf 1116982328389730334) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 7822131141761518780444) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 1130512369261789222) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751841) (lf 9076734923155465437220) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 872488965) (lf 3277113) (lf 140751447720016) (lf 872488965)) (node (lf 7046897705) (lf 918834390481076278) (lf 7046897705) (lf 7046897705)) (node (lf 114362498449544) (lf 9297978762848117375020) (lf 114362498449544) (lf 114362498449544)) (node (lf 15906726059) (lf 1130538760359821392) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485289) (lf 1144052852273938499) (lf 3154485289) (lf 3154485289)) (node (lf 15101206733) (lf 1107970729612066824) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 1098953083654176776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136348821) (lf 16912769148) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813353) (lf 112162266251316) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956932425629850) (lf 1130538756333289492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140754200477940) (lf 82469278122006) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1843393) (lf 864783491727163427) (lf 1843393) (lf 1843393)) (node (lf 8523341871) (lf 7527055294175667142684) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 108862053597240) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1098969576328593446) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 1153056760375722092) (lf 13221601413)) (node (lf 11611234443) (lf 954868679756505152) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 9372080991117006307372) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 1071984265065775208) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918820095354028164) (lf 3539327) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308936883) (lf 92369580261406) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 85221547114508) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 8781587004781436207116) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642887) (lf 878301993364799516) (lf 14429642887) (lf 14429642887)) (node (lf 516123) (lf 116561118134336) (lf 516123) (lf 516123)) (node (lf 14832804045) (lf 1098963531296833558) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719069) (lf 1153051257046138902) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517413531813) (lf 819749701120606252) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559293) (lf 9150359766565317345310) (lf 17248559293) (lf 17248559293)) (node (lf 7315693605) (lf 138005219033144) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 1153055656166457382) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 1135019269370642508) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1117010368217940032) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 1130538762373087342) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745353871) (lf 11678277678) (lf 11745353871) (lf 11745353871)) (node (lf 134702322573477) (lf 100066832859176) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 891797947900542990) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 7674584206371291693076) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302683) (lf 878297595452440606) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 139652204838996) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 1044925283906158628) (lf 14967038111) (lf 14967038111)) (node (lf 115457101795695841518534718) (lf 1062939679261130788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120682653817520134) (lf 1144021519279570988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295867589) (lf 6641602578033813061672) (lf 14295867589) (lf 14295867589)) (node (lf 7986815079) (lf 1130537660042870852) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 127550328864824) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1153051260133146692) (lf 1597573)) (node (lf 2751782921) (lf 918833285130903604) (lf 2751782921) (lf 2751782921)) (node (lf 14430036103) (lf 1135024765116842024) (lf 14430036103) (lf 14430036103)) (node (lf 13282196222757368004648) (lf 140750776918086) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1122437) (lf 3309929) (lf 1122437) (lf 1122437)) (node (lf 61026049810447) (lf 138552827994236) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040845455) (lf 936833943771676680) (lf 16040845455) (lf 16040845455)) (node (lf 9224480056519836713138) (lf 747672308692598792) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 1753123) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 98967723868206) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 891797948303196180) (lf 1810635) (lf 1810635)) (node (lf 66528306077753) (lf 1153051256911921172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399822) (lf 1134993975838007326) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 7527028272577902870556) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 137999850078246) (lf 827427) (lf 827427)) (node (lf 1157564759124410592) (lf 8781695104366632828964) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 9003074071839315427408) (lf 1409392645)) (node (lf 128104447402149) (lf 117659958534198) (lf 128104447402149) (lf 128104447402149)) (node (lf 127557309071496) (lf 9150449846254446313516) (lf 127557309071496) (lf 127557309071496)) (node (lf 1941613) (lf 129752774836312) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932933) (lf 3375485) (lf 42333143932933) (lf 42333143932933)) (node (lf 385065) (lf 94568469331996) (lf 385065) (lf 385065)) (node (lf 14295916691) (lf 698136016963354636) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028021) (lf 1044909887320686600) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650327059) (lf 17046986878) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524279136297) (lf 136351522422836) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389402717) (lf 137998776074262) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 140747555143702) (lf 1024123) (lf 1024123))) (node (node (lf 352291) (lf 954870334661230632) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 7822284264148849655836) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 10402594872) (lf 1925315) (lf 1925315)) (node (lf 3416479) (lf 8560181054193896308774) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 1116998268757762112) (lf 15771984011) (lf 15771984011)) (node (lf 100344237589254090412032012) (lf 9150404811357684154414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 1130538761970434152) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828892453707908) (lf 13087506460) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8929043885775664726162) (lf 100066161770526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206549) (lf 1062934733606715404) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827109511223) (lf 140746884317196) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118208171532423) (lf 117658213703708) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 138551351017536) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 747687708499165220) (lf 14832738461) (lf 14832738461)) (node (lf 139104664527069) (lf 7305658340891777351716) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125906229469349) (lf 954870334929666092) (lf 125906229469349) (lf 125906229469349)) (node (lf 614467) (lf 7822203200455068467230) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1130512371275055172) (lf 15906709733) (lf 15906709733)) (node (lf 3211535) (lf 1098986069003108408) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 117661972586580) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 1144031967324389460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 1130538762775740532) (lf 7449976913) (lf 7449976913))) (node (node (lf 3422740499) (lf 12080144436) (lf 3422740499) (lf 3422740499)) (node (lf 134702322458773) (lf 14362673192) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 1044920335231418382) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310323415) (lf 747678907909849108) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478020865789331144716) (lf 819741998096760862) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 17047404670) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1071946881670430756) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 7674728330355460833316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100616656707719) (lf 819750800632234030) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295801989) (lf 9371720700947792756776) (lf 14295801989) (lf 14295801989)) (node (lf 7449927719) (lf 140750642700356) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 1099005860212703288) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 548869) (lf 3178789) (lf 140753461166136) (lf 548869)) (node (lf 6715398561535624495238) (lf 954858789453594670) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 9150404808059149271080) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 138001997561926) (lf 16577798375) (lf 16577798375))) (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 1135023662652096579) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966988999) (lf 1130484879457419272) (lf 14966988999) (lf 14966988999)) (node (lf 893033) (lf 7305586267904576503816) (lf 893033) (lf 893033))) (node (node (lf 14161207443) (lf 12885426211) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319459988) (lf 95669054717996) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 189122443157588) (lf 1098963530759962638) (lf 189122443157588) (lf 189122443157588)) (node (lf 9372063017957968363702) (lf 1098959680723943444) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10537312397) (lf 918841536971112478) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 139654620758136) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457315920) (lf 140748495478820) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 9002902910864219226148) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204363) (lf 3195187) (lf 140750776631366) (lf 1204363)) (node (lf 3825541157) (lf 1008905283517022260) (lf 3825541157) (lf 3825541157)) (node (lf 14027382921) (lf 6715398563727063498796) (lf 14027382921) (lf 14027382921)) (node (lf 136904835899561) (lf 1130531063778312272) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 131404458746023) (lf 1135043456478969976) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978771065127054) (lf 1130531058946473992) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 66528305913909) (lf 8707610875103090622472) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147990677) (lf 15033172035) (lf 12147990677) (lf 12147990677)) (node (lf 135801968320663) (lf 14362722350) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 1044920335634071572) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466033208) (lf 1153011674626949142) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12953313437) (lf 878296496611885096) (lf 12953313437) (lf 12953313437)) (node (lf 4362592311) (lf 7084324429206577840156) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344150720) (lf 1153055656032239652) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 1108015258624950360) (lf 4630814725)) (node (lf 1044928033423917192) (lf 1135007172595253302) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 963886880033243180) (lf 1925323) (lf 1925323)) (node (lf 7315497005) (lf 135250333057112) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 532521) (lf 112160655638556) (lf 532521) (lf 532521)) (node (lf 1744981) (lf 1130493675819008012) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 6051198665889813790732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1252030385236402182) (lf 774708756574732316) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11511308765289750364200) (lf 116560447045686) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369933) (lf 936833944711200790) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 936831191771381782) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 1135014319756378152) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 7084306415907579953182) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 138004547862584) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 140748629147686) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 1543626759) (lf 1543626759)) (node (lf 7315234859) (lf 954875276826345539) (lf 7315234859) (lf 7315234859)) (node (lf 112713566560397) (lf 7822284278442500816950) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 1099008061853302892) (lf 8523735147) (lf 8523735147))) (node (node (lf 1215997189164187654) (lf 11275624488) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 64325255864357) (lf 123155906297886) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 1107970729880502284) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775538391) (lf 9076861011850404134926) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10134659209) (lf 1144000075715338268) (lf 10134659209) (lf 10134659209)) (node (lf 1564851) (lf 136353133035596) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1130511269615927332) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513899808129212) (lf 9002758795676143108132) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412490009117514285188) (lf 1116987273641295907) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 9150395795362336374814) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1044942876092203076) (lf 15906676933) (lf 15906676933)) (node (lf 3162391) (lf 1062958370958917688) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3326245) (lf 936856480538820676) (lf 548875)) (node (lf 8486322024707295297670) (lf 1116988376039227438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1468229558381068294) (lf 963882481718231080) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16040911047) (lf 1130533262130511942) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188972292462395396) (lf 3490145) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1433647) (lf 1144030866671910996) (lf 1433647) (lf 1433647)) (node (lf 14966988943) (lf 1130494775062216712) (lf 14966988943) (lf 14966988943)) (node (lf 7986913395) (lf 7231862342004387381256) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465157) (lf 13690830883) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508519) (lf 112161729380396) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 1130493676355878932) (lf 778333) (lf 778333)) (node (lf 66528440393833) (lf 9002902902068126203924) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386137229) (lf 117658347921438) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 6420178592157042720796) (lf 8389107741) (lf 8389107741)) (node (lf 15101305041) (lf 882796796832153638) (lf 15101305041) (lf 15101305041)) (node (lf 141304358969569) (lf 8707800041680603316260) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1597587) (lf 3424567) (lf 1044949469739286608) (lf 1597587)) (node (lf 57728185999397) (lf 1144013272338382900) (lf 57728185999397) (lf 57728185999397)) (node (lf 15637979273) (lf 7084369473998944649260) (lf 15637979273) (lf 15637979273)) (node (lf 1925227) (lf 1130534362313244752) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3309943) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 1144050653250650179) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712333) (lf 1130534357481406472) (lf 1712333) (lf 1712333)) (node (lf 136905641320661) (lf 74772696727560) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14295670933) (lf 16643981379) (lf 14295670933) (lf 14295670933)) (node (lf 1107986125593821334) (lf 139649654702126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 1071941933398343700) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 8707610882799672016918) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1581213) (lf 810740302842593320) (lf 1581213) (lf 1581213)) (node (lf 4228309023) (lf 9150359765465805717532) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 140754334040102) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 91265371144230) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 9076870070726705397868) (lf 13221568645)) (node (lf 3154485291) (lf 1144014369366499382) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710789) (lf 1117010366875762732) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 17181925464) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031301390908245950482) (lf 136349911810076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 1130511268005314572) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040563618513076) (lf 140746884055052) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282224791) (lf 810737553593761820) (lf 12282224791) (lf 12282224791)) (node (lf 499763) (lf 138550679928886) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 1130531059885998102) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050138345532) (lf 1098960780235833366) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274378863047984037892) (lf 878297596391964716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 9371702681051725103134) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 138005084799032) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 9076861025044543668262) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 4764917767) (lf 4764917767)) (node (lf 7315234853) (lf 1117004865827602499) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323533) (lf 7822338327135587500096) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 140754334613612) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 11544059948) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 94569274638376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 747682759824424974) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672183) (lf 9002686729286012026900) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 237595) (lf 774708756708950046) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 123159530176596) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1130517866685792292) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529086) (lf 936838887815708708) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30239724216359) (lf 1144008871808172067) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512599404548) (lf 9371810767442782191646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 1071964473856475204) (lf 15369543845) (lf 15369543845)) (node (lf 3326231) (lf 1044949469739221048) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1153035866970128452) (lf 1138821)) (node (lf 22542605918217) (lf 819754099167117364) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503909063) (lf 963886879764807720) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 1107994370387132486) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342520455) (lf 3178857) (lf 11342520455) (lf 11342520455)) (node (lf 7449468967) (lf 136353804124227) (lf 7449468967) (lf 7449468967)) (node (lf 16040681615) (lf 1130511267736879112) (lf 16040681615) (lf 16040681615)) (node (lf 16577880275) (lf 8707601867903835865096) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645083369476) (lf 14228414548) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 136350985551916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 137998641856532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440295481) (lf 140747421188116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551816850382935736334) (lf 1116979577060089886) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 6346436651858344083484) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 936839992360697894) (lf 843877) (lf 843877)) (node (lf 141304224751809) (lf 1153035864822644772) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1409359877) (lf 3309881) (lf 8707908152260916215888) (lf 1409359877)) (node (lf 7046766601) (lf 918834384642531382) (lf 7046766601) (lf 7046766601)) (node (lf 1044949476048404616) (lf 7527136367765052981292) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040943819) (lf 140751448268880) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 4362461229) (lf 1144052856904466556) (lf 4362461229) (lf 4362461229)) (node (lf 1728595) (lf 1130538755527983112) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 140746615619592) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136309) (lf 116560312827956) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 140747421474836) (lf 1810525) (lf 1810525)) (node (lf 136905708437736) (lf 1044917583901818902) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 123158188507292) (lf 918826688060915747) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341855) (lf 7822203199355556839452) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 138001997414456) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 140748628885542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 9076897093423981297774) (lf 11074183301)) (node (lf 15772000427) (lf 117660629622848) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 7822230230848925761582) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 1130534363923857512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 107214463729699) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 76974069055500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040562678857908) (lf 1153035863212032012) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429905047) (lf 918841536836894748) (lf 14429905047) (lf 14429905047)) (node (lf 1007679) (lf 14362869824) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 1130537656955863062) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719037) (lf 1153055655092715542) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 95119098552453) (lf 918828892922937388) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922748) (lf 9297933719155262193694) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 891820483057057819) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 891820483057057848) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 1144026466477916236) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 9150539935839179931724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 140753461534830) (lf 17114718383) (lf 17114718383))) (node (node (lf 783713206178758790) (lf 11677491246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 105564391079976) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 936833944174329870) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421719) (lf 738671708655091732) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269907) (lf 810737553727979550) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 15034138720) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 1130531060825522212) (lf 2089183) (lf 2089183)) (node (lf 141304358953199) (lf 1098968476816965668) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100617059377319) (lf 810743601377476654) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369609413) (lf 7527046293573482151976) (lf 15369609413) (lf 15369609413)) (node (lf 7047274567) (lf 1107993270875504708) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 129749620555832) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 8707800060372300988486) (lf 1138823)) (node (lf 7046766631) (lf 954862087988478004) (lf 7046766631) (lf 7046766631)) (node (lf 14027382981) (lf 1144031964371599400) (lf 14027382981) (lf 14027382981)) (node (lf 16712016103) (lf 140754334302278) (lf 16712016103) (lf 16712016103))) (node (node (lf 11342520453) (lf 3342697) (lf 11342520453) (lf 11342520453)) (node (lf 96218744414351) (lf 139652339622014) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065159878) (lf 1130517864806744072) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007157) (lf 7231871349203642138632) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 1753155) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 100067235512366) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 936833944576983060) (lf 2056413) (lf 2056413)) (node (lf 66528305946681) (lf 7674584207470803320854) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10671546511) (lf 1135014319085289502) (lf 10671546511) (lf 10671546511)) (node (lf 12684992669) (lf 963862689703329820) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 1044926383417786406) (lf 942183) (lf 942183)) (node (lf 1157564759124410560) (lf 9003056033251550101540) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 9076861048134287851600) (lf 2483134469)) (node (lf 128104447402121) (lf 117660831891510) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 9371810775139363586092) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 138004547862616) (lf 8389501035) (lf 8389501035))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 532527) (lf 95667980976156) (lf 532527) (lf 532527)) (node (lf 16309215443) (lf 698139315498287116) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205973) (lf 140746615881736) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 30238650327047) (lf 17046683715) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953542185) (lf 138550545711156) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 882790749182656534) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 891795195497594902) (lf 1040507) (lf 1040507))) (node (node (lf 417827) (lf 117660831776808) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 963875883843059740) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 16845045816) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 936839987864404006) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 1135012667535679552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 963886880167460910) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930401964) (lf 140754334580840) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1171471) (lf 10940039198) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1130533258238197772) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975260727) (lf 9076861010750892507148) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782210711) (lf 117660831678492) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 139650862661696) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 1130494776941264932) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 7674593222366639472676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413499013) (lf 117659288231980) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 963865988372480030) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 936856485035114564) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 140750642249784) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 117661971939395) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 9298276022413756923988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 140754334679156) (lf 909421) (lf 909421))) (node (node (lf 10134659219) (lf 12214255651) (lf 10134659219) (lf 10134659219)) (node (lf 846776247694688404) (lf 123156577386536) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553853078) (lf 1130531059349127182) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310323383) (lf 8560036929110215540756) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164980977407000588) (lf 878301993499017246) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 136354475212896) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 1098968479434702884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106334) (lf 8560172045895129923620) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875314855) (lf 819750794189783086) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369543813) (lf 6715398561528040243240) (lf 15369543813) (lf 15369543813)) (node (lf 7986798663) (lf 140754334285892) (lf 7986798663) (lf 7986798663)) (node (lf 3408159) (lf 140753058463800) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p37618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45828e5ce91239301948e3c093238b1f4c420886508170f6c20544ff87b6218420544fd89fa148c27f51c380b205b28e0c4b909f546fe34885eb0b8946f60b58ef4a37713441f851b9a36646d68da8144915322a43f385f50dc6166430e889d110a1f440308145000a02428dbc051030e45da455c315115546d68d48860a36717fc20751b181220cc644287d0865f0cbc1b38330a35f019c0528012a25b06e489651ad8d9a0b5433148ab837646aa409c8130fbf22ac3ef51ab8bf201b40fa4815837603ec18681f5028a20548d4c8a10fd90c1e0ed8137060b0c1c1af8304a34f05c439f8565076e1dc4830819aa34b15c420884f6a177021485d51a382a215d427d50cf8252156427246d78792433a368c4410941198e36b85ad0da1197e33185ab0cbd4686253849f016603da8cfc5f70c3946762f781eaa33702ac06951998d221b3a81cc6910bd61b3a817c3c106513fc62e180309fdf3fc47f79039205d465e2d491958b5619e27f7cff11fdd464e2f384750cc540e638f9038a323210444f518f8bce4272819c8b910b645820e7c1b9007e09cc0e74ff19fe240cc38e8fec9fe31c8438d8ff0a31b1a448be518b826a0c0a8c4c0ab01ed461e34886d2a30b070c8c1c615041d43561dd90d4a303235441fc35b109a20fa8bfc8d1105f22d4417517d8c1a1ddc383517b850a0a3412a80d4a2f31c1c382832709f145de05580d4a2eb05e40b980d4a2e72174453c8bb114d45c60e28255006145be3bb8678a2db45848b5d147012545a6032914aa2cf0c3c0fa5165804617128b1c60322c30f6c206515f85a20dea8aec36306ea0a0a8adc1c30c2217128acc1f522af212c3e4515580e644a28a9d153167e1a8c59b51538d4a1a9c5b95151811e2026404914f91761f2a410c8ab104145364258896a2970f6c2069149811e451e42d914591721f228a1c253055545066e782e51a6544fe26b88c310df22d4437513d8cee03dc250513b8b8a1d1434b8534a273181431648bf8026201c45c87a883a706e485981d28f7b22fc3de88890b0522ce1c083d08f7f1efc459474b8a7a1d2a89bc3d907dd10261ed8408a26b22e442d51338a4214cc23c51318372073a3a5c73d0e951a4e3a28692a25f0f642e683ee8d271a4c29a512d85ca173c02181d0a257173430e4831868e204445c8830a253094c05880f6a24f1b243b2512582a215d40d140dd8af60f2c3c240d981b2005c06e51238aaa0fd423c51218e8615cc3808782a23b0efc3a186e50f221e0a424c6c50d661712324c38d0c921d3a3b3c88f11222122288c743077e15bc3c987830c1a0e5c2a887670c621eba231c56f2239117e22f851108c5447e3a085570d761da288ec7430f26446e1df8784a23305bc2c184d30301445e2ad8766a22b111c3a385770cd61e141b4863a8f5f1d043b287670d2217942e247ad80261ebc3d651138e861b943c185230d3944462c28773221f232c44350ab801a0004855510d87921e1a885c5cf039d44260bd91078afa06da882c0b1053e03da881c2d906f544062aa847ca1ff1b0c39b487785a20caa419c80f10651ed63da88770a111e1e3a18786a1fb228441a50f987c243e287dc3e10382016c01850f9895e101287bc5550a6942a6005800121511f8e45d87e2a1eb0e440db44878906121c2778534a1e734146818534a1e3203c44c4857910a215a854c11721521422877c875101f22ec40447bb8f76203a05ac179016942ae28490ab07e1226e44d90ed914221da875c2e918c543760e190dca193153c22090c8a1d3075c01850e38916438a86ec20d0c16185c21c47fda1ba1ff2873c66505611f1e3fe87c721cb221c2c250e389120ac2870c6150419437e0e1820ea1bb233444350db823a04b401850d98b761b3a86bc0f521ab094c15850d38aaa138a85bc5150a220d5c1a690b6a1a342d42c250cf8e8615dc33b8784a19b070c30b820ea197153c864c4b508f1431e42987d991561f62862c8550fcb22843f250c38d221b32854d0a90fc543062a8839d217f1d043b350bd9176214285dc617041942e63f98888a16f16143a790b5a0ce2222859c857110a2032858c393211542be315843ca15b1424855c851215322ec43a47f5905622d43fa50a784a641fa852c62b0e711e063a18780a147003400085cd07de1874850c8511176226284fc6a507121d3284ec6310cb5426e41588b51185426612982aca12f094c32a81d9050942562d48706a1271f0c4635091816e18f484548a38c1a1c1a3e0c7c1114541e61c59078a11f232c45e5083870e420a846c1c5038e0dea845c253051142262228534a10f1d041d086570ed1225639e8894a10b1f1c4168318a1071cf42a586a50e9941be1d3906ea10341c41e8481b908a1fce46087f28f571eac40d8250a0ff07541cc8282905321144608828a0fb0f941f38534a0f7100401850798a9619143a7507785a241d6129839906f541ce0b7854b030141c68338844a0df0b3418c48958a961d32425c8b910211f163e2884a8b4f1eac44a85a6a0db0f241dd879ea0d703fc018506989721392833c8c1117d41964219063919a1ff2830c8d31007224440148cb919a232a82fc3990509417646588cd10851f0e3e187f8a0b72c5c05f8b668b1305bc29f83810301161e0b885670752066a287c5890a1e161a82cc447093d) (ReplayFast.packedGroup 6 0xf6c108823f1ebe485e0dd8603061a485c0fa521ba42a46f290cc1691e3d485e8f78818a42b011426880fb07e2051442787e791721f9a909c3110dc5484618681f4a41f14ac27b51b38b3616642cb91b30622476e43191db0dc548368f691e71489482e22084a4948b06ec522520990a2134445d88750a19481e2f0862ca40b03ec0a252038b6e16e4018520187b60c548d991cb23cf479c43151f780ca02428f8c061012147ae23984670a6947462768534a39315c429a44ff8fda228427f5149a292458a8b5c5fb22c103e60c3805101a9024e7c680f92392024a8a7c60b0c5941b640888b191721d7e3e480948127024c3af8f8108423e5c7be87330bae3e4a3afd16b23d6024a370c06522c10d2637285c484f301948f640938b3a165c8f880930b8e47dc8f88f8b0c121d7c7b780950fa2221441b87d3108222c47ca87190b3635bc6b6862d08423df42eb8f9306920c248668f97007602543e9884110f61f2c45d88510ea609e483684c707da1434226857d0cb21e7431885770f0d0d262cc85970dc20d243b583cf1f2e1d4c3cf475f8b2e47c42ce875f01273d7c03180928ebf02543e8888510461f2c45d88510386171c8fb91f11f1618241f18d6f1ada10847be803b0bae3e4c34885c50c6218cc31a8f910ebe47fc866914f0e0e0a3c27684f3079247443c28535079e063c3a9854d0f4d47fe18f832506f51d7e2e3859b0ebe1b3c3668399098e197c22683eca3f7165c8b451f79f1e174c7be842123e33e0403280950b36165c3e991ef9082219420740f9a39203e28edc885115d475e2ee82110c59474e0e1820ca39308cc7b742f780ca47c4046420f804e036a07ccf8d01f247247c5820f012a1f2c45d885108423df401d8f9707b20fc426787331f25083e17b8f6e8127024c3e88885102e083a17dcf9109363b8217bc2f71f2a02543e88885102e0bec7af91678376018c522c60122cd0bee7c580950f9622ec42882f71f2a1c6430485dd1ade35b40e182fb0612433410684211efa0f6401d91cf07e23e4c26382791f2d1de6318865c84f31de48eb8753050209e48d6906d06f50256049800101290bee3e587d1117622144288837068e0b7c17d842107b23df217dc4211efa00ec8e783f11f26131c7cb87530cc50bde7c591d31ebe018c04987cb0fa222ec4428851102e20dc7b782f7148a018c0dd834703ea0b7c2d082faa3a73dbc7c591d30002018404a8f1f0f9613d419388bb10a2453a8e9cf8b0bba024c3e587d311762104428887b148a142426384211efa00ec8e78f93031e3e5a522c5dd0e3e3e5c7c9818f098e10847be83d900760fc23bcd1d70ea6094c83f86628eab098432e44dda3a619620c7c6910ea61b3207ccf8d1f1e47240c78f5f01f23dba107c1f3041e0a5c7c8420f89360a5477040f980c63e2c04987cb0fa222ec4428851102e03e4107830f23de3e52107c1bb03ea18048f58f9481f313747c5806301261f2c45d88510fa2221440b820f106e03e478f8755061e3e5427a914e8eab018c0dd81f5148a0d1c30082df08423e543aa8f7c81f33e2c03180930f9622ec42887d1110a205c10787c911721f9c41b830d01f113767c5806301261f2c45d88510fa2221440b820f106e06ec18481f5068e168430082df1f2a47bc17dc75523f5083e031870d0e321c7c7cb8f951f261a4410782f786120c348a784f51e3d083e0dd860903ea17f47c8877708221c120c7cf6f03863e3c0c790cd09ba083c78f8f8b08423df401d80950f9622ec42883d923b5083e0e1818f217643347c5860907c602246b78d6d00c2024c3e587d30fa222ec420888510a221ec4118f9723ee0c447ca87310a12142c2be84210c523df41ec803b0eaa473c268820f1f263bd41e7869105f60bdc3d285c50ef247f612d837aa29f182438484210d223df48c38f9289bb3e2c30483e31ade1c3438c871f1f2e3e547c985df0d2245f42e2825b088e18ea0c7cf8b03860f8c18484dd23fa3c7c18e832323f600ec0c7809507df453c428418f9ade35b41ec803b07e20fbc2688095098e116477a87d11d9603fc4428051106e00c41a380ad05be0dec0c78138a3fb0c248fbc06101261f2c3e887c91176221445c8851106e1f9c07cc34705be03e28f7c72f1f2610847be91878076473a07cc0611f1610847be83d900760fc41f784c709a2116477a8ecb00a2051407c818702711d5601d83f1239e131c7c985df230d13761848f8b038618241f1870d0e321c7c7ca8f93064e177c3488f1f0b8a018404987c911721f9c7ca8f930d22177c7cb86091ade35b48fb84ed09e6051407d8ef509ba14d431b91ee89bb13743aa86cca3ef47dc38251fb88423df28fcc1bb0c020c540fa51cb8376180c0fa420f8c16070c107828f0592191c8e583ef1ef947de3bb91eea2b306ec1869159012547d614a81f2a2d701947ca916b23d947ce032809323e31f4c420886522c547be33f8f90a3b70fc426891daa3db0f6c8d951eb8e623e5a8e4d1c91f0147a63e48090a3cf221440b51e58c1a1ddc8be91e38b7619e28f0c5c90c39477e30e9161226a225a8eec03723b7059477a51d9852e07ca8ebc75323ab196c8e9c5bb0d9947461ec82c90cfe09847c78f970ea6196c32f85bb089a1b3426383eca39f0f642eb84cf07e1472e21091cb1f0147363e9884110ca)) (q (ReplayFast.packedGroup 6 0x2244412486b9122223a420c89110d51f4e42087d28f6f22143db4879910a21e2431c88510c521a64528868905722d4415481f9182207a1adc8c106b5219e4608866904f2334413482d919a20b241dc8a111590b3e45d82ce8f6722ec3d947d791761f5a40ec8b910391ea645c87a88a2f220c28b482790fa145a412c8810a2d207e43f851686b720ec1ad42cf904e0b3a40ec825059d094640f82508f67207412840138f66004a3d8c7b100251ea63d480128f6f1edc00951258ea617948ea51218b76196a88dc06b22d5445e03891caa20b07048ce41cf8baa073a866c07122c542ee0ba9124a10f1d0488b4f8b845e44b27c0c74322353df603e9104821305dc084469d8e8a1a7212fc1c504bd1dfe3a1877e8f071d0c3c147858e861e12105c1c3041508260e18208832705cc0c941eb838207aa0f4c1c103d107960e081e483cf07040f342078386081a202c3e1080918ee3a3863a8ecb1d043b247638e821d8a3b0c7410ec10b760e382dc898b0f9c26241a382ea068a3b4c7410ed122561c78894864f02041934f6f8aee49127afc3c5224103763a180dc9e3f0214866489f8ab6421a40cc36f06d20caa17dc4b909ed0a3691e884e841b1e9435d87a281270a040b48f1f01260834037806705f63e02143c28706c20a32106cf8b1e3e083414080931ede1c8485d8f5f037617e4111830d23562064420889f2256108c7be50bb841a0a04050842301263e2c78f820d038642ec1848f7d0b9a0f6490d8280a30702940735159808a3e4283bc6310cb120f61e090768ff31fe41ad88911079453642088189d97088c765420d850205ac1064f958a36487277ac44508f935be220847c902b18346b747ed8c624162207c5732219083677a80931f0217dc7b7820d1ebe088c8a68814841b3e040498f6f1dea17dc1ed8281038601dc8a68f1f01f645642078f9510c2185445087ed240a0c24050820ca29b05a41404815902a3c7a850c045225642847c850e184461c5c522914d0c390c9e0e1832721c145661ed91b8a28b14ac28047ef8fde05127cbc5791f27110424f486d918221b27c8c3d90b9a46ea7c7c195036d041e3498535020e1312770c4d507e30f641f841f5837607d2765c1bb0bf24842748c39d06f535be3bb87049adb02040e183272305063e2f2818e916317dc8b047db8006023a3adc5cb0e36467a206c03701210a0620683e301263a447c586191ede092c21e828100b21d6c78f808301fe1f6c031805f1ebe3b840e18617041622a607780308fb703fc0418093046e1f6c7ca88a91ebe0c3c91b82fb8d020bea454c05907c6070c30b820b00620a3c05180ef1f263b8491f87c88fb7024c11b924d1ebe22c48ee80908eb7024c390823700c21f6c7af81c321761d6c1848f951f26451445447db80c2024c11b91588eb7184c0498d6f1ada070c85d808504160a3c7c987c911721f6c3408f911f2e0aa4150866f1dc247fc34380e71f1e02942f3875b1d9611d432c4f9381261f4611b80948503024c30c8f8b087a3a447b787210496103477a816d01060a04031805f1ebe3b840e1861704160aa49234281810600dc04982371ade35b404887d30fa21f2442088851172227c40b88370fb61a047c8860f09363b849278f5f038642ec105924d06120c8c18e828f05423e541a380e706f617d47cb82e9014a47847c98ecb1f1e1d5c1409192a2b317e48ac51d983764762926c1c3064e42ea458c0930bf21f444428817249a22c2927c5f923e94936049849b248d22c68fa8ee0881b3e047488065012617dc1ed88b10819492e3198534a49318c43a98658a48f1a047c85191a3221f4a922c677221922c6049823710b722c442d51d187de0242279c4f323a1204640888b923d1126624c8534a48701b440a52418aaa1392888c5652221129e22085348947128c29284a6906308841878831148948fe073923d91721f6a91dc0a301cd471e2bb907c9073233441c835a906b471c41a52398fda471e45087ce8127024c8e3808500fe3b8403c8e91010601747af8f6f04423c7c186923783760a5404a915703e1471e8e38092a46b03ec919c4d1008a045a8fac1bb043a47d2918c56d0b2948be3488704a447087404851c79f02471c03b807500ba3d7c3018f6f1e3e0f6c911522d8bba1de290fc2e909aa045a90bc03722913e361ed8f8ca3730c448dc51c79ede01747c08e910466471a7c6c221242d166618691ca89d70f642cc409381263a447c6842909d546f60e190baa35f204c07348518dea0cba275c0931d223e348d781692379139e273851b09d5166626880450a1221d443c88bb110a214445783f10b321b8a90ec51909ed4836038920ca4330e4c14151bd9f023c7c7c58f6f085e3df4037870d24323d7c18691bca4333e0478f8f8b085e3df430f862b00de1c340e1820d061246f68de80fb09a2051428487ef8fde210443d51ef8dea13f28d7cf8d0126486474847b98c0601c40dd83db235e47bc3dc52199ede3e0490f85c724323e2c8a78f5f243a086c580522ba2c248a607387df10bd487638c92271f29486690e9218a43f487c90c52278c0e18b2912c52b0a4a13da90fcf6f1f020f6c037921f1ebe180c911c30d081e218c44288170436472a910c36f0555487e7c0921d00de0f6c0e1860b085e08347be830924363e2a90ec06f1ede) (q (ReplayFast.packedGroup 6 0x3b0c01a8ee10fae07940f4826100b6030480d83d90b9a0fc4089810d135a1eb2770c5c70bde17b4770901aa5b3015c2f682fd03d14b5e96b87b98f7240aa96bc29f1d8617dc773805f239a084496ac29f012a3b0a969c5cf253d4b462f7805b08094b3e1368aeea59b061c06d46398c72097a965c5bb0b561b4a964c035258f017c047528da2c240aa944c44d226d1d7e3af928ca09f176c472475fa09e4b1c81592a70ebe49d47e7475fa512406c82792c7205617ec14f8ec30ebe4a9c7368e6b00fa4b247d1803922d14b2602d8498a513413c963902b0bf60a7c76192a7007645a291fcfa300a6126611e9288892b125424c51d98bfa476288dc18723351d7e773829f1d864a9c827911b00061d7c14f8ec30532017c91f511b853e3b0c827805f254e4b143e4913522364b1c81552bf85ce4afa963d04f084a1a0c81f52c5853e022c76152c3889a4b062ed9136a57f17640e852bd8bb645e295dc5fb257300d48b452b7825e0c0a95ac4430c754ace168832c906720cc1a352b189a24a2a922d2450f914abe3999054a55b023c8ab81f2a557218c8b04ee19dc24142954c61704154a9601a92a4a28f451c8b052a580be4a92953d003053e08cc76152a5a236451e8a3808ca5471ea43ea80c2a54349147e7529f807e09b4898529d808a0b940e8529b80de477a94cc5ed03d143c602381d121e2467a94bc2d107820cb294ac51909f54a4e1cc908aa52304bc834528f829a042293ec5e303cd49e625c91c8a3ab011c2ed88e505ca23a642c87bb03a1239626883f0853f05a414f47b98d161a0493e903e853f0a7c81587b9085241323dcc29f2056109c472429f853e1ee476f8049208e101c27e8f531dce019c474904d0bee458442e90bd23aa40fc216901b22b249e28eac8e90d164132474cf53080e3b9c033843108162194251914d0c0a4a3c7e7823f00ee101c251820b02d60a3c8ea429f9ea60a7c7e7806d11d240ac301916110ca4534947c59920050a7e03987b91dbe012405080ab03860a7c81583e30c2e46f4018820b078222fe16b832c853f01cc050909f209e1ee476f804901563d4c7368e6b00de17ec8b0885d217a22fc826842f2512182c80d8fa30416176c0239137053e113406b9177073e0a12946c8bf20994a2e2ed913121660fc23dcc7b9205623a62148427209a2396345903e8f731ee477380a1080e13f457e88e911ca4132474c0b7085e10c480d903f08f611545b148e580e6087c7e7909f117f1a0482747b99ea6411c0b58f1b01f600f40b58f1b20060264050809d014a019c7368e6b117e3e8c472904d08524a2481587b91f9d239611a88e9251623943d4528b909e3e4480d868b085a40fa944c60b0bc64a1e8e9820b03d220f40f352858bde07a2941c36905111ec63ec87b0917f00f405b81c90372089c13682e5050e23c445f81cca50317bc0f3527fa4761ed63da8860a4fb1224827527b8ae213da93cc16b1e3549de2fc822503e512060318225081911ee23d851d090149d63018071052e438292dc04524b549ce8dc84410a32127a938c2a90c22437a84fc2a9213d48ee037916090771ab42e244eb8e3213aa371c68f239e1b8c41d8854a3ab01ac205892110be44643ef923b23a90a360528455051949be1dc83d6a4db160c40f8888a45301ac88d8299245149ae16882fea4d31854105526784b61712932c68b012503ae291852b094903a6075800901d1498e29485330941498626f8404a3bf17dc2e691dea4bf15e40d1459984361662863c5d3014a010413880c3218e44da92ec6050bba18b292dc4d107d949663999124a4af177c303872f0c5949562208476a4a70f141bd5251a1da2182927c5e708093b2e0368ecaa49b209c3f85209a4124562923c54d09c5491689a90cc851b039c14683eca46f172c38e861ca25b0104896522f8bae0fc290ec1f523cf479c8b047dd8fba039a90dc5790786068a908c29503e546fe8df80e690270a5440951afa35e07c2900c861235248128fac30d22c547863f187e8a3bb181c397922ea3ab070c30891d300620b5c0844f639ec63dcc10f8f58a397165c89b51bf8fbe1ec28ddc4e30a5611e28dcc44108f146ce05287aca357179c6b7519d8af6068a222c4450169464e6b48d6b0a6945e622a9136a2d701a414a85f903e53e7634586831f39458e86691e7222d44b622a912ea24f1cec3488738a21701ac88550e1a1c2433288cc5230a561282885d0cd0c060a54870481381ce204c0f950e190ca45340f94f63846a086c7b1509f8c22082a83cc56d0da141be3f28012919b1c8485048c18a7e4462083d07d020d22ee30a91789173087491b48b58bf24382418c063106122b603791b2914b01c47c648a180be493a448c06323e9223e1f091be910b01c4900459980e21662441c1b92215192639e864891031d0489345118a22118a0c0c16f0301065e0b88196833b05c40ce47518e7a1d420e6c1b9039907460dc81d0830705bc0c1418582de06120bec16f02f905fe0b7817e87d70f641f543ed87b20fb21f9c3d907e521fe199906e833705c40cd419982e206620f8c1bb03e107ce0dd81f28edf1cfc3b747758e7e1dd23b8c73f0ee11db639f876c90fb1cf483c484d8e7a427a3a6c73d0e991d3e39e874e8ee71cfc3b9418f8e5a063a402c84d10091fee42687fa904b) (ReplayFast.packedGroup 6 0x15bc3c7934f87921e129a6c61504114d2e2608108a6930e5c85f534780fa081a9a2c66926814d0e0ab832ca6830edc2b48772a67f112405a52ed82164bb296bc5e525ae19728f1c5b523c54cf62a3874ea6771cfc36e82cd23021dc299cc74324f14cde34c8100a66b037c87353338aee3e0284dd09b05d94cc6166833705d941ae2b2906aa65f0e8c85f46498a8e19221acc35904c60bb2996c66320114cae3ca93298d7a1d92993c5e50ef14c96100902ea6470eac3b8532191924a9a98fc3890d521d32980c551074215bc3c583c5217e1e0c3c2864d26014c7612983c905614c6e0ea82fea63319a43b9531783aa090a98ac2d106054c4e292847ca62315a484f530f89ca4c36295847ca6170e843ca93098aa21d92420c84108b54c1e09784e4a60b07b418b53038c2208228a4c6dd0ee2452439253018c1a1eba97fc8cb0ee54bf63fd8870916f1f1445b52fb850617a40f452f9824e0c0a97bc75305094bd60ea8300a5e712e427c517f8dba0b340f7877122fe0c5a978c6a70e4d4bbe20d85c4a5db1a7c18152eb83de0c5a974c07d00614b9e04b824aa5cb10740aa84fca5c70edc3b892e1a0c20672349c6930da54b7e0e48282a5bb02dc31e8288a5b7233c833884ca5ab0dbc1424185816e0612962c5430d461d32953c6a3112947a639391498f7e2342856c3bb0561427e1d8906b8dba1dc2170c2e1107141461668838a09b0e142a080bf02260612420c841118d40fe3519044a0570a0c12b8658a037179436785bb0cb13ca609d86d906593a860fb82aa9d0f178c0f24e859e523a1c038806f1d093a1e7948ea100da3a1a794c06100c60194794500380c645227e7c5db253d3e8e2688045215a0fc278dc5e3009a079a76fc227253d3b0e95f82e710653a462ef922e90134a743afc8090129119e02392bf2166473a0c8c051027205cc0c88534823b01ec83540e988ce047407484212056471495392d4853f180c0f940ff8da61b341688e9081d30a7c761901b0076047407f862b0c52119c95380e90ebe39ac248849d0936125c81f902b011e45a43e585970c0642f4407913707e23f3c2268455098e08f476f8fa3200602ac89881d1257e4a7413082df20a23c6c36980510d26064406d4e6da2a24a7a239c59703e5119e3af80e9053e119c761411d81d21d7c14f8ec3023a119e032909e823b03a43af811d213d040608082dc823b0a7c761904d006600ec80d80371e3600d476f91e91f4603fc074875f053e39b4735824900fa02ac1f081c10062040c08e92d108e6119c24e8534a09b41342fb91cd258949c603e9270a58b4a9c96251e9853e3b0c82691e9205617dc032803925b54a8601c915125a547a6074849b0ebd03fe074875f09360a7c76180ff1f4600e43af80e91dc23f3c03192a723d24a8481552dba54e452a917c6050e6618b207fc75f01d203fc84fc49b20553e4601d91d1239d3d4e01b840d07de3e4207fc29f1d8603fc78d80370ebe03a47708fcf00c64a9c8a44ee789aa48ba07fc75f1ea60a7c76180e91dc23f3c03192a71dce03fc95087c9213e024290ec30924394a863af80e91dc24a8284fc03b006a406c76f80ab21f53d4e074807b00fe40ac773c75f01d23b847e78f53254e47d48014ee180fa427a45cc5f90e4244aa074d003053e3b0c773805f01d23f3c7708f53061a22e2770c1651dc14b5e2dd86d2a59b04f43d652af8fa60252946c03711c94a1e02981e69dc33c6c14f8ec3200603a47e78221006e3b9c02f8ee10b2e022c3e4884b2421411e17281cc9dc30a7c7618f1b006e03a47e7900304423b9c02f808b0f92212c3e590bd1dc2413490886032056411c472842120353b8678d80e91f9e0a7c7618225006e3b9c02f89ad902245aa107c80903a103a6074904d053e3b0c773805f041e406c8018233084202548e2902a841f0a7c7618ee700be083c8289003053e3b0c01d8233258a1f2c85e91cf208d083e074904d1dce400c4d6823d1f463b8414f8ec300763b9c02f80e9209a02343e590bd101e26b411e8fa30bb644dc226900304664a7c76f913104c20b9478d820f00a2007c96649ad8ebe177c4d6523f847a07a2107c0e9209a39b4735820f0bb648fa107c2df053e3b0c01d8ee700be03a4826808d0f96203c85e8e6d1cd60fc489b84c7089a411c4728f1b00a212647d18229226209840c3820f0271415634a82dc9dc30a7c761823300be00e404587cb0f92203c89a81d10b2e176c80d8421251926b6957913881d33b9c96b80e88f7317bc02d928681d30a7c7618237012a1f2c85e875f0c2239b473587b901d200dc4d68fa300a63b840f481e725b6021482a85f720554b6e105883d23a5415614f8ec3010a45a481549ad853e3b0c11b80950f96203c7c5900281d302dc14f8ec3046e02543e4923d0f96203c30c8f1b030e411c80187210d16415481f859315762bfc580853f0e6e05fc96c87f31f46222401c88830b0a0ae42b380e88f730a7c7618237012a0cc444e87cb101e017c76f80a525a63e8c4d68f1b25b2411c828875b0f7126b614f8ec3046e02543e5880f1dbe4b4c7d18035217a1d7c3088ee1135a4b6c1ae8369054e0a24105801503cd4b6e14f8ec31dbe00d4770875f0c224b6c80d805b03ce0e649498289041608241b7808106594b6e2e683f109a2411a4d6d0bd053e)))) (q (q (ReplayFast.packedGroup 6 0xd8c1ba82890a6605dc290817921f6015c2f18e8708fe2fd41388d8b1b6208749da4bf584e20d8c1b8823317e920861389033139e0d8c1ba82890a6605dc290837102f24ee4119939b104243ec02b85e31d0e11fc5fac30317ee48bc22c8dfa90431814105828f23a63b84119827106c60dc467680951b0e02943e68e91277620841808bf905920d045fa539ba77240cc13889cf006608f49cd84910d12024a9cdcced273602949de87cb0fae030c22c842b1ac94ef61198033258d4eee386823304e200cc18480950f961f3c3eb90fd018611646b280591a1a0d1c1748d870e6635fa9dcd3b9047a35829dcd03302ee05e47708d6121f633c46d890c788b2431a9cdc36306ea0a24299852108fa024c22b8b0ea06740cc9cd82330cfe37229cdc9cf206619fc9dc82271b9140ce4e79033273619fc656804f1bdd4e6e1b18375051214cc29083e908fe4e6c33f93b9995a01346be539b84de19fc6708cad08b2026c5fb5191a322016c0278c8aa32332540268d64a0670dd41b590330562273c01993b92322175433f868919c238b4245939b1c214ee61ba836b20660ab41b182890a6605dc290817921f611fc0bc817721f619fc6708def04e211645fb823d0d0e39529dbc48b1c59464633f8d7ca067273c1b183750512464433f9032a763159c9b95033a72614cc2908ce11afa4ec49db8cad009e11fc6f7845917ee08ac1099032a76f4ec41148aeea76b11645fb53b18baa33840198211039e202c40687d90662215c9d8804f195a4edc716845727694ede10885330a52148429792c7011643cc032848b1c214ed6061800901154ec667080331bde4ebe22c9136a323273c1b18375051214cc0bb81730a4214bc0bc90fb009a015c23f867f1bde33846568d2f08b209c45d4919103b630a49d6c11309c631028c8cbf7043a08dc819cda71caa182c1054a05a32202524e7c36306ea0a240bb81792066273c0e090fb275200c49d78a0504e24eb2502c5210a6611fc1ba817306d6337473193b1055a368c14b8a05017e25329d8c23d0d0239429d7c36306ea0a244e7817902ee07049d749cfa0660d8c1ba828902ee0dac0bc89cf055a070c018939311e5273e9c989cea75f23cc01849cf939e46c429981770a5205e495581c300620f8c25453ad8cfe33829c9d3ad272633729d6c26d04e235e2955d2ab05320a546d352ab8a6614a4290852f19de0a5c87951b182f205d407b503386c60dd4144853302ee0dac290817923624aac81982ab275a4ebc0e090fb006211fc1f193b1199232f48858cd0a76309c49da89cea75f0dac1b18375051246c481982ab255614cc0bb852102f24ec413893af139e00c41f0847f276b4e9422c93b39b1e0a5467953b1999232f4662829504de273a9d7c36306ea0a24955827111dd4eb68d893ad04e20af44e753a982ee05e49d453ad84224eba819d2ab06c60dd414491b10a661484248847d206608449d693af9992084c10f8cc524fa33629d6c17702f209c49d293a308ae43ec6cb8213012540ce24d849102ee05e49d68271274a4e8c22b90fb1b2e3804049860300e2073c8198806a75b12449d5c68919a54ea60f381c10b5e00c29d3c3a907a14e960bb817913ae276401853a3a746115c2298ccca747334c22c8ddea7434e84109822919194e866ae821d19154e7e9cf822b043e35729cfcd750426367a955c36306ea0a240bb8179255600c466e81c11af24e7613688eea5570d8c1ba82892362368c66e85330a420f841f1847f1bd63834020860300e24aac6bc826d0bb6084c4ec913108aa201c714884b2422124468052ab9b460f8c706860307c237ac02085af03ce08449558e51048245a465452ab8422368c1f18e0d00e2180c95580710c0605e40ba881722d607cc680828f01ed4e5630c8248a36305dc0bc81c300620f841f185af236233746f58e0d00824e546bc81e7042208ec11e8ca91ca24e5e2fb9168a72b09b447951b18a4214cc1f0847f272e09bc4ec939d272a148429983e108fe09bc4ec939d199a011c1f18cd10baa16bc1b1864319d227b43b4922f042208fc8988c81101a01948d8539d84de17542d783e307c20d8c290803f08b237643438de70c8637ec4f68769245e084411f8c952737019473653978b5e0f849cb827113b211646b281e7047a4e663438de6a72f33140f3823d272b1a1c66c49cf82ee05e44e789cd00614e4e1378cc49103155c1ce88808f6b1ed48f65391817e060a9c7c12f02d94e361f383e309f14e2e2f385e509c14e2629e90810e9d4e1e41788468c6f1d1c0aec6370a6905660ac815d00614e162b2873f02de14fc40f53838972138a0f5c2fd03d54e0612c82b0a6ff0f841f28476a6fb1ad436385c4a6f71594835910f0b054de62da85a90da541ae1d8906aa6ef42e42c15375819a064a292c52b0a4a13ea9b9c19d26e31ff42c1536f9196418c1db9341033a199406f84a8a28b15c48a284a8a6db12e42b8841126d7469427c86d90276469a5f7c5650ace2fba9b4c3bd07961e929b3c3a30ec94cbe2af932ea35b46b417f5365824e0c120f5c5ed03d54d8e0fc8242a6c307f4121535f8ae21074254535d8cee0aba159c6ed0ae61e0a157c2b306d20aba9adc571029a13ea9acc6ed1edd4d5e0fb832ea6871c049a153558252138a9a9c81905594bc61a092f0a6a3) (ReplayFast.packedGroup 6 0x338401c8e738912431c66847d18bce1f4267cc5f3046e002401a8e7319f235c283dc68b19a53a06004868b1c4139ce9cb82370c3214cc29485210a5e464c950868100c6017c7088d9319ea092c7704cf9846e4a84340805f1c82126c67c4dad8b761982685c035218d34262998529093d17ce2f98681195930b605292288be717cc2fac235192117ce0e78cb90bea325464085f30082122464c85f71a0632d42fb86310b9a12446168c830e1e01ac65891610bca1d4c42e8659217a4a22681c6310c1a1ddc248867919060a3c052806b245530b624891df00d6320a405c22b25a517d60e7837502ee0d8c0bc90fb05061a0465686310bce197423485f38d163272004c1cf06ea05dc1b181790be600246408c950bce43ec1418c8b04564b4c340880f195a226431885f50e3632c465c87530cb517d60bc817721f6322c11585cf233e4e62004c2370bea002466686810d1637bc6ef880b0f9244d45028bf789123762502c5f70dc1202e9648bf6801308dc0e7837502ee0d8c0bc90fb05060024502817902ee43ec66285cf0d02467c3458ce119a2122466940098bce00240bc817721f6179c340868b1afa024c3e8c4690ef1002601a823704da4b4c95086811016203400480650fb20cc4061844d0d16197468186311c2117d60e7837502ee0d8c0bc87210e361c546d890fb05061f442fa8dcc8fa308dc6738d8325421a04032805f1ce6385c24d8d088beb05e40bb90fb07c208dc2fa818f19d2361c950868100c636b22fac17902ee43ec11b85f519d230b46c345f58ea6179c1f0817702f2196c32f85bf20f517ce0e785f30e42324411b81cf0be61f4438a871b0f9642f434085f50bee17e401d85cd07e2131c91783e3226e11349248e81225a33922fac681007617343e590bd07e2131c68587c9226a1b8434585f5245d342e7398e77031e39c22fac60f0c620f8c34087c910961f2c85e85cd2492228403181f3051e126c33c8d0b0eee34222f9c5f3046e4e6c3e58331217a22742fa912aa7371f442f94d039a06334c71692c9093633da681c489091633849648d028be732442e6817702e608d42f9861d2142226444e90bd101e0cc404a8c81190a01047e783f1239e322c2638cb100ae480e17e81388be708d42f985f727361f2c9018095273332643459398a73742f42fa5203812a32b22fac5f90bee17d42f985cd0c321a2c9019249195a32649ccc4891939492601d9187226e0fc422684c7245e3a0473884891c613a062f28dad1ce649247404dad8bca1a440c78e771b5a4e4e318915aa45f385c70d818f1c29480e1f083e3087144963a9837506c6449433181df05053fc60bb81790b823fc28fbc065045a02428c8c4b3036d3b7e11080909a6305dc0bc92029753134460641d387d234c40e99136939f1154587475f8a5212820f2c48b1a01073e0e789cf03ca32a40268d79175237ac76f80332726012c3af8d2a9dbf089c6e2475fa516134471e41e5839e0d8c1ba8289139e2ea46f58cdd00661d7c6bc805703ca394476f90c71c1a126c3408e62a18f08dc9cb4edf839e0d8c1ba8289139e2ea46f58cdd0ebe35e402b81e51ca208dc6958d0100be3d4c71e41e583ca30a61198dc483cb37ac3af8d790bc602543e587c90f9e42f489a90fd185238348668da3047a182c0f291d305be371418483470e1a18b2614cd2b1bd638f492d8455084a38a23afc2290ebe3f3a5d4c03300b6013c02c93931af232a46958229012a08a43e5880f208e3712410c36302e60dc46148ba8839f273c1b18375051214cc29081cf104209c476f804f08fe431c8c893a3161d46462189398a18f09c422c8b0ea06702940614edf939e073c1b183750512208476f85330a42431c1f4845908fe40ca863cc9508561a1c6525033939e40cc0e7836306ea0a244108edf04e2124464190c702e62ea41b18371232232540e48059190a0ff4614cc4102260bfc6144edf8d12327265fcedf1921208629985211902013c026804b08fe4e4c3438cd908624e8c65f8ccd0a4214bc66a84e309a231020e7d033039e20846688489275520860e789cf17ea00cc032808f0f9642f440791f7198a175441051f782ee05e487d8057199a32fc2e9928d19a92fd61198cca90434e4c8988cc4839f40cc4e7882117ea47dc0e78687092233f20e7c06500661a1c8638de700b635d41149151039d47de01984891c1208dc8fb87cb09224b1c67a51f78b9214cc0bb85290a4214bc0bc90bd101e073c8c990fb275e3762411c331104530b63af92d297f30cc404a4bf590421a243438e24904340cc4e7803310421754114929f101a0cc45fc91f70452175494f880d0662202c3ec82710066022c004805f0186115c5fa4bf9904208a42ea929f101a0cc481989cf0066122473692c900ca124467a4bf7892233ca5faccf709363802410c271139e00cc1b18375051214cc0bb85210a5e05e44108bf504222fe487d80570bc6076c23f8c2d17ee11646d88d8f00c6022c3e4884b148a37dc348872f09c61b4a5fbc211185234c46888d1900c62fda698c1731752148429793ac985b1484299847f06c605cc297876909d230b46148ba91886310435481131a6130b622c8db11be63464174864318592fe6044824297ef174c8e8913697eb2084138808906c60dd41448bf527422bba5fad033139e)) (q (ReplayFast.packedGroup 6 0x18c416485dd0a660dd41b1852105061084690c4790cb933e62758c5f859232743418cac8c5f13ac46b8c8c89d7341c16483450c12073c2ee83e30a660dd40bb83630a4205e42758cc900c618bc23c8823199a023c3e587c9217a212c8ec8ce10c62197432c828319aa07048e780310b8a33940eb86ad24b922863418dde8dc720448ec44eb85920d1430481cf0bba0f8c299837502ee0d8c29083710a5e05e4317847909d618c432e86590506070401885c503ae4974356869d0e621d92275c03507c605dc0bc86e3038200c402b84eb00c6023c3e587c9217a212c8ec8e2d1bde34bc22a925b1c811b8e01a86e31b2e363c6ae8fcf0f9b42cc95e46e3806a018c04787cb0f92203c42591d91afa3f3c6f7462f88420d12275cd970d06369a1a2c2c900120dd40bb836302f233646528e251b3e08741a28de721f60a0c6ba8247259d0d163418e5500c6087401a8455011e1f2c3e490bd109644dc2cb88911ce50b2600482c9194a13ac1ba834506d6122c158862f19b233f40528e550532017c01a80e70fbe1f34963462f842208749548d9e89d700241648cd9068a395470485fb194a00d4032914685930d140e7837506c60dac2ee862f05060b246408cad18be109464c84eb047a0ab461691b1190513ae65685fb02f205dc87d8c9500820dd41b5862d185a328464191b1055a474c18484eb114232d2275c62d0e1a1b8c65892d9192213ac6424c5f995a05e40bb90fb06ea0dac30586090c0e34c464682ad00ae0a5c6428c950a5214842978ca109ee138c2688c5e85930b241a284251a41208e01a803b19990b26245817902ee0d8c1ba862f050643ec13081cf0bba0d140b9836b06e205d407b828f055a182c11e84b30c5a43740db870d079e0f5c398832d02ca0b241198cf91b6236d468a8e711ba50b2604a8823059139c603284d10f6918be257862e9a4314cc29484a89a0f08741198d8a985730ac15f82b9161930ae6158b06997f436432d4c2b858a2c82317d191085618bc65f82111856471265fc1cf0cbe46440bc81770bba19742de85bf006200cc215862f068a0dd41b59229197e015c1568425236202543e590bd1a0e33346908ce49a0f341c6908def1bb24a946794d079c2a39c49528d069a433b9c8c38d20a453073c8c8817902ee177432e85bd0b7e00c4019842b0c5e48a46b28d711afe02541f79186a453109491480950f96203c95f8df31f9e33928c8c1cf0cbe0d8c0b9836b02ea1d4c1eb9190a45347146658db51b62358403285db1cd947161148c5784663582317c345039e320431784af0cbd18be64a8cad0bba0dd41b5862f197e0ab42ee8cbf191a0a5c65c87531922070464a85210a5e32c461591c500ae076c64284e909aa0ba462b51c582ee05e4743c8f9006130ae1b183711d0e30ac9d44cbf86c60dc4305823d0c5a3a1c9d486bd1857015c181462f995a322c3178807844e3242317c5dd191632fc226865d0c5e176c13681b907b23f3c4038cb91856169c2fd8425193130ae6488c8b06c60dc43a98cb106021a3c1738cb50e6230ac38f8ca0997f176c65f85db00821f5e4068857226d0d160e78345238a1f5a8efc039006a33128e2c5dd095e1de2863c2291f9d1f5e0e783450fa2002466c8ca51bce00d474087d71aea3f3c2ed880d066239b49648065218d1f5e65287d700ca017c863ce091ce7126c67e47d78bd21de42268e810fa2379c04787cb217a44dc2cb848922d238220f5c05703d50d1600483450fae336474084891ce63822740c2331b8139ce01a80651a0747140474cf9846636f23ebc605039e18c41b18375050617a40e0852906d614843eb8d031ce61e0c67c84af0cb21d9435686bd0b8a007491f4e73891214bc29484f70c0a0d8c1ba8283039e17a40e0863106e21ccc34e89210b89342e25786589a071224297852909ee18140bc817721f617a4318817306d614841b881750c5a08f40eb81d5065612bc0b1865919f21e0c3a984e1027205b267cc37506d619e424882aa8faf18140e7863106c60dd414185e902f205dc0e0836b0fae18b411e81d700621244155867911f21ddc15f83d712191f5e0e7863106c60dd414185e902f205dc87d853302e60dac29081750e621cbc1eb87650cb2432c0db43458012073c318836306ea0a0c2f4817902ee43ec0e08c81192a32943028489193232841a280310b8a015c0eb8c850c5a134438687d7191a01c44508ca119321ed465a47d78e1a328464c91d31dc21ba46418cb500d61ed21a2c489193218140bc817721f617a400e87d7191a08f48e9923f0c5a3b8416f870d190601ac1a288a18e6232e21a2cc9106123264294852f196a13dc8f689bf10c20b1c87e83448faf326430285e90a5214bc3eb862d114213dc4df88d784363242450cca1192a1484297872f19221384658821b099e26f23ebc603042232449068cb51a0632e2060c6811bdd022e3e5808a8013030400486811c8117ce3408e10818317cc7408cf91ce600d40bc817721f6073c2f481c1046e05cc3188d0b17ee0f642e68491091233d4052805f25921f2c3e490bd0fae212c91e83f1226e228407384c7089a364c147865d0c22082c13081d703aa030401881391a3a043408988d70f59342e2f98e8119f2342c739c17902ee43ec666868119c200ec7394cf99d0217cc3408cf9198a) (q (ReplayFast.packedGroup 6 0xdd43d88283026e00240e78ba910424aac6668ce504da33b4405880d10ae33e489693b299f323bc6624ced99fa0a546cf4ce59aba0a546764ccd8a6614a4916913308461282410cba906d60dd415589a706c61ec4141800902e620844e6894b04da02fc6b48a03084644ca410c009104233160bb817907c2013c0184821826e2ea41ba89a706c61ec41418009039e14cc0bb81730a5214840bc8479104200c466a939f245a12925d4c375134e0d8c3d88283026e00240e7853302ee14a4290817919a20f8c2528cc50062013c23c8ba8998b0dac1ba82ab199232f414a88f498af1e243b249a7934e101c1b183750f620a0c09b8009039e14cc2908c571a12317c6668479273e05cc6628cd5813e2aec57c80bf15dd33160bb8179198933360bb8179009e3316018939d0d1635d262fc1cf06c60dd43d88283001248b4217913298af3324662821318ae44cc345842f19b1315e93a8ce1175348b45cec68b19b1269e2de836306ea1ec414181cf0b5e14cc29083e11a411d7e29984070ebd1ec6004853302ee14a40bc81c1009a00c41f184a1026e05e40bb90fb0a66148423c81c1001201340188821039e1ec4664860300e205e40ba80f7051e4584432914d03e6086c66547b182f205dc0e0804d006216f41f190fb0bd214cc0b985290f62244c46e80bf093e23cc32c868b095a379c6fd892904824974748930a90430f8c6688dd90f63115448942c98382013401841378592380409b859d86ea0dac0bc817501ee126c156434582ee05e44d289a700610b266cb817902ea04dc07b828f03d6086c6dc41eb8c0601c487041379b2e334c004837502ee0d8c1b58179055633dc14a88f911ea00c40268283012609b45834009859207ac64e81371c0201943d88cd300122ea42998529093e128417b8d971dc220841088345012507ae0e78009059204dc5d4853306ea05dc1b1852902f207ac226859d0f62127c250922d050643ec4108b9d08aa376417b8d8e973b334417b8cc88f6305dc0bc91df21f6208a2cec1eb089a002416481371752073c299837502ee0d8c29481791902115464a90fb050616720f5c1cf00120b2409b8ba90bba14cc0bb85290a4205e40f58c8119321ec464590fb08f232540208d090c6219642508cb90ea632c42eb9137109e44d48668c8d104308f477047b183d6201c1b1837503920a0c0f58c8104da073c00482c9026e2ea40bb81790f623214684922d2266317c1f080590062090c4d247b1826e0b242998529093e0d8c1ba81c90506320413681cf00120b2409b8ba90bba14cc0bb81790c6248b432d913307c2448c1fc8ca10062276c2698cb90ea632c20f5c2c9001204dc5d4817702f207ac66887b10452339466247b180ca05dc0bc87b1198a43ec4118ccd0f9b023c3e590bd23f644da3d8c065039e0dd41b181c900720a0c04787cb0f9242f489a92c1199a1a0c670922d18be433466441eb80120b2409b8ba9039e14cc1ba83630a4200d45ce81c904521ec414181eb08f2376491692bb1bdd07ae0f58b9d06c60dd40e48283026e315c9d2805907fa20843e68d1c98af0f841b1837503920a0c16481cf001204dc5d485dd02ee05e41fc8031038616fc32d87cd045200d46c98e1b00c61d4c73685d91c292e761648009026e2ea40e7853306ea0d8c29485210a5e2e74141919318ae019401a92bb011e35f43e4922d226a34c21f6c08f0f961f2485e884b226e0fb452285d7098e48ba5cec2c9026e05e40bb8ce483d70b240e78009026e2ea413681eb173a35820f5ccd50f9244d442587cb04da098401a82c9039e002409b8ba9046633e40f592bb173a35f49168d31a266317c8668d5c98bf0f840bb817903860fe40184b9d84c214cc0bb85290a4205e487d84790b3b48b424f41eba17a09b4130853302ee05cc29081791ad243ec23c8dd9245a0f6489b8e110b3a175c8ec8e151b2607ac11e8d1d173a02e462f4cf9859204dc0bb817900ca35a4672d0fb0869335609b8cd500ca36d4119809499ab00d40464c5fa17a1eb408683ec975333646528e0902ee05e43e68d7521f610da3e6c065006a08a41a2d1fb1cd904de1648009026e38941a286831ca90d161648137068a10f23d8c7cd218d0d160e78631001204dc66c817902ee0f8c1a281c300620dd41b185e721f60a0c6ba81b904da197402c8d27194a33640198173089a100424d8cfd16222af4478805f014a40cc08687b0826f05e40bb83e3068a070c01882c9039e0dd41b185dd026e18c4275823d050619741fc913289d717741f1863122b614cc29083710a5e46f4210925d0dd211e434e86ad0cb104de16481371c6e1a0c73b413798be14cc1648521084211e40bc817707c60d140e180310066073c29784eb1996333466a8233012a1f2c85e91cf19ca1ccc3a99125203604dc27144eb98be10840e785dd02f205dc1f18345038600c40198617059213ac6ef8db91c4208cc04a87cb217a203c8e790c71c62024c399823d0c5913ae62f842102f205dc1f18345038600c427586831bdd13ae275845500661a0c6e48233012a1f2c85e92bd24b635f402b8d2e8c5f15a497144eb8d0639021a2c62f059213ac64e8c81068a073c2ee83e30a6605dc290852f02f233e43188d31038243ec0188479192a015c32e8455190a075c65084e3175134c60e7834519f2) (ReplayFast.packedGroup 6 0x1d472884311952109470680651a5622b4108823d081a34069228da2915b01d472880791c5238f42128e0d086232a403286191a5633746f584d1115a178c6e28cf9244e39aa67cc7190f6922b6386872f0f6a03a230cc0751ca201e47148e3d086232a466e8deb1cce461c42a90ed099e371438f850880eb070466e8deb02ee14a4290852f02f218646548e3d115a399c27084cf00ea02640b38031271a2a0203ac0791c5218646548e3d115a399c38d8cdd1bd6109c70685f70b9a07040bb836306e205e4695804511ca42844278211226a48ec6a88075006216bc18181e8915b18646548e3d19ba37ac2e68dc50e4222b47d18d2a915b028496c461999ba37ac2e68619038205dc0b98179007633e470683e317fe00c471e88ad00ba3d4c69580910f9642f41f89187098e480c7334cf9846e17dc0328cdd1bd600ec8a54cdd80f238a467c8c8119b933e603c8e29085a32a42158e51046e01e4714842d195200d420f8e0d00ca10ac7288ced8bee452a66ac4df2405333610e8295061a4b1c8ab81f099030154235917498bf0dd41b1817302f2035406c805305092ffe0bb81790386021401848a18bb6011c072d151226101e603c80e519ba12ac1ba8363068b0a1429981730a4205e406c80d300aa11da03cc0e519ba12ac29981770a4205e4029834500f212ac2998529094201cc65488a11b4601e47068b9d843a47ca03cc05d1142368c03c807f010632a46808d51173a37ac01d8295043a023c3e4884b03e20c346e24b9d88421a2c72848a1895614cc29488a100fa2e725d4c239012922860728cdd02f2014c25585210a6605dc1a2d0fb08ee45d2072c0b701ca34045d488a11952039468080b7039e018c0f6807f00f60d125d4cda300fa0022450c0e51a0202dc45042c982ee05e416440e581ca32a406f84ab0a6602dc29484a100f2073a072c0df095614cc05b852901ca00245cec085094103966d1821d01c9273e00a81ce81cb029402f8da3139e354401a92c90f920a5407249cf9b4600d402f89cf25921f2c3e490bd226a43347068ba9109607d41848b9c9753165c2fc8e51084245e46f54b9d8f9244d402f817702ea4334706808302c613d40748a451b89273e10e8da281cb06ec91e884b03e607c407285a1027a1ea24d3c2951645235e2b4819c915b368c1128e50914301cc0e748539c5a47646cb48139c22400c6d3480b8a960e3c3a747d9a0ca0f423e8c08525511ec61e781b6868b368c6a88e0d1f1a371209bc009026e320c03d8c8900fa323403f8c991922166440b88630c0601748b04137801204dc64c808501060dac06f83750556323414a8345191232341b5837119220ca410d830d17fd13ae8378116868b04dc64c82110012021464680831902029402e8c91052a322418691ae826f328420380df0a6614a42508009026e323404085290a5e101c27c8c8106ea0d8c275828f053232b41a28289195209c458943458012320402e837506c61ec43e88ca5047a0a0c645826d06891f4610886310102322402e80250bee102c42e8863101e2274405875b191632c42f4915b19221a443908cb5115a18723d8c6110c6219e40408c8900ba00941b8852f26060c24205885d10c2203c8d49205190a1ec4652880b191617a496c915b0df21a723d8c63106d60dc42ee925d22b61ba419644eb80123204052805d01ce1f7c42f840a868b1f442038345245a10e21a2c44d08d2325402090330faa1f6489a88532396458209bc8d70012180c64080a500ba204a04fc6ed09ed002604f8009085a028409b41d38b5e16c4018406980d2204a09bc13703a607040e1939f11cd074e004809d03a600240bb8179006223ac11a83e30a521484297816b02d2138c68a84f91b6236f42688a8083a700241a28cc503a50d1609b8cd906ea0d8c0e0801b03860a0c6ba939f04da0d120e9c1371bce074c004837502ee0d8c290852f02f205ac71c84e31a4e134448d82c300622c44026828283a704dc66c800906ea05dc1b1817911d600c40268283259e35d209bc09f0862002204fc009039e04dc04f81d30f62389411f84ea8f63002409b81c303a605dc0bc88a10f62013401888eb046a36e23d8c1d319a604dc450800903863314299852108f20dd41b1817305061ec4049822b19aa0d12450c009026e070c66281cf013e18c4299852108f20dd40bb836302f208ec141809b006216bc32e41d3801204dc0e18cc51142074c108823f04761a2c6f38d7508aa010413685db0faf1f5c89841d38d16073c09b85330a4200240e18cc508f2027c2758ee111420dd40bb836302f2379c22a804124c60f8c018804d00960a0c6ba8d2704da176c0e944eb9dc214cc29484ea914304dc04f81cf0a6614a44508ee10d163364275c4eb094122860048137047e2e7242bc68119c1027e004813710ae14cc294849f038605dc0bc83e3013e00c242bc857114238b43408e249143002409b81c30a6605dc2948179114201345d448a1801204dc42b89a70a6614840e18cc508f20dd41b18283173a273c4508dee975300c41f1849e934f09845d489a70f612ea602693a8934f2e741368f9c90af14cc00485290852127a3d8ccd304da024a09bc37506d605e40ba87b1026e0ab407b41378f62269c09b859d18be1a2c70448218a6614a4290852f19a209b48c947b186c6))))) (q (q (q (ReplayFast.packedGroup 6 0xec456808f0f9642f43aac8e51c7117ce1408de70bb600ec456817302f2023c45087cb04c242f494480da850301d402a80c188ea45d2045c6e3011201d40b9817901160f8c34580c1006600ec01c8bff115617cc06d841f04fe0a02060c68b01161b8c3aa80c1135a0f8c2038bff00aa2fdc6ef40c18dc6022c3aa83e311062ffc02a80c08eab1d54345808b19ba26b62448d9700c622b4244849b135a33da66ec75511071a2c04588ad1a2a4aac683805f011e1f24425927719b91d56371808b07c62ffc028868b0eaa347c34084891a5d1d56456808b07c62ffc37180530d1601d404a87cb217a203c6888ee71a3a18c424480931c62220c2f287549a3b0f8c5ff805301120dd41b58d150562092c3e84d1581be341e34085330a52148429793b721e532a695788588be735942e7c24907dd022e37185f3011600cc01d868b195201d2045c68b0116341c2e74d11889a44bc45545cf80ea073c700408b80ea18c445680151a22173c226808b217a44bc34588aa9a23014c00a88ad0a6614a4290852f04c2022c40788831a0e464a045c08b19eb05e40ba806500c6017c6c98cf5055203da2e7c05300a2015445685cf0f9602522e7c8ad00ea203c6888d191aca173c0e8865d05d617946f94d11a17a01d46838d1d1dce3854448c5e50cb917ce37188910be6341e456939699b3098406d4ca9a2ea22ae23784751bbd224603a8033007600e4340889090af14cc0b985290a4214bc0bc919310ae3762448c17302f237bc6be885788ea208613f80da902700cc8b446e38012208403e889119ba22b4004882100fa224465486e3102600d442b481380120174456808f0f92212c93b8297001222b403e88128dc7002402e8cd91b3e395401a86e2912320842488009104201f465488911c1233646cf82f7806a0bda448c8ad20da22b444885f722d200d483d4891915a32a4410889100ea002403d807d1b26350c4558e170c1a342470d4891801201f402e828f112238246c9906d24ed2246004805d112233646cf80350c064ab2448c00900ba1a2c6698d97006a204493b48219952002402e8025115a01d441085e91122382467a8cd1014a4b243e4884b247a45ac6c980e7051e0a6470886310c22456c31885330a5230b68f184a11a1618c4011802506c61484614cba91a121eba5d4c52906d60dc4297869d0ea61e0a448c00900ba22b444885f7257217dc8e68ba919952246004805d115a336467e8035011e1f244258c291a9a02046cf8603112130a603a8cfd19b200246168e550c6201744568035011e1f2489a88210bd232a4011802501120d8c290813b23da021c72d86111a0e0a3c68487af0c6214cc2948c289a1318c48b74d0780ba22b401a808f0f9248f48c148219952002402e88ad23be023c3e587c9101e44d44108d071aea3364736859722c1341e004805d115a477c67648219c1220844418d689a031c042804cdd9b3e1a046d34cc5a1a21d3a654c415001122b603a88ad03a718640e98211026e32941f7822b191522b630c8807846e3a0230cc1d3042214cc1b185290a42177430c83ef001204dc4038d07010a01f4456863124ba1cc43978765185319645fac4af094122b6108861907de074c09b88ad04663722456c1d3042218641f781370012341c04288ad139f08cc6da48ad8bf6074c108861907de04dc5fa8035001201748a34807900e074c108861907de04dc00480811a0d201e403861904220fbc0e981370c16341a104c37506d601f41588208900f08442ee861907de002400a81e9004a074c09b81c106ea0dac1b8852f065a475c683807d04120ac431885c50d621a721f7c05307dd18660e991c5100e322a1f8c42509490fbe2f4827f03cd074e0b4816b03a60794294852f07e210bc21484f907de05e40bb80770386248401843ef8a5214bc27c821b0a5e1484271817702f234446cd83ef1b1d0fc66de8d1502ee14a4290852f02f210bc21484e31b6213e41f7c4d1150229f404c803083a7074c0f2c015009200220e9c1e51b82074c10d8d9e83cb074c11a821f1b15074e0bb8179038601dc662803100120f8c21981cf88de45d20c8c17702f2074a03cc17702f216f42df803080eb01e471480751af2064465484311ca2073c1178dc4839f01e471481911952109c70684311ca238f466e8deb00ea35e42ed81cf217a22648cf87211b89073e03c8e29032232a42138e0d0862394471e8cdd1bd601d46bc85db008e05dc0b983f111ca131c695804b02720b7c6e2872121e1064671e81911c1a019466e8deb00ea35e402385290a5e073c6a884f903ca08a404841e58112064466e84391c1a37ac03a8d790bb6011c1b185210f961f2485e9135230e0fc413c923b1cce131c73585fb0bbe1a4439791dd1cc61b343bb90be839f30a40c88e0d00ca33746f580751af2176c02381651a5623941f7840c832333746f580751af2011c03c8e29084a394411881cf0122079469580751af201e471484251ca208c466e8deb0bb6011c1bc853302ee05cc294852f0f9642f440783f103a2131c16f81390322273a0e7c079039e38a20f2c0751af201e471484251ca208c471e8cdd1bd63d4c0e7c05f03c901d603a801500a6073a03accdd1bd601e471480751ca210c42128ca91c1a00ec0328619115a4b64108823d1a020242456c0791c52) (ReplayFast.packedGroup 6 0x32b44328cb5229a183414f828f1a1232e2041c035011e04dc456817523120a3c0418c8d0b3a07ac64c408381820aa404140c1806a023c6508137115a01d40b9846f039e320406c803300a2014c64a8261190a4ac46454083811e00d46568ca1026e22b403a85330a521484297849f07c62ffc019805500a2014c64a8c8509c6322c26885db2516020c1308cb10d02329492c8cb8811f0794456807502ee05e404c8009039e45d423a808f038600c40f9823f11d5023e0f2817902e6026400480d304c201d48ba8475089a2fd4456817503e246242ce828f011e022c06041f1813200240f2807517ea05e41ba817706d60aac0f88ce511ea3a1a0f8c8ad00ea079404c8009039e45d4226847502f205cc06982610412022c21481f11bcd08260bc817301a609848ba844d115a022c10441f3a2ea01d40bc817301a609842268bf5115a07cc6ba8de70117176c0454281993a1a2c65242099bb2363c8858cf283e705cc0bc80d5089a034c13081f10b9a022c93241f18d16377a060cdd903d6363a047c5330a521484297919303d63572045c0470fad020e77382eb11d1017e0bb8179135226ac0184035811600d4212807501160a0401a8821102622b402f800900ba023c3e4884b010601f46c991d909223842041c52910261484299852f00ea022c14080350856376402f8cd1104222b4004805d011e1f2c40790c723261f3c87e87c9109617743728e1123b2364c305823d247e082431682df06121c341a38db480bf073c03a40358a6614a402f849f00be204c03a808b006a03045d48d690c16070c14085dd115a18c40418dd907c211d42e288e50cb1020e041805d19e90306409805f006a0a0403a88ad02e605e46c980630182072413f885701b600ec6da844d07d9030602f88131b26018c01a828100ea22b46b4808301823762041c039011e1f2c85e817302f2228437192c080bf0a041f18bff082a16741f1828117fe020c031805f19dd020e1b583e305022ffc1ba82ab02f205dc20a803103823fc401a808b084222b43aa808319e6363c6b28295007226a404784110c561f246fd884b102a48443008df681070704045842107c60a045ff88ad0076023c3e587c9217a212c04181f1089a4b0489b8ce508e507c6456828107c62ffc04584210382020c01d808f0f92212c1b58375055618240b9817901b60984450841119ca26a40f981f10c56180418487091b05020e0b981791aba020c37188a08eab1d543418ddf10a600ec408475582e605e46be8def0072228404782610f96036c85e92c2810735746c7803923a24b0201ac083115a0a04409800917ee1f3402e8023004a01d404585dd19a200d404787c91096498c03e8d9323b2384431886050cb217144558754810722b4140881300122fdc3e6805d004a022c1ba836b17fe020c03f84210556208c04787cb134e33246618cbd199a332a4d3c37106d60ca40ba89a71b1e34e467783d908aa02944878ae1259a2d124d3cc2d185234fc4d38cea985b36c467889a788aa269a614c36b06e20c34666832919e611545a24bf780ba00947008cd317fe020c03f80351b2e351c67b8ccd1b711f36899800900ba204c140808b115a01d42108cd1006a023c3e4884b17ee1814372807d00f6364c6a18e1b0f9a47e470b4bf78d063842409c281011622b403a840700ca204c01a882117ee002466980950f9244d48f68ce70c0e1a0c67087cd19d12fde03a8281102600e401d8bf7018235925fbc07505022fd60b9817904fe034a410c039007605cc0bc842b104635942378820975308f41f742a982f205d4154807d01ed26b6012916491cb181431885c10b863fc445581cf0ea922ae31883630a422ea43bb87ae902701944568d0290131f2489a806508151b9600480230bba181401286310b8a14cc1ba852906d61b941558c2c8dcb002401185dd0c0a009431885c506e214bc404925d0dca1a7435886ad247e457432d46e58046177430280250c6217141b185210dca1cc43aa87af1a1520262998529047a45745fa922c8eab14cc29487550cf11f3629985291a121d5607984a08dc7113466c45f38c120054004837506d617cc24d82aa8be7006c00e85dd06c6148431885c50cf230a42e7c659019e196a140c08b002a00240298055006622b414085f3012a1f2c85e880f0b9e36c48278d608b9f0054004805500a2014c1b1837105fe14bc29084e3006601d42e78d651dce496c6bf844d1b0e1ccc3a9901a8b9f22b403a85cf208e4afc1308df324b237ea2f9cde31ae236f42ed88088b9f176c94e4281802a002402980511a1a015468c85db006622b40b980950f9642f440792c12262113413080d8811722b404587cd1b3e0a0470485cf0c06204a2e7c08b0f9a367c03186e3011201d42f985cf1ae90a0604587cd1b3e018c37182811bce00ec456807502e605e43aa801500fe17cc67e808f1aea1f2c3e4827f217a212c06d9211089a472a3aac3e301161b8c0bb81790eaa35d4441c1c100a600c23aac6e30f9a022c6cf88ad00c60a046f3803b011e1f2c85e85db0be601443aa8d268f9b022c37182811bce22b43e683e317fe01440298d271aea176c04a8e390f9642f494647cd8502379c01d88ad00ea05cc0bc8e0900ca220c6ba827f00a6036c22687cc910701941408de70be6014469385db00ca)) (q (ReplayFast.packedGroup 6 0x181c3835179871e41cc3fd9320a2df131429a44658aee14cc2328784a2d716b4316516585e60dea8aec2571b0d455e085816ca2a33edc755822d1ed1452e3e1859ca29318348f187069ca30e3c728514780920a0a3bac6d90ee944ce03d9128a0c3094c155909901be199483088d6a26301dc934512f85620aac308912d80ee474a892c7f302fd4446125824500ee4612882c0f521a9418683093408edf1b64332876ea1fb133c7ef50f3878e41d2878c0cb0505438637a815f0659350e2ac8d42a1bb151c22b874ea1b3446427c4207a69a3c7c103808109f942ce74d82191d8138e61688e39107a1d1485950d78aaa4c3a868c3830e99433e3808786a18f04ec67350b385a220f41e087470de541ee361906f825e0c12678c39919e20bfa836c6c103ba0c12827c4130869411e12d8d869ae335c427c5033888e19ac31d4ff1882210d27e7d07d0f5d3e767b786970c2a0ab27c6c1db05fd3d4e3648cf29e531d4c1824f1b82560bfa773c54503053b7e73181b69d4318ac39d4e879a3e2352740c4110945106620c84fc90270d9c1b788129cef2284739d061033539c64508f29033539b628d852b08fd39ae0e38d829c6f0eac71b4e67a6824cd446b4e6382a2068a72dd0670fe6152c2ce874f016e18f49494e558a324c4a6c5c6771b15394683387f30732152c442859d0e9e0dbc96e4e41824e34c271ec74704ae0dea71cc39903c21b041804e37917a2324718c8231a3d34c60688d309c5b078436083049b4703c46d14e298d3e389625c90ce9c37152c3a748a981e622a270bc17705a641d2704c54b071e38240c04e158c4a1b0439b4e1183be04ac1824e0d82624dd2704d093112938061fa93829be702041054def8d9a0c0a6f5c11f026200c2276c1730aee11042ae84ed093d379e1b782ac9bc7053c0d14d4d8aaa35326e9c305185a139a6e4c39b23153716832819c9b8302846dac13b02d9369e1cc836f05e60a0a6d1c0ed0061367e315927c9b370dbc1b083751ae9365e1b783610601364e050824a8d3b0b5434e4d8f86020c0c02b81e69b170f2486b440f8dda103a6c3c4470c75360e16980309aff0e6483a908d05aa17126bec55507ea33f42704d318aba064a37fc6ff1a6135c6295849e8d2f0ab46b882b089db1d0c88685350c261a5c27687089af30f243a186ff0df235d6846926706f535c603e91d29ad30b541bd4d658b5a16a43844d6186f6423412b85c49abb01542024d518d2e17126a6c3f508ed351e2bd83cb0f0d350e09a81929a7319cc2e24d318df21712697c4bb09c134ae12b92b49a4f12bc23d4d21874e420268fc7c507a1347644a810b0d3e139a68cc4af224534562578d6e9a230e7c06882889a1b19b495a4d09873e03448454d0784ae18ea681c3f524a933f6295847699ef190c99e4cf5825e139a679c3f509cd1bce2e286f304060caa678c36f051533be179828a8de71ba437985c499db07541254ceb8ae21292674c2530509339e20884fc99cb08a47364ce18762452266ec73f22210826021820883cb08ec0f24cd987064e22669c0631dbd0d661c2835891cb1b0c4724cd1876a4c6240ac441102933361e29342999713049ad4cc9812e4d82661c4b926a932f61cd92f89173088c45c4cb987324bd240ec1bf10390b3e0df82ce8f5706f43d547b3837a1eca128c1bd04a132b61c588e8914315a445047cf8ada1f3a375c39d0dd516761c7859c8a6715dc29945218a9e148264ec047258132463068d08991b150c98f4c8b808a3b9a642c21f22d5320e03791ec834715e40d141f38bd607ca5ffc3e317fd30b602d92809853157c9b34bf784823c6a5fac05b22092ea63a0817307461da4328864b0a6a12fc2e249ab876e418c46585691142066c36c813b09f5269e29d84ad0b0923a62a49390826704cc0c948e585a2462a455c299268122861db8770910b0e3c2a587f320ce0604976889491070e7409786c90605215e0fb902e90a715bc1e28782904715a483188cb03360c443b841a3878e03d40d148218aca160a40ad1ab08f1204e16986e290234d64407c7a70dad1f5e0af921a8f9f153c258859489d7029401e84ea8f9b159c39f85852222221c332906321aa037c0ce47cb8b06443c3b847c987823a823dcc57b07961e0a3afc5190a461b0c9834755829e0f0c19446eb8d7a1d8a372c36f06be075414246e3855a0ac405592e88c030e6496a83008be70e0c962459d8a96060a299c6710dd61dfa290c441096211f226ec1830ff623243a7447380fa46121f6c3ed094911c632b908688cb19ac2e244258f8e06721f6d18900fe127a1a4c6eb06910aa61e5919c853f11942388534850300ec676420989a60bac08b41f380b249820f8c555088249e20f2c0770c2a1ee20e7c17702f2220a09bc5e509b903061fa843c811f12bc36840838d761d9202fc4690cb100d601a808f010604dc0f28c9907c6073c060807502ee05e40f8805f038207ca02fc035011e079464c81cf00ea020c09b8c83191a0a5406081f1115a10541b583750556090c02f41f3882a00c20f8c5330a5217cc2524137806a023c65081cf026e01d40f28c99084232541f188ad17fe2ea40288c8b190a475464841e58182020c3af41cf811e00d40608280810700d4047808300fe326403d8c8900fa3234301805d115a01d493a9161110a) (q (ReplayFast.packedGroup 6 0x50ee20e8086a8730e0c3a75437897e14d2a1ac6e7097e13daa19c55924f10426260810906e614d289dc613227550c6127838506b51d461c48750a57b16a42f492bca73f15c49cf4e77878207dc1db856910ae39dc195542fa13a18c49f84471874211c29c3c2cd074e4ee49c38316a82f075ca0b542d87421ab43b2542b87420deaa14c4911add509e2f586d2a84b17a432c42ef870e0bbaa11c5eb01fd0bbe17793baa84300a401180f6a47b0f2c3a18175211a48f485f541f87260f5a91ec64d2479507631e8286a0a30eb482846958d2a1b3aa0dc5770b8a1bfc3388786a8331c048e05417819e0a0aa0ac79107ad1a6e34d84c105b9504e19993b8a8230e8432b93ab113d4f1e1dd8393278d503e36e92baa81b0b64195540b83ee0f048305409859a0bb2a03c1f707824262985c3ab2615501668f877285b71d1416d837aa807009c00c80d4a80310fc29a53ff847605b2733d0631196399a9f7c6650ed9030631580c0828f0df49f74143828e002c0a153fd882210ea9fdc7410aae12e424a84f8a75f4eec8498c8ca4bf053c92f4d1f871e233c46a93af1a3d4fe60e081c304894fde248925e8107155c04153f58f2e0f5a177c11305dd4fce02480d4a7e316a433c5073917a1fc41c3907305c622529f7c3ab27db0d041e853058dba4c129f5c0a102d94fa69ef8348a7cf014409c53df8ab64f7a9f2c6bb0e694c161d88337059a05c42b488a10c5e4cec46880df049a20bc98282aaa7c71a4438353e1872e1d929efc6510d721d82867c3c5219d20ee2ad90870eca192c328883aa6f318242e248e98d224de438347f9859a1fe447442a183ee1f24157836f05414f763158248a6a70f040fb93dd1006234c45093410db219949a953dd876e15a446b819b01be04ec9edd3db0f91379e0cc813b26ae215c3bb8de6a7b70dbc42b53af871e4eba151c2d710ad02c615180b0a7b3098c41c53d78db24c129eac7910dad4f4e33286d90ed932fe2f28cbea10b421445e53d184020aaa9e7c5e303d14f3606f931d8cee4c729e5c16b08794f2683188cb1ce20dbc73353c784a6424446787ff1ccd4f1637a815710a21f4427e53c38bc60a1a9e0c67d0e9d4efe989852b22451afe0ab857123811abe35f86af1a714ef635f873aa7770e1c2a2811303014ee61d383d0a1230e3c2a587f320ce42429dbc3bb276d399e1db8e66a76f094c8eb8677213142462ce90910e9d4ed62a592db26214ece3f98180a50b016c94253af8fe6419c83982e911294eb62ef86ce8feb0eec1eb42ef8fea0bba8e6c54b071e47342ce53ab85120a140299298a75308ac1148eb0a74b0f9c1f084e0a743014c02882fea5774aec4214d398cda34e28f4c6dd23d14e7e20884a890274bb4409539d8c6612a295fc39d257e1da29cdc39d003a4df4181805706014e660c39286a72f1e3436b5391805600740694f1b83b63c6a411c3b110461fc29c4c569076e066a9c0c39d0d92155c3b45375876e208a46bc3b711ad4d9e2aa847f0a5613a29b0c1e7009a0bfa276c67709d94d6e1118eaaa68715ec07a84410cee12bc252533d882e10ea99ac5e30bbe0c12992c41121b315c486c53218cca037c157531f8b7616cc384531989724c4e1fa90d2a61f179432d41e38262078c182530b9d0e1dca150c77705414c1e12c933ea5f307140e182aca5c722a497152f58ae61e1a977c39b1a8604d494352e1a6820edc2b492e083cf0bfc96381e68d630b4436086b10de547f63a391fc85430a8419552ed8cde19d42e252e9897215541fa84e0a5cf232c8fc873f075e05c483188cb11ae0c4c06f8839049a0ac2971c2af270208040184313876215a44508313033535a63a28d68a5bb0144029830498af0ac4155861123a518e61ce86bd18ad02c605886389c1b15741cd8e0ca5a7130429a4f8d873604c47c652cf894a128c22392eea1c30f0c87052cd8d863722960c6c30ab24b02943d2c7250e0bfa964c8bd0e9d39c62b483b720c6232c73852c785fe17b418152c38db21402960c13520d14afe18085e91b1d4af6122824b00ee437a95dc8cb11414ae602a919aa563462400a919aa55f41c444a52ab8aaa11da954c70125654a9630a8706a5431f8408b529d85a233328e6c7fb23994a360b787f8a517146427152898a5a147c271528183aa4d9293bc0c525ce00c2933c57b20f946be30291aea4cb206c1e852298cd648a2931d189002a45da930c4ab08651c9639284d30e51496e20884f8a4b301cc03b82aaa49315e483e415382a64c9291fc36f05ea0a1291ec7410f7203742bd860d1f9d48be20292d100aa0a0a878c39903be43c28a3c39903be451a915c78d07ad48a6338937ca4230e6436386530ec5480e71e86789cef1b6409d8e76a2d7181c8b5870687e30fc425451fb846608dc10e8fb0a3f319949a051f3871e41ca8efc4bf0dce1ac434e51dd8e661e72739c16909f939061cc8e40994b0edc2b48e732681201e760822b1d3517d640385f51949475e33b8f6f0c2a1a5a830c3b720c1475624d84fc9cb70e3c72d51d185a20ca28a5c0b7229513761c7854b09b947364648750a397368c92f51c5992608d465351b18d9a0c028d7c6070f0d46ae89491890511467636e862ea32710448c8c571093d42ce8598eaa9ae315c46b8518b8c2a01f410551858c5a44e43038780a307) (ReplayFast.packedGroup 6 0x844120929f1ef5011e398872f1fbe3feca8390050c564024a888f7b008e473c42c87bb10aa1f942eb950f03a2084c7db832702d63cf491a8f08aa1f4024a88950f1ef5544612083eeaa0f1cc421886891fe53c5e82584d51e2d43f67bb8f6b099e3dc275ad0fd20113a1e74393229d5b3ab42678eb4a21f153427050538ace161488788a0a07b14ac28e84e09eeb15ac9794f658a461652759d031207a133c8084ea7aa0e414a74bcf651d2e3acc10a8ea69ecb3dd411682211ec93dd67ba82171f65543e175816b1e1154362aa84e0aa1701dc10555098722531c1eb5507a092133c80e550582fe42e42c05125a24a2222a81c3970ec554063cc8764a9ff1534834457f8a9615fc85a8894a4974e2c32c874724951cae30d833d0e5553f616892b690270b5440954bb8d7a532aa5bc2bf157d44563c491149a0752dc2578d030c7a00d429f94b7297614e4564874103e22b2aa21c79728851e061e48780a9f719c42bb849ea9f3187c2194d038a7e14e456494b70a6e340a95ac64b256953de1be93eca3031cfc127918119a153d61c38180a437462c90d4f53825e3d4a9aac55926a90a060328280a3ef00e48fb545b8742516a8c6c72d2319343612d8d0c91cb0e6c472530781de4c1a823c66f208d53ce1ba80350c7a0d8c14447cd876e1f325d4c55f17511b8e97c86e2a6df15a49b7533b87624cea90ac3d92429331629e8cc4a4cb0e0493242db82ee0b6a97fc56525fe160aa78c38d0e9953be29e853f12c553b61c58182a9d7055c8f74bcf8aca159c5e754e986ba0cb2a73c70b0e6d53960ef82fea9c730fc9bd8c2ea4cb49940c1528f82364a3aa70c5270941537e2f58404a9bb15942b38aeca9b7424c32448b3875222caa6cc8890b09535e2b884f8a8eb148ca3a54d5803e005406947fd8ffa1612a69c6170b89357623a8d5ca9a3097431d54cf8a56147427254cd87160602a65c39d0ed14bfe97f8886a9931594991525f8786497a90dc32724364d32a63c36706ba0c02907d20f095152ae0e094aaa98b157c3b454c391de0ad447a54c187563372934c07d24d152fe2938531093d52f629e853b182552ee29e853f15a152e61b782d10d2d350e1cd8d42a5ab03540ef92d5274152de29f853b158d52d602a84e6a96709fc9b251c5a38a08cc11b8dc2a9630f9c2e085b70e0e13daa57c7070a0152b61c08182a95707141424c6f8a7614e46375497a92e2b52a54c53d0a722a22a53c13b09f94d1e31e8034a51f13049475239a4720502934d34724d24acaa52c53b0a722d828e8c15723a13af6a528233046a3af2a52ceaf046e3fd2a51c5df0bc60c02a50c13b09f131ce29e853918e53fe679a8ff9062a3eba5e0c53f0a7614e45e0523f873248faa4fc53b0a7229a28fdd37b15853ac61ce937d0ed11f2e2b287ca9d4b47ec752821f046a3a72752d1fb1d4a086c758549d8ab611da6d6c5ad1b593a8e75182131d25526ea4d8ad6a9270704a49549b957232b457047c78ace1f1c0cc46618b6216fc330528f85a64a3a9b8c56726e20662a4cc6cb06012f0e29e853f0a762f0aa4bcad705822b7aa4ac53d0a762da200bc017002a03da6b0c3991ac12f1629e853f0a722f12a49c1c304854e8e3f98cac80eb4e8c03a4d5d8bce357237cc3c50df250323fec7fd0335524678f8246a91f159c9b8819a9b8b0ea46e252538e860b449294c758256046c6d1460183c2177c3004c7198ea140c638548d823604ac454548b8bd20c12a44c15109f1521e03d807d23a1521659182b7161d520e29e90d0890712e493c848309f152061cd81731b0742346c1837aa8ff21ac2c2547d86ce1e1a8d8c1c1038e46c2a3dc07b00e605b28d8c5c30b6246c2a3cc5f307064202a3bc56707521092975c3a7062d25c64c389710c92267a5eacbd306762f521d6c3ad25d54dce2b383a926e551d629584a89bdf0c0c34892c71bdd51ce435850ea8e30dfc1c18b18a7d3008400a8138a22b14cc2bb93e90c9644529f4c83b27d20d743c1532798524c9c997517f866a45faa37c55710921d92a0ec39707ad465689c86052329386e1c787f320ce167470d80b7283951a6a3486d728de2ca2177c6a705dd51be1df941f05722c52a36ccd1211e33daa34d46917062cec0d4946d17020e5c1eb83bb035e2ca4573856902e22d2c1d88acd070e51bc5bf86dd26760a44317546f870e2ca40b88b4b059a0ec439f808316de4eec3f8906310720a4446b546d83522b9c2b4838916ee15c4a3683d706d60db41dd8b2919a2233c8338cf7191a2d940f88b6ea8db2b9c1ca8393159a2c549d7887d16de22f425c89aaa8d349bc1af8397072a0e4ca34546ba11e1d3aa34c3b917062e045668b1510fa22f473881a915cd4cde99b837aa8cf177484e4cc38ab2330aa32cf7d23fd517ea10945f0b89518e04090de864315642714105864204128c2c5e323095186013802101ed354683e8d510a69517e4d6802b01ed517624d84910865516e32986b90ec551660508242a69f15cc9a74105820a515e34c82dca8ab155c27054538a364692151c14b0545514636192b69a630e7c698544f82ca064aa26c525273d04ce2ac839f019604caa25c5551a2951261c39304a88f106c27e53c987824f22a22c8150cb54fd61cb83b927e9510e1cb8082a883037c9cf543f8ae226aaa1ec17303e1)))) (q (q (ReplayFast.packedGroup 6 0x13dc0e88a3f10b239146df87131069216601d87db03a2149c203852d0db213dc18a827910ba42f442c88bb230e36ca45dc3150fb600ec29384070a5a1b6427b81d10bc628fc6e788598e3220d61198c1a868f133c63c41d18bc61d1c3a281c10c3e171429384070a5a1b6427b892080771f6c2f183150e8e1d140e081d10c3e17144d6801d279e00ec42c8db280770b7c386803b068e1cbc41a832711d6216410e8d8c906b20d442cc23311d520d66e78dbf1a7a175c2678094868f0b7c386806510b2474c1848dd504660d1c41a809090b336ac10e88ea83a31f6c2f18315147e22ec01d92271c9239f48c3914f10b236ac3e981d09177101c3a285270e8614b46fc86071176364410e870a947f0c543a2874125b24a2436647db8bc61f6c42dc4af0dc11f6e2188cab0bc6101c18a85270a3e14b464b85d30fb632cc42d862d0c0e138465184f7196e133c3888c7890b7216c65d8cb690b732cc64b85e3080e1d1c3a285270a3e14b40e086d909c2328c27b84cf1502187c2e247db992e178c18a87450e824b64643928919461b343868fa28dc31d1c3a0865888ef0c54298851f08f20fbc23b45fd866228fa187c30f180d0cc60e085e318d90c563ed85fd0662380c18a823d1c161d1c3a086871c1e17a4685433184220c5411e86e10fb6070440485e90bda216c1988e270d0e38aa198ca450d0e0cc2522c03b1cb238ec65491ce90b7216c2fe8315047a07046ee8de9101217a48cc485b8bfa0c5411e87470e8a07041f085ef22b6202470986811c15205e3458e0a90131d1c3a283e329a51f6e344868b0bfa0c5411e87451c16394c34183e30bd24e4c72b46e18bfa0c5411e80a10e8e1d140e08ca719360f8c30b85c50bd21a1c65545fd842202842fe8315047a329c6498ca30e421b8444b91350bee1d1c3a08687195617a432c805f089a325c85188b08dc3467c74d85c700be325a2fec21110b617f480485f10dc117f603285fd062a08f46f4803b1012084404846418d02372a2fec5f700ca08448b643eb8c820faa02fc7470e821a2c3438c9f00be32aa248cdf50e363792198c489200d01a603184911c1612242458e5719fe17f48ec881700d20cc43ed4491a4ea442c2488e56947f40243078e57083e1a0c713431581420c541244491892233fa452c063242e34a2385c7450e861c1c1849162862b188c18a46098b26388a18ac1c10bc631b4304870b062a1d1c3a290090b8a22946ee803b04221d143a18a3f148a1cc470f4a3f9b2a38648b388170662334a452ccd5114a18ac108920d0e8628fc6a28ab10e3236726a2c5270a5a1b7427b8a98947f0dcc1b6832b0a4e14b427b8a3e914b08446d588a524ea39d266ac62b0e8a1d0c522c70502ae1c1a304c6090e1602840e08ca70bc631b464d8cd5191e180c03882110c0e32dc8f38a4499ab31b464d8c8f19aa32dc301807104221d143a18cbb243a1c1a65dc7311975335664d8c8f04224832636c7470e8a0f8c9bc4c5b80b63352385c0a104921c2c6db8d8d0422316c3028c6c98b736341088c5b18db49d46e54c5b842222963a387430cf20a3c0f5470b8e8e1d140e083e30c12370c2f193788c1302849ca431586e60db419480a10422149c29681c10492178c3858d450be218143048501062a32dc6ea8dab1ab6229470c43159d0a0db41b98329062a316c1bb836d055a3654709830f22a1316e1bb836d055a1d0c6a98d3b1b520c4462d866918d9354e522830f102e218c91d91511aa50c561bb836d055a0dcc1948d8d1a7a372c18a91509a8b07041b9836d0652028412485e30e161d1c3a290091a8a1712911c30f062a34f26a2c3e306e60db419482111a8a324c6c68db7244636ca6a2c5270a5a0f8c2808d451a7636ac1888a3e9a8b0f8c293852d0a0249146ad920d1a8949161868a3ea44700ec801470b8e8e1d1429387430c0e1c2c9c685c4a3331a1c6f65151852e316a38ac7150e42375287bc6811c5d1c5e38b87151b7d40263a3874503820f842f785c49fe71744267845307d537c63a3837706da1d0c6f886811b961a2c307867921c636ea6f8c3e30e8e14c43a283790a4e147c0e08ff3227617142f8860f20121a046f850098b9a1a0430e87171ce9401e3408e649fe717a42f68ff30bf21a1c6d24ff38d0e48dc73445cb8b9a172c6fa44b5896a4b42772c3972a013b3e256864319893ad6323864516d13a6e2e6919e973b1cbc8cc48a790421d9c9dc48758cd2337242fc38d0c8a33123ddc39d0aa24caa284c7f320ce21ac206c8c111290a3619d93b88483110487b420b84de08a40724095a4fe167c284808d8d56229c43a4047a2a2088410a8e9a80071cc40238003085e3ada001c73104163cf41208feb00c20a34772840b10be218443287df23521f4c04680950006001410880e7028a2e741478309269a3eda146c731008e10ac7f982411fd618ac5ce8fb71dc21a0c80342418842011a105c0470e62082c2108fea84171cc41058fb70e62491410e806502ca103478440478e623f7c7fd872f2012011c75b918710b21f4c01d81d11f6e02340308f3d041718ac19341d180c6488a023c72f0e6240247ef85d71ff63ad430384311fe6011c767845507d6213c42c91350f76074410584291fd5082e0208683200e43347db832700ee082c7708f3d051e3b94037828c83a3) (q (ReplayFast.packedGroup 6 0x329a01dc67d001700140058063007601042048e0a80830cc42188c9a8077018c00580050076382c002831506da0dcc6db8e070082181c305861f1c323654195871904420c3a020c0051b6e178c02083150e8e1d143a081c10b8a08cc4e38643095e26e201dc33100c6002c18a837706da013401d80691b410136198821d009a3682031c00b0d0e010600280411c1e17a442d4041862a1d1c3a281c107c60cc40b38de91ca60fbc2f48cdb101217140208da10be2183c72b829700c610262138ca680c7087403192ac82cf122418a837706da059c01d821f046e109c64741678382059c80385e9101237c20b3c897109607043408e650bd220246d48c8509163412026c31506ee0db401dd0e30fa1002e3a3874108ee01340028e0306621242002c005080e52fc01d80050016101c18a85310a4e12847708d99043636ea01dc03b0016001423b8407062a1d1c29887450a4e1d0c0e0840902ce178c30285c5003a49f4370867909423b8407a85a71b4a086c6e345a786da1d0c2298a7b20c2261a01dc03b0813101c00294be807700ec18a8ee11b22002c10d8db280770014203853129c1002e01d800b000a102201dc00b000a11dc3a387410bc600ec32c8dec881337843458de885031814a5f403b800a002c3448de08017001423b83db062a1d1c3a287410e86070401d80450016174c14085e30812114c60989b9136e305489b85c5109e17c430f86050c0e304433e863f1cea1b6c2d344098502178c005803b0216001423b83150382102494487450e821b3436a870d0e5e0b7c7118e351b761344282440982161d1c3a2851f0e8214b42748e3309aa172c3218c188503002c01d810b000a11dc18a851f0e8214b414085ed09d21a843428e3309aa1022350ce271cb2114c26a8c0c8503002c2e9803b008a001423b83db062a1d1c3a287410e8607041408e2708a6304c4dc89b7182a44dc31f85c5109e19f42f8884b1cae169c8ad860d1b42397436f911685031a1c005404da84a38aa005c03b0216001423b8407062a1d1c3a281c125120a042f6800b0d4213444de804c8d431d1c3a086591c7d0a0601d810b2512001423b840708660fac140406ba2b652fa01dc3150a3e14b401d92d909c201aa2e6c68b1ca5172e60989b9181a1714351861f182112463438e2680d701ac01d800508ee0fac715831525b238cc3a08e23099e102660c864318190fae3a38741284901ae18a803b25b2001423b87470e8201ac22981670bc61964140c5e3062a1d1c3a281c11cd20a042e2860b0c0a369493a8e64850326f42678e3e82cf0014203843280d70c5400284771372101c3a387450a4e14b40e084330bc6171430384f7181d00ee6928d17000a101c18a81c10076178c219403b880e1d1c3a285270a5a00ec27b8d350e3226fc60d804da9f2171201dd289080e1d1c3a285270a5a00ec27c83271a2601348668d2910c6227445c404d8e8e1d1430385c50e1626f439784cf1a6500ee4df85c50c0e10ca002c0050b9a17dc026800b0e1a00ec8958897226a17dc204403b809a17b43a2831525b217342fb8005080e1d1c293852d0382346c6d9803b09f23504037923b23ea26fc4308d910b8a46a430a9205062237e201dc03b02d2101c21c404d8b9a17dc002806b0076101c2e5804d092237d430e8897226a48ec6a0828109a6346c0b38438850337d4296851f09c20c541b283730872059c68d87171b6501362e6800500d60a042fb804d099e13446e78cb31a661c840b3912b1aae225c89a923a809b17342e5806b0a5a147c27085f7000a00ec203831506ca1d041b989bb183210e402687db02ce0c0c0f48c010bd20fac6e788cd1a650fae2fb83db0eb61c6c3508899112e42842d390bd07d634b23edc4070a4e14b442c45cd800a01ac01d8407062a149c28f852d1bd217342708e59099e10e43ed816710b313e460b47db9b8639641b283731a521c5e18182e91801173601d806b080e0c5496c800b0b9a10e2005c5ed147d001601d91c500d600ec18a80050bda4b6451f85cd0e2e002c11a8d168e2f0c5401d806b000a4b642f68a3f0e2e1732005c315007601ac026800525b217b451f929905be17348ac884f226a21543f29233001622c22e6c70d1bd234a426881691a9e49fc2cb8fa28a0b42a467c400580d600ec0028de91cb2370c38f85d71f4605ac6944005800a08d46e74005800a141403585f70e36087c6c884cf24fd141600281691a76088c69e4347899e052685587b4800b01ac296851f09c2001438d803b0e6e08d429384070a5a13dc1a38db2800b17dc18a8327000a48ec2824005862a185489683090a5a101c293806b064e13e436c871b09561d043a1885d10c242f48d490ed0b9a01bc38b84cf239e00140a44717846a36ca2e6c315064e141611a8d3c829331f42828c7b029214f4829406b862a01ac38b85cd1bca36fc11a8dbf0e3a39242fb92371132225c85e884b226a322c5028d2519461f6c6ce83272536352a3edcecb0fb520d63a087430f391c5e0358e491c8a17b451f872d1c9d07461888c0480d737942e681d100d6390a2e6c03b1c7501ae2e683151b7e1c5c11a8e9b112e44d441a8d9d1dc201aa41ac07111691f6e0b38d4a80d722c40358cfa8e27371c11c8caa83a300ec3408e3a80771f6c2f18407062a149c296803b0db2) (ReplayFast.packedGroup 6 0x22243f9906723e6167444a880b016e18f423d84810ac241f42b88a6d15021144266882688bb0f8c1f385630ace159422e8991013e268a22ec3e307ca12840cf938d1241114e03a8315071e152c1f183e507c224a428684530b3a1fdc3f987fb10d222244648585101614542b185670c7a117422a92ab0afe4b144c68491150115fe1f183e513322a64248c4a1033e4e32229c931016e01d42868315125215fc248807507c20c54494854b02f61d2422a8453111212042b0457f87c21d242d783e307ca1704891847b24e61b3431e8665202a202c46287c11fb21c7434644558b0a158c22a4531895e244a286c075062a141649484af122612461c7854b1d9e33dc32185151081122e351857e88ab0f8c1f385850ace29b4a44898688a7114c085917923e629a43fd88c9112a1a7c9d2445387c20f9c22988c710d6143c28184e314d1114e1c783e107ce2254962869f09d229a218ac4530b26163c18a445387c2405c6f08ddf09210fce1d583d080eb12ac22a807507e6153c494407582f61d242de85af003a00ac32c80d51226114c494856d07c212ac03a850508ae40746f6848a8a0b0f847698ccf091512462c6848b8b2241f222ac4ab07c2122c22a88890fe6419c248859d101602dc31e847b1225122e25583e107c610d42b1892102d24e32244d38d07c652c40af89a288ab24842a5858309560f841f18433086a16dc2d783e708aa12241f9851909ee122c25ac0a10c59122e37689408913122c1f183e7091229a453d85030ae6027c5384489891212461c787f320ce43742ce448b87c21204244c7ff09560f8c1f283e70ae2535c250813b01be06642b883e307ce11dea4488e288ab12ac1f0847712361154240c7f320ce34748f9447788ee0e3c3f99067081911de2558455919e0f941f391a527a6464a229c45508a61372234d0931015109e3f9906723e6135444a440787c20f9c2a6840709c6102634f810b1c11101e1f083e7221d0fce1f283e126fe11e431e83eb816e1372198c4cf09a2382218ac3e11bf637fc2c5907c85ef0f941f083e70aaa138495584790d3e18f405b91cc850313541f9420b8baa082a13cc6310c6a0ac2072c5a90b661972032c0650072039210fc4b925164bca0b3c6c929f901ae1c686450a7a1d3a034c71d1805018e38e8ec2807718c49f88658806f1544772400b8c26223a002c1c10e8a1d1c18a800507c217bc942900905be002c01b80631b7600ec713806922b643da034c3e10e8e14c41bc85270a3e366403484232276327c4188e3480d3366411a8e03241a1a0471a860d1c5d00ee01b803b0009018e00580371c4600148048dbb0e321c8471a86071c4d00de3a080050bde018c3a280370e1a1b3410f900908560fd403483eb05ed01a6002842b006e1c34035821f0e821d0c3ce8280806f001420f806902ce00dc035821f062a0014942806325b2002c80485ef00b609e487c430f8de213da13cc69f05be0d943a0874306e6131c36183f504f230846128c23297a15942c2888920ce22148688ba1035e302a13cc2390446321c64d8c8f0a0a185465b4167800a10b401b8315000a4a1416f85ef07c21d1c29883790a4e147c0e0816704f20cc4404913b194e36844188e5c84f310ac7054167862a0014616837706ca09e40b392d084f300dc10f8315000a4a1403192d920120b7c263842b1a52329c2828e5d0c2a368411088a4806f001403480370856370a034c42d000900de0028037083e36da01bc31500c64b640028d17192600dc10f85ef07c21d1c3a28065061e375413c87b510ca131c3e992d1090202442348d8d0e26456c034430f800a4024306864080d7087c18a8005250a018c96c9009096a131c36184b1085a10ac20f83eb061e101c6e38dc3192636dc03287b500d63752203c4c70afa0b7c2038409190e326c6558505196e183433d8cae88131d0411c8c231822190c2c98e6e880f34a46538e0b006e019467c850d1cba21ec30a87d319a63682187c005043e12c41f5842b20120bdc2c9828085ef371c6e1806b0e290a063908e5e843f0c5403192d91a4a00146df90090be210b4215841f194638ec7038037047245a20b3c46b08d20a22031c00500c6016c2f790f880d71834034c67b1b95018e18a8005250a0d941b992b680bf0e3c840880a80171a2c005404d843e08d46c640418d1e47b48b986aa8017002c002842f0082382c25590090bde0f843a387451b8601340358da0809b086c90692751cba183472b404188460012005c00b000a402434585fd1c1618143418e128017101c2558747000a0f843a285ef00d6001480485ef0016017c3418ca70c0a32ba005c689062a1a2c341804d1cca36a400583ef05ee0102026c00520120c543028e531b420fbc17b8cda808349d4671403ba0120cc4140400b843a36a2002c0050d12002a002c041000a0cc40268e52800b0014044800b095610d2002c00500760cc400584ab08ee1a241f58e0e807700ec0058005102d00ee01d804d8d16002a020c00b095611dc1f5403b80760f8c00584ab08ee0c543a383770e8a0db40e08e531bd20fbc2f48cdb1012171422a8da10c1e395c1568297164500ee1f1800b0e8e1d140e0803b008201346f48e570c1e17142f68e591c763fcc42a87e502d205ac6a78d291b860ba491a404d8d0a002a020c00b0d0a))) (q (ReplayFast.packedGroup 6 0x16f432c83e112c6255c321868c88ef06a40c68189133e123446e878d00ea24a404f8743098e0f3c25588e30a6224c42b38e4b08ee41f22f8c50f0b0a140c2b38998831b06244cf8665035206344a044d18352063603a892909561c3a0c5c613156d06260d78173133e062424685f120fa156403a89290e3a19942de84af117216bc32c84ab07c21e8c4d1890d0706062c2c790490e2a40742688a8f0aca33120c5c99f0312123438e85bd0b6e19e425781730be241f40c6818b0b5e196484545f180ea24a44cf8189091a1c7433285bd095e22e42d7865909560d941bb80050be21e8c73789a3050a163a4d1ca6129822ada2f8c8b9034e27d42f8858512e315942b389a28be3221c44488cb20ce25c49a085f1156d27d6002837706ca0a120c4c1af00ea24a404f874302e6267c2d785c107c227d4246907d0e3a15640c486cd1262406478b891a926324c4281891a93eb027c3bd871d0f4d272e1cb922a938f0f941f0855d01a211e225ac3e307c212d24b6c2c712d9267e1f183e1086a0f8c1f3816929ae2482387c8a519ba0edc471468d8cca3a9c822868d0eee1c3c07449878b7a16bc32c8075125226644c3899f131a190c281903e937b01d44dd8928896b12d421a497580ea24a41f183e712ea282c48284f9140204ec22844b58b6e16bc1f183e1096a10ca4ddc4ad122526e61c18cf68bab12ac4db409f9372027c1df941d1375027e04f84910baa29624ddc581127126e62c087910f12298424882c7138d256e29f853912b526de2bb83e3004a0f94015913d093d26b6434888c8ecf1d9c1e84961a74622224a2c3a1217d24162b983e307ce055c680489782ea225a466c96105ee2aaa45dc3cb056522c64588944917314f429d8a74916b05cc2ae907c91630bdc4cf48a58a7e14ec4ab489d8dba03a244cc6bd0f2e30a244bc74324cd0c86094832090c70f8c1f387da89d304bc274485ba776216697e84da909f1d0c8e3484b825234c2418d071274d0c861f083e70641206e1d18192902f0e4498a48098d7a1ff61ce830289d30f841f386c90aae13a23fbcf67043a3a623edc57529111ed627386cf0eb70f841f3855709c51c763a081730abe41f238bc81b03011c560c48f1c8e27405c22c8ed68e170b44370c3b906511b7e0ea83048333037c0cc46ab876a4bfa350ca8905ee256a345c3ab0f951a1e09d867b8db213f22c0c581121a0bdc0d788dc8c830e441df83d68bab0b1c4df458192420f8ca758905013e17542c089408bab01d449445818aca14f404f8383079e0bdc3a480750b02434434f85d52772210c46593230db218d63d187348bab0ce424888ea8b030f8ca75809f117a23243e285d50c6a0ce42c084911395160646585650b0118d6465906307c653ac04f895514a2159499181a50db225fc27e813b0b0d17569dc83d10756294210fc57d07c6298410f8a890a062aac54e8491013e53ac4e38a4b067217544b181270c6a1e8c784463587c6140c5558a9d29d6292c24889c706720f8426884d31fba3f7c39684888bab140c5558a9d013e2adc2b283e329d6292c24889c706720e049dc88431196160699186d90911087e1f0821f155613563618cf489971b64a64421f87c60f8454e8cc3025e087c0a8815712c604ec4cf8a4b0702161c832828c88ef155c48d890d0a6e01d423b80bf125223cc2c088871196132c00e855b0056157c06a83970f1a1d644a08cd1211623e2265c88720c614641f183e70352238c2658905075e066ca50892089970ee4a0f4477803a156c015855f01aa14dc1f08ed108ee3b6c26a91250a6e01d4265447788ee0f8400e855b0056157c06a8ed119ae05bc29b80750eba3b642278827110e132e2c0892888ef0f8400e855b0056157c06a8ed10a6e01d42658ec908ee541454944778a3211da2a9c797283901d6259856d0baa16542a9855100ea24e2309c2f712d101d603a88dc8bab12cc1f183e1086a17542db85af0c261e5425a461389660f8c2db83e1086a17542d781b1096a1cc4244895f05ee2a72304c025003a45d400445fd8aa215bc3c585948be329ec32489f48bab0f8c1f085d3896610ca2e5d0071ca5169e36a873a8b1f190c32289d88b1b15ac27c458b91ba15fe17b89388a2b0eec8a1450d87764262150c3c505411416a3988c6899b1aec1f083e728a912261f183e724f512062b8847787c60f9c0b284f8813f15dc04f446987ce15941d88585110e232c3b8895f0db2468a228c567075e1ff2213c46923e5101e168839926350cc6a6d8cac862b06f40df835a85ef0bdc4948075880e0c5403a842708a20cc448d44518b1e164481a4427862a01d4213833108a211dc2b6907c88ef38842c98e4a88a3182472744279236101e20382f71251027e1f183e7013d0bde18a80750a96114421384770a1e161419885630ace120425782f689030f8c1f3898d29122a0223bc451084e0f8444487f320ce167440580b70c7a349a228c31508a222243f990670b3a1164405445180ea152c2c285630ace114222ac489153d11461f183e708ee2482213c0750a96115418a83e11112109c2408a68862b01d418a850508a112461f183e108bb18ac229c0a1087111462298075062a0f8c1f083e7202e11442198731234a2a4a228c07507c2377c6f08453062a152c0bd816f0e921cf422e8585110e) (q (ReplayFast.packedGroup 6 0x330c38e94a9005e1612266c07512520fcc1f383e307ca15cc27c813b0b0e418c4438801105e13dc36c89050ace1d0c1f084e9099a330c38e88b5295226f42c244e980ea24a41f983e707c60f942b984f90276161c83188870ace027c29f8585095612d2266c3f312a221fc4aa449186fa0ccc45344898956128a1f2c48908d20f9425784b488d301d449483e107ce11a2244c07512520fcc4a0847f12e212442558585110e232ca6486d909122482248c4b507cb01d449483f308fe25c40c483e307c212443f8888707ca14fc1c081830b0a02dc255927313750f9603a892907ca14e448d858107c20f9c9aa84cc87cb12444438075125211fc4b8818907ca16142559193124112461f183f300ea24a44a088cb29921b6483184910b0e04ec27e892089a31af49b2449187e611fc248896c899b13344b144a9895651fa23fc863124111b61c0828c87e700744864273a0c6232c2c38687264505262b7877e805f06241f183e509564642015c38107e500960c483e307ca11b200ec189003a00944a0802b034e162a012c07512520094489853b003a16bc0a481890aca161444388cb19a2441447c402b8af6123a012c01d034e23740ba82f712721d042ad9248803b238c0a4807512520f941f0801d0056340c46e82f71272195ca4e84d1095625041db802480570074471814900ea24a41f283e102e6157406889c7109e11fc25589410cae0edc49c853d004b1f3443a88f8803b007403a8929122614ec4dd88e302920094015827301ee00bc254401d80ea24a4489853b1376238c0a48025003a00ac06a827301ee13a4254c7cd128109ce03a8929122614ec4dd814903120f8c1f290d5095223e42bb83b304e516be03a892903120f8c2558f97137511b62bb84a8805f06240a4850d04a643541dd8173072616dc01780250b821d0c4db85771ede0dec83e871d28ca0b7423686e523a511b62de85af08da19622e5c3b92565163e2b28cd0876b0ed443a457f877e272a298d057052e3f4a293c50326f5123e3c68f8088b31e5c37544558a7a53c2118d0b3042e08c47e64149829223cc16188ea88a73d8c113822b04263ec21f8c5af0b820f843da425f9502140c54c4149835e05220c5c3b5230105260c5825f00ea24a41df83a5029212ac68188f904e721d44a0425f804a4e44004818b0352097c1eb83970b15097e01585bd04be0524255852700ea24a41ea837b059609cc45881710ace15fc4a6894912c6093c1c6853d07661cf41ad94d884e701d4494878d11e62374a6e88e3128223e41c5816f076646020c5c14900ea24a40d7818b04e61e343cb81a907e212bc45243f1895624a41f885850be211521f8c8890fe623cc46e8cad0a6109ce2298149031606bc03a892909221e74255818907ca15dc25783f11172163c13980f5111216142b388b084e7419c1398938831700941dd81af272200240a484ab0a4e01d449481890fea0d841cb81a905624ccc247907d0a6e22c40c585671cce4392229c3e307c2114a0a4c18907c205241f181af272249ca139c74f10160e344a441498b7a16bc00e802b137a19740a480d704e619fc0c48ed504e206241f09013003a00ac4ec845901ae3b52139d03703121a0481d41498b7a16bc32e89bd07c60f8421a8bf7012612d438682730b1e172c80f901120621ccc39885db1d6605240744273937a12d41f083e3086a2fdc04985bd0b5e19743cb801d07c200ac997904101b61c4c1398ed68b9716f42d7865d0b1e4102293c18907c652fc25787410b7a16bc32d85270312163c2e5476d800a35cc6b384cf1b01149e3a085bd0b5e196c00283650a4e1d0c1b9807507c60f9c446879d0e661cc43158d8f09ee12bc2c7876d1af522360c48e790cfe39ba3e0c7bd0e9d09ce13989d889930ddc264477b86ca0ddc00282828ef33d6410e8e8c8edb26fc51281cb13c511a629d853908d2229238ac39124dd1c3e1378ecc8d4315943b6468d89561994a6046138762337222ac56308a91826a3593408b1f163c4f6864714e915861df941e89d3094c1e485bd0b5e0e4c14489cb0cb113463c6847089930014142448d876e4bfa23bc10b016e05fa234d35514d106361ce9328831319942de85b700ea267c2558189031a11dc33c848d08d21d0403a8929036e05d46f1907d0a6e243426483ab074e2942264ccdd128111a62558929031612bc0db88a50afe11a46f1895488ef063433b890d057e23e2227c38b04e2060a0c6c18d095e267a0c6c189133e12ac03a89290cca22940c6844f091a11dc2bf84550b0a221c44488cb0fe613241a683870ee628cc2748a8e88ab01d449485650ace2a3c266845489930604085875b123511de2278189133e19942688968889f113c3c683bf00ea24a40c68189114a267c25585af0352123433b8975283e1de49a4855705722772227c189031a1a8403a8929114a267c25583e307ce113c28c857f12be1f6c27c8157116204ec2288954889f027c2d785c107c20f9c27193a5025e1b3a0c6c18900ea24a4452899f095616f42d785c107c2131c0c6809f08ee19642b086cd119a225c28189870be205c42b38889111a1f0430982f714ea1a343048e4d2032412c22784c9103d18263a1877b0c1241f2309c0751252267c2558189114a027c2638561112e17c444687c1119a140c2d785c10d9a) (ReplayFast.packedGroup 6 0x47c94985e91ad2423442790d500fa1432020c253023e0e441dd80411b4e53cc1bd4041823e0eec70b825307220f5c16f83cf00a2176c091905f295607840ea82f305fa097c1bd8035039e017492c82450b02132489c870d0e620594020846b012a1a246dc409583a232c464c8c89012a32d20e8c23306962fe441b40418a5e14a427b8347008236f46a481d11c8d01060208e7b1b9a35540e8c23303a1010601a85d1008237644e78f90808301042678df71b6234fc04ac5ff0d1e0c4446e4041812a01046ac43479962328464c8c95196a175c1a344c98776094c091905f0722047c179837b039e160492c84c9190210e22c0c07f010a0aaa264c2530246417c1c883bb023e0bcc1bd81cf24b210ea122c3bb04a6048c82f8391023e0bcc1bd8179030e4b52091c11f0c7a00d441e83bb030e094c09185a90caa46dc1558245003e474a122c1230bba05ac67641ad835a091411a82331d2909160d68f73046e3a320d6c2272751048e1dd811f0c7a00d483a8391211a0144409411f87760e441eb83730e821d141bb8747000a0c0417f811f09920a0c2f281230d9a3574399865908de4f2a091c39106e6001417f83bb06ee047c141818727420c0426485e502161a7c1eb87470e8a1d043a186c309be048c2ed85810f3a06b42c98131048a38244cd9061156509164a1906112c904c623482cf0c0a10ca08fc1b507220dcc00282ff06021d1c1bb87450e821d0c1dd83d7023e11fc15882ab0b021b043ce411f86e60e4400283010d3e0bfc3a387410e860eec1eb879d23ba4c3c360826f048a26ec098811f137a070c4d149bd86ee26f43ad82aa937b1d1c3a283770b021d6c1584245800a1d1c3a2824527f207ec23449bb82161d044dd816b238926ee5fd8e09172d26de12289a388a6269200fc01f002a03524cfc5710822023a3ecc7d90335266611d912c932304bca7f498d8cae34424c3c73d0a86207a4bfc25b256925d62af8119032525c686c84a302761994652496d8bbe430a4b4c67721a9258e266878292bf1bf437b846892b7157c32b80d11a29255e32b8d088f7b159429c87bd1919255620894d692a31bb4356827d128101d612982ab211601d4141494d84a60314077933e8e2f0e0438b802a929326b422d49418ae61dfa448c55f265e30a43778890927312cc918485990b20602498c4b30bf924a63c5839d0ec924862b785510f0613343c2485b8a8a044c42d427d8ce219ac234427784ee09f41bd491b8c0e1a6423449138aee4472486c09d013200c2482d119234900760558051003917162d982d10b6a16a42e24853860a30b49b346ef874250b4a2d90bf0c9a11a2266c60d217e18c4266430b8dde214a167c6310c1e11a207ec0fd06160b3c3f4814491f314e42c144eba3e613ac2ce48f38fe222f4475447987f2033423c48eb8b3a202c05b863d0a41238e2b582fa8e131a44396870891bb476c641411d80aa357420285eb0ed1007600e811c9027007440948cd803a358245cc01d1d6122d600e8e6a9163007463a48a9803a5232453c01d1b05229600e9480912f0074a37488d803a37aa43fc01d222921d600e941a9077007441d4863803a4b8a358c01d0d61213e00e92ec9093007469c46af803a1aba400c01d24511f0600e92ce88cb007423247b5803a472a3d7c01d24ed1d6e00e88a88e3b00746d14713803a35fa37fc01d1ae91bce00e8d9a8dc7007471c4687803a1bfa2f8c01d1af1176e00e86e2869300741a441cf803a073a2eac01d2725171600e86f28b8300745d442c9803a0b220acc01d02b116f600e90da8b6f00749be45af803a4c022c5c01d22e1160600e915a8a23007442444e9803a1442266c01d0f5d11a600e85c480630074018406180c203ec91c8468896b15cc376877e87cf488c1f38d8c891300146ea8d8505ce39f2240c53d0aca1f0223fc051223511a601c91f087e7164c71943f18bf2490a1f3c3111a750f9639993ac87c700141f18d631b020ba468743e3a2820b9c1758d16847f182c11f912c87c3089c1098d8c864308ac1098da084df001413783211af509be137826d19bd0c861388cc686331d143a1918285ef00741448285015643a212fc01d0782094c168883d1c2e05e4a7993a10062521c9e8421f877e4bd20c4c41b2289027e1b7836105fd01d600e85e9272500be00e81cf00110076017847f003a2642012c1272635007600e807512520f9423f83f30752159c2ea850f110e418c0ce80df004a0f92017c3e50ae6241400e80751252027c23f83f307c60f9c27b84f90db204ec0c4821f005e26644bf84b5074e0cec255850f110e224c41687c506320d3c1e8402f803a01d4494802f07e5087e1f2874300ea24a4a4f88b512b506261f383e307ca15cc27c813b003a01d4494847f07e60f84661848109c61d6c29b88b1005f0ea4a47401d80ea24a41f2809f08fe0f8c1f083e7003a26642818991131a15cc66184f9116205943ad401d80ea24a41f2809f005e097c00e832112bd007603a892907ca027c017825f0ace0fcc1d4818907c614fc17b801d021616243f887f320c622240ce858501be122200ec07512520f9404f801d07e21d6c10f402f80ea24a42b383e5013e0fcc1f183e70ae613e409d858720c6221c266802f096a12ac2c2846929de3d4c4ad402f87ca15cc03a892907c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c47d8901125a098c4774037806e09b41dc81af11f6240413683a5126a23bca2180e9122d00de13683bb11e900b6016893504da0efc49e826d077623d401b818b04da0eec1de81c301b64d04a10827185320a5c77140db806e23ec39e826d07722404467817104da0e94166943111dd00de01b802d04da0eec1dc83bf077a25dc4d0897b0aca25cc4d0896f0b7e16e42d8865b0cf2036c33486451cc1062e1e9826c81b70b341c6818a806f00dc2458924805b1a7c01b87971852006c014826d06ba1d942ad80db005a510c09c83bb07720efc1de83a511de09c45178a4d1342285453b896515160e141668171049e413405f81130fe2330441c4271805a006c09c88fb0e7e0e141388983131225ec4b98943209a0b34127928c84e30e1439f817104e225645038a3914ca093c3fc427182e20e1439f81c104e227f451a8953049e413405f81130fe20b84763427182e20e1439f81c1059a03a44a58a032776044c05f87f127b23b1a074c2cd02e20e1439f824f10721fc49dd88d8806f1a7c13683bb07720efc1d281c3038203a401b827113e227444f489d5139a27942b2917f28b22692138c0e90b8609b41df83b90b721c1c1dd82710572283a138c3bd077e0ee41dd869f006e09c4190836585722852190c321068f0ae44fe43218aca070436e8321066e37441314321857227da131c6dd070a0cdc99d82631ef109c65528993148228341388a2681d309b41dd83b9077e0ef41a380e90cc20c84074863d077e0ee41de838d07c60f941b286a5145e15a484f88cf20ce1d3c405853d129e06cc2e843658b020f5451440e98b860efc1dc85b90e0e0eec1de83e7071a0f8c1f2864502e203a41b28a29155a283c166856903150f9e15c8a1087cb290c3528a1687c72654352897687ab0db41b586a503e22a521b2c6a5145e1b7450b432195662a9c515899b148e2844138c38502e215a4137c24f267509b61368271035e16c43a085bf003600a4069865b04dd09c613885b10b8609b43a083210d9e16fc1a38e7f06ca196c734868907e50d9613885b10b8609b43a083210d9e0d1c3a1879d1cfd0cae0e181c11b5e084c6c4432184e2122c13683650e821d0c2df85b107ae196c190804d27f20f544e289c91382159432285cd10bd0c863a081c30b86071c1f287310c560cac19082c3135e26cc1f1848902ca0f9a190c1c3038227444d289d5066a0f846b1427184da0d940e381c104e20c841eb873306010c8613683650e82071c0e082ff025e46c2138c26d009a4fe4473404d8386070402683211aed09b60e281c704da0e5c2e7426d84da17fc13889eb0c86275c4f58395128e0e444e88363275e276c0f889de87ab070c0e089b684e317fc1ea839504da1b840e082710e1d1b8600d802901a517fe0e281c70b9f17fc1bd45818b022a9c51586a7150916062e78a1f0d4628a2136c03504da4232264c4c90fed09b61c8826d07aa23ec37081c111de05a40e5858112020cd47bd46e184da07040e185bf0b62196c74b45cf8d4a1aa4541426d91ce0e541c885b10b860f54136868f0d9d09b646c868f126a070447785cf239a09b47d3468f8c564fe22ffc01b004600a40b980d3001117d60e281c7072652ac9a3837a8ba32a8451386a51545173e49689350d4a23ea264c22904263aa2243c487241d122e0da84c9126a24242e788fb0712070c0e381c10362236416282c7057e23bc47388f51c36524c4228169274e40bc24545cf8356237a2c0c1c3038e1b82264c7950aa224e2245c333120111be0ab885088d71aec834443785ca20cc7c5434b8f4a42fa1a3c9e913a21a944f5431b8e6218b2188c7011edd0bf61ae832885e71bf44a040758782094c1588173073e0dec16b82d900ea0314065803084ff026c0eb8242839f1b24948411f83ee21da04acb7f17061b745a540519d6a2c3c3218b1880830144a79811f0776385c129839106e24e842ed83d700820c0c17f81d51d22073c92c85810382097c8c685f5258e091433b809483a3140c2454095a31a19940b985290a5e05d404a81d1183d0916294852f09ed07468c685290a5e05d40e884f71795074633285290a5e32949e3813b0a02307435a884e812b2e8c5c58ca5027614045cf4051823e0eec1298391211a41d4028809503a1048e1c785671d9d02561dd839107ae0104028827f060a1d4c1298d690bca047c83a80950afa048c1228e170bb6033c8a382f30d9a032c28681ed0d3e18f4165883d0cb21e7431980f51786037c05b8f6f271e1b6498f813b232612ac3e38aeb0e96473445e88c517262e444168869063642dc23042f38bca0eec1c883d70ea61ccc32c8ced0b6652e2122c0ab04fe0c142f2875304a618c42e7947b114d048e15885d505550256028804107760e441eb8095024609fc794412387760e4404a8051023e20f483a825320be1b9491f876900a6227c2af8122812b01441dd811f20ea0e448468253012a074682f81e100a6204a091d177003e315a04ac0510776094c1c8811f0082385c13f83050bca025406480cf08ea11bc32788a70bb61c4c92c85810c0a10da04ac04100a209fc18285e50d3e18f405b83bb023e094c70b86590c62176c06581b5170247345664051823e20f41dd907504a60e4483f828303be014445a80ef18ad017632b879c80a30e4412982830776) (ReplayFast.packedGroup 6 0x11a2492c5510ed1248629e92db20d5215e1dc885726ae07dc1b786d927de0ab248dc50f0b0a15942b38bf30a062fc21f0c3bf072e156c1f04917922e3abc10b8f70922f08541108e92921b1e3c0a449098cfe5302457c56d09623e4a43cc50b10f222ba482c631273924062f288758c6611a2011c02310e90f8601183e088eb008c23a448f8046123a2d8c0230b6116e601185b8803b008c00e48fb80462432167c023059d09f6011827c91eb008c4af4131804604c2266c02309991bbe01186ee9123008c44848ef80462542014c023005101d601180748b8b008c2e2425f8046097a17bc02305ed002e011800a9027008c40948e7804631b245cc0231171237e0118d509163008c45848a9804622a244bc023112d2236011888c90ff008c43f45f5804617d241dc02310751a3e011868e909f008c427484980462122357c0230d5d200601188008cc3008c3304465804611923dac0230f691bce01186f28eb7008c3ad471d80461c72371c0230dc51a1e01186868dcb008c372434980460d222e0c0230b81056601181588b7b008c2de45b7804616da2d7c0230b5d223e011888e8a23008c28844e9804613a2234c02308d100c60118030893b008c318860d093a3542016c21b044e3a2a011c02d04c2008a46ec53b08a123661b585290f092316321805e808f011c7db8f7b042e3ada45bc2151f9908667ff8fb704323dea118c23121663da41128fa091570e6492948a782764b0a44ec4b90ae20c3e20d830e90eb1e5c1cb883a8eff156c3b44323a6064d343bf431d86460c741bd47a981f6019c3d4486980ce02948df45d98ea604da24cc2d72695082607d87e50411083e04284988073176401c91f705ce08b410746e98dd20b64196424189760902431c625277920f60b98573097247ac661483787465312419c3ab0aca5012418c157082247ba40dc5730dda1e241e487828ff3044c38b47678ae61d9a3fbc4ab26491ebe44388bd0f5d1f063ff906320ce221c3d7d4390d1216123bcd0670d1250e22dfc53b15f214e457d8d03109616fa367c37d0d9d1ac61e086b084ef001413b44798aba11e23b6c17521e50a0602282808ecf055ca0c41e5800a079224cc005093109be2a6826e8e97153449c41c7838e246a235c55708d51ca61dc887682cf0e740b347138bbe2e721bbc36906ed0c2e3c7830a8e1f193c69546f381961eba372c7411f9d1b862b893fa8d9f0ccc9c346bb87364e62358d2f910c51a3e1e086b08cc315c43e046018792475a2ffc367297117d61e288748ba3177495e401b80364e6a01fc03f19c9173e2ee86008b870e8491e437786ee1bca2dfc2c515dd16e62b9910d12fe257a2d8c57312be1e0a247c57308eb0e5c1df83e088ab12e44aa43e18f1a258c247432b8e8250f214ac789010509c635d812919e507ae1df87910565071625e84e2838741ec61684d483831d9c2c1408b85ae052c81740298f162482011c02d0b7e16e40e181c5038e00a40458393295618f401a81eb0382013433c83d311ea008c1388ee9052a3f420e0c1af038107ae0e281c70e860efc1bd41c1926a07140e08393050602dca55863d09ba2362045c02912120afc47a404d8e8250aa014c5c312120a3c01685bf0b62070c0e281c10a1a00a41c985150a5a1d0428f89f505061964226847509360cac0458455009a1ccc39883e10eda13848d28a7c8117070c0e085cf03d6357c0458d908b9f35ac0458ddc8657070c1958daf03d6387a2e6c3c906f5170e16381c30382516447342139156235a0d0c54924c903de3bc821304523a72014c3bb0be9008e0118029034203da2c0c54502260d0438b45319112269a245c411120912261c08549030111561c98211038614341dd94ab0bea497402643f387960f9e376815121760f968ea8d4687c737042c342638d3e098a1eac30108120bfa1dec10b27650d961c18d210e990d1e422828c866b14f4190c383068220c442642e18ace0a4a15ad2af07a10a5e46b932126810a4e28188f884df15ac2ca426d8a7a160a131c10b29fd07be2b2877283971d0c0f8418b8abe206a074c3d1116e1ca206dd2bb005500b60168909058a23ba01bc38d1d9d00b60e381c104da0d7401682ff006e09b41dd94c311cd00de0b59492805b09b41dd83b901b6062c06d826d07760efc016829713e100b62d885c3006e1d2407486cf04da0efc1dc85b90e0e036c01683bb077a07040f789cd13ee283c4d481cb0dba3e920f7c5b10b861d2436781ef12d626944e189af02e215a41c6826e83df070c0f78fd3056a1b744f440e9806e1cf4016826d07760efc1de83a50916098c07489f113a225bc4e689e507120b340b885690a7a1d3445e88cb10720a4c3b940e981b609b41dd83bf01d20a5e50a82b5139103a601b838d04c6122c06d802d04da0eec07489f71352283416681cb066a426c22a40e9856a098c06d826d077a25ac07489ae84c7036c13683bb0772062e4ea89fd056a26ca06dc26d07760ee406d834713a9036e01b8749005a09b41dd83b9077e16fc2dc85b10b8619e434787070d9e036c2df85b10e92196c0c589cd141e191444e418b838614c436e82b913d103a601b817104da15a439e83a5059a50c44678cd0806f09b41de88df04da0eec1df803701b70d944f8403784da15a40b883b9077e16e42e181c1006e)) (q (ReplayFast.packedGroup 6 0x20521a8c3d907ba14ec2568949134d0cae1d1911f0e8215640b984b91296227493c938b0dce21d20e5c1c1123e072c0d2936d11c1072e48f81a519860ff42ac81291c02238422a813b02aa05340ab8031127e12e4094855902e61d0c2b98535015e062c5398a49095a23720e0c1af06aa242c2b3873d0a7a05c41ee83df104e1eba0d3c503132d04d654b850314fd045646d811510de04d429e873f13520d5209ac135022a21bc46d873f035e069452b8981135214e49b68a54826b21bc08a88db034a072c48f81350252246209ac919026a4db44ce4135923215940b98741026a11ac0d381c10a7624d42b281c10a7612e4493837d274e50fc42141a78e821cfc0b9832b135214ec48c8135124e0d040d3432b9316265c09a834112f1072e2b2873f0a720d44470411590de136408a892e834f07c45374115822a14e448c81150a76244448f88db022a13640d3832b03951f8e3a0883d0252062a0e5c5390a7605cc55a8a7303962a1a08ac8db035e045448541358abe12e4364813509c9045648f88db11ee24fc08a81c10ace0d5208ac33b05be236c0d281270fca0044006800707be0f740b885670752523c93681450fd21f8c08a8d2291ef247c47b81c10ace23840d288da82b3056493c48f786760d0c1a08a19136228c4380815726ae0afc4b2426d8abe07ca0d3c91f127e21bc136874310de1d240b981a7121623dc0f887e7122124d60f88984924f28840f88a1c91e31e9c3c1486f807e249a26cc8db007e268c49f84d910de23c454881eb14b523c639e853d11e2295c4d4898691e307ac485486f953607ac52f44d989b22a6c3768f6f057e284a26cc03f124e13643f3c4ad0fcd136648f89110a7a1d0c0b982c511e234c408584d9287218f4068855d1a2913661ec83df118621bc26c893493530f7c1ee81710ace49b24d1c9a30f1224fa4d2c2c513e5268e49f8c29265e1794477891e84db159c13649a187060a324cdc3cb2175265629c853b14cd0d560d288e084db05c41ee83df0e7a14f440f888904d90d461ef83dd02e249b20e0c3df07ba160c0e0888706a60d4441341c187be0f740e0835506ae49b24c9c55708e926462bb83e083e715dc23a411d8746157c08e818b00b207cc20285e7106d26262179022834f069c4704987834e263a4bed1f30a9649324b8c1a91309098e83387f323e6098c44a496b8ad647024b3c2d11ced138e2209279097205e40bb84e302aa107497944e38b7a00c420084e292cb27fc504929d13f12576364889e926b07c448c49318f2a11c247bc92f123225dc49b48f3a3c205123f3c3d907ba1f9a43cc36b06c600a242dc3c90051210637a897c8fcf0e0c2a387e6903b0ff49c1415987b20f6c208844912c6402c1fe8158900b1a9c42d47e78c86210467b47e5a53a25f21f5c3f5126a1a7c6be903d0c7a0fac89147e1867651e22d0c4110fb500fe01f81ab11c100fe01f8931127e247c25985a08d1332b44f045a59fe2178421d45a382e20f7c1ee8517100a066a2d0c569076e166e4b780df033a18bc40186d911a647e425984110b2348948c9456387064e9a01fc03f126e26240d885630b22166c3c788db0a961684497459b8dae0afc47b4591927e00fc49b8563131215f44b583830e7a05c41ef83dd103e168c43c859a8ac715a449f89890752158c2c889390a36247c2c9c6ed234916462c8892f28f20cec36b82bf14123d7c4ff45918e9624622b1c78f13120ea42b1891f123224bc15f947911ee0cec18889028ac7164c2c88563123e12e420891a509464bcc223816511ea13942f593828b471cf40b883df07ba209c40f88bd119e434438888a08b430e0c39e817107be0f744138843117a4e9c38f90d08b370ea42d285a1119e1ffc42288a10336484c9d344a3a3261ddc8d242658276496a128c70109f900fe49b896507b20f6c01f854d0ada247c2088e0725e63814805927902aa05341fe8449006100fe128803f04ca06d452b4265882212cc1ed9027036a297452a878f04ca298a01fc4b307b20f6c48c93af123e1044805902704ca128c06f803f19ce35c479f8777155e53ac9388a4f1fc60c347dd403f87b60f6480583a9001a166c09d8169032e3ae43ff90630fe623cc2ce92d1007e3e0a251c4110916267c86c84a325a2055c0b28777231a0c14518426582e20f7c1ee856912e2261c06f87ff11ad09464c489771232153434485630ad209440d883d907b6259c4ae89910e8612e4702900b09ee14d41fd844711e909464c4897704a21a7c48f84b929fe059492d425187520e0c39e81710b4a0044007800d000e168c44a8e09056a22f446388c906760d0483187c3022e16743f087e50fce20740a2883f032e09941488250932310444ae4689931212cc39e817107b20f7c1ee896b104a264446383f528721a24807499187061cf41ef83dd104a231c868884d0d3e33dc5358991143926260da890a9307190c405497b8822409a4bbc3d907be1a8c2a1913f0be525ce06f896f882225c22b7c56f0f1e16524b5c9370a9625960d888da92c715d4979495f8d3e53c213ac27501ad25667ff8ec104423f324a9c3c103ee0ab41b78e7692a3418c46582128ffb0b443fe494f83aa44424a5c4b92349251e1ee83df103d250e2589078927b0e3c66249358aaa382444a810b118e452c8dd492d8c96) (q (ReplayFast.packedGroup 6 0xf741ef816f0a2e1fec0c189471112161422b8910801b001c4378567001e040c29f816f07be0f7455a873d071e252428b8825128e042c3fd88c71112060c44a874f0b0a02dc86e869f118218f42558a7921ae2a32003c91f022a12e42ab8007001a15cc008938b022e1d94359813512820bcc3724135899a0b3c27b41178ae60d741b187850c6e16c2008c5730972155c3a08761217e1b141ae83630b6205743c2400d822a001c4408557123e21bc2b3800f020628c40068aaf0022042c7008a79022e4d2485f8a6307420d0446c89f2822f21bc31e83508023040c007888114620e1c2ab886f0a7e05bc1ec83df07ba06043f887f3104e21141ab8dfd1a6e4fb426f93e114c5003600781152886020c53183a11349001e14e846b0752247c08a81350996001c831884327da0a343b3800c800f21bc2b381030a7e132c00385850956247c2b983a9022a12e42ab8587033a04ec06f91c10eee1bdc380811700224fb208bc4b90aae040c437853f001a11b4008c8450fe6060408584e50d8a1982006c557039e2862003c3a9022a131c081886f0a7e00440068007110e222444990630fe61f142c3818127da0a34479811689971e24497446b923e04542ab829d091e242a14ec00f127d04d62ab800f02060e041c381350f1a073c51841358aae073c50d4115820604540ca817b007e06dc007878d127d045643781030a7e045472689a8822b247c4378567022a0a7409a800f12f207ac49f429d832a040c0bd803f0f61069e3d987dc826b040c437853f02de251c4448585001e298c4b287e4822b0f6c08a8e1c81cf1af43fe400f820621bc0b78011001e00341ef83dd0e7e4e1448988cf0ffe260433e8135034e11ac9a083b711ae4e24450813b0db2132c54b906b147a05141dc8167065a1fac51182cb0fbe0e1c41f829d01cd132e1ef83dd10de040c9c288cf08d6228436c87ff271204ec9a085650a7e22242c288d701be1994265446b930206a447041a79302069c0d48710834f19f44378565020614fc1ef83dd270a22242c284ab0e7e05bc9368825118e1ffc467934111ae4e24450866501be04ec36c846b1536069c54b4711826a21bc2b281030a7e0f7c1ee9385111216140b7873f104a231c48987fb133a0e3c4a4859d112a4374085869f19e626120d3c711112904d633e898110de1594081853f07be0f749c288890b0a12ac39f816f24da1ffc46781350352069c3afd34111ae4e244508665130d19f64c0867d03521d7c1ef83dd10de040c9c288cf0aca1b644508771131e0ec4420475f93021e5c3af810310de0f7c1ee856512261fec9c288890e6a1ce435e861f0046265233ec10302de0f741ef886f0a7e159439f8825118e19f440589368cfb21bc2b281030a7e0f7c1ee873f02de2094463867d0d3e225449b863d0ebe2604437856502060f7c1ee93851112244c3fd8797072e11648438995934e040c50e93bb14cd19f631e89810cfa1e5ca81467d8ebe21bc2b281030a7e0f7c1ee9385111216140b7873f104a231c48987fb119e19f43b9834d126e25c644a88c112311d7e4c0886f0aca040c29f83df07ba4e14444858509561cfc0b78825118e244c3fd94430ebe06040c1810b016e24dc44a874f21ba1a7c31e94cf132a44044b84995820605bc1ee83df10de14fc2b2873f104a231c3af8981288624dc3a7938511121614467867d26811d7e4c09443020621bc1ef83dd0aca4e14467834d070e0e3c3b88a2d0db21d7c26a90ff08420bec54d498b876207024c3c0df02761b642354981921621bc2b281030a7e0f7c1ee93851112161446783ab0d061dca4bec66b0b6125e643789190a0624ba489c10310de14fc0b783df07ba1cfc2b285168d13040c3448a6a88cb0efc489886308c9259643784ad10fe294a4a5c6f10dce11a24a4c10302de0f7c1ee897c926b040c1ef8804924f110468c48d98a9202fc1d492648d3b12fc34e46e58e861e1446c835d0dca14d431990be85df0b3419b82ee9203194c3b448f7859a0cdc84244e38aaa138a478c411088212bc8c84103820621ba46dc57711e116462578d4c87cb0f9415441038206236a00ec4b9133e1104989801d2245132e255846b8a4a33aa0e5c1a90f45070620887730ee2199436c85908207040c0d7890a8207040c08ac411123d040e08181cb123e0eac2b2873f034a2464470853902e2168c4a3813b119e132c27e4103927e04540e081cb020611aa448c789096a4cbc30783a30f1212d441d8631112123be1d1818b12ea049401848dd82aa207c43ac1650315040e1d1855f0e8205cc2bb80d7026a040c2208535097e130420884af06aa464c41e84fc903f031c06680308207035c09a81a5034e157c2bb84750fca0ea42b383a3132a0474081841107b20f7c1ed83dd1bae376c40f87ff033a037ca3a883d294e168a41ec7770999069e0d3898a8fcb29742818a548207040c08e80d7026a15dc2af874102e614d422484470822469447d88f508721ebe2ef85dd106d136620e94d68207035c09a84c1029a255206bc5770abe1d040b9878910fe30a499785330dde1ab435c890111de14d426280270032040c06b818a88d72ad454385390a062aa454d86ed034a26742c98411199612fca7584fd149204ec1aa8451095a29ca1aac55d088212bc4cf8479232601ec018827d0156) (ReplayFast.packedGroup 6 0x2d5a081c103167202a45938b7d12a2221c3f88569076e05c40908b7b268a19a446788d3194a200c09d88d7052203a41c98b7d0e7e4eec1c38b6d06b6510c16582cd16920ee4937832d06521e6430a870516ee1a444d3889f16c504860818b3901522c9c5be8951117a0edc39f8171191a0e245b682bd268a19a467b8afd119e234c6528b63100604ec46b80df05220d6c16582cd20e62d2456583b9026603446988329024207f4018858b267d040e0548b270206056615c8b12820702a45938b7d12a2221c2b48103057a0afc57e8b5703aa05645bc81b516ee269c149815c82b31af43cb9508820702a45938b7d16f60af49a282bf15fa233c5ab81d51c3603a60d78aca81532df40548103167203a45898385058a0b0c5ab835115f903a60818b3902b20f7c1ed80e88207056408182b71625040e0ac804116ae0b1c0818afc81532df40ac8b7b01522c4c1c681a716720b141618b5715fa0e541dd935316924c149738b79117a1fd4035879b16ed0f6646980df1006235a15bc2c5035e2d5a0d3c1590ad206bc5ab82c115fa069c5bc83e712ce2d220d3c1af16ae0e6c1c68967169238dc32481b1024e2d8c5bb906d0aba3834a4181930d3e204c65e40a996f62df40ac81a716720e241ec8b57056e02a41998b4887b3094c1dd8e67117a33dc5b183d9036614f45bb42b784a60edc1e0940b1cce2bf4421833f07a1069e2b4804116ae069c5bc83e71692502c15b43e78706427c82e828c834f01045ab838302b2094c878839f02e61b8c5a48e370362049c5bb8e2d0a7a520c3a7869f0c7a32f4409908a82b3069c5ab835302b22ce40d383df96ae02a4163833315fa502c5a44159834e2d5c0ac8353858a2c4a0acc1a716ae2b2c0ac82b7858e2bf20d3cacb034e2dec15b8b39070e0d4457e83df0f322ddc1a982c316250f7e1dd941c86a30eec9a9855306a10ade56581a716f60e5c1dd856900822c4c1eb87990f2e2ddc5bc82a905862d8c15b8afc87bb152c3f888bd089e202a0d3c357278e2c4c147891d034d0f6e1dd856904a626347338b63110e269a1ecc3bb04a63444733863d25910d5e0da8b7686a714fc1dd82530f9a399c25584ad0fe22d8c9dd8657088235345b6435196f24c145a442b7959614fc9a98b4926f6140c7a98b6c855325844d341a7800e14fc1c5806b0c8a22f446384dd20c61f0c05d938911ae069c0c0429d87d62db20d3c0fb10d105765b1895d16d905661cc82532816075483f8b4919d202dc31e84dd16f6195c5b1813500822d5a09ac549076e068441194ac81530a3c1d482c7058a2bf4589940b04a62d240548b3903aa41fc05b8135073233a4565863d0342017c5b1865716f504d61628b13058e2bf4147940b169202a459c8103873e0754674825321e241fc093830505fe0d9c16982d50bca41842ea85da815315a439f83a902e20df4166930b274e1f643338843027e418c41c88d70152069a074c1b316ed00fe00386a500ce420c70488c701f6043c3e181450b3a46cc3f4400f8ffe233c45093890db204ec2e54007923e001c132886f007e003c2818918801f003c497403f801e24bc0ae80e914ae0564007803f0f4e04d2074c91f020621bc01f829d02b2003c0ae80070796236c15489770e0203a428788930f8a11b43f3835081d321bc07487e7055103a601f829d02b2003c0ae80070796236c380810310de1b64154897707020d4419d83a719b21a1407442a9926e056615b891106a6056415442b786ae0adc081886f0a7e0f641ee844d095a143c44487f310ce116c31e891902b2155c3b483a10d110d5e15b8007053a0f2c0ba815121761b8448c4351853a1d0c0038175146e07c451d42b786a605644378103126a0aa448884ad0a1e0d4444942a9800e0a742bd874302ea156c9a18441113e14d415b835709e613bc1548d4686af0d5c47842b794120adc4f04357853a1d0c2ad80070af605d42208535097e09f432887610eee054427e435382ba242a0acc69f053a0574081886f0a7e0f641ef835314ae056452a893509ae286c4368801111223c428784ad14a5056614e8743000e05d42ab815886a70d4c48c8007053a0f2c0ba891f02a21b8485d4353820621bc34f853f07b20f7c49a84d710e20d463e2846d123e001c14e83cb02a2240c95488fc84cb12e42d0400f801e099449f42a989360aa2132c00707960f9c48f415d8352001e00388e0826b0f6c4bd400d895e0faa003c86f0ace040c29f816f07be0f7400680070e7a0e3c28b8825128e1fec463888912e1001e0038936822b178413e400d801a001c4378567022a1cf41ab8353153612e42b9813504ca066a09ac00710de159c081853f0ffe418c3f98887030606042c280b7021612ac9df8134822b001c081816f07ba0f7c437853f0ace2094463815d022a1a7c44a8a9b0972251c444931302690576081816f10de159c29f83dd07be145c3fd800702162524a7a812f14590456081886f0a7e159c006800709ce04541a6838f0b4604ec54d84b90ae605b421184f8822b139c081816f07ba0f7c437853f0ace20944638007022a18f4405815d07ea29ca0aec10302de21bc29f8567128e14c208ac10310de14fc2b383dd07be05bc28b87fb030602dca678947111216142558825118e001c8808115101604d64d38a72822b040c437853f0ace)))) (q (q (ReplayFast.packedGroup 6 0x1e94452932f012e193437985b70c164c5a3aad47529ad1d464a68571251e049c2bd818b0d6a1b1c065884f00624d7c20e852b09f11c1683188cb2712228409d86d909fa46f414b45a384a641fc38290f10b451c460ab92968e0b075404b936288bb104422e46ff897e4692372c0c50d8b13bc4aa469986fa504a248cbe709222fa2344c559025204cc0c980c508aa13be0aa84ee8cfb10442d046678326115e06284568cc30e7c0b9825307820a843d28c29265e192632986d28bb7332c4a6845711dd170e16b804c8b6315c49b543d987b207022d1c0c5006116862b8819509fa535c36c852b0c5e4dbc06f888721b212ac48d457b8f4a30a22bcc2530505145e19986a906c90eb619e83ac89e74c0c9a6821e89df053401844eb895a2d9a274cb7116ea2dcc59b8921168d137e47d843889af1bb444884fc899b0ccc57a4025873e0092265c09f25ee0c1225ec1d520fe0a1c3a98d9688eb1994a3a446ba5724952231c2030dfd117e4d6845e88b7140c623434986921e020a7c2d10eda497c0a783c324d21d5222bc0cb0061113e3ad82b08803157c09386bd297652cc0c5428b8bda0a2a1efc145002746a400943db8ca6193423443d5875e06721e3d2bb08d90e564318348871316b4890435b8bd646b21abc40109cd0d4e32a86cc86a314f42c290b50c9108e611c935a86530e3407a42f187ee4952150c7452205001e00387a8853b001c4344291800e13aa009c007002509b600387b6841b001c3d641cb8a861aa43a841b381d612f43ad41a787123b3a0d1c2d11109041e0fb810682b30b6413b41078542037c6f340e9816e062a054c3a10051022e0458ae501d202a45ab82c502b103a6074808b15ca2df42b2810682430e640ea82d107a9041e0d58b7681d303a45bb808b03562b92074c0e90116069457240f5a58a42d414940e9824203a407a878d16ae022c572810702b32c4c6c582f0820f048407480f50f1a0ca207acb7d1a062b2c0458ae5020e2d8c15489a7095a03d4589410781162b942bc81210e8203a42be81750ab611040ac8b13113e02a45ab820d020e068c178415981520ca2090c159034e2c4c0458ae51b162c9c0908acb16f60e3c7678b6302b203a43c88b79039612ac0d9888905260a720d9c7f320ce167440592a7016e18f40d941cb82b203a43c88b7915962dec1c78ecf16c6340c49e85850c7a22243f990670b3a4a9c05b81b3a8962db20d3cb7b01d2340c565808b15ca0cc45b181590c8a01ac42f84dd118e12ac05b886b268611048918583164e2db415f850316ae1e445bc415981d215f404581cb15c903a6565808b15ca05d4074815916f60e842388b63034e2df41e580dd0b861ee42ab8b6d134e22243f993bb16724844400827d0ec61a6413b8300834f03a40ac8b7b08e22d8c681808b15ca269c25680f5910e232c6688b2704a60f1c07a81a916ae439ca604159834e2df40ac80a90241069e565838f034e3b3c5b141a7959603a4681808b15ca069c59380a916ae0eac2bc80f5036612ac905866510661dcc59c8e5b119d06ce484893c834f2b2c2c788cf1196419c220880b0c7a09b2074c3510153022c0d48ae481170d4c5bb808b015203a40d381b30f1a2d5c1488b2712ae2d8c29d84ad279a51da1a9c1b1034d0a4607481a70152157c2bb84750241069e0d38b57011603a41d080a90522216c178c2bf164d0a467c781a7811602a41df80e90f1a507a074c0e90ace2ddc0d381b11595069e074856716ee2dec04580a905222d5c0d382bf108a2c9c16386d70cee2bf43c7940716f211b45a4429181d2159c1ab41a7871e069a074cb7b01d22ddc0d8808b01522b2c0da8b5707520afc5938291071e1ffc83187f320ce210c8f9859d112a202c1e882e9016e18f49498b38834f1fcc8338cf711d62d8a074cb7b011602a43a180e9164e0f2412981a7159605cc1cf837b059606bc5ab83831d9e2d8c0688d311c82042c0948b3916da323435488c310564b7c17841a781162dec0748b27015214f40d38b5707521f04148d3cd0339069e1c780e9164e06cc29e808b01520e4c3c8909116f22224767858505260a445b140e9824203a40d381208627019c15bc0e103f9069e1c783b3036614f40458261015224743c88b791d9e2d8c0d384410c7a09b4831819d0336038c07081fd11120adc2c241fd8fe6419c0fe41b38152056404581b3015109b61c7853d0fe2221c45e859d0b0a225405b84ab118244045b641a7800e0ecc26e880b117a231c83187c3033a066c8f9806701c2069a0d9c2bf0ac22d5a045c08b06a1056636b8b2681170c4c054826d062606cc5bb856702b22c9c5898b7b0c8a0e34189839502e602a43a181951d9e33145b184ab0aee3dbc36b8677088211e43c884a509da5194045875a86270c4c1a8c35316ad0c4e1898acb162602a42748b770ace0aa44c88b6286272c4c1898329858a2d5a189cacb16262dec054831316262dec1988b630152159c5bb854f08c612c4335864509ba02dca22852086270ae4593831316ee1e4c36b431390fa231c435833116c6152c42f858309561b5c1f5879116da140c5bc42b785260a46255829c83fb001c1c7854b23e6060c67b81a781f600f4951415d876e1cfc0b8906311960c4c41c410387220b44442800e815302a4593815901522c9c0818121857e) (q (ReplayFast.packedGroup 6 0xf6c3b4428ba31250a2139cab915b62b8c9d78aea82131114064803080cb0e7c3448064818b2b7c03ac2bf15b1019603a806502ae0f143808573219e1b9c2be866b11b60a2c2af80c50212106404341c784ae0a22092c74304a6173208cc3a929ed021e1cf803108ae0492032c065024e021c4aa851b0922199a08ac41123263fc408a843a810f06940328e41294a1b9c09d83650f8218d42d084ad08a1019620886e700ea06942b9839f02e604644aa84fd0982515c0e384af00ca0474099827311ea03143d7840080cb05cc1cf8075034a04644aa84c1082213f4a2b81c7095e529425586d9097e14ac28d86e70e8615f413087a7102219ec2b385851112419c2ac947701be4e7c3be827d06f6171c12a88fb0926021c0f6934d0422076419a90271d7e01947cd43358c6a0cd43678b3c89270e7c22b858b024b04940c941c792aa12fc20884fd0e864c946b8877d04fa0dec8aa85a482331b9c0d282a506ca071c33d8635066a2d6c5b88b3d0a2e2e12084c57302e6130408c81090a024d2c249947c86cb1b9c03a81a50afa04ec15281c710221d445718adf15d22bac56e86a306760d923a8d48f07520ecc590467b95be19ec57544cd8ea213345794751867e0ce459846e780ea1b963768ccb073e4b94673859309bf115c26f469587b6457445c467d9c7a23d22bdc4ad16a510962b3842489bf146ca27440189f2130426f428b854a15cc1cf818b12ea049413984fb09fa12fc20d841d07b611a42c5828b106d09ce37b86fd11ea0f6c41b85ed04e50a960aa814d08ae21d2139c6f70dfa0f6c14341338c9a4b2c41b40d183c2417a065c69f06c901d61398075026612e409486e5031501d606882a516d614ec5af82730e82032c3d984010cc206945a094dd15da0df497284ad134e51dc15f889301be2cbc3e28075274e0ccc5a840cb854a03445b5853b16be09cc0658661095a143c44987c5034a2bb41d4948f027610045a0837d058e4e9c15f8b0506662cbc9ab8b5081970a945ba80d116d614ec5af82730afa2e1c0d294dd15da23e41d493b1291e224c06f813b0f8a53dc5a0928f01961d4458282bb85762cba152c273054a0cac13982a5026612e42af874102e615f42bd9279088e1124288841b09de535a152c2730abe0e7c152866119964b942088457289e13f2330c55f0de21b9c37744e985ba16d48e942a584e6034408e94a50afa15ec15284e9034a1f0433081570cf919864748635082216c427e84bf02761b4c22887af24c118d65a68503168d16865b3850316c113a62af81270cce0554248c09902d90a9606894a509d209cc2be8821110e224c3e281a50c6a12442d08661054a1a544a88ae88d2b529441088930f8a221c0a3895115b51246345882106121b742488b3d06fa12a231ac4e901a2529434586d904e6157c97286668b432d340a38b3089d303445a9853b0aca069456f83b7134e12b4829888719ba1b64831866511ae4e2406f813b289912a61d588871c62224a139c39f0d1209cc5af8b89070603445b581a529ba3b3a139c4e901a2069425487ad075616845758b3f06fa09cc1e8833310622d3a139c5651086104413945a1906252543d686350cf6431c2d0467b95c62b7428b8ada8c6b1b6437a94c911aa1f1431a8b3f0d322d3a31ac5652992234c43585850ef2233a2f9cae3191a2b6a254c4e901a212a42f981271c5a1594a4a86d91296532412b88cf11a6419c4358585095618d4575866392e618ba31ad28f024e0e7ca4194390d3e18f47088289018a1eda254c0d1292a2b7c25486d90be74b94a2986668953159431788a101be234c254896e8b4315f49c487ff20ce520c34f86348ab32d545ae8c8d166513a61cf84e90ab204cc66181291c4a17ac0c980c509de168481c869525ca4d2c22b45a182660e7c2ac8129032603143de44e981a206942f987c10f66198c27484110b410cd62818b5516e60cd459b45a18f6619ec2d044e98f6604ec0ab84e927111ece5c3850316e9198e20885f301a206942d086d925ca3e5433345a18f8252548d3813b0b4117ce06881a529ba15f43d094950b06221c44490631196419c3e685f311424e2436c813b25ca1f7433386630f65199e1cf8127251e199a3eec51b252917ce5af8b89170e17cc5ba463b8c7611a23d9c7b320951f365718adf15d217cc57544e989d21ffc2819067170a323459e47c195c6140c57447bda51e1ede27788fb02d91ece8a98b85167a1ef45b847ad96be2d745998b530aca069a32ac36f19dd193e32a864f08d11ea64478438888b111401842a5963a051c59540d181a2267a0e3c53d0a722dca068c95b082234c40b28e4101be0e7c0b981a5109604940b584fd0f52094c06880050f660764688864f1296071ca3282a5266d071e31e81d90db2537412481c704ee40bc1d284e90f5a14e444388bd05262d6ca1c8b8481a3094c068839f05051ece9e7928508711eb683188cb033a1dc457647a981a2157425788f11a2a20548f1860d0c9e517a11cc23912b11e6e35e889e8f330b4438188cc8f2712fc4514781800a45923b9c71d09821254a6b47618c3e189423446e78dce1cb43b0476d8dce0f6a31bc6370e1d11162c584448d1b535ca3a868d2231012e025818a8ec30f6c41b46f38de2511a065c02506e60d9c09381d5013e4a040c580c50196) (ReplayFast.packedGroup 6 0x213c3b083f7086509e64cf879704f2007c28a90d50c220eec1298571082219bca1a94eb08d21d8462b81d91b25144e16d84688a131cc430f8353040114160d48032893f03c48d243ff80aa0ffc24f44ff849213362b88411133e10e496884b925e635b48d244b58a5e0542206c7ff20c61fcc8338887081908ee11d814d02d909e61dd8253072642c415982790cb1127e8158286883307546cb907e87e7449c2d343e5a14a3a84315911106bb17b44a5421b84363aaa1a9d189063b01ec20c42f392961ce2159c2890bd20a0a100d1e30cf2193c0e341618402058442841518a5a1a6c1bd40b58062115c05a40f1897e1a6c71e846881bb252ca2b8e3c81a3056c2c5831c80cb3c7c398860b28c613f2030cb5b158a2d0c5aa82ef1665015e33882f28067015c1f280d102a201840198065158a2c845aa8b5b01ba11c45ae838f01ea15942b38b5f01e22b7a06ec06100ca2b146818151006615f45a984ad076a0d745af8b5d242206dc06e87b90dee09f2068c3e501a1073e1c781ce81a30544030806506a611c45628b2116aa2d741c780d116be15940e7858e81a300cc8ef81510566034425a435380c201945e0835316422d7c5a9830f895a0ed2076c18d01da146c28c830e86a701942be835287cb01941f2415180ca05441f2c57d1dbd073e467850911a505d62ab81ce82a305440308b2100ca340c019857d06a62d7c3d183b50f3615ea0a8c57d00ca00cc3d281b713364da43d388b1093d053e02c875a8287146c67e40d186d214cc13e864f01a10506097931881db0f6c375406180ca15f40db8e63028205d4030857d00ca00cc0db814f01da452447840618afa01940db815100664a3c8d184fd097e107420d8061028505d62be8065036e00cc0a0817506a603c20a0c05707e615f4032803307ca06dc0a88141082225543d387a526d213f428d84bf27ee1bf434a449f82a24a3c3da81df1c22027c36388010ea6361c47a8d4687cb0fcc032857d036e00cc0a081b702a21e941f2877708cf10446b843e582a20f92222c01f05110fce2be8065036e398c076c57d00ca00cc1a981b702a24a3c68180ed08221a341e1c2bf165d03b607688fb08890d4e1f981b682eb155425c81b702ea15d431b84b9025e05448d190d32482002c4b1415f8a260a4a0a7c7d711620e6416883c302be4d2ca7287b481e3266c07680f107324a3c458803103be033c70882ff19e20b5432b8352828310440ba839902a21f6c0a0851b0a5a0b443eb814f1e361dca222c19f116205b2200c55b11710f2e42485b886bb4a9c281850485171c041974265819e0422118c3a10a3612fc3b28649217d014e0299176818b08c45ba40338066015e032857d04ca06da019c0650afa015c06281b7082205443ed84fd097e130401988f1133e1834030871c806705440198140818b015c2be87a50f4e119c06288f1133e195c2ad87770cee4b9414540c58afa019402b84670f4a104420083cb095613ac22280c509fa1ddc6b840c58802340c2c1813b02ae0d7436c8f6f0ea20312222c5130ace2ae456d880515c50f2e03280570afa119c20087a50822143c22283cb09f910062d087c10ace269c44488930fe61f142008503159e4eec59e44678f4e0e843d2841102ea05449b487db13360f9428d84bf098203b437e870128ae0f6c47d8e3d0ed223d42ef87a888074ebc5c2440196aa2cdc5b8811915c50f2e36c870106bb222444588930fe61efc3e2835d07962b149dd8b3287970f2c9dd8b3d08da2cc21e5cac125e22b3a1aecb5515922dc42368b46866b1bcc4aa851b0ddd015e2be806500ae06da118cad316824ebc5c4409187060e045684057882253ac2b894350462019445d8e6302a202443ed86f319ce015c28d852b098212ac377919309421eb48cb80ed0daa23ec750843b099a000a118c57d00ca06dc2be81510669082e06786570ab63452048c57109f214bc296851b286a1bcc0308773133d018628d864f019e018473694290121050e38e810880c3018485d40918e1e100c234406186ba4a0a02cc17725a500e6220849f102a09f2019c41102ae13f43818955098212fc8f78309032a398c1e187d70f6a03b4019809d046235c401c921b1d0a0184215862d0bc617742e3828701f201640a18e891eaa082c7934059a04e3c447a29215201900e604e83090422075c0b68059087218a436980910072050e0a1806f09fd00e67ab8e891e4e00e479e409181223faa118c09d07864fdc8e184348283255425f852f0a5a146c20884fd032a050495288a30e0e51d4303877301da0274030414192aa12fc297852d0a56146c06e899b07964fdc3b9809d0229015e37989550a361bbc02b8ce70dda13042088571286a145a02bc19512aa14bc296851b19ce10446b8947508e61dcc0768033013a01843898003085605b402b80470ab202448fa8fc71faa3da42338fb88123409c8168f8908ce4032030ce85006615c420092d100b208c42ac80610816218443291a90fa6050404880fb1d0501867888f8900c23aea2accf451e62400c7444517a32e19e401d86d504ae3a849a6873b0006145c9fb843106ba05b49f382888a2f3d248108fc1043647d2248c3ff08710cd667383350dda1e8a222c0650afa05440db436587421ae44804335874210442b8943512aa13f428d872d0de2))) (q (ReplayFast.packedGroup 6 0x4ba412a80f8838f2bc457c8b05033f14ec18741398cd21aaa099c2bd165d034657d8abb039e163a032c47502761b9a01dc0d101be01940198393035206bc00b941f1a060da41b5836d074a0efc01d813303e2498c29982890dc212e42b8924b02b214740cf4133806601940d781a9283e0efc1d28d0301a2518400b857101be0e4c9378159095610440508473087601ec8d58601234100ee0198065035e06a4a0f83bf074a0db41b583691a06034406f8393027204cc0f8926305120acc01d8659088e05640cfc4ab23250566212807c827311c493182890506193411686210c02133a099c03300ca0e4c93783f281a304cc019839300ca49bc4cf80a1035e507c13f8d0306d20e941df8665232e478c8a48445234a122c98b84b9046212ac068413380660e4c032926f0c5642941f283d7224e1d1c2d5825706d6267c223939f026611142d241338cc250cc1f9407d95b20ed45764065806615f4032813302b20ee403e80a1072606a40d785c70271056609980650066056405083d3072623c4208927123ca0914121824903b20754311849e82b3169493888f080fb0e4c1dc819f08de01f40ff91ab2312175432794f302b1067e37a819f21c20cbc374836f05ae01f40ff941705b104ce4cf806481a33374062406580660e4c2be850500ca0ee411b8017026601f42ea802f000a51940688ce6826702842748017048609249ee800503b2075431184cd08d21e7422381c724c645d4a198132846f028411b44e98df65032266c571219e1be413e42378066019411b83930772104427f8629099a055c18f44cd8ae2433c13e84bf09d1121656d93bb157108de01980650afa08da0e3c4850df611a41ed81c6890b503440c86d2846f092431193dd048607641c98571082219243ce866704ae111c482828918be1c4c34440658a0a00cc1c9806528c208dc03e8f7d235646242ea90df005e41fc2da82dd07a609da11bc0a10a0a019400b8033072615f4121824903b207549ee84110c46133424282370f3a13cc03d84d907a603c2279c0050ae246ac01783db0eb250da11bc393077e03c411b44cd8a0a019420885710066133403d947b035e11549f444cd872646ac2e691a080cb028403242378ae613dc27c88f502aa01e4082867c80cb00cc11b85ed00ca1334125423780664f742f64229846e08a47d040479ebe13cc1129185008d0fc611183f08dc31b8438980b309dd09fe9cf852b089210444aa922509de35b413f45f58bea13f233cc4170c5914ce1c9926f24e206a400b849b07ae06bc1b483bf22ee0a24300824902d214ca300c6310c0a19e22ead12923120a0a222c6110baa111486f453389fa1e4ca6b4513877e25f2274c6fb02ae140224bc50d0e1e094c2b8849728221e748678600892f094c84b941703f6144c3ad414f8ae2125c0a74109a1aa145430885750082094c2b8896908821e74105855b282201640fc8108892b0f6c8ff93ab0fba1da216dc1af0726010412983bb02a215c424a8535092e143416d91770032515c27b42db81e603bc2b880410776094c1c9828309d21d6c29984ef05b607eca5745d184061742274c01903ae13a2029c2530726014a38ec63d18bd1c4e3a08712863f15c427e84f90eaa0c7c30a852f24051c4e2ab92788de31f44103825182ae0942377c53b0a7231da373c4fd0eaa1b6433286a08dab0ebc21246d387b60a2207fcc910b16465c07f87688d9f17749e14417882e181c27e46bf8ae6433a35cc43b086a178489c4039897e00e2335c4110ae210ec7f891af240d0ffe96883ff249e45ea31bc5ad21291746381832e8b8f06a425c83930b8e055c3b386bf09b21e7437d870307b646aa2e3c1a9002e12e41e9839312aa469403d84ef226646ac8c4863702f241fc082827685b3193c2e34139a8c2005c47884110ba2055c16c816d290e04e22e8c57128c2005c239927123ca44cc98b82450ba10b668d591890cae0b643ce447382da13f409c8473262d17d625f870685b315c48678ccd0cd60dbc16c82b30be91a560ea809f20fd1a362b884e28d13055c1e983930822255427f84fd0a3614b429784bf28ea18a438087990da632443b4879c8cf70dbc12b832d0ce31bec23446678cf211a49cf86fb244919262b890cf0e021bfc13e44ff89fe092a2f6c3d3072617b40aa814d0c6e00140ea81d7005e162c1bd8151020a469231bc24b0486188c86f44758b6211d465245ed882213f44aa91e528e9132e0ea84ca8ba3054427b44998c5210120c3c457030e056c24c45cd8ba218c432c878d0cf1171e2c582f68b4f13042c5815080a742c402982848b4b02849ee44cfa8b61bbc28e84cf0d5a1d7431d45a18e7210ec37880990c9e46aa2bdc571082250d41ae86250ec248bc22390591fe2128401d809923550d761ae873a87e718ac39c894f0e721cec1f985ed222115d63a2864f13e9133e3b1876d0e690d762198555087508b639c835d0e7508862148e72842f085c1108ea3045a085474f84cf1d5108b674c84cf1d1d088611682211ece3d842678f5a842f43f42ba8917042e3ab22bacfb51f5e133c7d44559885e01cc8c4847a81e314bc0784555809e537a11cc4af0c9e353210cc2190aaa088c1178f68844b256411c8eb7044a3eda2aac8b71f4114ce129839325f642c228bc571082223c425794350cde) (q (ReplayFast.packedGroup 6 0x11a40ad868f258e078c018830104b209020acc15905190b76833806a831b1e5c0c642db8cde1d8216cc4ab024500fe84188bd20c64e2401f88d685af155c9c58010859f0dfc1be8b08859319dc9cf42b78cee44349eb82ae856b411c23442b38782457a0ccc13b03310a261988aea850b0dfc62a4281a3d241aa13fc411049109e63088df284e71af439a425f910e092646590630ae24dbc9c488a10a56229a05fcad3017e2c6a122c557103908e62208238816b162c05a4231897208c2022c045243d00ce8f1803284830be43c0423b8732195211bc12d06ad089621189888443053446e421d8e8a09020e3c721038d086e001808a8433094c3e442178e5e25b2107cbff041d047e1e0811e84170f042e242078bae0a02100c571090d07c62b8848283d30e0415a41318c6204c20f0c3a90fb1071e117843680c708bc03141918732097a0acd05d20d505460018b0e8247233c3ff875e82130edc208857120c6232c0ce819b01be04ec74091190cca1dd428040dd8dea0372082c0fb053903fe5b58669164503e68ef86c108d101f622594d080a722340c5404b8092012a01dc5710e261a4a019d197059d000e019839300060eec01d83d6809b1b74561403b8066000c02681570ba200ec2ba804104a615f418880530f3a04242ad94110416053ca03405380fa00ee026803300060eec1c9825301a20a8407c81570ba206bc2be857100761e741ed80530006094c3e480330a2a1d040ab85d100820eec1c982a1092900ee07c8033000601340d78157008206a43cb86f5238200ea07cc0030622013602680f90066000c0208253072615f42b8844101fe1e7402e81090e82156ca0880f300b20bda07fc04d00fb145c001404d806606bc07c8003008206a42be80ff0f3a013486a86750cde01f425c85570a221394080c16508a901f6681810100f901363a081af0776094c029863d0eb200d416d804c8203000c01990d50cca04043e0863512de12ac3094101891a011a07fc571006606bc07c8003008206a41dd825307261e5c01d84b9113a09e4029863d01fe00d41bd851f249503fe07980ef0b7a014c02080ff280645dc82a94b481ff01041dd825307260acc14186590b7619bc16e850d04761a5a01dd4dd0776094c06282730076269c56393c716d103e601981eb000601042be80f9021207ac1dd83930cee125a07cc033000606bc020825307264c7433b8f6f276e014c28686f70c7a00d409282dd02020414a0193ff0505034601a871d29e500ee44388891cce419c01d407d970e2dd45a08ad305de2d42023cae926f62b7201dc5f315d5000e001803b0ae2011c3e8820702ae4bca023c0470006034422a816900c9011e03e803b00660e4c1e980f9008e081a07cc0d1006606bc03e80031a0603e422a824502d23a9207cc0d1000612e422a91a502d21cc475240d180fa000c01981a900762c149b68ad480fb00cc0f580030ae6264c01d86f1077e1d0c1c980f9006606bc0d484e300fa3a940b4845480fb2b5455d8af902462c0a001c03b01fe000c11b80330726081c1dc804782ae081c3e8831f231613f2001c0ff008e000c01d8033035206bc681821708220914112821902d202744aa84fd0442465c8a4870b03d1000e01981a9008e537407f81af00760344001806502d20cd2032c07d1f6e087475b4003807600cc0d780ff008e06a4a6e80d10ae20e4c208943507ae0da41d28065095615ec36888f10b421814100860106a61564001807d8466086a032c03303525374681826100fa05442c280df110e222483188cb033601940338b2f12762b4c15b8b8881a3071c23880d0808f00cc07f83bf0ae61e142898f5f03d606bc0d4803b07260564023809902d205ac04e819112aa169c0f09335043105665808afb1576056457a82ef24222bca099d3c5040d03fe01983d3035e340c01d839301fe1f4410381570266255418f8ee1044104ce01d86f101ff00cc1e981af0afa06a4681803b072604cc0f8879d0e82085c20882451d4a114c04c8169013a0b244aa84fd0a3612fc260822101fe4792122c4110ae200ec8ca822112aa13dc0ab916a8443104401981a90a5651d48c980df0956054210bcaf116022c1457d8ad50cd2140c24641f1826615c401983d3035e06a401d878d02b207c4752866b0856085a0f8c4110e8600cc1e981af1a0606a41c9809902d202744aa84fd0a5614bc26086d90eee1c042c5919328ea0dec25580df059608842878887105a09140f88424848b2ba456e83ad15b1088631a86d50f81085e75291af0c5a173c2ef85e30992085c8a98b7082b32c045818afb15aa2aec1c7856701e904ce01981af035200ec1c981eb0f2e5374099899f11e203440ac8ea5013205a48c486f3040105664788509133d054603e8159076e0ecc59740d195e22c0c0688b048267104401d93c500661e5c0f583d3035e0e4c0e383ff02a24a3c09984ab08663fc43988220826700cc3cb803b03d6071c20881a929ba15c4681858500fa221c4449067026623ec224936f17122dac4c18ad2826715c47528731244a4dbc09941518ae21044a1a803303d606a41c980c504e616c429784c10d36054471e82550ec223ec75242378ae63d7c191422d809e10120ffcf1304463bf20f8c3af07662c7a07cc573235e18b42f186cf0bba0fec2ef828509ce) (ReplayFast.packedGroup 6 0x13a4656880b16310ece00e84ff00060ae456b431f835e13ca0a8cb730a062e120a0cad10ab22b2201cc01d00720ae40a84039803a13cc28b81af007214cc0a08003063e2f145648b7516e62c44334838f0c8a182218fc0030766159c18f85a50b1d0c7e18f8ad28a6713cc28b801d035e00e428081751a06000c29982b9083114ce001813907c30ae458d40398006007427f874303d615cc1f0868d178a15ec2d085a70a661d0c34681eb00060ecc2b3841900d600e44aa816905fd169e1d985670b4b10340ce80df133d1686001858f85722c622bdcad11592159c2accabd06522b3a299c3b3122a05fa17cc2f903010f664cf84af07b1145e279801d09fe145c57081af0a02000c0f5899f11e210442578017256250bca14851b12aa46940b2816908761cbc6cf83048a2f145c57081af02820fac3e081388a2f2b8457681af00061104257803912aa46940b486f7022900e625787430a3614bc01c451595c6537407a4513896e2552288cb6916ce03d45b0417f871e05fa286d0b905251356586832916a910361c7840c88e7312c2818c5088332c442818b1687f702ac01843eb8a7e14e45ca438d934e2b8201bcb53006e2d7217fc8bd118e418c3e1819b083247ca139c645071a0fea0bfc567291e4ec42c18273111102f605e811102fd00e62b98441133e104429a92b1007109ce3f9829081ff159c14a8292803b2c7400e84ff09e611cc10d827315b203fc17f8b07066213542558b2307d62c9207fc0ff05fd13562b3885e81ff159c0e78b2f26822c1c19880ff0ace073c9a0866508ef23c404542ff835e2afa139c47704e6159c5968b070a020aa45914273835e2ee45dd82ff0f2e140429c8bb5095a414c36c827288ef2f8c5e88be5113214042b28b8f05522f6a239c4f3003a0d363c8864085ff2ee4a218bb683fb0ebc2b3853d0b06523c9d88889027e1fcc0fe80a50b390a5629f83a90ace221c44490630fe6161c0ce858908ee52b213ac94b08d2187c39b42718d86372416a92c111ca0e6c83d84d500b60a549c0827101ca367ca73401d9656086c27f827509e62b642b382ff035e2c1c55f83310116217c00e8b2285bb160c16e888885ff2c1c1c680f516490a460338291030109d627f84f3069a2cb413a8b2b05fe05d404542ff8a062c9213acb27035e05d417f85670b06221c831857f04ea31841db87cb27121b6409d82490b963c7c62e93751ff109d60d7817505fe159c2c188890fe6221c8318003165e0edc9bd87cb11ae4e2436c80670276172c5d98c5913f609d4613434d97c611cc5ef817517ba14e40d78b8f17c215fc5f2856526f60a4c5ec88871112222c0ab88cb0fe61efc2e586d90ee21a841a681810216205c34f86810e451426255810888e72f845f1850317be05d45ee42ff8a7e14e45db4275871653b405c8181007a11ca056c2d1073a05cc093818b24a60bfc9d080ad04e90cbe0ab8703065e185c27e401d89560072282c67f090114062ad818c84730774a4c421d843a08e227fc1a909e7086c615431f95a22af418f858e89d32b44272c06b1579138e83387f3071e16748f9874f016e042c31e8852899f12bc00ec01d08a90a0619d8280899b0b1458d44cb8092466a264c2bf16590a161c1828482970e242624019829622fa00ac019002a058a13bc3a10d924e04180863d006a09da1d6c5570759084e46787ff04250bf61af82fc893f15143fc449785a2528c316914f0c0e1ca224ac1710ad24cea246c76f0915121e2a282d124d60c04085869f10b1111619e8444889712fc427434b873a52ec1a544498ab60b4422594cb257e112408f444b873a0f24363844a89071b64388447781f61006088829c879710043258651079623d423ac6b50d3910062ad94cb1a1a100436386730b7111ce08683de88971ad4225884910ee25fc10185b68897156c41e897f0d0d0d261e4878927be0d2441d835f089621244bf846888971e243569112869316cc33983488893192c328868688570f242b9842b0f0e19cc33684010b6e194434e83ca88570e8c2af86f70dfa20f41e5897f062f194420042559992095421b40fd8e7e05c4465883911421b6c07e402b82e200aa14dc7a50855092e14d831680570e041d5873f0056211418a8569070215241d5802b24ca078438b8843017a03ec831829d0339076631381d90495095e12b9032888f0ccca044279878a21dc95982790f0d111630d8724886f046c095803088574cbc96b8c2881071e2404144198276455a204c557070e0e84a7a8183021602dc272875321150b5e25c82d681db477c07643ff860a1d4c67841bf837a06fc41c41df83be00c21fdc6690c1100a61ce802887e7075483f84190812027a1f2d40f028d035e25e84770995020e1d1808301ad0f4e9c488d7114203ec07186dd07bd0f1e2598ff0876b1b741e343ad87421da49c093aa86f3037c8ce436d8742194c2ef876886d7094c1e085c2852303ec14843618d4a0d040f443578dda243219ad389020a235a191c13b12d50c7e847806a861f419c4af42f98aca1fc43f987fb11962224464934127821612159c2590061041e1df81070fe9099e0ea8ad484830964159420b86de0d8418141e3961a32b4562415d87ba0e0c71b815d04ce202a0b0c6e306f206420adc6f5078205cc1cd820b05a2477c94b816123fa))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc98388fa840b4f542be81519022022a058c205016205444b387b2840b022c94e81518ace18d405880a1075e054417f887c82ff0e44a0a409f8dea1c42047d1df0dda103c70a8848809707dc8e84015816200540478741073a027c02540b9851e2d1c47f8b45021a0f2c5a88053a7120a7446b404b824e062c943836706de44bc025805281630054058816908aa022a058c0b100a216ec0d7822881630054047c08b251e02062b8809d11f610443ad9307011e036201ccc310a0630ca003c0510b76001c09381af16ba2b7c58682290a7a159c2c18889061e374a003c051002a16ec16f8d030072131c09780b10ace160c44487f3040a0e449b082d1010224cc58c8ad1169e13cc2c783af017202eca4793b1027a001c950408185be04bc1c8936105a2340c2b385831112419c26380811a062af458588ed075e05fa102cd030ace160c44490670fe62b145ae85b9112a1a7c27140b1825e2bac55c8ad715be0cc41c88ae126c20dcc10240399a06014400a85bb051e08a41c880b10ace05042c1888911261fcc279803912662c645b9858f01760434085936105a207465a783af291e0a749d840398ace050468187f309e602dc83381710e7a0e3c44291f310160b2c168810b0c7a0acc156803904d6144441f847b075e12ac0e842ad96224a9c58b40b18b760144114801515d62b5455c8ae915c60e3c28a92a70d461d0c46180b10f7e1cac56e4229847e08562b38ade840b1a340454081810253c20b1cc2f187a4c4461f40b18722027e168811b26c1019618080050235014600a809f024e02c402880648163374c3658d430d760124409406580ca027c093839b079e00542be80b10a6e16fc0c986bb02c6374c16882f50f4e08520b1c5390a7a0f3c2be8c7f07c20d0c3d08ffa81634dcc06f936106ce0dbc168912e813f0f3c2dd910681031a7c6e94065879e0192028c0510b6901962dd949680a30b0420c401b98ce140c63440158afa16ec00a80510e82135408d8165013e02c4045801b1d4a105c31685ad0d8e177438387dd2995006e8de8229040a13f425392a527c6146416a92be802b027c02880b10afa05b400a81af0316157c3d286bb0696019416883ef01020f9a00ac57d0b761354028809f036e03941dd816d027600540ba815502c60ab47529335227223c4157801b1782037c3e387c0855b46f48e9860b087206b20b1c57d0b7606dc02884d5013e03940b6801502ea0eec09d8ebd266a453c89c82af003623c406f850f17824dc444487f3293503961dd874105a2054c98a926b092e4b1c35a8ea5005e118a04fc0510e8215f42dd84d50162027c097812702ca046c2e180e511521fdc68185b31235039660b85031835027e05880510afa05b42868163013e06bc0c5855f04421e9435d834b264e0d9c1b780e50d2d027e2dd8d0300a202c40b6850d02c605d42e185270afa06dc1dd8155027616f42558327003619946528b04803712ac1568375013e006c616904e864f46f419391d3244a18448c845bd9236114444387051811149e5e485031799058e2be85bb02c514360b6815715f901462be85bb09aa02c402883bb0b790d6e2558ff0856730b41ad8304845346f428691d280a301442be85bb09aa02c40db87a1024e05b400a8155056601948de91d30c1608a421ccc2d08710ace2dd805101622f3c15943e7a3a6182c11442b395ea2bdc5808b0507ce2c0a0b1c4d5002b00540f3836705a6058a028c57d0b76135402883c10afa02c42de405185a215f42dd84d5016206dc3d08127197a4bbc0b692c703ce1b340ab8e0d1b5a0144762900504662bf208dc2d102a6090421b40b18b7615f42e380b1272e0f240db81270316157c35d836f05aa1712058c5c70afa16ec26a83c907c202c408d812b02ca1b5c33b8f6f115242b415982af06de08148de87551aca1c246c740b187c2171c2be85bb09aa0f240b686771ede0c9c29382ad06de0dd496381e7016200520b1c01502c6079ca3d80812441171e2be85bb05a2054c26a8743048210dc96385c724d5172e42483c90e8600bc23182ae8b8f3dbc01785f08b8b3e74339866d109216dca4588b88b872f3c57d85b311f1006e1ce85ff03ce47f400d45bd8f3a0f5a0e8cb4d03a22d1a120c179048113561cd90f4847f2d6c26a8b5c840f2e6419d8b9a808b03ec10390c5008908567fd8f9b045e0854821823f1f8d16ee731808a8b73078c5a945b59602140c57d45b3910e232c5808b0520d62bd22d5c2c505862bda16cc56700d6217c83382d916a10be629e838f05f1048e091885e8b5346f4896850d8c2a13f210fc6730dfa087a18bc5a90b560c5a1bdc4410b2102c61c883c90e8614348fe837b11ea02c410f45a7895e10ea029c0ef01e6014a2d2d3b3111116863c486ea86ef146c98642298452201a159c2b318ad08e61b7823906ed163e1c5853f03011566311862908d114ce1b790ac8a4f3dbc193935c80a7014c45a86ba8a1b0dbc16a8849055913ce2ce94ed1631129e2fa84f888e70e443fa43e18afa203a1d9c7430aee129a001c00301150c7e628847326f630d20cfcba5175e149c5d5403982820cc46568b850a1a2dca00ed3771959000e00e8039063e000a091c4ab20ce048a001c003033e0f8218fc0390766159c279857f063e14c600185178a62113402887f320ce) (ReplayFast.packedGroup 6 0x30d419d8726813f025c02380070856027c05fc5390a76310204fd29d1616159c2c188930f8a221c416937301be0ea42b9809f162d025e05f8097008d02fe0258047253a001c093818b035e10ac05b8b4318de0ebc9d880df0ace160c444886701632d4c256864708c210fc1644097800e06bc1f0404b800e06bc58640478116011c3d98419000e049c1cd85bb251e00544b3804b06fe025c2ae8193103e05540334097812e14e429d86ef02b231aa04bc63509520564275891a80cf025c0b6404b808e1ecc003801512ce159c2be804b0f3a11cc11f404b824e06bc00d80a102da04ec11091a718de1b742758450808f022c0238007058a06bc5af804b0a722d52023c5670afa011c3ce847300ce02c4072868b090602fa072c53d0a72312a05fc56701620ea497f831f07061412058cc4d18aa314c14280f480cf30fc63983b700ce120c3e54047800e15f40d780150f4a30a434f80471636259c025853918920a04618404b8ace02c42c14047800e00540d78c3f1872259c29c8066800f16ec0238ad7000e012c2dd80b9220d02c6208825e811f116c627404b808e10640254067a9c630f2025c567008e001c0258bab0a7223e4443906300ce1af40e880b117622e941db87cb25fe4e2446b93750db2199409d80df175a09240c4841d1ff21cdc8e9823d298e07e2033c567008e012c5d588f911261f14443882d0a72001c5d780671762023c5d38bad26e6037c1d4929d0ae62e9404fc28d06760d3c15b4067808e2eac29c83b70f96067c36c87111759012e2b380070a7e160c443888920c61fcc02586bd0162019c9b985870b12037c09d810b10120c14105836705620aac308899902d9019e0458007009602c40e885670a7e160c443804700ce30fc61783af291e04ec3e586d919cd019e0c687970a02036428d85191dba26ac05f8c448097159c29f858311121fcc0238007073a012c9b9858901be042c033809f05a2054c98a926b258e1ad42e5409f808e0a3c04f89d3186203fc619409f91261f142368c4913ce0a52033c3810ace14fc2c188930f8a4e9c44487f30b1252b401e9373014a221c831858701f6019c1d482df013e05143f4820d037a27bc07e89e6813f0e0444987c508da12a4629404b8116001c02385670a7e160c443809f01ce012ca718007008e027c2b3853f0b06221c1dd801503f22c6a025c39d0e820b441e0811b009639c49b08bfd01ca30fa073cc3d18a60eec0fc8014813f011c003808f1876001c1e58047186e14fc2b3858311121fcc0f14047813e16ec55c82c5008e16ec04f800701ce14040868bec81cf001c04f85bb008e07440738bef05522faa073c007008e02e61dd8552808f0b142dd809f0f82011c1e080150096022a023c007013e16ec1f580b9008e16ec57640b98b76023c56f40b1873a1d0408d80e6813f0b140588ac90162001c04f839d158a1e5c3fa409f8162027c05c41f99196418c733829704b2096c0fd81f90b6e10dc10540b98a722b4c00a8acf12ce140c8fd40b1813e001c05880b90ace0aa45aa850116c102e605c856705522dd400a8b7116c2259c045863506f2267a05cc53f16ea00545b8937b12ce2d1a058c007013e02c42b382a9017104368ef86bd073a0c5c3bf864b04e902e635e839d01164a3c8ef80b916a60c5c3bf864b08d21d8420d80810b4d02e635e8459031a1e5c280851d0e6a1cec5b586d9245a510431740b1813e001c05885670552140c5c38b6716f20c5c20888f1089616c2058c53f0ace160c44487f3299a0434a7680bb110e418c04f828f01622e1c49580528163027c0038015011614fc2b3858311121fcca7680bb195a53344439063051e02c405c817f8782012a058c53f0ace160c44487f3299a0434a7680bb110e232c1d7906b2762523c49d829c813f0b14003808f01622ef4058800703a2027c2818ace813f14e42b3858311121fcc04f40b1858a001c058817e83a30f243c486bd0c720d242d085190f0a48b439d417f811e2d52058c0070a7e159c04f87f311121614149808b10360f2c275409f811e16e41e5808a811f1e342394007800e023c2dd8ad6811f001c55e8007013e023c2b38b11163610349c482f9011604ec085928f010205b2047c007157a027c0038bc5051e0b7c058808f02fd073e1e783e0811f023c20c417f87520e3c39e856702e2160c9b9948f11121fcc18a8295052102c600380b102471064586810783d6022a058c09f071e159c0038bc50b0622243f9906703021d34085869f11da2c340fe88171615027e58c80078b76001c55c8007013e16ec058833107162b84322848115da19dc23b40b1800e16ec5754007813e2f142b385831112419c27480b1013e2f142b3858311121fcc4439063051e53b4a6680bb16e624cc08682c516ba0e440298b890246001c08381d082470eec0bf40f9a3be1bb420786730cda212407c93350e6d02c604f8bc50ace0b7204fc5bb01622ae405885bb15d602c42dd8ae30b7602c4281812315d22bb404594dd013e073c42f8add0956262a091c7c1011f023c04540b181622b4411480b10ace022c569812309c908a6058822927aa0b149ac8bbe845302c42bd420585224e22058c0b1040a159c11482a901162da48ef928f082212bc478808105b610ea114c56701164a3c04f887d0c8a0b6426e83af016e)) (q (ReplayFast.packedGroup 6 0x5242066c2c305722bc205cc0b90009031e44388890fe64eec13f8ad2817f159c3cb839715820aa459a802327be421c325861f05e6022a058c4850fe21fcc4658889011610440f594eb29ba2bb456e838d076212bc0e040678a72044c033405196820144560408395b62ba40038ab8803b2b6c00e8b3480cf159c2d28582803b159c29d801c800b02fc5868067017e001406680c70ace04a40458cc307d2191c256885f01ca03a45ae4005810602fc0028b5b0a062d52002c005010615f406380e70006019c04580bf000a020c00a857d05362d6c56f8c6f0ace160c4448867110e418c5998b5501ea02dc15c8b2101620c4406f83d5168503d635385670b062224436818b0216059428984da81cf197c3d386472091020e05f8b0d017e00540638083095a08541a84083810602fc5ae408380ce022c1958015017e019c0028083018e05cc3a0855f01160474073853b16be12b41db9053084a337436c80df0cca339c100848a81cf11741618bc681cb12b422f89a6819b02fc00a8ade818f02fc0028b52817f031c05f82c501ca0df406640e5858a032a066c3a90ace269c443889320c61f142c3819d0d324e9c09d80df16160cfc61593db15dd032e0018b08818f0b140028b0e817f0b1400a8ad6815b4f2445e403b968a023c57c4005817e2c3400a8067017e00ec045800515be159c26780ad047d001601d808b000a02fc03380150fc6088426b8adf16aa0b845ad40058076022c2b9888920ce21b43a180bf00ce15740b98003166601ac5ae87e310fe2d545ad85390a061a9c22083b300b212dc26d810b0316033440f8005185500ee05f8b0d002a02fc5f780670aba05cc001857d15be2d7c06580c70f4a4cbc61486510075032e5ae885f00d612ac45e81090115031e03383a30882022c2b882210de6339c41d872d0b8102fe01c80be8077022c220803a817f0b14033801515ae2c442b383a9017e2c6c06388f9011602b420c40c780062c24444889320ce1f1464694f716322c5c1a48c2a817f2c4429c83a90ace000c58480bf0b0a022c0638b19191a22f4465868303dd031e255855d0e820afc220899f11e22c1c23c814e817f0ea42b38003059e221c254906311962c2c0ce81ef05324f2458340bb8ace14e447c891b0a121eca056c1730aba0ecc25f85770e86110402c86ed06aa339a04fc15708cd025e1448ae0811f4d04332895280cf00548834053800e100a028c5670a7e160c09c8050806703ac019911880a3221c831938911121fcc29f838b0b1e53b405d80fb20c605c439f83b7037e014a025c15509b1011e1de88ce8073133c045403796d60aa458d401b957a0ae455f40158b7613fa003d3bb0fe62224281815f1009001601086770eb611049af400385be000c2dd8007002a070c00d907b03ba076c00280471571006e2dd857d02f61ec42dd8007002a070c002801b15bd005604585bb000e001401c8037009600540bf82c517ae2e345ea8bd30a7a032c712404b80720f3c2dd91088073022c0038175002a00142dd857d15be11cc047879c800b001c00286c320f6070c18381dd0072011e6a18813259900e62be85bb000e00140e181b7003741ec0ee812f0d86082c18383910776514416a82d30035001600a804b012e00e416280070096005404b80510072159c00288bd01163894023869f2906269c6214039835e00e45864051910e00141628887000a005404b804b0073014404540059196418c0038015000a161c09d812f27d50016003812f002a025c00281af0096019a002c39b00720014935406787c2019a047c08f013e197a04bc015000e16ec2be80ad0e86022c0db868d0096001c32f8096815b012c2dd857d0f3a11cc0db409f8e8604bc25c8573011e434c31e8035053d025e045808f825e0e4410f808f012e41bc18194cf03ba0b54424863a812f1b2c35b82b4811f08e435b820a80cf15f43ce847302c5012e003804b04e200da025c0070b7615f401b9443036d00de00386c9025e0054183888320de082c1b382d505a6077400dc84f089d001e2dd801b000e0b1456b40078b76006c01b800680730e6c16882a30482054c7c68030806f06bc56f401b811600dc1628037079e15f4003801b0072049c07c87a323be056c9478567073603940258b1b0e0a221c2c280970956197c20890470ec20d72025c127009612ac050862b27f9012e2b38585110e418c1f140378116019c025801b251e001c01c81270736023c01b80979c1a15740f3819306ce0dbc063881f09de49640b640378ace00da047c1af000d019e025801b000e00e4028c567035e00dc023d28f024e0e6c706855d0326031c40f84ef00cd00e6093855f03161af4268880929764b742f488128037011c00d81cf003601440238007024e025c00a8039011e12bc276408f86fe159c04785390a761bbc635833b014236d40f0408f86fe159c050816d0276078431a8451067613aa01cc007002a025c093808f007210ac050811d02da04ec05f809f011d006e2b3801b000e06bc11f401b80a2011c0038127035e025c00a8c7100360284215816d023a31bc09d809f86b61142028c0510115025e22480ac80a3025c1628097079e011c2b9929d0792159c003857d013e03943d38583269e1e0c444888b0cda1b6483387bf11ea039c34f805103ba4d92073d0d118a2) (q (ReplayFast.packedGroup 6 0x26004802f06ea0d8c01a863d068901fe0bb85290a5e05e401884ef00fe13e208ec0bb01ba03d48bc80e6822f233c469862f0fe6419c40192a7040904161c78983084e137445e803d20c606fc0cd8105033902568f987fb1192260a008c4b90aa21d042b5887900220b5c29a8633022e23d444b81490c1e0bea001c0030129043e0019468821b000c90441098006248a083c003169503fe0018b6481fb000c28340f98006142a07ac00316dd03c60018ae681d3000c58a40e780062b32072c00315fd03760018b7e8187000c5c140bf876e15a413188cf0ffe22840cd86d9064502f62b4859a8137026c10c82a30eb5026ea0380bd03ee075c14390770bba026c12340bd800a086405e827b03ee090c05593f2817b501c10c81f704a602ac00f940322ee4fcc17b81d720ee177412340b98bba41da05ac5510f2a1652053c7450e8e11a204cc78f1272146c2c9808a804b07541cc907f04aa49aa002c005004a0b4c2d1405f8a960e0c39e88b324ca07a402f8843108a18fc32187f323e6043c1718839014e030c3ea82bf0f55021e1fa8d4d0ea6138203ec003000a06c405e40218eee01f447a4005835e022c05f8087000602fc0d28021000a02d40d88b5917062b9c04c940b058e2bfa05ad359011500160458005063a176c01040878dda198405a402183620332002c005017e022c0108087016b1bd404cc003034a06c459d8b5917062b9c5a580b506fa38dc4258098816b000c0d281b101162cec5ac8b8117062b9c5a58b6506fa38dc2a380991c524342010c02101164d6405f4021834a022c05f839f02e6039401080b902ae05a40b2814d079a115c0c9851d016a021c27a80dd0c4a124205cc17301160e7c05f81a501ca008404386f5079a25541cf851b0982124c25a4087810e022a04cc003167602e45c040218042055497280990dea50ec1e6813303b20372072c08b0dca02fa043d2e5073e46946738ccb09bd00160d2808b017e157c152866106ca135c27e800501ca10744a68ccb010d03962af83650cc20e7c1e685710de603c427d400589fa11bc04286171996061c002933f010d02fe0d88003019a069457380e7170615a40728b8116762dfc3528b5906820df405f8b650a8e190c30482c70d02199457f8ce1280e2d2a073c0e502a20332072c0e501160a943d2823112a9039604580cd054a0e7c0b9812506221a6c4aa40cd80062ca415f8b58819715b429a40c780062cea05fc0030e921e9c5bf83410d4a0b1458a884b265902f658a82c516b102ee0018b80817332345b740b180060afc594409780062ca2033c00316b1001e3a0800700cd020e22091c880d7419c4dc40678732090408d82d124d6054c0ef4053857e2c8a001c21b000501463a0855703e1011e33686af072a1cd201fc35f29d100de26086c480470e4424b401d86fa111a00ac5410179001e0bb836a800b0da433d4003802a000c00281af000e2b5c2b385170006014458740078006001400380150aae07cc56b80531635006e9da803e8007001c01b8003003a006c028804700ce022c25c91a50db2115409d8567000a06bc01185310ece2cd45b48b4500d60ebc47b4067970a0cc45b34037800a001c028801d0036155c0f980238ace014c01b401b80ce006c00e8567000a06bc00180231581019e00383f500ce006c3a48047000a06bc00a800305862aec0508577095e1104493837b087a32fca338cf32a1a0fb409681b280cf006c3a48047003a00140d7857d0f3a014432f8ad30c8a01ac82488bd159e232c45087192009006e00281af15a2001c00281af00a2036400d9307011612e4362812d0489014601c8006808f00140038051003a001c0238053a6da022a023c007003a0014a21804700a6159c006803680a7159c154803916d101463c88464808f00140838007000a510c0d78ad10c8a000c56083851a0600742b38ad30c12199423b8023834e2b1a00ec007002a00740288aeb001a025a00ec0070aae00140f98051000a001ca21801515d20074a6e838b0a7e2bb41548ae10116008c023931880a3005400281af1571008e2b28cd120d62b6456e815710ad007600a82c315a9001e0038b11004600740038005079e032c0288abd02460e1c0334051800e00740658abd01062c6a00ec01515ae001e00281af000600540028007003a2b8c5648d0316e22cdc2b382a916c201445ba899116e6454c42682c31c1222f40458afb0216418c4cf80a1033205b2028c56705522d841db83d90115007600281af0039008e0d78004803b001c0028015000600745718b7300d622f404581eb04fe031200ec005000e00545718ac90ace0aa45b080230115001e00281af000e000c028801d0ace02c4029814081632cfc1948b3c80a300140838003000a001c00e8051018a02c4041d3bb01061fc2058c4e9117a020e13f808a80a32cfc03588bd011607ac13f8b40803b000c00a800715d62ae49d78ada800f00140d780b1010600740028015000e2b3c2bf85670526031c04540078ace001c9dd82a916f21fc43f98b671112156c24780ba803b001400a8003167a2b04281805113220072041c0b1002a000c04140238f2e0e5c01193df210e192c30f82f2816300140d780050006005405880bf011607ac2b387970a72031c2c284ab0172033405090a50c5642bc21d86f517ea) (ReplayFast.packedGroup 6 0x2b5c58d80e5028d048e4279192823f0aec5af411d858e038208dc2c5161d045e3c58f5e821f10d424c843a82130e041bf8abc820f371445940cb8d22509a04ec4410962464c6738c910f9d00de04e803711f502c63ad80cb016222ba07fc25904a6034a07ad14d10f503c63f780f881cf17dc38d80e681d700542c640e98e4217dc073c0f924a24582072c01b1085019e03386fb02a1038e1638ac481c32bdc15e8b2080231e2c008407d879e01f201bc027006d00be2ab802e81bb04cc00140298052000a06bc005299503363dd8002818f029c46f4099813205240f581b7018e07ac03e40c780061e3c09640c38c0e0c6a02dc05b083e108c10793fd011502ee0d880028163130c42740ad8986025e065800280cf11d40a8406586ee395423e84fb088619c202ecef50083153c00140338a9a000a017c6b31a5d003e019884f01d500162a88003801e019c0588003058a0b1c074800501c9008e0da800e803715a41db906311964e243b8813b0db225ac04540158a363d92007c1af0007042407380ad01ba057c078801b020e00bc16f80150a960e3c00780c30006045a007c023077e008c0178391001e0f5a00ac02f0036022c011800f02be02b4073801500820334074404181ce02b40af800f0046022c00d802f0ac2005605d888101ea0b7c0788107075e037408480c3000615a43b8862f119e234446987f30f7e200c9c4813d027e01741c580e908e2010407f8097002a0af407080e5041a09b40ea885d101a102c0e684111f11017609d85450302042c22293eb01c900be007810f0045006e011815f01e202b406e8109001e022c7af80c301ce00bc063801b01760e5c937402f80461c54007c00f0047057c0db400f8246041c007809701160c4407380ad02be048c083800f012e008c04580f1018e030c9a9879d27921fc49dd80f5097200bc12983ad081201742a480fe805f058c0724023801e025c091810702be03c405682d102a60e44032804101d20ee441a811b024a4b1c01791fd004617c408f82c301c9008e02082d10722030c3ce89670b6e0394011936104063a92007c123020e039c00780c701ae1e3405d93af01ea1d9c04540d781ce057c078800f018e030c3348ca50276035c085816d0142049a06bc56919a2233c3f993bb01ea0e1c0c0817d0a9202dc49380fe801f048c08382d107220a3c056800f0f1a15dc06b811d021637bc13c82b9080e03a206bc12f05a20e4440b92c70d6e09f435f808a801f039c0af80f10246041c06b80ad0212030c3ce8669001e4b8465287f301c603840ac816701e905662a28181022203ec1ef40d785a20e441dc838f071602ec074878d0186003c3f982bd04ee039407a854501ad048e0af80f1015a037407383090246056405d83970f1a030c0018569057a3344334862f0116039446788d1194a1fcc4178173018e05d407a854502f60e2c06b80e882f7151409d8cd1119e1fcc15e80e50302042c9f54173875e0e1c1668337049612520acc0e7015a048c06e816f0e7a0e3c0ac80c70d4a420c45e88c3118e414441587c3049a093c998859d01d2072405b921882b302b4073883501ba05643fd88c913064a9c04580ff0d1a03d20acc0e70246167405b812702b20ae40744127857a039208bc1172621048e04b830902be03c405680e7024e1e7409180e505864edc0744163858603a2091c0e7015a057c07881270176025c06e8123084e382432286a501d201040634123824e02ec1c7873d0f3a20d404b83af01ba05bc0918163018e0b3419b86a5210622f446188c7107220ac3e182ed0b3a072405b82690af203a20b1c10b0176025c1d7804101d221f419888bd01fe418c0458163032e037c7b786770d1a14cc6f7416382163702093c09707760c2406e81090f1a030c0019449114218bc04580c7119e234c0ba80410fe6200c07a80e9271215141c5813d030210040c141238e921cf406e8393072203a40638123059a0cdc35288c3119220fc4158358815b057c05640ed87024344405869f0c7a1b7c65c810b030a08ea066c2b90dae025a056c1b7015a033405d8797057203a408780ed0115033607380f1019a030c0568109029d02b60db80f1019a030c1db80ad01fe039c04b83bb0aa6041405d40cd836e0d340b940ad815a049c04b8163069a03320b1c16302e71e440874163857e019a093c0ad27aa06da081d3bb2126072a056c0f101ce042406181b7015a025c081814f024e02ea081c0ad012e06dc07880c301ce0424280814f017502b60db80c301e2039c1dd80ad0a02010405d80e9071e21f408188bd25ce041a056c1b7018603c4073816327ea02ec05693c70c8a03a20b1c1b70186041c07380f1021e031c1c383bb0f2e4b9c05d88bd278e048c074414f8a9609cc0a7401d83920074414869882bf052404540ad815a202a0adc22704563f6a065c54f0882032a0acc3f3097a02ea0a8c651125905260d58e6303520332082c38f02920412015c2bf0055053e3349345194a4b8418988ce820b15a439f8104829b15441b641498ad251b20a0c34302730eac743405780ae0f6a099c551125104b68ef83570dda1ce439a85df04f904160b78643020904a60d58ad680cb0b440329314817b12cc05e41278f2e043a091c0bb10fa048a092c11b24d5048e0d780e6806b12c42a7846b0a41)))) (q (q (ReplayFast.packedGroup 6 0x23c48d2895509461fb4004860d02ae18dc063409f813e02ae25f852b00f2044c04c813d0822464c3f6812f02d2036c05080ab020504be20893fd0ab21ae204fc09f02be04f420891a512aa1fb40b484350bce23d457641138202052203cc099027a17940898137006612e40b1804b0ea6197c80d865924960e64097807906e2539209bc5d9026e001409241138bca02640a38753099e430c37f86cc813f057c0118adf07561dac04c815f004618f405d813d013e1d243cf8125028e147c29b865f287223243e2838315d22ae415f828d06c22b6456e819115b5027e04c815f15d6027c00d8657017d027e0af8aeb027a0014092875301762ae404c8ae90a92027c56d83410e2e042c089814915c5027e0af8aeb01321dac05d8ab9058a019c3298549089a04f400281250ea60e0457483ab02ea38445718405013e2b7436e833b051a499438b8847016e042c3df83ff088a099a04fc09f000e18040814099813204f405a815f004602ec0a78aeb15a22e245ae838109920b141638b191606094ca058b4f03321fc44218699167e075483f907b016e3b9c5b94199827a418c46589ab1cce235c14b852b01be0a9c252414f813218f40cc84dd084e202c45e88c920c61f140ce8adf120e2d7c0a7803c833b02dc04c82bf058a0b1c0cd8ad515ae0fcc56d869910622b720cdd063016e0e3c0b7873d075206fc01e8b05163604241f98b510d322d0201ec03d0669066631e809915722b1456982bf058a0b1c1c18abf157a2aeca058ac31c6e26e4a1c801b0a86133c564419789720632055c5dd0cf1000e0558002819b0334001400b8016000a0a6c14d0005064e7ba800281d703ac001418da48e000a058c0b10005027604e800283174c240014015802a000a01ac0350005062649880028023004400140b5816a000a05ec0bd0005061e9a88002830b0f1c00140a98152000a0c1c879000505fe42d800282fb2494001417b8ade000a0b9c8af000505b64a1800282c709bc00141618616000a0aec8e30005056649c800282a717f40014149a9fe000a0a3c7cf000505062908002827f16bc001413d8ad6000a09dc56d000504ce3c58002825b12c400141298f2a000a093c78f000504962ca80028237130c13e4117800612c42a7865105e1041e0b4933c820b226c30e4103800610442e940f78966000a076c5dd11cd03968648002805b03dc119802c81bb05a4a8582fc8167500423040ab816602ac86540db8bce08b2066c4c10b1902960bb803080fb16ac033405789a643aa029cfe5085e3f5a01dc3b7020900a65a38b3102062d3a00dc01b00462d4a00dc15f15c200a405d8ac700762cd402b8b69019a2d9c1da8b4500360d0c57c896700a5006e01480bb158e057c570803b166a015c5b480cd16ce0ed45a2856907020ea4487800302724e9c08386d90116210c83188cb00362d842a2871724ca0444052871107a62c8a02bc15f15c200a42b480bb158e0e0402b8b451c6e202c03e867f261501f601d8b3502be2b8401480bb158e015c5a2815d161e0e0471b854b06724dd457c87f101d9015e02b8b67005202ec563815f15c200ec59a807d1ca205841098b2280fb02ec563815f15c200a4587948527920f7202bc02901762b1c0af8ae100762cd41da807d168a0d0c57c896702425212014cb6b00ae00ec59a83c500522da405d8ac7058a2c3c09082c715f1015e5b5803b166a000c5a2811f16ce0cec04580db16d21e2c06e90c10d6a015c05f40db81762b1c1c0815f15c24e9c42283a9000651e41318b6080fb057c57083a9000651e42b180e516c100ee001803b03622b1a01dc15f15c2008c5a983a90076000c1b08b6900fa2d842c082ef16d6022c08b8b4480fb000c01d815f15c2008c5a983a906c22da408c884300362dac3c5874a8077008c5b3803b023e2daa01dc15f00762da416f8b5300fa2b1c5b380030f2a2b8408d849f01b62d8436c93e48237057c5708b53057e2c8c19f833315f22d14a05811a80772d9c08f8b6b00462d4c08d8b5302be2b841db8171000609840d88ac7057e017c68f8b23067e0ccc01d411f8132022a084c109023e2d0419f8b05078607dc237808a823f0f3c1628b1b02422c140b0811e82130e0c1e881e9021221143548b4103460e64266410980062dd41c183d1108a098c045400b88fa0ddc23d85250886002c2c640bf858a019e0018b170116008c586806703622af408480bf1622049458d878b16324b149d788c916121f1494e846d161504960af8ad7076a16045858b09024a0afc583412582be2b5c2b489670e222bbc36c8140817f2c5c0458023161a000c0d88abd0212049458d80bf02ea2c240a388430036052456b40bf962e022c0118b0d000606c455e8109024a2c6c58c80bf0251049600180110ece2c645858263068d019e001808b024a2c4458b8023161a019c58c9471036206ac55e8ad7017e098c58d88451ebe0a345854125962e008c5868067163251c40458003258a419c0d88abd024a2c6c7af8b0b074e1f82092c00307561f84a3c93af16160d0c58481ab15de2b5c4b38213160d019e011808b162e02ec55e81251622000c586806716363d7c58582ef16120e7442d8c2a80cf000c0d58ad70b020ed45848b0b21820cbc0338b0f057e00ac583834312ce2bba092cb0d0006220458481ab0022) (q (ReplayFast.packedGroup 6 0x432022c227046a3dfc7918ef9008a3e7a02dc05d00b6015a02ec16d1dc205ca02bc04307de0392001c0412626139c0e284bb0a46050c01885e5000604c4905403f807e0cb400c82a106e645ba029c4c500f1013e0af8ade8087010409692548043056c7b54013857e2bc2005c049008205b492a80732312177400480b0800305ac0b480a10042108c0c984fd29ae0334296852f097e002c0298001085a23ec04c8013009e3e0c7dd82251e1616a4898832500860c24a75825900c6508c812404f814200840b48423032610b406688fb0132004c00080530016535c25f852f0a5a10bc27e816b009e16a48988325061253ac12c9423060a01747c28ef31f0e1c8402b405d80ba3c3481482e500d9017639081c7045e3c3c1738c02809f3ef477d8f5d0e423e2c87780f8802730b496880c900b900060b5816900420284211842f0016014c000804f0026535c25f80cd09fa02ec011842d11f6026407580a300ca3f147e186851f7d01960328f2d00d2165c2cf85fb1f9245f48c6870d1f9603e417484d3011901a607d806f010648ec42e886121da03e407e833b067a26d410381110419019639085f701f221cc89a916100de3cac3428f2e809f3bf47768eff00de03a2009c00102d20284010842329ae12fc28d8193019a13f40b5802308de0bf41458703085a23ec04c80eb002649aca1387690f3d004e2f78c2d25a20324032400180a605a405080210846535c25f852f0a5a13f436c8193085e0334027816b02be079403b85a922620c94216803106121c04a7582590132028ca11830500d2004c39085f701f221cc89a9161000201bc03881c701261a1479240719dd6018c777401380263c6477c871f05ce2f9c3318c648027004c7918f9f00de03ec38f80f080270b940098f5100db1c7c2698c6280d301a47a58f131f32004e03780fb002501a60368ef71e2a08bc173806880db17dc0418f211e9e010c0314053801600840b480a1084610bc0b580531f5e3c0c79a8fe31fea16a407d806f0bee0c24040405382d202840108423019a23ec051800b29ae14bc21784fd07d205ac03680531f623c1479b81e50b5203ec0378f730612004e90281b90086004a036c1690142008421180cd11f6002ca6b84bf0a5e14b427e819302d601b47d58f0103ca16a489883251eda53ac12c9423060a3fa438d84d305d6318a036c16901420084211842d0132033447d800b032605ac01185f700da16a418494eb00e2155403e8f3b1e0e020e91d806f240101f6073806f1e661a1479c4071885a01f2036c42d1f5a1a147d9400b813e01b43018071010606ec0b480a10042108ca6b851b032610bc066816b004610b447d91610132217443090ed01fa02940058f36814b180c038916110c243b407c842d085e039c052855520021a147f740a58e1a01f603e805c8017028c2178f0501f6134c1068ffd0086155400580b91ee5027e036860300e2020c0b480a10042108c0668023085a23ec8b0809910c22194876914d01f21c3438f87210b3210b421194d70a36064c2178f51013e1552036c0a5010600840b480a1084610bc066816b085a23ec04c806d1e823d0c39085f90446172408280f880db028c21681bb29ae146c0c9842f00da0c340558f0d01f6481407887e90e3e083481480430aaa002c7c280b9819230b2055c7211d9603d407c40a58042108c1f48053085a02647f086851fcd027e005807d819201f2041c021084605a40b580831fc6108c1128f3f07e23c2a041c02102d210bc0418f4b085a02647a386851e99020e010842f0c0601c40b5808322c20c340f6886110ca46a48a6814503ea03ec0ff4083804210bc7fa842d01323fb43428ff6810346d48b040218822040c0b480cd29ae146c27e80a10176008c09e86070862026409287310cf2495c01082510f3e05f40a6808101b90086218816909fa535c28d813d024a1cc429584bf22fa464a00bc13d00f20294041401580424cd4010809f251e027404c813d01720054303831927c645ac25380d70155005605c815f013a026409e84fd09ee48940b48015097e1e7c06b91930916048c748801706a6050408740b98042027405c84fd02d204f427b84bf244a045205cc1530e864a3c303862d27d602ae0508155086a04f42788217060a4b4403c90fa8043027c04e812b013202ec09e816b02ca535c07584fd0a3614ac29784bf0c0e45f425384350bc200840638405086e341ca6a8376813f4a3c04c80bb027a055c128832f29ae03ac27e851b0a5614b4297809f02d610d42f080c70cf21e7c06b875718b63324121843704ba47fa04fc32f02ae4cd49f5862c813b04040b184b9013205240c685eb07fa0274210815d0326181c0ab84ef00424f8a04ec4b90822027204cc04b013219440a987410082110406d852f097e0544007841b02e612744278601020e13f204cc0990bba179c0814099804604f40258041024a02643cf809f0882036c25f864f083653ea04fc65b213a027a03cc04102f24222025c0790226057c09e8411015603bc3f6804b09f213dc2ee80b90cba05a400283a11fe204949688d5d0af232448d040ef882202ac04e40b98bba02e432c809f8c66464a04ed4d702d210ea01bc099027a027c06d84bf082223c44cf87ed025e05a401b80ef0139036e0258441028e010404c813d0822) (ReplayFast.packedGroup 6 0x6fc01e400f817652da006c0090e1a02ec00b800d296e0f3c07182c5001d003638680bb002e000c00d8ac1001a0df4422906719ee2b4415f8abf079202a405f401780121c341628067002e0e8409f80a9026605fc1b4818b0d3e007c15f8283163e007458e401f8e1a0b14033801701520da41d0817f00120f3c83f800a802f1c34001801b058a019c0048017003e022c94e8b4f08da21143f9848902161a541638b02803f005c59f8aeb023221143f993bb16e6000c00d848902161c3416280670e1a000c068808b0292065c032809d2072107c91240178e1a000c00d82c500ce15243a18009137223243e282c713420afc00b801f00420c84598809b15e500860018ad501362b7200fc2bf15b20c8458e4017802206440908af080232bd48538b1e801f019c8538aba8013000c05d80d9016e006c004800f004200441c08549034252b419d87fb119233dc013801702be001c03a401782be2b72008c0bb002d003e00180bb01b200241cc8011003e0b449d09177001e0d0c55d8219296d003e00180d9075202dc00782bf000e2afa00fc0110752000c05d80d900120e6405b8ac30676003c009817f296d004e05d8ac306762b4c0268569114204e4468834f105e4bac16381ed1576028498b40118752000c1e780bb01b200241cc80b700360e042a481a1295a0b1c15f833b0fe21fec83188cb119233dc0088b1f169e05fc5a888d701be01140454011800602ec06c80d10732500c00f82d1274203542c580af11560044581809b1659004609d800301a20e64002874102ce001c29a801315e22cbc25b81d511421c642434009800602ec06c80b70036002401783a9002215240d094ad057e0cec1a087f116622c74465808f013604fc5a04011805e0ea400480030176036405b8ac10682003c0088ac3027e2b4c15f940b157d004609d870d017602dc01783a915820d040078741000a0654006884510ce000c06c801b07ca022c56980110266054c0c18ac900be08c425585410c7a02ca017c0b70176000c00d8021005a068400b402d8682057c56d400f8122000c00d83d1034221140358ad0801302ec05b800f0012008600180d9016e0f3c00d83a5004202a4013864309ba005a013c15f15d500860af805a802f057c55c400f81760ea4004c2c70006006c55d8af306820682001c00300720024021814107ee0fe400782570192008401888fb082a005a010c02d004211a42098172801f000c096804f008205ec05f400980121044045400d95722b3c08c8ac0801300e400b8003025a054c220800d02da05cca7d80730012018c007864f097e022a007d467231e10ca006c13b000600e409681530e86104420a841308460394024800d071202ec069802700a50036064864f005a00c2001c147006a013c1e780030f3e051c0968441124e045c1bd83f500ae00cc3a9802f09ce11fc0074003828e00d409480bb00aa000c01a8abb001a2c0a02ac0a100d100fe5698b890a960c8402e8b87066601b45a8403580ee057c02a808b006a02ec0968099028202dc01f804f07562b8c55c8adb0a8a4ebc9328aeb068206245744035825a02ec01a40778176022c03b812d006b026401a899e80ef051c0968001251e02640a080cf019200c4972841d08761cc400a405995b62cc4a058af280ab013c266808b017601dc3a081890cae04ec0008041088204b4021814100b20154064899f08220064018801527d251ea03bc08b0176013c0628399000604b458281d501320afc6748b2e80e300fc56f404f804604b404580bb158a013c5af815316ba01040bd8b5b013202745aa92a7118e1f0c2ce80b70281013e011804f00df00fc045406d82c22b4c0848b88807b4d1401e405d858a0172019c033010d00560118014804305dc0104069825a0302032c0332671018e02083b2805b05dc016405f800a251202ec17100bd016e02d83b707522d7a02dcadf07562bb202bc6570b21011607b8056803303dc9fe401781160114220812d0276128402093fd030a0fe44aa927b0c0e01ec00c8016808b05cc220812d0276128402280f300f6051c27e843b086a1ddc39880230f3e30ac44f80150195011626084bf02e61104096813b0942010421d84350c0a178402284690fda11f2026c04d15a5015e2468e8080272c9415f8b548017002c00980e0808b01541fd403f876e02f2016c74501590086020811b0765002e108811c8007008400584210846000c75240218006084402b84530422015c0058003085200b2005c147025a01041088021001635bc04c808a801704b40af80bb02e605b401f84350996517400586050ae900fe096815f017605cc0b68055257200fc21d807307ee462433a8575016100fe0b6812d01764ae402a804102be05cc09d85e10c0a030c89c80a7043a05ec04b80b123c651841a984c4804305b40968041115a18f46b7804300aa01fc045401987ee029a001c21100ba000c2108211000601748de87d107820214096813b0082010c8dc85dd01da186404b81250186453c04c8019016a1ccc01086b1046e033c0a54021a8ce126c13240038422016c02e91bd0fa20f04042812d088204ec020844d035a022421180432372074c02480bb013205ac0b48003024a03fc01f818f008a00840318c9d045621547fa8f051e6e08247fe40639ee63ddc7788f710e36))) (q (ReplayFast.packedGroup 4 0x260018007003600245758ae90c8626e445e88c90f8a137404a819d011500261d48003003615240b78091000e002442188450fe6419c0c094ad1372005c0058b848013000c00d82c5000e22cc1638009170a2c642648b0301362d3c1998b3f214e02dc09a800b823e2e22004c2c71166000c003801b0c8626e426e8095117a02dc00483330116067482d8b0107e62cf2004c0030036190c26e80b7137222f404a803b057e0b1c16283a9000e0024036819b15ea2c7c5858127030e0fcc02380288013000c82d8b4d1602026c595400782be1c3405f80bb000e2ae4007800b00120b1c3bd8abb001a502c56083e51585003605d80071572002c00681910025001e00583cf001a016c004870d0006006c0038011058a23140338aeb01160e8484580f7006d0046003800b00121c341a1802d15aa429c05f4007801e002c14780090e1a000c00d83b5005600ec16283430682019c02c90a70022001c581400f8e1a0f3c05d800d15a6000c16280670012016c576800f0742002c12982c701a2422c1418b0503ae07545a08119108a1fcc9dd8b75260e022c02584ef00a1003e001801b15a62e2401f8095058e2d0408586951609002e007800d00121c341e7800300360b1403382bf00ea002c59783b500562c7c1a080251639005e46590630e7e) (q (ReplayFast.packedGroup 2 0x22c00084110032094400a8060800f03dc04e808a800b000c011811f16bd000e0018005000e002c0048b8702660562005c009000e057c0378ae88013000c002812902b1000e0af80bb000e0024567811f00122b4c0048ab90006006c56889b9117a232c9a28abf01220f3c07182c51c6e2aec55e940b1585) (ReplayFast.packedGroup 0 0x458023000600040af80708003008c002800316be001c00180bb01ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37618 : (runProg 6 (evenMask 217) (s37618,get4 s37618 0) p37618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h24 h43 h56 h64 h72 h76 h80 h92 h100 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R Z7724 u92 92),(R u1 Z3 1)⟩,⟨Z979,Z4376,Z979,Z979⟩,⟨Z1756,Z5345,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z6570,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R Z4652 u43 43),Z1141,Z1141⟩,⟨Z1976,Z5954,Z1976,Z1976⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6710 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4002 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1355 u92 92),(R (R Z4796 u8 8) u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2241,Z6150,Z2241,Z2241⟩,⟨Z3044,(R Z7239 u92 92),Z3044,Z3044⟩⟩,⟨⟨(R Z694 u16 16),Z4211,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2457 u16 16),Z6392,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3259,Z7531,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R Z7775 u64 64),(R u65 Z25 65)⟩,⟨Z997,Z4443,Z997,Z997⟩,⟨(R u100 Z1847 100),Z5409,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2663,(R Z6602 u108 108),Z2663,Z2663⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3823,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1187,Z4698,Z1187,Z1187⟩,⟨(R u103 Z2025 103),(R Z6002 u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2953,Z6809,Z2953,Z2953⟩⟩,⟨⟨Z492,(R (R (R Z4028 u8 8) u43 43) u72 72),Z492,Z492⟩,⟨Z1402,(R (R Z4815 u8 8) u72 72),Z1402,Z1402⟩,⟨(R u109 Z2317 109),(R Z6206 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3072,(R Z7313 u108 108),Z3072,Z3072⟩⟩,⟨⟨(R u80 Z758 80),Z4250,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1535 93),Z5085,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),Z6428,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3313,(R Z7556 u64 64),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7811 u64 64),(R u1 Z42 1)⟩,⟨Z1031,Z4494,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5474,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2742,(R Z6638 u108 108),Z2742,Z2742⟩⟩,⟨⟨(R Z268 u8 8),Z3875,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 Z1212 24),(R (R Z4755 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2122 109),Z6035,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2987,(R Z6873 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R (R Z534 u12 12) u43 43),(R (R Z4048 u8 8) u72 72),(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,⟨Z1426,(R (R Z4837 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u45 Z2334 45),Z6256,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7364,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4294,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5158,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z6510 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3335,(R Z7611 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,Z4548,Z1095,Z1095⟩,⟨Z1948,Z5585,Z1948,Z1948⟩,⟨Z2785,Z6673,Z2785,Z2785⟩⟩,⟨⟨Z314,(R (R Z3983 u8 8) u72 72),Z314,Z314⟩,⟨Z1316,(R (R Z4775 u8 8) u72 72),Z1316,Z1316⟩,⟨(R Z2183 u108 108),Z6086,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3021,Z7087,Z3021,Z3021⟩⟩,⟨⟨Z558,Z4180,Z558,Z558⟩,⟨(R u93 Z1486 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2381,(R Z6358 u92 92),Z2381,Z2381⟩,⟨Z3205,(R Z7494 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z927,(R Z4347 u43 43),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5232,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6540,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3412,(R Z7697 u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R (R Z7731 u64 64) u92 92),(R u1 Z8 1)⟩,⟨Z984,(R Z4399 u43 43),Z984,Z984⟩,⟨(R (R (R Z1786 u36 36) u39 39) u43 43),Z5362,(R (R (R Z1786 u36 36) u39 39) u43 43),(R (R (R Z1786 u36 36) u39 39) u43 43)⟩,⟨(R u113 Z2604 113),Z6578,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R Z1145 u88 88),Z4668,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2009 103),Z5966,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6778 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z455,(R (R Z4006 u8 8) u72 72),Z455,Z455⟩,⟨Z1360,(R (R Z4800 u8 8) u72 72),Z1360,Z1360⟩,⟨(R (R (R Z2266 u12 12) u36 36) u43 43),Z6162,(R (R (R Z2266 u12 12) u36 36) u43 43),(R (R (R Z2266 u12 12) u36 36) u43 43)⟩,⟨Z3049,(R (R Z7247 u64 64) u92 92),Z3049,Z3049⟩⟩,⟨⟨(R u80 Z710 80),Z4226,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1507 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6400 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3291,(R Z7538 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,Z7784,(R u65 Z29 65)⟩,⟨(R u24 Z1001 24),Z4458,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u100 Z1854 100),Z5434,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2670 100),Z6610,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3850,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1193,Z4723,Z1193,Z1193⟩,⟨(R u103 Z2029 103),Z6010,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2965,Z6815,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4032 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1407 u92 92),(R (R Z4821 u8 8) u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2321 109),Z6212,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3077 u64 64),Z7323,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4258,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1556 29),Z5093,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R Z7578 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R (R Z7826 u64 64) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4507,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5491,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,(R Z6648 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z283,Z3879,Z283,Z283⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4761 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2144,Z6050,Z2144,Z2144⟩,⟨Z2991,(R Z6910 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R Z538 u43 43),Z4132,(R Z538 u43 43),(R Z538 u43 43)⟩,⟨(R Z1438 u12 12),(R (R (R Z4843 u8 8) u43 43) u72 72),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2338 45),(R Z6266 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,(R Z7376 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4310,Z883,Z883⟩,⟨(R u93 Z1594 93),Z5201,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z6518 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3351,Z7619,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,Z4596,Z1101,Z1101⟩,⟨Z1962,Z5660,Z1962,Z1962⟩,⟨(R u56 Z2796 56),Z6680,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z3987 u8 8) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1323,(R (R Z4781 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2187,(R Z6098 u64 64),Z2187,Z2187⟩,⟨Z3029,(R Z7169 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4188,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1490 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),Z6366,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,(R Z7500 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z933,Z4358,Z933,Z933⟩,⟨Z1712,Z5255,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6548,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3424,(R Z7702 u92 92),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7743,(R u1 Z16 1)⟩,⟨Z989,Z4414,Z989,Z989⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5387,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2614 113),Z6586,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3763,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u24 Z1151 24),(R Z4675 u43 43),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2013 103),(R Z5986 u92 92),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2921 113),Z6798,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z477,(R (R Z4015 u8 8) u72 72),Z477,Z477⟩,⟨Z1370,(R (R Z4806 u8 8) u72 72),Z1370,Z1370⟩,⟨(R u45 Z2299 45),Z6182,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3055,(R Z7264 u64 64),Z3055,Z3055⟩⟩,⟨⟨Z715,(R Z4232 u43 43),Z715,Z715⟩,⟨(R u93 Z1527 93),Z5061,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2477 80),Z6412,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3297,Z7542,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R Z7798 u108 108),(R u65 Z34 65)⟩,⟨Z1005,Z4467,Z1005,Z1005⟩,⟨(R u100 Z1863 100),Z5447,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2708 113),Z6618,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3857,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z4728,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2058 103),Z6018,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2976,(R Z6833 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z502,(R (R Z4040 u8 8) u72 72),Z502,Z502⟩,⟨(R Z1411 u92 92),(R (R Z4826 u8 8) u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2325 109),Z6222,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3083,(R Z7331 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4263,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1566 29),Z5101,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R Z6494 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3321,(R Z7582 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7846,(R u65 Z66 65)⟩,⟨Z1065,Z4512,Z1065,Z1065⟩,⟨Z1934,Z5506,Z1934,Z1934⟩,⟨Z2777,Z6654,Z2777,Z2777⟩⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,⟨(R u93 Z1281 93),(R (R Z4766 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,Z6066,Z2151,Z2151⟩,⟨Z2995,(R Z6994 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z545 76),Z4140,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1471 29),(R (R Z4848 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),Z6274,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,Z7385,Z3183,Z3183⟩⟩,⟨⟨Z907,Z4318,Z907,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),Z5208,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6525 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3357,(R Z7629 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1111 24),Z4612,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1967,(R Z5732 u43 43),Z1967,Z1967⟩,⟨(R u103 Z2830 103),Z6690,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z3991 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1332,(R (R Z4785 u8 8) u72 72),Z1332,Z1332⟩,⟨Z2231,(R Z6126 u92 92),Z2231,Z2231⟩,⟨Z3033,(R Z7204 u92 92),Z3033,Z3033⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4196,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z4886 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6374 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3234 u64 64),(R (R Z7515 u92 92) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z957,Z4366,Z957,Z957⟩,⟨(R Z1736 u36 36),Z5297,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2575,Z6556,Z2575,Z2575⟩,⟨Z3451,(R Z7709 u92 92),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R Z7753 u64 64) u108 108),(R u65 Z21 65)⟩,⟨Z993,Z4423,Z993,Z993⟩,⟨(R u100 Z1800 100),Z5401,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2628,Z6596,Z2628,Z2628⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3794,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u24 Z1158 24),(R Z4684 u43 43),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2021 103),Z5994,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2934 113),Z6803,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4023 u8 8) u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1383,(R (R Z4811 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z6194,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3062,Z7280,Z3062,Z3062⟩⟩,⟨⟨(R Z746 u16 16),Z4244,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z5076,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z6420,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3306,(R Z7546 u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7805,(R u1 Z38 1)⟩,⟨Z1009,Z4486,Z1009,Z1009⟩,⟨(R (R u100 Z1868 100) u108 108),Z5457,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2720 113),(R Z6630 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z255,Z3866,Z255,Z255⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4751 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2110 109),(R Z6026 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2983,(R Z6849 u108 108),Z2983,Z2983⟩⟩,⟨⟨Z510,(R (R Z4044 u8 8) u72 72),Z510,Z510⟩,⟨Z1418,(R (R (R Z4832 u8 8) u43 43) u72 72),Z1418,Z1418⟩,⟨(R u45 Z2330 45),Z6242,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7348 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4280,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5113,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R Z6502 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3327,(R Z7596 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R Z4532 u43 43),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,Z5525,Z1943,Z1943⟩,⟨(R Z2781 u120 120),Z6664,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3978 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z4770 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,Z6078,Z2158,Z2158⟩,⟨Z2999,(R Z7017 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z551,Z4162,Z551,Z551⟩,⟨(R u29 Z1477 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),Z6286,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3198,(R Z7490 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z922,Z4336,Z922,Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5223,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z6534,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,(R Z7689 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3730,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1131,Z4619,Z1131,Z1131⟩,⟨Z1972,(R Z5840 u43 43),Z1972,Z1972⟩,⟨(R Z2835 u120 120),(R Z6700 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z406,(R (R Z3996 u8 8) u72 72),Z406,Z406⟩,⟨Z1350,(R (R Z4790 u8 8) u72 72),Z1350,Z1350⟩,⟨(R Z2237 u108 108),(R Z6142 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3038,Z7209,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4203,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R (R (R Z4891 u8 8) u43 43) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6382,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3244,(R Z7520 u92 92),Z3244,Z3244⟩⟩,⟨⟨Z968,Z4371,Z968,Z968⟩,⟨(R u100 Z1751 100),Z5324,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2579 49),Z6564,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,(R (R Z7716 u92 92) u108 108),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R Z7725 u92 92),(R u1 Z4 1)⟩,⟨Z980,Z4386,Z980,Z980⟩,⟨Z1757,Z5349,Z1757,Z1757⟩,⟨(R u49 Z2591 49),Z6572,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3741,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1142 u88 88),Z4662,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2004 103),Z5958,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6763 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4003 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1356 u92 92),(R (R Z4797 u8 8) u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2254,Z6154,Z2254,Z2254⟩,⟨Z3045,(R (R Z7241 u92 92) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R Z695 u16 16),Z4218,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6394,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3260,(R Z7532 u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,(R Z7776 u108 108),(R u65 Z26 65)⟩,⟨Z998,(R Z4447 u43 43),Z998,Z998⟩,⟨(R u100 Z1848 100),Z5415,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2664 100),(R Z6604 u108 108),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z1190,Z4702,Z1190,Z1190⟩,⟨(R u103 Z2026 103),(R Z6004 u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2958,(R Z6811 u108 108),Z2958,Z2958⟩⟩,⟨⟨Z495,(R (R Z4029 u8 8) u72 72),Z495,Z495⟩,⟨Z1403,(R (R Z4817 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u109 Z2318 109),(R Z6207 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3073 u64 64),Z7314,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z776,Z4252,Z776,Z776⟩,⟨(R u93 Z1536 93),Z5087,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2500 49),Z6430,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3314 u120 120),Z7559,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R (R Z7822 u64 64) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4502,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1905 109),Z5479,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2748 56),(R Z6640 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z270 u8 8),Z3876,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4756 u8 8) u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u109 Z2128 109),Z6038,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2988,Z6876,Z2988,Z2988⟩⟩,⟨⟨(R (R Z535 u12 12) u43 43),Z4122,(R (R Z535 u12 12) u43 43),(R (R Z535 u12 12) u43 43)⟩,⟨Z1431,(R (R Z4838 u8 8) u72 72),Z1431,Z1431⟩,⟨(R u45 Z2335 45),Z6258,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7365,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4302,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z5163,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R Z6512 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,(R Z7612 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1096 24),Z4551,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1950,Z5635,Z1950,Z1950⟩,⟨(R Z2786 u120 120),Z6674,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z317,(R (R Z3984 u8 8) u72 72),Z317,Z317⟩,⟨Z1317,(R (R Z4777 u8 8) u72 72),Z1317,Z1317⟩,⟨(R Z2184 u108 108),Z6088,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3023 u43 43),(R Z7106 u64 64),(R Z3023 u43 43),(R Z3023 u43 43)⟩⟩,⟨⟨Z564,Z4184,Z564,Z564⟩,⟨(R u93 Z1487 93),(R (R (R Z4870 u8 8) u43 43) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R Z6360 u92 92),Z2382,Z2382⟩,⟨Z3206,Z7495,Z3206,Z3206⟩⟩,⟨⟨Z929,(R Z4348 u43 43),Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5233,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6542 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3413,(R (R Z7698 u92 92) u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R Z7734 u108 108),(R u1 Z9 1)⟩,⟨Z985,(R Z4400 u43 43),Z985,Z985⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),Z5370,(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,⟨(R u113 Z2605 113),Z6580,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3760,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1146,Z4670,Z1146,Z1146⟩,⟨(R u103 Z2010 103),Z5974,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6793,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z459,(R (R Z4007 u8 8) u72 72),Z459,Z459⟩,⟨Z1363,(R (R Z4801 u8 8) u72 72),Z1363,Z1363⟩,⟨(R (R (R Z2267 u12 12) u36 36) u43 43),(R Z6166 u64 64),(R (R (R Z2267 u12 12) u36 36) u43 43),(R (R (R Z2267 u12 12) u36 36) u43 43)⟩,⟨Z3051,(R Z7258 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z712 80),Z4227,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),Z5057,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),(R Z6406 u92 92),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3293,(R Z7539 u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z7789,(R u65 Z30 65)⟩,⟨(R u24 Z1002 24),Z4462,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u100 Z1856 100),Z5440,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2674 100),Z6612,(R u100 Z2674 100),(R u100 Z2674 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z4724,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,Z6012,Z2030,Z2030⟩,⟨Z2970,(R Z6817 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4037 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1408 u92 92),(R (R Z4823 u8 8) u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),Z6214,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),Z7324,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4260,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1557 29),Z5095,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z6444,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R Z7579 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R (R Z7831 u64 64) u108 108),(R u65 Z63 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4508,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1917 109),Z5492,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,(R (R Z6650 u64 64) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨Z1254,(R (R (R Z4762 u8 8) u43 43) u72 72),Z1254,Z1254⟩,⟨Z2145,(R Z6058 u92 92),Z2145,Z2145⟩,⟨Z2992,Z6951,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z541 76),Z4134,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1439 u12 12),(R (R Z4844 u8 8) u72 72),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2339 45),(R Z6268 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),(R Z7377 u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z894,Z4312,Z894,Z894⟩,⟨(R u93 Z1595 93),(R Z5202 u43 43),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),(R Z6520 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7620,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3677,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1105,(R Z4599 u43 43),Z1105,Z1105⟩,⟨Z1963,Z5673,Z1963,Z1963⟩,⟨(R u103 Z2827 103),Z6682,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z3988 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1327,(R (R Z4782 u8 8) u72 72),Z1327,Z1327⟩,⟨(R Z2188 u108 108),Z6106,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3030,Z7174,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4190,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1491 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6368,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,(R Z7512 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z934,Z4362,Z934,Z934⟩,⟨(R Z1733 u36 36),Z5259,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3425,(R (R Z7704 u64 64) u92 92),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7744,(R u1 Z18 1)⟩,⟨(R u24 Z990 24),Z4415,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5388,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2615 113),Z6588,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3764,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1152 24),(R Z4676 u43 43),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2015 103),(R Z5988 u92 92),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2927 113),(R Z6799 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,(R (R Z4016 u8 8) u72 72),Z478,Z478⟩,⟨Z1376,(R (R (R Z4807 u8 8) u43 43) u72 72),Z1376,Z1376⟩,⟨(R u45 Z2302 45),Z6184,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3056,(R Z7272 u108 108),Z3056,Z3056⟩⟩,⟨⟨Z722,Z4234,Z722,Z722⟩,⟨(R u93 Z1528 93),Z5064,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2481 80),Z6414,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3300,Z7543,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z35,Z3582,(R Z7800 u108 108),Z35⟩,⟨(R u24 Z1006 24),Z4468,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5451,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u113 Z2713 113),Z6620,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),Z4730,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 (R u100 Z2061 100) 103),Z6020,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨Z2978,(R Z6834 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z503,(R (R Z4041 u8 8) u72 72),Z503,Z503⟩,⟨Z1414,(R (R Z4827 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z6224,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3089,(R Z7345 u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u80 Z819 80),Z4266,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1567 29),Z5103,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z6496 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,(R Z7583 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R Z7847 u64 64),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4519,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z5507,Z1936,Z1936⟩,⟨Z2778,Z6656,Z2778,Z2778⟩⟩,⟨⟨(R Z294 u72 72),Z3885,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z4767 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2152,Z6070,Z2152,Z2152⟩,⟨Z2996,(R Z7000 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z546 76),Z4142,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1472 29),(R (R Z4850 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),Z6280,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3195,Z7390,Z3195,Z3195⟩⟩,⟨⟨Z908,Z4321,Z908,Z908⟩,⟨(R u80 Z1642 80),Z5210,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2528 49),(R Z6526 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3359,Z7630,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3725,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z4615,Z1114,Z1114⟩,⟨Z1968,Z5736,Z1968,Z1968⟩,⟨Z2831,Z6694,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z3992 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1341,(R (R Z4786 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2232,Z6130,Z2232,Z2232⟩,⟨Z3034,Z7206,Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4198,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R Z6376 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3235 u64 64),(R Z7516 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z959,Z4367,Z959,Z959⟩,⟨Z1737,Z5311,Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z6558,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,(R (R Z7711 u64 64) u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,Z7761,(R u65 Z22 65)⟩,⟨(R u24 Z994 24),Z4427,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u103 Z1808 103),(R Z5405 u43 43),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 Z2646 56),(R Z6598 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u76 Z181 76),Z3797,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1160,(R Z4687 u43 43),Z1160,Z1160⟩,⟨(R u103 Z2022 103),Z5996,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),(R Z6805 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4024 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1386,(R (R Z4812 u8 8) u72 72),Z1386,Z1386⟩,⟨(R u109 Z2314 109),Z6196,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3066,Z7285,Z3066,Z3066⟩⟩,⟨⟨(R Z747 u16 16),Z4246,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z5077,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2493 49),(R Z6422 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3309,(R (R Z7551 u64 64) u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,Z7808,(R u1 Z39 1)⟩,⟨Z1018,Z4487,Z1018,Z1018⟩,⟨(R (R u100 Z1869 100) u108 108),(R Z5458 u43 43),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2731,(R Z6632 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨(R u24 Z1206 24),(R (R Z4752 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2115 109),(R Z6028 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2984,(R Z6855 u64 64),Z2984,Z2984⟩⟩,⟨⟨Z512,(R (R Z4045 u8 8) u72 72),Z512,Z512⟩,⟨Z1420,(R (R Z4833 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u45 Z2331 45),Z6244,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7350 u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4285,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5114,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R Z6504 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,(R Z7598 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z4535,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1945,(R Z5526 u43 43),Z1945,Z1945⟩,⟨(R Z2782 u120 120),Z6666,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z298,(R (R Z3979 u8 8) u72 72),Z298,Z298⟩,⟨(R u93 Z1299 93),(R (R Z4771 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2159,Z6080,Z2159,Z2159⟩,⟨Z3000,(R Z7019 u108 108),Z3000,Z3000⟩⟩,⟨⟨Z554,Z4164,Z554,Z554⟩,⟨(R u29 Z1483 29),(R (R Z4856 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),Z6288,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3199,Z7491,Z3199,Z3199⟩⟩,⟨⟨Z923,Z4342,Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5226,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6535,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,(R Z7691 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3732,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z4620,Z1138,Z1138⟩,⟨Z1973,(R Z5841 u43 43),Z1973,Z1973⟩,⟨(R u56 Z2841 56),Z6702,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3998 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,(R (R Z4792 u8 8) u72 72),Z1352,Z1352⟩,⟨(R Z2238 u108 108),(R Z6144 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,Z7218,Z3041,Z3041⟩⟩,⟨⟨Z671,Z4206,Z671,Z671⟩,⟨(R u93 Z1499 93),(R (R (R Z4892 u8 8) u43 43) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),Z6384,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3245,(R (R Z7521 u64 64) u92 92),Z3245,Z3245⟩⟩,⟨⟨Z969,Z4373,Z969,Z969⟩,⟨(R u100 Z1752 100),Z5325,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2587 49),(R Z6566 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3458,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,(R (R Z7726 u64 64) u92 92),(R u1 Z5 1)⟩,⟨Z981,Z4388,Z981,Z981⟩,⟨Z1763,(R Z5357 u43 43),Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R Z6574 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),Z4666,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2007 103),Z5962,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 Z2852 56),Z6766,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4004 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1357 u92 92),(R (R Z4798 u8 8) u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6156,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3046,(R Z7242 u92 92),Z3046,Z3046⟩⟩,⟨⟨Z696,Z4219,Z696,Z696⟩,⟨(R u29 Z1505 29),(R (R Z4901 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6396,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3261,Z7533,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3553,(R Z7779 u108 108),(R u65 Z27 65)⟩,⟨Z999,(R Z4448 u43 43),Z999,Z999⟩,⟨(R u100 Z1850 100),Z5416,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2668 100),Z6606,(R u100 Z2668 100),(R u100 Z2668 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,Z4706,Z1191,Z1191⟩,⟨(R u103 Z2027 103),Z6006,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2959,Z6812,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4030 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1404,(R (R Z4819 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R Z6208 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3074 u64 64),Z7315,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4254,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1553,Z5090,Z1553,Z1553⟩,⟨(R u49 Z2502 49),Z6432,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3315 u120 120),Z7564,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R Z7824 u108 108),(R u1 Z44 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4503,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1906 109),Z5480,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2749 56),(R Z6644 u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4757 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2133,Z6046,Z2133,Z2133⟩,⟨Z2989,(R Z6877 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z4124,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨(R Z1436 u12 12),(R (R Z4840 u8 8) u72 72),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2336 45),Z6260,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7369 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4306,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z5176,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R Z6514 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,(R Z7613 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1098 24),Z4594,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1956,Z5651,Z1956,Z1956⟩,⟨Z2787,Z6676,Z2787,Z2787⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3985 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1321,(R (R (R Z4778 u8 8) u43 43) u72 72),Z1321,Z1321⟩,⟨(R Z2185 u108 108),Z6090,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3026,(R (R Z7127 u64 64) u92 92),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4186,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1488 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z6362,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3207,Z7496,Z3207,Z3207⟩⟩,⟨⟨Z931,Z4350,Z931,Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5234,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6544 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3417,(R Z7699 u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R Z7740 u64 64),(R u1 Z11 1)⟩,⟨Z986,Z4402,Z986,Z986⟩,⟨(R (R Z1788 u36 36) u39 39),Z5383,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2612 113),Z6582,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3761,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R Z1147 u88 88),Z4671,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2011 103),Z5978,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6795 u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z466,(R (R Z4008 u8 8) u72 72),Z466,Z466⟩,⟨Z1368,(R (R Z4802 u8 8) u72 72),Z1368,Z1368⟩,⟨(R (R Z2268 u12 12) u36 36),Z6178,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3052,Z7259,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z713 80),Z4228,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1509 29),Z5058,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),(R Z6408 u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3294,Z7540,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7795 u64 64),(R u65 Z31 65)⟩,⟨Z1003,Z4463,Z1003,Z1003⟩,⟨(R u100 Z1857 100),Z5441,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2676 u120 120),Z6614,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3855,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z4726,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2044 56),Z6014,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2973,(R Z6829 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4038 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1409 u92 92),(R (R Z4824 u8 8) u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2323 109),Z6216,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3079,Z7326,Z3079,Z3079⟩⟩,⟨⟨(R u80 Z813 80),Z4261,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1564 29),(R Z5096 u43 43),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R Z6446 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R Z7580 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7835,(R u65 Z64 65)⟩,⟨Z1042,Z4510,Z1042,Z1042⟩,⟨Z1924,Z5493,Z1924,Z1924⟩,⟨Z2769,(R (R Z6651 u64 64) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨(R u29 Z1255 29),(R (R Z4763 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,Z6062,Z2146,Z2146⟩,⟨Z2993,(R Z6958 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z542 76),Z4136,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1468 29),(R (R Z4846 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z6270,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3181 u64 64),(R Z7378 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z904,Z4314,Z904,Z904⟩,⟨Z1604,Z5205,Z1604,Z1604⟩,⟨(R u49 Z2525 49),(R Z6522 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3353,(R Z7622 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1107 24),(R Z4600 u43 43),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1964,(R Z5697 u43 43),Z1964,Z1964⟩,⟨Z2828,Z6684,Z2828,Z2828⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z3989 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1329,(R (R Z4783 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2229,Z6114,Z2229,Z2229⟩,⟨Z3031,Z7175,Z3031,Z3031⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4192,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1492 93),(R (R (R Z4883 u8 8) u43 43) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6370,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3232 u64 64),(R Z7513 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z936,Z4364,Z936,Z936⟩,⟨(R Z1734 u36 36),(R Z5262 u43 43),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3427,(R (R Z7705 u92 92) u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,Z7745,(R u65 Z19 65)⟩,⟨Z991,Z4418,Z991,Z991⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5389,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2616 113),Z6590,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3765,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1154 24),(R Z4682 u43 43),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2016 103),Z5990,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2928 113),Z6800,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4021 u8 8) u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1380,(R (R Z4808 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u45 Z2303 45),(R Z6190 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3060,(R Z7275 u108 108),Z3060,Z3060⟩⟩,⟨⟨Z724,Z4242,Z724,Z724⟩,⟨(R u93 Z1529 93),Z5066,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u108 108),Z6416,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3302,Z7544,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R (R Z7802 u64 64) u108 108),(R u1 Z36 1)⟩,⟨(R u24 Z1007 24),Z4478,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5452,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2714 113),Z6624,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨(R u24 Z1202 24),Z4731,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u100 Z2067 100),Z6022,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2979,(R Z6836 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z504,(R (R Z4042 u8 8) u72 72),Z504,Z504⟩,⟨Z1415,(R (R Z4829 u8 8) u72 72),Z1415,Z1415⟩,⟨(R u109 Z2328 109),Z6228,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7346 u92 92) u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4269,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1568 29),Z5106,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R Z6498 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,(R Z7585 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R Z7848 u64 64),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z4527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z5508,Z1937,Z1937⟩,⟨Z2779,Z6658,Z2779,Z2779⟩⟩,⟨⟨(R Z295 u72 72),Z3886,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z4768 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R Z6074 u108 108),Z2156,Z2156⟩,⟨Z2997,Z7012,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z547 76),Z4144,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1475 29),(R (R Z4852 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2360 109),Z6282,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3196,(R Z7391 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z920,Z4322,Z920,Z920⟩,⟨(R u80 Z1648 80),Z5219,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2529 49),(R Z6528 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3372,(R Z7631 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,Z4616,Z1127,Z1127⟩,⟨Z1969,(R Z5740 u43 43),Z1969,Z1969⟩,⟨(R u103 Z2832 103),Z6696,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z3994 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1342,(R (R Z4787 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2235,Z6134,Z2235,Z2235⟩,⟨Z3035,Z7207,Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4200,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z4888 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6378,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3237,(R Z7517 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z960,Z4368,Z960,Z960⟩,⟨(R u100 Z1749 100),Z5314,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2577 49),Z6560,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3454,(R (R Z7712 u92 92) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R Z7762 u64 64),(R u65 Z23 65)⟩,⟨(R u24 Z995 24),Z4435,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u103 Z1809 103),(R Z5406 u43 43),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2652 u36 36),(R Z6599 u64 64),(R Z2652 u36 36),(R Z2652 u36 36)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3799,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1164,(R Z4688 u43 43),Z1164,Z1164⟩,⟨(R u103 Z2023 103),Z5998,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2942,(R Z6807 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4025 u8 8) u43 43) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1400,(R (R Z4813 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6198,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3067,(R Z7286 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R Z748 u16 16),Z4247,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),Z5079,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),(R Z6424 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3311 u120 120),Z7553,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,Z7809,(R u1 Z40 1)⟩,⟨Z1019,(R Z4491 u43 43),Z1019,Z1019⟩,⟨(R (R u100 Z1870 100) u108 108),Z5461,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2734,(R Z6634 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z265,Z3873,Z265,Z265⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4753 u8 8) u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2116 109),Z6030,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2985,(R Z6863 u108 108),Z2985,Z2985⟩⟩,⟨⟨Z524,(R (R Z4046 u8 8) u72 72),Z524,Z524⟩,⟨Z1422,(R (R Z4835 u8 8) u72 72),Z1422,Z1422⟩,⟨(R u45 Z2332 45),(R Z6252 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7352 u64 64) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4288,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5141,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3331,Z7599,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R u93 Z1088 93),Z4543,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1946,Z5529,Z1946,Z1946⟩,⟨(R Z2783 u120 120),Z6668,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3980 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1304,(R (R Z4772 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2181,Z6082,Z2181,Z2181⟩,⟨Z3006,(R (R Z7021 u64 64) u108 108),Z3006,Z3006⟩⟩,⟨⟨Z556,(R Z4167 u43 43),Z556,Z556⟩,⟨(R u93 Z1484 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6350,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3201,Z7492,Z3201,Z3201⟩⟩,⟨⟨Z924,Z4344,Z924,Z924⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5228,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6536,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3384,(R Z7694 u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,(R Z4650 u43 43),Z1139,Z1139⟩,⟨Z1974,(R Z5842 u43 43),Z1974,Z1974⟩,⟨(R u56 Z2843 56),Z6704,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3999 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1353,(R (R (R Z4793 u8 8) u43 43) u72 72),Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z6146,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3042,(R Z7220 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R Z692 u16 16),Z4207,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z4893 u8 8) u43 43) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6386,Z2435,Z2435⟩,⟨Z3255,Z7523,Z3255,Z3255⟩⟩,⟨⟨Z970,Z4374,Z970,Z970⟩,⟨(R u100 Z1753 100),Z5326,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2588 49),(R Z6567 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3460,(R Z7720 u92 92),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,(R (R Z7729 u64 64) u92 92),(R u1 Z7 1)⟩,⟨Z983,Z4394,Z983,Z983⟩,⟨Z1765,Z5360,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z6576 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z139,Z3758,Z139,Z139⟩,⟨(R Z1144 u88 88),Z4667,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2008 103),Z5964,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6770,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4005 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1359 u92 92),(R (R Z4799 u8 8) u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u43 43),Z6158,(R (R (R Z2264 u12 12) u36 36) u43 43),(R (R (R Z2264 u12 12) u36 36) u43 43)⟩,⟨Z3047,(R Z7245 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u80 Z708 80),Z4220,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),(R (R Z4902 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6398 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3263,Z7536,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3555,(R (R Z7781 u64 64) u108 108),(R u65 Z28 65)⟩,⟨(R u24 Z1000 24),Z4450,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u100 Z1851 100),Z5419,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2669,Z6608,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1192,Z4722,Z1192,Z1192⟩,⟨(R u103 Z2028 103),Z6008,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2962,Z6813,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4031 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1406,(R (R (R Z4820 u8 8) u43 43) u72 72),Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z6210,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3075 u64 64),(R Z7319 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4256,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1554 29),Z5091,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3316 u120 120),(R Z7565 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R Z7825 u108 108),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),Z4506,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5488 u43 43),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2750 56),(R Z6646 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4759 u8 8) u72 72),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2136,Z6048,Z2136,Z2136⟩,⟨Z2990,Z6903,Z2990,Z2990⟩⟩,⟨⟨(R (R Z537 u12 12) u43 43),Z4130,(R (R Z537 u12 12) u43 43),(R (R Z537 u12 12) u43 43)⟩,⟨(R Z1437 u12 12),(R (R Z4842 u8 8) u72 72),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2337 45),Z6262,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7370 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4308,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5197,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z6516 u92 92),Z2522,Z2522⟩,⟨Z3341,(R (R Z7617 u64 64) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1099 24),Z4595,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1957,Z5656,Z1957,Z1957⟩,⟨(R u56 Z2789 56),Z6678,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z3986 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1322,(R (R Z4779 u8 8) u72 72),Z1322,Z1322⟩,⟨(R Z2186 u108 108),Z6094,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3028,Z7165,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z593 76),Z4187,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1489 93),(R (R Z4873 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6364,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3208,Z7498,Z3208,Z3208⟩⟩,⟨⟨Z932,Z4357,Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5244,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6546,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3422,(R Z7700 u92 92),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3496,(R Z7741 u108 108),(R u1 Z14 1)⟩,⟨Z988,Z4410,Z988,Z988⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5384 u43 43),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u113 Z2613 113),Z6584,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3762,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1148,Z4672,Z1148,Z1148⟩,⟨(R u103 Z2012 103),Z5980,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u49 Z2895 49),Z6796,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z476,(R (R Z4013 u8 8) u72 72),Z476,Z476⟩,⟨Z1369,(R (R Z4804 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z6180,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3054,Z7262,Z3054,Z3054⟩⟩,⟨⟨Z714,(R Z4231 u43 43),Z714,Z714⟩,⟨(R u29 Z1510 29),Z5059,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2476 80),Z6410,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3296,Z7541,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7797 u108 108),(R u65 Z32 65)⟩,⟨Z1004,Z4466,Z1004,Z1004⟩,⟨(R u100 Z1860 100),Z5443,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2681,Z6616,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z3856,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z4727,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6016,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨Z2975,(R (R Z6832 u92 92) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4039 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1410 u92 92),(R (R Z4825 u8 8) u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2324 109),Z6218,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,Z7327,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4262,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1565 29),Z5099,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),(R Z6448 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,(R (R Z7581 u92 92) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7844,(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z4511,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1930,(R Z5496 u43 43),Z1930,Z1930⟩,⟨Z2770,(R (R Z6652 u64 64) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨Z1278,(R (R Z4765 u8 8) u72 72),Z1278,Z1278⟩,⟨Z2150,Z6064,Z2150,Z2150⟩,⟨Z2994,(R (R Z6991 u64 64) u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z544 76),Z4138,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1469 29),(R (R Z4847 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z6272,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3182 u64 64),(R Z7380 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z906,Z4316,Z906,Z906⟩,⟨Z1606,Z5207,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R Z6524 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3355,Z7625,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1108 24),Z4611,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1966,Z5718,Z1966,Z1966⟩,⟨(R u103 Z2829 103),(R Z6688 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z3990 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1330,(R (R Z4784 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨Z3032,Z7185,Z3032,Z3032⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4194,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z6372,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3233 u64 64),(R Z7514 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z941,Z4365,Z941,Z941⟩,⟨(R Z1735 u36 36),Z5267,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3430,(R Z7706 u92 92),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7747 u64 64),(R u65 Z20 65)⟩,⟨Z992,Z4422,Z992,Z992⟩,⟨(R u100 Z1799 100),(R Z5397 u43 43),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2617 113),Z6594,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3793,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1155 24),(R Z4683 u43 43),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2019 103),Z5992,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2933 113),Z6801,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4022 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1382,(R (R Z4810 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u45 Z2312 45),(R Z6192 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3061,(R (R Z7277 u64 64) u108 108),Z3061,Z3061⟩⟩,⟨⟨(R Z745 u16 16),Z4243,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1530 93),Z5073,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z6418,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3303,(R Z7545 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3586,Z7803,(R u1 Z37 1)⟩,⟨(R u24 Z1008 24),Z4479,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u100 Z1867 100),Z5455,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2719 113),(R Z6626 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R u24 Z1203 24),Z4732,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2083,Z6024,Z2083,Z2083⟩,⟨Z2982,(R (R Z6838 u64 64) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z505,(R (R Z4043 u8 8) u72 72),Z505,Z505⟩,⟨Z1417,(R (R Z4831 u8 8) u72 72),Z1417,Z1417⟩,⟨Z2329,(R Z6231 u64 64),Z2329,Z2329⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7347 u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4277,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1569 29),Z5108,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),(R Z6500 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R (R Z7587 u64 64) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,Z7849,(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R Z4531 u43 43),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z5514,Z1940,Z1940⟩,⟨Z2780,Z6660,Z2780,Z2780⟩⟩,⟨⟨(R Z296 u72 72),Z3922,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z4769 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,(R Z6075 u108 108),Z2157,Z2157⟩,⟨Z2998,(R Z7015 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z548 76),Z4156,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1476 29),(R (R (R Z4853 u8 8) u43 43) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),Z6284,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3197,(R Z7396 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z921,Z4334,Z921,Z921⟩,⟨(R (R Z1654 u88 88) u92 92),Z5220,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2530 49),Z6533,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,(R Z7688 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z4618,Z1128,Z1128⟩,⟨Z1971,Z5799,Z1971,Z1971⟩,⟨(R u103 Z2833 103),(R Z6698 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3995 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1343,(R (R Z4788 u8 8) u72 72),Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z6138,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3037,(R Z7208 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4202,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R (R (R Z4889 u8 8) u43 43) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6380,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3242,(R Z7519 u92 92),Z3242,Z3242⟩⟩,⟨⟨Z967,Z4370,Z967,Z967⟩,⟨(R u100 Z1750 100),Z5318,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2578 49),Z6562,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3455,(R (R Z7713 u92 92) u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,Z7771,(R u65 Z24 65)⟩,⟨(R u24 Z996 24),Z4442,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u100 Z1845 100),(R Z5407 u43 43),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u100 Z2662 100),(R Z6600 u64 64),(R u100 Z2662 100),(R u100 Z2662 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3800,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1186,(R Z4692 u43 43),Z1186,Z1186⟩,⟨(R u103 Z2024 103),Z6000,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2946,Z6808,Z2946,Z2946⟩⟩,⟨⟨Z491,(R (R (R Z4027 u8 8) u43 43) u72 72),Z491,Z491⟩,⟨Z1401,(R (R Z4814 u8 8) u72 72),Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z6202,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3068,Z7312,Z3068,Z3068⟩⟩,⟨⟨(R u80 Z755 80),Z4248,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1534 93),(R Z5082 u43 43),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),Z6426,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3312 u120 120),Z7554,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,Z7810,(R u1 Z41 1)⟩,⟨Z1025,(R Z4492 u43 43),Z1025,Z1025⟩,⟨Z1871,Z5463,Z1871,Z1871⟩,⟨(R u56 Z2736 56),(R Z6636 u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4754 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2121 109),Z6034,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2986,(R (R Z6868 u64 64) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z529,(R (R Z4047 u8 8) u72 72),Z529,Z529⟩,⟨Z1424,(R (R Z4836 u8 8) u72 72),Z1424,Z1424⟩,⟨(R u45 Z2333 45),Z6254,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7363 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4292 u43 43),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5142 u43 43),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,(R Z7605 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,Z4547,Z1091,Z1091⟩,⟨Z1947,(R Z5566 u43 43),Z1947,Z1947⟩,⟨(R Z2784 u120 120),(R Z6672 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z300,(R (R Z3982 u8 8) u72 72),Z300,Z300⟩,⟨Z1307,(R (R Z4773 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2182,Z6084,Z2182,Z2182⟩,⟨Z3012,Z7029,Z3012,Z3012⟩⟩,⟨⟨Z557,(R Z4168 u43 43),Z557,Z557⟩,⟨(R u93 Z1485 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z6352,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3202,Z7493,Z3202,Z3202⟩⟩,⟨⟨Z926,(R Z4346 u43 43),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5229 u43 43),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6538,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,(R (R Z7696 u64 64) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,(R Z4651 u43 43),Z1140,Z1140⟩,⟨Z1975,Z5850,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6708 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4001 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1354 u92 92),(R (R Z4794 u8 8) u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2240 u108 108),Z6148,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3043,Z7221,Z3043,Z3043⟩⟩,⟨⟨(R Z693 u16 16),Z4208,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4895 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),Z6390,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3258,Z7525,Z3258,Z3258⟩⟩,⟨⟨Z971,Z4375,Z971,Z971⟩,⟨(R u100 Z1754 100),Z5328,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2589 49),(R Z6568 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3462,(R (R Z7722 u64 64) u92 92),Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37618 ok37618)
