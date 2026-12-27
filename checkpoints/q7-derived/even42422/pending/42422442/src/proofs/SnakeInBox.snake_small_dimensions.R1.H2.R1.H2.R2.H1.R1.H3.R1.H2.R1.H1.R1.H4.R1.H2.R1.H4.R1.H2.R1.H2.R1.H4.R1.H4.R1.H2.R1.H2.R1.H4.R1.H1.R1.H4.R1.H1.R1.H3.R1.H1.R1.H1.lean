import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s29024 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277107) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 16912449552) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 1130533257969762312) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 792723703766220812) (lf 15369543845) (lf 15369543845))) (node (node (lf 4899282953) (lf 3244397) (lf 4899282953) (lf 4899282953)) (node (lf 9002857885867424645268) (lf 11677319208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 16845553686) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 7305649325995941199894) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10537312389) (lf 1135014318951071772) (lf 10537312389) (lf 10537312389)) (node (lf 2056381) (lf 131956428636256) (lf 2056381) (lf 2056381)) (node (lf 118211661586583) (lf 1130531062973005892) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 828759099599945766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026919682631049378) (lf 1080971124496269356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 9298239972726016966702) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 6789068426640514777096) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703804) (lf 8707908145663846449220) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 1135001672419213328) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679563) (lf 1130504670935449612) (lf 1679563) (lf 1679563)) (node (lf 16040911047) (lf 107761535320076) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582155) (lf 3187075) (lf 24740152582155) (lf 24740152582155)) (node (lf 135802102669463) (lf 123156845821996) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206733) (lf 972868789379727398) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574767) (lf 118757322850326) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5972877333) (lf 12886237248) (lf 5972877333) (lf 5972877333)) (node (lf 4094074925) (lf 918833285130780712) (lf 4094074925) (lf 4094074925)) (node (lf 6510288969) (lf 1130522267685158992) (lf 6510288969) (lf 6510288969)) (node (lf 7986896983) (lf 972878686393663544) (lf 7986896983) (lf 7986896983))) (node (node (lf 31338833174565) (lf 963870386754863158) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 9298059833138968330294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 6789140484234552836104) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 9076843033735778336848) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 1144026463994478608) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1130531059349127182) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957033582820) (lf 8707800029585975410702) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7527046286980775231620) (lf 112163272884259) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825655861) (lf 112162266251316) (lf 3825655861) (lf 3825655861)) (node (lf 16443449555) (lf 138002669371472) (lf 16443449555) (lf 16443449555)) (node (lf 17114718383) (lf 11812503588) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269899) (lf 16107462768) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 963882476215304232) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 16846094424) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365750) (lf 1071986465498316908) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 11611234443) (lf 1135017070347386952) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 9298167931624653324364) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 7674674271766769500168) (lf 1876131) (lf 1876131)) (lf 3244303))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 900805692213231644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027382927) (lf 1130537656821645332) (lf 14027382927) (lf 14027382927)) (node (lf 68727060930637) (lf 90169885884436) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1225023080250851336) (lf 123156241842192) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12416630964) (lf 131954281152576) (lf 12416630964) (lf 12416630964)) (node (lf 1098999269854691476) (lf 972878684984377400) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507057856721) (lf 7969885242734605287460) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 303139) (lf 109964249595944) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 7527091331768779194412) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 16846340214) (lf 1810525) (lf 1810525)) (node (lf 1693418338057388088) (lf 127555697705016) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 130304007577771) (lf 10469212176) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874249) (lf 738675560167014408) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149)) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852366) (lf 98959536488464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595131529) (lf 1130537656016338952) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 7969732107153134878732) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960357789828) (lf 3285391) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633258023) (lf 13690830888) (lf 65424633258023) (lf 65424633258023)) (node (lf 62128917192781) (lf 1130504672546062372) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 91269531746326) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838659603) (lf 1597480) (lf 5838659603) (lf 5838659603)) (node (lf 2056383) (lf 139654083887216) (lf 2056383) (lf 2056383)) (node (lf 8191327264458147414166) (lf 13154607172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 1107982276497424422) (lf 8389566517) (lf 8389566517))) (node (node (lf 1368103) (lf 878307492130979886) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8265042163909842763828) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 81372987424776) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 7969930297422576746566) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715651726) (lf 1135002771930857488) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663115) (lf 936833944040112140) (lf 1663115) (lf 1663115)) (node (lf 15503777959) (lf 118756651761676) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015642742935) (lf 98967723868206) (lf 105015642742935) (lf 105015642742935)) (node (lf 16175079633) (lf 1130533259983028262) (lf 16175079633) (lf 16175079633)) (node (lf 13503584177088541540398) (lf 6789149506826970382372) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 3825377289) (lf 13422362691) (lf 3825377289) (lf 3825377289)) (node (lf 8389107757) (lf 900819985864507432) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1130534362313244752) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 12349472824) (lf 7986667575) (lf 7986667575))) (node (node (lf 57728185999399) (lf 900827140743299136) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 8855446067257749012544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 792724803009429512) (lf 123709890961617) (lf 123709890961617)) (node (lf 3416479) (lf 129756331606096) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 11074183301) (lf 11074183301)) (node (lf 16308936883) (lf 10469310492) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 1130493676355878932) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957033566408) (lf 127552879132686) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 25839664226311) (lf 1335312) (lf 25839664226311) (lf 25839664226311)) (node (lf 3825655849) (lf 138550545711156) (lf 3825655849) (lf 3825655849)) (node (lf 16443400341) (lf 138004279984232) (lf 16443400341) (lf 16443400341)) (node (lf 62129856946257) (lf 8560118002699601379364) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10478164998020038606860) (lf 16912449603) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 1144026463994478632) (lf 4228309039) (lf 4228309039)) (node (lf 2056413) (lf 1130538761970434152) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 16510222454) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8633859947400709554314) (lf 1080976068271767619) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 9371954913417183887446) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 7305793433487435923464) (lf 1892515) (lf 1892515)) (lf 3408153))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573477) (lf 6715389547731715719196) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040681671) (lf 738675561106538518) (lf 16040681671) (lf 16040681671)) (node (lf 68726792233005) (lf 7674674278363839266836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 138551552344080) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 131954818023496) (lf 499763) (lf 499763)) (node (lf 1761367) (lf 1130533261190987832) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 9002902910864219226148) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1368227) (lf 123158389325864) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 8265060173910305767468) (lf 175926223011896) (lf 175926223011896)) (node (lf 8389369933) (lf 7231754255613330292744) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 135252279214136) (lf 2072827) (lf 2072827))) (node (node (lf 97318390243469) (lf 1144000075715018768) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877768) (lf 828747552714588168) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 8707836055084459556872) (lf 7852564549) (lf 7852564549)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 97318524477583) (lf 117653515862032) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906121) (lf 16845438984) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 9076536751577721241612) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957927) (lf 16912449576) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750363153) (lf 11007123492) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 7674674279463350894614) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145159) (lf 11678277678) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 918828887084204072) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 1130522267014070342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662517) (lf 101166210285606) (lf 16443662517) (lf 16443662517))) (node (node (lf 88859811120685952352403462) (lf 918833290969448500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 8265105214304626065460) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1827031) (lf 7305586267904576503816) (lf 1827031) (lf 1827031)) (node (lf 14093884496544365527102) (lf 8560262136579375169606) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 132503030849709) (lf 963875879145439248) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162573) (lf 1130531059214909452) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047258153) (lf 6789140487533087719438) (lf 7047258153) (lf 7047258153))) (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010591510958326464662) (lf 117659421818926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353737) (lf 16845684774) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058031) (lf 8560036937906308562980) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1261038683465875464) (lf 13691805772) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559197) (lf 900825483422728232) (lf 12953559197) (lf 12953559197)) (node (lf 778333) (lf 16846028880) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 1062963873080770640) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57727112224777) (lf 1080971125838446656) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 8265105225299742343240) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764496) (lf 91268592222216) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 8781713156148537688168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 109961632350236) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 828747553519894548) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 7969669061156398088212) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 107213926793232) (lf 11745222791) (lf 11745222791)) (node (lf 3825639465) (lf 117659958689846) (lf 3825639465) (lf 3825639465)) (node (lf 16443449541) (lf 138005219508342) (lf 16443449541) (lf 16443449541)) (node (lf 1657386792662171728) (lf 9076626836764408348708) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 8117414155484147122316) (lf 17047249022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 1080987063388209192) (lf 12953575599) (lf 12953575599)) (node (lf 2056415) (lf 1130537662727225452) (lf 2056415) (lf 2056415)) (node (lf 7986815065) (lf 107764488110136) (lf 7986815065) (lf 7986815065))) (node (node (lf 59926403915789) (lf 1144026468625399884) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852101) (lf 698134917183275016) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 8707745983091911983112) (lf 1990851) (lf 1990851)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3228003) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025317) (lf 7527082315773431414812) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040648847) (lf 828747553654112278) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873101) (lf 8707800032884510294036) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 123158993305676) (lf 516123) (lf 516123)) (node (lf 103367511432038939215151174) (lf 1130538758749208632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367650955440) (lf 8781623046772594769956) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 29140078370853) (lf 138551552344104) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559217) (lf 8265105209906579554348) (lf 12953559217) (lf 12953559217)) (node (lf 15101305037) (lf 76974940848136) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 108864805060676) (lf 2072701) (lf 2072701))) (node (node (lf 130304812884133) (lf 12080021520) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 891797947497889800) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645)) (lf 3457321)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 783720896249823248) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262138234951729288) (lf 738675560435449868) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 828759097855115276) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091735) (lf 100067101294636) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396644407632368042000) (lf 828753601303609382) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298240007367613317292) (lf 8560172038198548529174) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870385950048390) (lf 12080144436) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 918829986595848232) (lf 4362575925) (lf 4362575925)) (node (lf 5973401673) (lf 1130537660177088582) (lf 5973401673) (lf 5973401673)) (node (lf 16443547829) (lf 118758396592166) (lf 16443547829) (lf 16443547829))) (node (node (lf 1035927981531652258) (lf 1144013272338382900) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490495621) (lf 7379562420672666271798) (lf 13490495621) (lf 13490495621)) (node (lf 12986944728738600517712) (lf 9076473698983914684424) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 8560262142076933308496) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (node (lf 1080969475564880044) (lf 1135017065582231568) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827939109294114947084) (lf 10403020812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 936845489046421518) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 774704907278172292) (lf 3441023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651826838) (lf 139649654702126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 138001058758712) (lf 1728659) (lf 1728659)) (node (lf 17114718443) (lf 891809494249029668) (lf 17114718443) (lf 17114718443))) (node (node (lf 1261056277933621256) (lf 15033720928) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 16980091061) (lf 1008916274136809512) (lf 16980091061) (lf 16980091061)) (node (lf 778315) (lf 1130534362850115672) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 14496956504) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10920940896786378424328) (lf 918844280247222339) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8486466154191170060422) (lf 8265105227498765598796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 1044931879700856840) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 135255500439656) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864357) (lf 131951865233436) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730827) (lf 1130522263658627092) (lf 16040730827) (lf 16040730827)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 112161125400592) (lf 44531361898505) (lf 44531361898505)) (node (lf 532537) (lf 139650191573046) (lf 532537) (lf 532537)) (node (lf 14832672917) (lf 1130511270958104632) (lf 14832672917) (lf 14832672917)) (node (lf 132507192107217) (lf 8560172045895129923620) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15033958556) (lf 98966985670696) (lf 15033958556) (lf 15033958556)) (node (lf 17114325167) (lf 9297942734051098345516) (lf 17114325167) (lf 17114325167)) (node (lf 1728667) (lf 16846274670) (lf 1728667) (lf 1728667)) (node (lf 7852597305) (lf 8560226100085774745656) (lf 7852597305) (lf 7852597305))) (node (node (lf 11068532865973856059404) (lf 1135039060579942512) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166948361) (lf 698139315229851656) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 8560181037701221892104) (lf 1876069) (lf 1876069)) (lf 3522845))) (node (node (node (lf 1140924423) (lf 3178857) (lf 1140924423) (lf 1140924423)) (node (lf 9002857885867424759972) (lf 8855355975473992138780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071971074081079438) (lf 1130531059885998102) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130307900154029) (lf 130851816718356) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626131) (lf 900805692213452828) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 123159664394326) (lf 1564861) (lf 1564861)) (node (lf 135804250415303) (lf 1130512371275055172) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 9076843009546522525732) (lf 16443662547) (lf 16443662547))) (node (node (lf 88255274414891845003001860) (lf 810742501865848876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 9372080991117006307372) (lf 565315) (lf 565315)) (node (lf 2072797) (lf 8559928836122088685576) (lf 2072797) (lf 2072797)) (node (lf 14020088513050138345532) (lf 114362363281476) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8707655931444491223180) (lf 13690830864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 972862740790706184) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 792711609138135052) (lf 15906676933) (lf 15906676933)) (lf 3457325))))) (node (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 61026049810471) (lf 17046683664) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 1071941932593037320) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 6789140486433576091660) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605864921497911300) (lf 3162479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 12080021544) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 747687708499165220) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 8560027923010472411158) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147990677) (lf 1144021518205829148) (lf 12147990677) (lf 12147990677)) (node (lf 1564851) (lf 138553498501216) (lf 1564851) (lf 1564851)) (node (lf 135804653068439) (lf 1130533261996294212) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 936845490657034278) (lf 2007157) (lf 2007157))) (node (node (lf 1026915284114751620) (lf 1135001675037114412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 9372080992216517935150) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 7674512142180183867400) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 9076843027138708570180) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 1144008871808172048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 882790748511567884) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 8560226075896518934540) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740152582149) (lf 3219847) (lf 24740152582149) (lf 24740152582149)) (node (lf 100617327796375) (lf 131952938975276) (lf 100617327796375) (lf 100617327796375)) (node (lf 16174948557) (lf 1130522264866586662) (lf 16174948557) (lf 16174948557)) (node (lf 69826438324271) (lf 130851950936086) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3825393673) (lf 12885450816) (lf 3825393673) (lf 3825393673)) (node (lf 4094074909) (lf 963869282075574312) (lf 4094074909) (lf 4094074909)) (node (lf 794713) (lf 1044949473161969744) (lf 794713) (lf 794713)) (node (lf 7986896951) (lf 1044936280431722552) (lf 7986896951) (lf 7986896951))) (node (node (lf 22542605918217) (lf 1080963973643788342) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 9371846809433940754486) (lf 1630279) (lf 1630279)) (node (lf 1585320401323098192) (lf 8560027915313891016712) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293443) (lf 127557308317776) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 10000375941) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 1135039055815114768) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 1130533258372415502) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461640) (lf 114358739402766) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828892453707908) (lf 89620666875920) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362543159) (lf 117659824472116) (lf 4362543159) (lf 4362543159)) (node (lf 14564352149) (lf 118759068229720) (lf 14564352149) (lf 14564352149)) (node (lf 9372026984762366017710) (lf 7231952429390097743908) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 1008918473160097832) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 1130533264412213352) (lf 1827037) (lf 1827037)) (node (lf 1144050111280234678) (lf 15839133804) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 15772000427) (lf 1144024269602144328) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 9298239989218691383372) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 7969822176946659196936) (lf 1925351) (lf 1925351)) (lf 3408145))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 918820090991149084) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040845521) (lf 1130538756333289492) (lf 16040845521) (lf 16040845521)) (node (lf 68727060930605) (lf 936845489449074708) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225023080250834952) (lf 123158389325840) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12886417590) (lf 112163608428616) (lf 12886417590) (lf 12886417590)) (node (lf 1098997070428668052) (lf 1130522266074546232) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132507057856689) (lf 8560181053094384680996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 319523) (lf 112155286634531) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 8265006130714777223212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 6051162634893771505672) (lf 6510321741) (lf 6510321741)) (node (lf 1693417238545760312) (lf 129754720993336) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 95119232770189) (lf 85764591550480) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 747682759421771784) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 9076734907762302648328) (lf 7852630117) (lf 7852630117)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 97318524510375) (lf 105557411561488) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668971721) (lf 1107970729612066824) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 8560027917512914272268) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3342703) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633159703) (lf 14362001448) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395921) (lf 972867689868099620) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 828759098526203926) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838659591) (lf 11544059948) (lf 5838659591) (lf 5838659591)) (node (lf 1466539) (lf 139654889193596) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571222) (lf 16845930564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329300533) (lf 11812519974) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 30239724216359) (lf 1144009973803499566) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512800755778) (lf 7896125296833490157620) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15101321431) (lf 792716006916276232) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 8560226107782356140102) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715618958) (lf 1144009971319816208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 1130517865075179532) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322663) (lf 100067235512366) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556937) (lf 1130537658029604902) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 7231871364596804927524) (lf 16175194347) (lf 16175194347))) (node (node (lf 5972860937) (lf 13423370312) (lf 5972860937) (lf 5972860937)) (node (lf 8389107741) (lf 963870381587218472) (lf 8389107741) (lf 8389107741)) (node (lf 123709622509769) (lf 1130537660848177232) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975260759) (lf 13154779204) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 57727112241161) (lf 918839888039215168) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430052551) (lf 7896125307828606435400) (lf 14430052551) (lf 14430052551)) (node (lf 15101305049) (lf 6789149491433807593480) (lf 15101305049) (lf 15101305049)) (node (lf 3449251) (lf 8707908156658962727000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 94568469331996) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 747682760227078164) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 6051207677487115059220) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215980696489771014) (lf 548880) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 466999) (lf 139650057355316) (lf 466999) (lf 466999)) (node (lf 14832836805) (lf 138004548419692) (lf 14832836805) (lf 14832836805)) (node (lf 62129856913489) (lf 8707691955289546227748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 1008923970718318632) (lf 8523341879) (lf 8523341879)) (node (lf 1810587) (lf 15570526312) (lf 1810587) (lf 1810587)) (node (lf 7986913385) (lf 7305793459875714990136) (lf 7986913385) (lf 7986913385))) (node (node (lf 1417261) (lf 1080976073842098252) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 9372081014206750490710) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 7674728314962298044424) (lf 1990891) (lf 1990891)) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 7527046286976412385308) (lf 134702322573461) (lf 134702322573461)) (node (lf 13624729743) (lf 747682760361295894) (lf 13624729743) (lf 13624729743)) (node (lf 110016824881924623630630988) (lf 7969822183543728963604) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013707411) (lf 139651063988240) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 138551887888456) (lf 499755) (lf 499755)) (node (lf 65426915254343) (lf 1071957876786708536) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367919587504) (lf 108862657576996) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1400995) (lf 131952334995496) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 8855355984270085161004) (lf 12953575609) (lf 12953575609)) (node (lf 6241755165) (lf 7674476113383164837896) (lf 6241755165) (lf 6241755165)) (node (lf 2089211) (lf 7674737355146901635140) (lf 2089211) (lf 2089211))) (node (node (lf 130304007577765) (lf 327696) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485861384) (lf 1130504670667014152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 118756383326216) (lf 7852564517) (lf 7852564517)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 131403519221927) (lf 131948911853584) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443769540) (lf 698136016963354636) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986798631) (lf 90169349013516) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957911) (lf 17046683688) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843385361) (lf 16845668388) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 7969822184643240591382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100065692762246) (lf 13087653934) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056363) (lf 1008900880973791272) (lf 2056363) (lf 2056363)) (node (lf 1777753) (lf 1044943975603830854) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 8560226090190170095654) (lf 16980549861) (lf 16980549861))) (node (node (lf 100617059360903) (lf 963877534721294388) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758963909) (lf 8855401024664405458996) (lf 13758963909) (lf 13758963909)) (node (lf 17114587351) (lf 7674521149379438624776) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388927) (lf 118760544075846) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 132504104607919) (lf 918844280247222288) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928551661581) (lf 1130533258238197772) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161865) (lf 8560027918612425900046) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 123156980039726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080987069898653896) (lf 101166881374235) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114734831) (lf 8707610890496253411364) (lf 17114734831) (lf 17114734831))) (node (node (lf 1261056275651919880) (lf 14362632278) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980123837) (lf 1008911876090232872) (lf 16980123837) (lf 16980123837)) (node (lf 761939) (lf 1044953871208480856) (lf 761939) (lf 761939)) (node (lf 140204310421687) (lf 1071971072335528016) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57728185999369) (lf 1135012670153392192) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 8855401035659521736776) (lf 15503909063) (lf 15503909063)) (node (lf 843877) (lf 828759097586679816) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 9003074085033454960744) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412517) (lf 112160655638556) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 1130504671472320532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 82473304375316) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 98966985670672) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825639465) (lf 123157516910646) (lf 3825639465) (lf 3825639465)) (node (lf 14564237461) (lf 1441819) (lf 14564237461) (lf 14564237461)) (node (lf 1657386792662138960) (lf 101166076067876) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 15101075613) (lf 94568939094056) (lf 15101075613) (lf 15101075613)) (node (lf 17114341567) (lf 1135030259721961512) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 15838961772) (lf 1826971) (lf 1826971)) (node (lf 7986815033) (lf 7674737348549831868472) (lf 7986815033) (lf 7986815033))) (node (node (lf 11068316684945203691532) (lf 1080981571400237142) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874309) (lf 1130480481410842632) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 9076680864566774104072) (lf 1990819) (lf 1990819)) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3260771) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025301) (lf 7527091322972686172188) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040845455) (lf 1130504671606538262) (lf 16040845455) (lf 16040845455)) (node (lf 132507057873069) (lf 114359142055956) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1946329107) (lf 89620666974236) (lf 1946329107) (lf 1946329107)) (node (lf 417835) (lf 131955086458956) (lf 417835) (lf 417835)) (node (lf 103367511432038939215151126) (lf 12349300792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085497268139327664) (lf 9076770951952484466724) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 29139809902597) (lf 139648916504616) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953526449) (lf 8855401020266358947884) (lf 12953526449) (lf 12953526449)) (node (lf 16980386013) (lf 6051171642093026263048) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 8560226106682844512324) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 130303739076749) (lf 12214255632) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 1130512367248523272) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 129751499767816) (lf 15638241477) (lf 15638241477)) (lf 3375405)))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 819749693805658128) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 1130493675819008012) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 936845488912203788) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802505339063) (lf 109962706092076) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396716465226405969936) (lf 1130504672680280102) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 8560226081394077073430) (lf 1957999) (lf 1957999))) (node (node (lf 117659959222406) (lf 13087703092) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575917) (lf 1144009971319816232) (lf 4362575917) (lf 4362575917)) (node (lf 5973401673) (lf 1130538759688732742) (lf 5973401673) (lf 5973401673)) (node (lf 1135041812513980596) (lf 8707908129171172032550) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1035923583015338118) (lf 1144021519816441908) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15369609413) (lf 7527136373262611120182) (lf 15369609413) (lf 15369609413)) (node (lf 12986944728738600517712) (lf 82472499068936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555359906676926) (lf 8707836094666878156880) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 131954281685166) (lf 1144024264971190288) (lf 131954281685166) (lf 131954281685166)) (node (lf 130306155323595) (lf 16845471756) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404873) (lf 11812323342) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918820095354028164) (lf 3473791) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309215443) (lf 138001864065092) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 972874287541846052) (lf 16040943791) (lf 16040943791))) (node (node (lf 237595) (lf 15033172035) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 1080973869248479272) (lf 12684992669) (lf 12684992669)) (node (lf 778267) (lf 1130537661385048152) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 1062977067220303976) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8855401037858544992332) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 11812274184) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 135255768875116) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864341) (lf 138548935098396) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027415695) (lf 1044920335634071572) (lf 14027415695) (lf 14027415695)) (node (lf 68727060930667) (lf 7305649324896429572116) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361882121) (lf 112155286855696) (lf 44531361882121) (lf 44531361882121)) (node (lf 466985) (lf 109964048269376) (lf 466985) (lf 466985)) (node (lf 16443285653) (lf 891813891691561016) (lf 16443285653) (lf 16443285653)) (node (lf 132507192107185) (lf 9002893903664964468772) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15033958556) (lf 100066497314856) (lf 15033958556) (lf 15033958556)) (node (lf 1144019871287656622) (lf 9371729710346070769708) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 2056395) (lf 1130538762775740532) (lf 2056395) (lf 2056395)) (node (lf 7852466233) (lf 8781587028970692018232) (lf 7852466233) (lf 7852466233))) (node (node (lf 11068532865973856010252) (lf 1144046259834699888) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 1130484879457419272) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 108860778528776) (lf 7315726437) (lf 7315726437)) (lf 3178789))) (node (node (node (lf 2751602697) (lf 3211625) (lf 2751602697) (lf 2751602697)) (node (lf 9002857885867424759956) (lf 9298077833243826683932) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065159822) (lf 1130533258909286422) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104396091621) (lf 134150351650836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537312403) (lf 900827138327379996) (lf 10537312403) (lf 10537312403)) (node (lf 1548467) (lf 131955757547606) (lf 1548467) (lf 1548467)) (node (lf 119311441649815) (lf 936856485035114564) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 127554355527716) (lf 16443662515) (lf 16443662515))) (node (node (lf 99517413499013) (lf 819749701120606252) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 8855337970971087274030) (lf 581699) (lf 581699)) (node (lf 1810589) (lf 78074452492296) (lf 1810589) (lf 1810589)) (node (lf 114852565098911132447113276) (lf 8560262135479863541828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8707709976289488486540) (lf 14362001424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 1130522262853320712) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676901) (lf 6051198665889813790732) (lf 15906676901) (lf 15906676901)) (lf 3506477))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 94560953106448) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 1130534357481406472) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 7231862344203410636812) (lf 7449944167) (lf 7449944167))) (node (node (lf 9195012228) (lf 3211631) (lf 9195012228) (lf 9195012228)) (node (lf 31339772698647) (lf 12214255656) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843418185) (lf 138000521789476) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 8707601875600417259542) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 810733704834072708) (lf 1335336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564843) (lf 139653010145376) (lf 1564843) (lf 1564843)) (node (lf 135804116066455) (lf 1130537660042870852) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566579) (lf 972874287676063782) (lf 8389566579) (lf 8389566579))) (node (node (lf 1026919682161262724) (lf 1135014320024813612) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 7527091336166825705524) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 7969660047360073564168) (lf 6510338135) (lf 6510338135)) (node (lf 1139548160517701820) (lf 127556503011396) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 819750793317302288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 1130511268005314572) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 8707800028486463782924) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968418983) (lf 138550008840236) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101206729) (lf 1044926383417786406) (lf 15101206729) (lf 15101206729)) (node (lf 69826438291503) (lf 135249997512726) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5972877321) (lf 13087801408) (lf 5972877321) (lf 5972877321)) (node (lf 8389107765) (lf 1008905279020367912) (lf 8389107765) (lf 8389107765)) (node (lf 729161) (lf 1130531063778312272) (lf 729161) (lf 729161)) (node (lf 8523800663) (lf 1098979475960266808) (lf 8523800663) (lf 8523800663))) (node (node (lf 57727112241189) (lf 1144014371850010678) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027664485213765386246) (lf 8855355989767643299894) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101321433) (lf 8707601867903835865096) (lf 15101321433) (lf 15101321433)) (node (lf 3326211) (lf 8781713142954398154832) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 1144046255204073488) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 16845488142) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542600) (lf 118756785979406) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 85766403489808) (lf 1171471) (lf 1171471)) (node (lf 4362543159) (lf 123157382692916) (lf 4362543159) (lf 4362543159)) (node (lf 16443400389) (lf 138003206242392) (lf 16443400389) (lf 16443400389)) (node (lf 1974385) (lf 7305739405685070168100) (lf 1974385) (lf 1974385))) (node (node (lf 10478020865789331144716) (lf 16107724912) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 1080976068271767592) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 1130534363923857512) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 15973351534) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745452171) (lf 963882483530252364) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 9372026965513663807564) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (lf 3457297))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025331) (lf 1008892084880736284) (lf 134702591025331) (lf 134702591025331)) (node (lf 14966988943) (lf 10403086356) (lf 14966988943) (lf 14966988943)) (node (lf 62129722466349) (lf 972874286468104212) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 131954482479120) (lf 1204243) (lf 1204243)) (node (lf 12886417588) (lf 117661166649416) (lf 12886417588) (lf 12886417588)) (node (lf 1098999269451923604) (lf 1044936279022436408) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507057660081) (lf 8707755005684329529380) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 417827) (lf 112163272884264) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 7896107278036934131756) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389402717) (lf 792710509358055432) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 130854232637496) (lf 1024123) (lf 1024123))) (node (node (lf 130303739125925) (lf 783712100156669968) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 1130494775062216712) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 97318524510351) (lf 109955994943504) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013001) (lf 1130538755527983112) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927751) (lf 8781388846397831544844) (lf 7449927751) (lf 7449927751))) (node (node (lf 13422895238) (lf 3375473) (lf 13422895238) (lf 13422895238)) (node (lf 93696104730989123407855654) (lf 15033172008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418129) (lf 1044925283906158628) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127393965) (lf 972874286602321942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838921751) (lf 11543273516) (lf 5838921751) (lf 5838921751)) (node (lf 1466523) (lf 783720896249823272) (lf 1466523) (lf 1466523)) (node (lf 9076770979996205891734) (lf 1130517868967493702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549875) (lf 7674674288259443916838) (lf 16980549875) (lf 16980549875))) (node (node (lf 88859811084653856798556166) (lf 864790095440904244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953832472922519257092) (lf 8265060178308352278580) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843423) (lf 6789077433839769534472) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529086) (lf 8707800060372300988486) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 918834384642424848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 972862741059141644) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161895) (lf 129751768203276) (lf 7584161895) (lf 7584161895))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802505322647) (lf 109962840309806) (lf 135802505322647) (lf 135802505322647)) (node (lf 132505178579145) (lf 1130538757541249062) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090799) (lf 7305658340891777351716) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5973155861) (lf 13691543628) (lf 5973155861) (lf 5973155861)) (node (lf 12953559221) (lf 1080963973643681832) (lf 12953559221) (lf 12953559221)) (node (lf 15101272265) (lf 1130538760359821392) (lf 15101272265) (lf 15101272265)) (node (lf 69826975260727) (lf 13288996934) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 31338833158153) (lf 918841539252813888) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 8855355999663247949896) (lf 15503794375) (lf 15503794375)) (node (lf 15101305041) (lf 8560036922513145774088) (lf 15101305041) (lf 15101305041)) (node (lf 3482023) (lf 127557845188696) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 16308953267) (lf 95667980976156) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 1130494775867523092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 6789077440436839301140) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448974183116652550) (lf 1597456) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362543157) (lf 109963377180726) (lf 4362543157) (lf 4362543157)) (node (lf 16443482329) (lf 138004682637422) (lf 16443482329) (lf 16443482329)) (node (lf 62129722695761) (lf 8781478931584518651940) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537312397) (lf 17046986878) (lf 10537312397) (lf 10537312397)) (node (lf 8523341871) (lf 1080981565829988392) (lf 8523341871) (lf 8523341871)) (node (lf 1827027) (lf 16846225512) (lf 1827027) (lf 1827027)) (node (lf 7986913369) (lf 7674728341350577111096) (lf 7986913369) (lf 7986913369))) (node (node (lf 24741897609229) (lf 1135019269370642508) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 9298240000213807661152) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 7969876220142187741192) (lf 1925315) (lf 1925315)) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 8855211860285916020764) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040681615) (lf 96767426347030) (lf 16040681615) (lf 16040681615)) (node (lf 110016382146554406048989228) (lf 101165002326036) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 10940022812) (lf 12013723795) (lf 12013723795)) (node (lf 499739) (lf 139651399532616) (lf 499739) (lf 499739)) (node (lf 48934106488855) (lf 1130534360702631992) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 114360215797796) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1466531) (lf 131954482479144) (lf 1466531) (lf 1466531)) (node (lf 12953575601) (lf 9298077842039919706156) (lf 12953575601) (lf 12953575601)) (node (lf 8389369885) (lf 8559919828922833928200) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 7969885260326791331908) (lf 2056435) (lf 2056435))) (node (node (lf 103915728511117) (lf 11543085072) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 882790748243132424) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 8707908112678497615880) (lf 6778560549) (lf 6778560549)) (lf 3408169)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 105015240155279) (lf 138546786926608) (lf 105015240155279) (lf 105015240155279)) (node (lf 7969930299079227113608) (lf 1130481581190922252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6912794663) (lf 792724803277864972) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3539313) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 95669054717996) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192721) (lf 96768164585510) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368015970476) (lf 101165136543766) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117657878806662) (lf 12080021539) (lf 117657878806662) (lf 117657878806662)) (node (lf 2056347) (lf 819750793317302312) (lf 2056347) (lf 2056347)) (node (lf 6510288983) (lf 1130531063107223622) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461493) (lf 8707800042780114944038) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 127005875364007) (lf 1008913530995081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 8855446060660679245876) (lf 112713432342661) (lf 112713432342661)) (node (lf 2089183) (lf 7969669054559328321544) (lf 2089183) (lf 2089183)) (node (lf 1148555360443678942) (lf 127556637229126) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 132504104607917) (lf 1008916274136809488) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939109294114947140) (lf 1130537656284774412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161833) (lf 90169483231246) (lf 7584161833) (lf 7584161833))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761491) (lf 101166882185272) (lf 1761491) (lf 1761491)) (node (lf 140203907735727) (lf 91270471270436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261056277933637652) (lf 14362001475) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058221) (lf 918844280247222312) (lf 12685058221) (lf 12685058221)) (node (lf 1007709) (lf 1130531064315183192) (lf 1007709) (lf 1007709)) (node (lf 135805995245751) (lf 13960085584) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10920724715757726105608) (lf 1135014321366990912) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14430036103) (lf 9371909869724328706120) (lf 14430036103) (lf 14430036103)) (node (lf 876645) (lf 936845488643768328) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 129757942218856) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3490135) (lf 1543626759) (lf 1543626759)) (node (lf 64324987412501) (lf 117658213859356) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898083468) (lf 1130512368053829652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 6125057704176870785044) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 105557613084688) (lf 9346855575561) (lf 9346855575561)) (node (lf 466997) (lf 131953610063926) (lf 466997) (lf 466997)) (node (lf 16443449493) (lf 1441947) (lf 16443449493) (lf 16443449493)) (node (lf 1657386792527921232) (lf 7305793448880598712356) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1573020) (lf 107213926793256) (lf 1573020) (lf 1573020)) (node (lf 12819292335) (lf 1144052852273938472) (lf 12819292335) (lf 12819292335)) (node (lf 1728715) (lf 16846258284) (lf 1728715) (lf 1728715)) (node (lf 7986683961) (lf 108863999754296) (lf 7986683961) (lf 7986683961))) (node (node (lf 11068532865973856059428) (lf 1144031966183538774) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120437257) (lf 698136016694919176) (lf 44535120437257) (lf 44535120437257)) (node (lf 1597603) (lf 107761266884616) (lf 1597603) (lf 1597603)) (lf 3473693))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322458773) (lf 7527136358968959959068) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159878) (lf 1130517865746268182) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104127639757) (lf 118757188632596) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946329093) (lf 774708756574732316) (lf 1946329093) (lf 1946329093)) (node (lf 417819) (lf 138552156323916) (lf 417819) (lf 417819)) (node (lf 119311441748167) (lf 16845832248) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986913395) (lf 118758262374436) (lf 7986913395) (lf 7986913395))) (node (node (lf 55528894308389) (lf 139646432993320) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194305118384) (lf 8855446056262632734764) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101304989) (lf 792711608869699592) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347516) (lf 8707800059272789360708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6936768500368374268044) (lf 12885426192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013063) (lf 936833943771676680) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241445) (lf 130851011411976) (lf 15638241445) (lf 15638241445)) (lf 3391789)))) (node (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 918828887084204048) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443753096) (lf 1130494775330652172) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 11812306956) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 101553901350691461164236816) (lf 1130511269750145062) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826572574823) (lf 8707800033984021921814) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675913) (lf 12215148598) (lf 1543675913) (lf 1543675913)) (node (lf 4362575901) (lf 864790088797028392) (lf 4362575901) (lf 4362575901)) (node (lf 729175) (lf 13288824902) (lf 729175) (lf 729175)) (node (lf 2023543) (lf 127554489745446) (lf 2023543) (lf 2023543))) (node (node (lf 1035927981061849222) (lf 864791194952532022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758931077) (lf 7527172402059630149686) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401457348696) (lf 6125057697579801018376) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 118761215164496) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 131954281685164) (lf 1080976068271767568) (lf 131954281685164) (lf 131954281685164)) (node (lf 130305886871749) (lf 1130494775464869902) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 8560117990604973473806) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891447050372) (lf 3506559) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 105565196386356) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 108863463579718) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 1044931881579905060) (lf 17114718439) (lf 17114718439))) (node (node (lf 1286299) (lf 15033983072) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 1135017065582231592) (lf 16980091053) (lf 16980091053)) (node (lf 680011) (lf 1130538760896692312) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 1071984266475061352) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3154485291) (lf 963880284506996808) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 9298122895628379537484) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885)) (node (lf 3162383) (lf 135255903092846) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 139648446742556) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966988999) (lf 1130531059751780372) (lf 14966988999) (lf 14966988999)) (node (lf 68726792478765) (lf 8560027921910960783380) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1224988445433233416) (lf 112163272884240) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106115288719541) (lf 112163071557696) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269854691524) (lf 1130512370469748792) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507192074449) (lf 9076680879959936892964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1835200) (lf 109955994943523) (lf 1835200) (lf 1835200)) (node (lf 1581121) (lf 7527082324569524437036) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 16375832692) (lf 1663131) (lf 1663131)) (node (lf 7047159865) (lf 114361557975096) (lf 7047159865) (lf 7047159865))) (node (node (lf 97318390292645) (lf 1144052854756982908) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333810761) (lf 698140414741495816) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 7969930263337716285448) (lf 7852597349) (lf 7852597349)) (lf 3195173))) (node (node (node (lf 4899086345) (lf 3309929) (lf 4899086345) (lf 4899086345)) (node (lf 9002839869819446395028) (lf 9371864809538799108124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071978771065127054) (lf 1071941933532561430) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057823949) (lf 6125057705276382412822) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12147925139) (lf 918841536836894748) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 138552827412566) (lf 1548459) (lf 1548459)) (node (lf 135804250415255) (lf 1130522266879852612) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 129753378816036) (lf 16577880275) (lf 16577880275))) (node (node (lf 125906229502117) (lf 900827139401121836) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 9371846805035894243374) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 5534689829625983565832) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527037) (lf 8707836088069808390212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8707709974640019669132) (lf 15033171984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 1044920334828765192) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 6051207673089068548108) (lf 16443547845) (lf 16443547845)) (lf 3359023))))) (node (node (node (node (node (lf 1106053) (lf 3473717) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852390) (lf 95660598951952) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119310502109321) (lf 1098963530357309448) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986815079) (lf 7305649320498383061004) (lf 7986815079) (lf 7986815079))) (node (node (lf 109960357789828) (lf 3244399) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424767508519) (lf 13422362664) (lf 65424767508519) (lf 65424767508519)) (node (lf 44535388905489) (lf 828752501791981604) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 90170020102166) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 548904) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 138554572243056) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571270) (lf 1130538759554515012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415221) (lf 1044931881714122790) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8412526040113556504708) (lf 864786796906020910) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7527136372163099492404) (lf 1728707) (lf 1728707)) (node (lf 8523620447) (lf 8559955857719852957704) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 129755526299716) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 8781442908838841073806) (lf 918829986595848208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1925323) (lf 1130512367516958732) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 114358605185036) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968418967) (lf 139649520484396) (lf 135801968418967) (lf 135801968418967)) (node (lf 16174948553) (lf 1130531060959739942) (lf 16174948553) (lf 16174948553)) (node (lf 13503521126143666995246) (lf 792724804888477732) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5973155863) (lf 13423108168) (lf 5973155863) (lf 5973155863)) (node (lf 4094009373) (lf 864791188308672552) (lf 4094009373) (lf 4094009373)) (node (lf 15101272279) (lf 1130533262801600592) (lf 15101272279) (lf 15101272279)) (node (lf 8523800631) (lf 1107986675215024184) (lf 8523800631) (lf 8523800631))) (node (node (lf 31338833174537) (lf 900825483422752832) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 7896125303430559924288) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101321425) (lf 90169080578056) (lf 15101321425) (lf 15101321425)) (node (lf 3350935) (lf 9003074071839315427408) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 12148170899) (lf 1144052852273938448) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 738675560972320788) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957033582792) (lf 8707908115977032499214) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 25839664226315) (lf 107212852920336) (lf 25839664226315) (lf 25839664226315)) (node (lf 3825655849) (lf 131953475846196) (lf 3825655849) (lf 3825655849)) (node (lf 14161584277) (lf 127555161251944) (lf 14161584277) (lf 14161584277)) (node (lf 62129856946281) (lf 7969822192339821985828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164998020038606868) (lf 16912769148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 1135019264605519912) (lf 8523358271) (lf 8523358271)) (node (lf 1810635) (lf 1130537662458789992) (lf 1810635) (lf 1810635)) (node (lf 1144050110474928310) (lf 16376004724) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15772016811) (lf 1008918479804039244) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 8855446079352376918102) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 101164197019656) (lf 1892547) (lf 1892547)) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 99517816152213) (lf 6420241642551826022428) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040730767) (lf 16845537300) (lf 16040730767) (lf 16040730767)) (node (lf 68726792429613) (lf 11812372500) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 138549404860432) (lf 1543675923) (lf 1543675923)) (node (lf 516157) (lf 123158724870216) (lf 516157) (lf 516157)) (node (lf 1098999269854576788) (lf 1130531062167699512) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132506789224625) (lf 8781541981979301953572) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351843) (lf 117660831105064) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 7896125292435443646508) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321693) (lf 6789032397843495747592) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 134152767569976) (lf 1040507) (lf 1040507))) (node (node (lf 130303739125901) (lf 819740897712504848) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754491495030974873608) (lf 138000521560072) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315693605) (lf 8560262102494514708488) (lf 7315693605) (lf 7315693605)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 105015240155303) (lf 112155286634512) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 10402988040) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 9002749775282748817420) (lf 7449927719) (lf 7449927719))) (node (node (lf 13422895236) (lf 3408241) (lf 13422895236) (lf 13422895236)) (node (lf 93696104730989123407855638) (lf 16107044904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192777) (lf 1130537657895387172) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 11812388886) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782145171) (lf 13087637548) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 900814488306286632) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061472918) (lf 972886381565771846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 8560118003799113007142) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88859811120682653817520134) (lf 900827139937992756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 9371864822732938641460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114603743) (lf 7231799291609604079624) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 114362497499206) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 106114751783085) (lf 1144014369366392848) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 1130522263121756172) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258185) (lf 135249326424076) (lf 7047258185) (lf 7047258185))) (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 135801968320663) (lf 112161863598126) (lf 135801968320663) (lf 135801968320663)) (node (lf 132506252353741) (lf 11141341222) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 7969741127546529169444) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155849) (lf 13690830915) (lf 5973155849) (lf 5973155849)) (node (lf 12953559213) (lf 1144014369366392872) (lf 12953559213) (lf 12953559213)) (node (lf 123159866687688) (lf 13959913552) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975031351) (lf 1044949474571255888) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 57728185999397) (lf 1080969474624847936) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 9371864833728054919240) (lf 13490512007) (lf 13490512007)) (node (lf 15101272273) (lf 8707610875103090622472) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 129756868477016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 98966515908636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 138000521658388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 7674521155976508391444) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 10939072528) (lf 11745222795) (lf 11745222795)) (node (lf 4362543157) (lf 112162400469046) (lf 4362543157) (lf 4362543157)) (node (lf 14832836757) (lf 138005085290612) (lf 14832836757) (lf 14832836757)) (node (lf 1657386792662171752) (lf 9002839860469435924516) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14832345229) (lf 17046683715) (lf 14832345229) (lf 14832345229)) (node (lf 12953575607) (lf 1144031961552699432) (lf 12953575607) (lf 12953575607)) (node (lf 1827019) (lf 1130534364192292972) (lf 1827019) (lf 1827019)) (node (lf 7986913337) (lf 8560172056890246201400) (lf 7986913337) (lf 7986913337))) (node (node (lf 59926403964941) (lf 1144026466477916236) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 9372081028500401651824) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 8560172030501967134728) (lf 1925283) (lf 1925283)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 101716973625493) (lf 9371720694350722990108) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966907023) (lf 138000521674774) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091627) (lf 9002893894868871446548) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 117661435084876) (lf 516139) (lf 516139)) (node (lf 65426780905495) (lf 1130537659237564472) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919390896) (lf 8560262117887677497380) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1351717) (lf 138549404860456) (lf 1351717) (lf 1351717)) (node (lf 12953559225) (lf 9371864818334892130348) (lf 12953559225) (lf 12953559225)) (node (lf 1843421) (lf 8707493781512778776584) (lf 1843421) (lf 1843421)) (node (lf 2056427) (lf 8560181070686570725444) (lf 2056427) (lf 2056427))) (node (node (lf 130304007577741) (lf 11677319184) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125765) (lf 1130511267736879112) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906709733) (lf 9076842994153359736840) (lf 15906709733) (lf 15906709733)) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 131404458762415) (lf 139646432772112) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560226109437932765320) (lf 1130484879725854732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 7674593209172499939340) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091751) (lf 98967589650476) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396716473473078755400) (lf 138000521805862) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298226494919463764140) (lf 7674728322658879438870) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117659959222418) (lf 12080930868) (lf 117659959222418) (lf 117659959222418)) (node (lf 9224227824150015983770) (lf 900815587817930792) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288983) (lf 1130533262130511942) (lf 6510288983) (lf 6510288983)) (node (lf 16980549813) (lf 114360350015526) (lf 16980549813) (lf 16980549813))) (node (node (lf 819750800901554310) (lf 1080962877555081268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15369576645) (lf 9298167918430513791028) (lf 15369576645) (lf 15369576645)) (node (lf 1843297) (lf 8559964864919107715080) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678910) (lf 129755660517446) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 105564995961004) (lf 1080973869248479248) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344237589254090412032012) (lf 1130538755796418572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 828759097989333006) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 138550143057966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990867) (lf 101166881923128) (lf 1990867) (lf 1990867)) (node (lf 16175194287) (lf 828759099465728036) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261056277933637640) (lf 14362894422) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12685058205) (lf 963880277192015912) (lf 12685058205) (lf 12685058205)) (node (lf 761883) (lf 1130533263338471512) (lf 761883) (lf 761883)) (node (lf 140204310323415) (lf 1044953872617767000) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10920940896786378440712) (lf 1144019869408149568) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15503777927) (lf 9372081006510169096264) (lf 15503777927) (lf 15503777927)) (node (lf 106994141370981130044981282) (lf 972874285662797832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 134155988795496) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 123155772080156) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027415751) (lf 1130517865612050452) (lf 14027415751) (lf 14027415751)) (node (lf 9224444023324234301610) (lf 6789140490831622602772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898509) (lf 109964249595920) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362543145) (lf 138550679928886) (lf 4362543145) (lf 4362543145)) (node (lf 16443482309) (lf 2056368) (lf 16443482309) (lf 16443482309)) (node (lf 132507192107241) (lf 7969876235535350530084) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1835164) (lf 95668450738216) (lf 1835164) (lf 1835164)) (node (lf 17114325175) (lf 8855220876281263800364) (lf 17114325175) (lf 17114325175)) (node (lf 2056403) (lf 1130538762373087342) (lf 2056403) (lf 2056403)) (node (lf 7852597337) (lf 7969930289725995352120) (lf 7852597337) (lf 7852597337))) (node (node (lf 11068532857727317475340) (lf 1135039058432458864) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745221) (lf 1130481580922486792) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 7674737322161552801800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 6936804533563976614036) (lf 7896125283639350624284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999913480043151502) (lf 1044920335768289302) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104127639725) (lf 8707908119275567382548) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3557007381) (lf 878296495806578716) (lf 3557007381) (lf 3557007381)) (node (lf 94905178124558540946620442) (lf 139651667968076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 122610110881991) (lf 891820488761327684) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 8707908128071660404772) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274378863047984037892) (lf 139651063988264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 9298167914032467279916) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 6789041405042750504968) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675216444) (lf 9076734940747651481668) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8707709976289488486564) (lf 13422362640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 1130517864806744072) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 135249057988616) (lf 16443613413) (lf 16443613413)) (lf 3440941)))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 131404458746023) (lf 1080958476085461008) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 138000521592844) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 101164465455116) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944059559947) (lf 3539321) (lf 15944059559947) (lf 15944059559947)) (node (lf 135802102669479) (lf 117659287601196) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432137) (lf 1130512369261789222) (lf 14027432137) (lf 14027432137)) (node (lf 62129856897071) (lf 114359276273686) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3825393685) (lf 13087719478) (lf 3825393685) (lf 3825393685)) (node (lf 8389140541) (lf 900818886352863272) (lf 8389140541) (lf 8389140541)) (node (lf 6510288969) (lf 16845946950) (lf 6510288969) (lf 6510288969)) (node (lf 8523800691) (lf 936849889374634040) (lf 8523800691) (lf 8523800691))) (node (node (lf 8486322024707295297670) (lf 918834390481076278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369543813) (lf 7896107283534492270646) (lf 15369543813) (lf 15369543813)) (node (lf 1585320401457348688) (lf 792723703497785352) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 8707908152260916215888) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3490121) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 1135019264605519888) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 936833944174329870) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 101164599672846) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828892453707914) (lf 3539327) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655861) (lf 109963242962996) (lf 3825655861) (lf 3825655861)) (node (lf 14564352197) (lf 138001998282822) (lf 14564352197) (lf 14564352197)) (node (lf 16040911023) (lf 1107982276363206692) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269907) (lf 16107044899) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 1144024264971190312) (lf 16980091037) (lf 16980091037)) (node (lf 614427) (lf 14496784472) (lf 614427) (lf 614427)) (node (lf 1144050111280365782) (lf 15570698344) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 11745468587) (lf 1080973874818842696) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 8855446073854818779212) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 7305739390291907379208) (lf 1876163) (lf 1876163)) (node (lf 3211535) (lf 135256305746036) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337380) (lf 774704900767809564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040730823) (lf 1130533258775068692) (lf 16040730823) (lf 16040730823)) (node (lf 68727060930661) (lf 8707601874500905631764) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1225023080250851340) (lf 117660831105040) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105565532897460) (lf 117660629778496) (lf 105565532897460) (lf 105565532897460)) (node (lf 990910679371776148) (lf 1130517868027969592) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507192074417) (lf 107763145932836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15033958556) (lf 109962102112296) (lf 15033958556) (lf 15033958556)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9224371956932425629850) (lf 16846323828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693418338862694456) (lf 118759604551736) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 97318390292621) (lf 1144052856904466556) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852041) (lf 1130485978969063432) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181)) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 3178861) (lf 40134926016521) (lf 40134926016521)) (node (lf 9002857884217955877012) (lf 11543085096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071978770662473870) (lf 10403102742) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057823917) (lf 7231862349700968775702) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626117) (lf 1080971123422527516) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 139652339056726) (lf 1548443) (lf 1548443)) (node (lf 135804116164807) (lf 1044942876092203076) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 134151425392676) (lf 16577880243) (lf 16577880243))) (node (node (lf 810742502000967812) (lf 918841537910636588) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 8265060175009817395246) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 6051198663690790535176) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054703836) (lf 118760409858116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8707709976289488437388) (lf 16107044880) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013061) (lf 1130531058946473992) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 6125057699778824273932) (lf 16443547813) (lf 16443547813)) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p29024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x441c8655109874e441e06691058f8220ca881c5f12203186432050db8aaa153c2834827904e228c02f90daa1ff00ec04250fd8076021a87dc40921b943e6142818ea1ef1554283444b8702011c22550f584021a9a879c42108f543c6325866ca1df053405d50ed8be6190285ac14d216943ae108902ca17f42fc41a444b88960e82224c449087e157a86bc5f321ad43a62c8855ea1cf0de41c844d7870618641fc84d6a1cb18341d3450f829a010c05d420d8a1e1faa04bc20d03c2025c0e450e384e60b8282ac05321950aae3718640854b0a94155831690df228c43785b68efb1a3c349877d20a943860b4819ca1bf186c1f890dd8be6191286dc8312105421e0b180510c26421a86cc64d0d25435e1f8863ea1ab0a7c0ce50d3838e0c5a868c1630c2a063a867c61d2061433641a90bf0319432e1bd861109d60ea2864c2132059431e25a8510a18b0a0c17141ed83da077c18b50c386e60b8a860c7430e8a187c82250bf90ba1fa20bbc177104942f62e586c2a1770e9c85cd06110f142de1bc85e90721143e40a8837074d0e961bd83a48a1b14342a6850ea16b0dcc0aa47b78c2213bc1d442b990ba1eda15bc2b706060ae2859c5f10c8942a60b190a8a16300fc857c06701151f0644b87c0a15b002c0038112a157001c08a50a98c16016c0c742818822023213ec28105f609f2853c5910756141a7ffc0731ffd42962ca86b30f29401e1ac9006823700ec04280110179045e08d8013022d428e0b3804502fd1a6621084768d2b03a408245bb8d3216ec34a50a18eca15a4054904b0cd2076445687f991261fe204cc47d08ea0264069509f8c02061a263c4c70abd427604980b8a1371bdc38d509985360a5418b4e258152389284bc355056142560748114a12716e4417c5bb0d8505de450882f074d00c60b0803103a205da821c10304f53cce04980d29e63024c05e47479fda0c5c37f824e8e871d0c2e287469e5f3cc479986c71e5d22fe1a89042902722fc17b88231025424614788b91017226c405508f8e821cfc1578508a11b0a84284508b896e1c02844c16b0382008a603cc070e9a2fe283bc05320ed421e143818ea10b00542eb50838c2a0e9e1bd83a6a1030dec02f83a8a0ff091418b507d82d2188c2eb47b38fc61eca83dc62300ca066a83cd061109141de1bd83a7010620bc45087b2a0eb1d2c668507387c20f1c5f95071837e088a630ccef04ae3182837c6c101a611da836c5d70eda1bf42af506b880a18fa834c6170c812e6616582d91731229e17b8817116a20323d4c8a70f5221842ce489991561d7c3d5c7ab1131419e18f8774a0cb15943b9438f86f20e3a831c7db20c32284417505f8a961574227505d82c205da3bac7650ee9416e03180868ee71d943b950598eca0c943ba46f98eda1be282bc3790bbe0f4c1c7505583c20c5a37cc6f90abd414e0df809701a5030e38b8782817f02fc00480c2a09341242ce50518aee0e4c227504f8ed6164c39d8798a0470d14811504d8e261c342eb478b8ece1c943c5504b865219a43bc504986ca411e4338869103d1e163b583530b1e1e6430f83330ae61e14326903ca08b163c8205043837e08bc1144fc98ad219847e450418ed60d4c3cd503f8afa1e1281ec7690f061e1437b85f70bad023e0b3803f0bfe09c40c2408d811e001c046503b80c6023281cc59f0f2240de7e2885e8f97226c3e5503586b21e72819c5f50c8540c60b4829d033940be2f081768f4f0e0c3d344d789f20ee2262c4c509ae157a816c1690c3a066a815c2af0fc1086e04b821b01a540a60ae857502a9409e1268316a04b09141595023863e0d92810c0e902311e763b5879ca03f12d42af48838aee157a280c8a11105117622b845d0a02157a80ec601009a0e8280dc1130032034a3eec8a30fb91f8637b87448f4f13ec1fa83b8841f1e9c3f0409b8282026a105c20f04160c5a80cc57108421284227501588c2405280bc56d0ace2dda80ac45f0451404e313819ca02303b4089500f820203ec011500d8b961c6a805c57709bd402642a859ea00f1dac2ca86c10f35067e0b48629033d1eee44b87ba9103225c44050058ae2113a801c7690f09400645188269fff18a40ce484f916a213a7fec7d110c11fd645487f490ab3f1c430482b90d221523efc82b10ba1f7a7fdc32f1fd51e5e3b587969ff3209c451887a9fef1c241928776911b22343684ff5837e0892324c5b90e81191e32385b90c913fce0fa831702de08fc12f48b38b4622ba448c61f0e81223645988b511191eb63d688909fb70c9c7ed4ff19f8a22927f2c3231fc93fbe185822c9fdb05ac0b683169fd706fc0fd4fe98ed20cf434687869fcf18d43694fcf8eca3f3a7f2c7650ada1c243bb4fe390321f4645487d09fc33f441b048039152200a7efc385070e157a7eec66303b13f6e2b686630ef13f661228fd7837e0cd418b4fd5827615b40a34fd38eca0b3c38483610eea3f467e388189f9f15b43bb486d8fb61f8e45087e2904322fc1b087b18f6220823d0c7a110da16da3ffc8930ffd1ff645a87fc9f9b03a40114fcb896a13827e4c6d10ef2223c7e3c8a9114d3f1645a88b28f8722cc45a88168f5f0c7409d8365014a207c0a485a38f5e1f5a1b4c7d111521f0a1b3c36905ce0d9a2d0c5a30a6216827e1c2c306860d9a7e0c42708e9) (q (ReplayFast.packedGroup 6 0x1643f08e7d09da0e9441888330f7221348c98dff024e048475490b51ca9464e06b80aca2ff37f48a9812714220dcc7014e4b9c9600dc1c6842b085a046c0f78e84805f45fc01751918dbe41a2017cdfd005e392a8c7c08d0812104476b862b00ee1f8473f84ed024e3b0c1b98a108fc3018c3f0518d8dbe11e28c5c57723131084226518786ae0c5a8c2c42d0bca0e2a056c091006610bc05684990286460e2cb81568197015c065518181ca381a772c42b085a046c0f78ee4a29b0de402b81632299032e04880cb211d28c603180849423284451881b90fde206c1b3517f824237ea76dc8231db545f613984dca2f345e470540e586f20244847803301ca20928bcc03306f202448bc517b83de3b2a8bbc37901ce00148bb5179885e03948bbc8250719039600280e5022942e673f8e5982423962774c1271d053b6e8478dfa9dab101c76a41ff9cfe3b740ff8eda874f0e9c36590b88fd3135477443918fca1fa4800883521063b541c88e5aa2eb15c42265173884241428a6c091006645323dec0cd0f7a0e328b8ce811cfe37f402c8091085e1efe3df80cc82ef3b2470181771d8545be07e80eea11f00cc847516d95ca0434566516b85f20aea8b4c04122cf17cc1d051658c321912857c041215d458e01b90b6a2c30194044515f8c32443a80dd01b1d6d45368a6908ea2bb137c8adc555089d4566210844e82ef00cc847860902ed455e0328ff6a2ab213441451539bfa13b47044ef98bf244f2768cef91da21d447645151884a026a3dfc7bf0f82400441985b38b660e3a8a7c0d71c014536002882481971ef4065514b9ff244328a4d10d0bbe00dc43d911da002439a886c5df0c71433631083b8a17f420c850d0bf21a1423e2179056805f00bc217838ca05f40bc841506b8bf20e8277cc7550eba3be2825c54d0aaa11da817c8370fd6063280dcebd03523a9a7fbc2131fbb188c0cd48a98a8622a27edc58d0d313f2631483b8916b186c1dc48a98a8e11da3bec5f70ef9228e313908e91431d947e4489b8c1a433244bc3292141224e034901a91130ca47ee44438702110a43bc061010921d630b911c855717bc15547b786f61eda439c05f221921c60b0902e90d31d9482540c38ed2030a3c2c78520891e2e2c4878a90cf17cc83541478276051a3bdc7650ef505e60b08178829304ec0a4414b8276052a0a2c13b02890e2e1bc838a871b0de41c6419182c606421d4c37b075106360b1818c8f1b1d9c3c6478f8ece1e3a42ec7651fb521663b28ff68eef1d943bb47798eca1de23c8c7670f21208e1eb83908fb3208c3ec47c790461f1a423c86910cd20fe4348846902b21a441f47cd90d21f323d2c8150f491e8e42e87a2906b217441a48459126211241ec89310791fc644987f08f8b224c3e2483b913620ea402c89b10091fbe44d87ee8f3f22a43cf42f791520bda420c8a91081150645a8540901322d440442439112090a426c89710991ee645187b8800b228400245b790ee16da42bc8750b6d203e43985b6900321c42db454190ae15023cfc8590a810bde40782f68487200412140058f3e00123d1c7a300091e963d28004a1cb0164872514780c643fa868c05f21a141561e69054a13f059c84f508b8eda422a018c5e7006142963b590a4a107017c841503f8ed240fa3d3c0710f4d40ce30e9032843701ac10d40ef827e03ba380c76d0e0107260b581c88f2b1dac3ca47998ed61e623cdc76b0f35066e0b4819a833305a40cc4151827a05420c3c167030d06160b381848303059c0c0418382ce060a0cbc169032d195e3b786568f071da43c147818ed21e023bfc7690efd0ee61c183b8849f05b4127417f82ce05fa3c3c7690f0d3f3e1958fce87430e041d0501380de404a892c595224944863129120a19f01bc867409782d6025a875c06b21d5413e1ab904e833f01cc0cf501d870240727f4c57d1fd1110e22183a0a28b008c2e3819a8fc31f840425143896a141a3f0c00b02291ef63de88248b6b16d435341ff8c4a0a843f041f983f20bf40ff51418a8e11ea83dc09101990e4601b83909fb3041400c80b89023019404242ad855a044a225c5f908951f5e11d823d043f0d547ec421d8fae0bdc4348810833b01940b4907b0c46087410f819c89b3019426c47eb902a1faa87cc1a921f106760ce913f85220c5a89ec42108a144ee0308086a2730104203905aa02705a41579012a17342e431c51378aaa144289ac169053e189c0cc50d5884211d226cc16921a90e461bc85df0721131e26c84c6a267058c102818c831f058c0c750f982c6182c87c40978ca2025a898c29d05c543360b190e5040a4332897c609074d44ae0b4912aa25b033c0114fff8ade16c242dc169055e3ffa428c4f10a82214444d885aa2570a747ff50bb8c1242ea86ac62721a944a6327855ea24f079c18b51258d8240d2891c4c30abd11be237855ea2430e0c03885050771447e2bb84e0a073161c81c511d8dbe190a88dc1430a9f0d740aa447d8842157a23cc4790a9e11f23dec8a10f79221e44b8886a2331a9c3f588151115203645a880d05ed11562bb8454a22f0dcc11e50d78c36435a88ac5c30c81444e19a827ea22316342d8510f8dee1cfa2d9c5b3074d443614290d0a21705a47ff44e7807a021a271c4e30a8a139a865c0912195441e01e8084a197) (ReplayFast.packedGroup 6 0x9c40c244f589ee13d42af4e138b5e0dcc0af419d840a06721d3c605074d38462f984010885383e19881508887011c221446f88d611ba706c26f0309382e12c85eb02f13826306802701b641da703c6e70c8d195e21186569c0b186c3214dff848a0ad21f8c61b07e242ca3d9c60f00a2036410280830f6606326fec40b0c8d083610681909bf7186c1fc8644983718a40cd4c1983ba0c5a508c4e9110f16bc297485b871e3fe431c484b8bfe0612424c4d304f920ce2fa81828fd317a41d2c03707491f8625a90e88faf15dc89e47bf8bda41743ef90e68f7b18040c247bb881a0232354c601030519460f481828c6300fc0bf46118596063a2dac59121e5133e2c88506874b209c8734391807e0212110c03921cd067630581ab031903368ac84210a8611d2065c2211fb902468a5908e805f133c8914001800238d2012c627205500060178065011a0eec77680cb07fa1874204819b040243fc00080d7229e02147038e050c62009430690e5106220cc8008887071a439c24685b4800300bc065806521fe18740cd8201011a10241fe841107763bb43de805907221eec30880011c12024421780330f7d0006032861d0336080487f861100b219448a98dfd1832306c1d28831106640043e080cd024200046fd90b71c1e049c7018273033a0dbc172465180b2024401980cd22e21f0427688330749184602c86510d5244141d243918f7a0164776802f0196019487f861d03360804046840908220eec86790130722382477980910c2244221c8c7d7212a0e44701812d1bf50e4602c83908faf016470290cb1db91ef601780cb011a0ff4032847921923ae23ddc08d01960ff423c46519dae13b473f40cb81963b020f3c1e70ca202523dcc34f06e916ce019842f0b651e7e2ce879f10c116ce24d884b1092400483085b287230244019842f0f79032e06583a3005e01947fb847881cb091413b40cb811a03941fd85130722395401783bb1dda3ae40328ff721fe3b9c70386cb01ae032a354ce7f1c0a015483d4655838e175a0bbc54d0aaa11ea072c02f01ca3aec0bb8ebc892f0d740ae40e5805e019488380e506e643fc0aa902902a20cdc17240e5805e019477680e501ae1eec0178065220e3fdc0468eed1daa0fcc314819b0402125c3dc40e5805e01948838ff7011a3bb4072802f00ca02347768ed51da20fcc314885b0336080432a84978eba1d5c7668ec31cae125c30286cb0d52208a3ddd0ff1c111ee687f8e0a81cb39541c880e51dc119567748ec88c6301947fb90ff1c19126632a8095812a072224bced1221e3b3a1c8c3911dc61044770439187f60ff477740e580ca0eec1fd8ebb1fee43fc77880e51c1105de3ae87511d6e136475f40e58d96032e847842f1d55031e2cb815c805f00bc76040ad8c2e17bc36b8640805f38d404683bb1dda031c20883fd081237fc04680c708223bd4046840907fa0eec77680cb0c2a420c418883720021fac05680d701ca0e44017803d010a00448c69083106240040bb814d21de02e421581ef0716179474290b5024e3b2a0bbcc1b183237f409384991c0500be30a90831062400441b87eb01ae0e44419884d005e1b143718177092e10b472f81211d0900be30a90831062400441b87eb01ae0e440178e4b024e048472b8c49188e12661b982e30fae0b92017c0d7210620c4800802e8723015c03191471462002c0128119216e0a0c70781910be208148c88e0c81cb38148a38e7f024e3b0c85a8e58815b032c776808d0776420c4188833109a1ee4208862b00ee463c05687e10a461264215917f007643fc072801121dd0396046840907fa10440724177891605dc73040e59152412c26f40cb811a0ff477540c7818e3ad4776808d0776420c418883320021ee442680cb01ca3bbc2038ed92326382c01d90ff0022461477b81ef023602e4215814d1cba05de01b838c81cb0eec7769083106e1fac30a805901ca0dcc1718283217e06443188201046e05dc1c881ef1dbe1eec2168efc8f7720c4800838a8723420c419884d10621ee47088ede82ef101c77a40e587761f8484188370fd620c480080591d0e43e4763840702ee3b0c2ef838b085610b48bd811a8197023477683a300ee144c20980411462032c74184ed024e3b241b98a1101ae048470590b51cb9032e3ab8eaf06e60b9474381211cc209cc77f40c79d6a3bb404680e50f76031c77183fb1ddd031e72a83890776384c1fd8e8107223b141b990c5018e396c85a80cb1c0d031e305837900ae058c0738037229a381c7729057104a20a43f18005109a063c0c88635018e126a1c8c05721f21d643f483909c273b8403390ff1c12032e06b80ca8f77451c73e40e580ae058c04683bb1dda0394771806707e643fc0428ed91c1645e4012803d012210bc74191771cb90396776808d01ca3bac1dd806707e643fc042803d21723b6c41487bb109a38468c98e1283ff019c04240e58ea2015c0b18063228e28c40ff800b02323abc15080e51c213b56771875d1d893abe3ae8ed29d5b10b482b4eaba2aa126a73ece7d1d5a0fec7574e7d9caa018c0b180571cfa0fec8c08ee29cfb015c0b18eef01ca382272ace5507f63b5272acee107e63b5a354c789104a140435441ff820e3bac1f98ed90eba1d443ab81ff1d8512668419079093137fe7568eaf1d56))) (q (q (ReplayFast.packedGroup 6 0x3292634c1af03662f8262dcbfd035a3232321c6e30c3a190a623c5fb03e6060a43acc4710ea018c906813f027a154c2a58cd5022a484404681570a5616c4909901318b521d69068875007a331c046840f07fa47aa623c13d0aa6152c0468157081e10442d84875988e0a0443a4c4b8c3243ea43ac8750812472a43ad20d189631c48b0808900c2019c63485530ab214249068875198632f42768c9490eb17bc2ae855310ea11fa634cc6b034231b49088c689897483463b9157189631c66388c51024233828abccd5191718741554c4b807e312c645812718d1312e0d08c4b18d531de66a86e30822191a623d20d242a00fc6238c5b98b6339464681a11949316e62d81af0352320a62dcc87034a3262623ccd522ae316c6238c7118a204848fc8ce0988f33548ab803f035e311c8fc812d1915316e63b8c5b023e33928fcce5d23f148569068cc7a42a33946639211191a06844088ca4a42b33549069211242a06bc0d288111931485664381a91022320a909c5530ab202341fb840d0a0d484601f9208a41f1b8c2f786929c0b1b8c2f78e04a41b47dc905c37319a947d603091f4a41307ac8bf4c4b9896328227bc5ff09ed056e11a815aa40f21b482e4dfd8dce37f2902cff708f5480e2ae85530282034c10c8474a403157409e854b028202fc05c8047089947fe0628476a3f70dcc8fb51ed842201ac7fb91fa94c7298c8f64b1189ee061413784e094c72c440528a62a2ab45541c751fd8bb606ac31c51fb8aba154c6098474a3f315742a9808d187f0fec23a4c1b8ada0cac3bc4c1380e6306a5eacbd51826035406b8bf498272f4406c8c2897ab2f5460980db187d47de09e8154a3eb019c23b4e09879238228f9c12117b12fb65f68bfc996b04f40ab46438bde190a625c1211895325664a8c6d060e0c3465a82b1050a2b428eac5f90082100c8ea51f182ae129404651ef870611d28f6c9e3141e02ac50251eb8aba154c0568474a3d318743204159827a0562806d00d0d21479e02484e4845701241154cf788be2fb41ed83cf19ed2fb65f883c117d933ee8f383db07c233ea8f3cbf507a62fb250cc0ab143147962e58696a3c739742ae855308e933de22f8cf68d2b012c34a51e180a60ea28efc64d20f947761c08383083145f609f813d0a9615648be8104a3b704fc27d8114a3b305ec0fa51d78bf20ffc8eac4410741474e2e18696a3a3101432251cf8bfe13928e6c041007a137a72ec13d1cb9472e2a5855909bd47262008474a23344640c651c7870611fa8e2c14101a5308e8e28431085a308a8e2cc29086633ea8e1c0a711a1030e2bc83390185060613881808cfb02ac0a446718ce219f42eb51c18bf217dc26e46538ede194c2af51bf8ace3b7a13ac4b50a52137a115c275045546f60e28228a3770e041c2844ca37319ec33785d68e1f1c3c38a85d6a36f161c76390370b3946d603d80e2a3671a0422951b18ace4362763c34b1d8d46be2b390d91ffa167a8d6c5a101be46ae3e3886a85d718ec1d8841283b702d40a841d783b60bac0eb51a9818a11fa89bc591226e11fa8d3c4a321e5436619380a502913dce7b98ddf07863e2a36cc6d921b136fe1de83d51b7d469627a8476a3470cfc3c150ef8b0243ba759c31b21f136966d28ef703563aca115c5ff030d089e1158305044d21a62b18ee310d14686340844ca33b1ad48ce519f911e1b4a8cec3590f35097e38483290cc61dd445588ad100a1fe412f47c38f861e3a8cdc5732005062634d818906a208920ccc627033146662b28858a32f06f444b40ef897a03ba8cac3332005464e0358196a31f442c23c518da2423f2415951858c6a3cfa8c0c5932081026e214809aa2ff17ec0c1517b81e23bc285ec5c5217945e62b4877890271d9c393824110261e3a8bbc19305c145c62ca9040a2a73b047a1914f8bf6060212fc17103aa0bcc12f514d8d421e320a5c7fb0b46052a8a5c09d03b108263fe8208a2470604884c5ff0bf61e1a882c65921f13b1e2c38ec6a1f306f40ec50ef867e400a874c56910d1439633f86730bad40a62c49028a1970d1c3c744f3905613ca44ec847113943260c9822ca12b15cc19e858f06ae400c3cc879b0cee425285bc33d216d431635087909fc33f843bb4fd19fa21de285cc5730f0542de2b98ee4a16b188c0cc50958c3e40f283ccfc50f2140c612584b901dd40ae0d18f06913f1ec444f50298e4a1e3a7fcc1f50bf606127f8c6350da93f76195856d0cb21de27e6c4b50a113bce1d985d69de31c0c13d4eef83160a32775c727173d3ba603580229dcf19843b948a1891a2282772c68320053b8e45788470b31223644687909dc314542d04edf81ee051a76ec27f061607da76dc30503ed3b663938fbc9daf3fc43bb4ed58ebe1eac45c4ed18982157a767c72f0f1d3b36086828e9d970d2c763c7270f1d3b16120880c9d873b0c21b41319d6e04c2761c8450fa920ae41588bc9d7f17fc0c04eb9915a211421c4eb78fa21f22757c1f503861a3a755c04902fd3a1e3348e2c9d0b17d40c04e838c6e37c2740c0691f9939fe075824e9cb3123472c4e7d8dba190a730c5f50c81397e30083ff0885032e03580ca9cbb16bc0ab4e5b808a060a72cc827071d395e1b985af02b91bee37d824e9cab01bc8184e4b809217fc13a81849c6b16541ab879889ef) (ReplayFast.packedGroup 6 0x1e3294cc07b1b754a5e2c490c4a4270cd40ef922aa3db15fc90950ada15a28c233fc67f23d94a5605981f4a52702749155219a43222c2915c57b24554a462b484310ef14a3e0379136a51b369c0d28df0a4370d0c90d528b807a09da944c24701d209da943c4a701194a1618f8776a5071cec3ce52819c3a035471d527f8e4e4532101c2030f1949f606a8dc6a4d3027405481510afe2f02759ceb306361fd4934527b891a2ee293cc71d0f3949de1d584149fc73f8c65e52759fbe40f2939c6b305e549c62ca91a6a07f1a0481f526f863a32f2936c5950d663292935c3ab08f149a640c83648d6b05b49284447846206fc1ac86b5088e10943138ff4a4cf1dbc0e1831685130a24103524b816e492a179c5950f35080e1798203051944b6068912c9faf04fc1238fd6a4cb15b41959261028d498e07f81daa4c322cc7e7525f8ff21f5292ecf33000e3cc292dc57b1fbd08260de8209241903e607c80ff004513fe09e8595084215fc27f84749fc73f8c1b252598aee48c2821c39308a9195619b9042826b043409a42fd86160bf41888654a4af0c2c17e8278a38f0e148e3470184921c023e6c7cd103d2da63318b68a4ab2efc44b8b74a4a70cd4081857b02a207cc13e5251848e008a927c3351fae3fb412485d6a49b15dc1c9921509b9082610487ce9a270ca42b68d132419492e2bf8150a4930fc413f52298e7248a2923c31703760762922c5770899109611292410451108e2118425039113fe3b590350abe189437e84ff0e8948062a5855d2402114232acfed0caa0c5a921c0451065490603590e0a47f092418b523d8b7a16e43a251ef870a47ba917c335245d48ee042841698330cd41318c18a473062c785523780ca065a91ac0d71c3948ce1798206a4630e4c226522f83ee48b61318316a457040c0a852298e66175a8fec66923f9489e0e18656a44b127c22a52239f9e03c438184e2a4431f4465e521f893e414290ec33b016e07ea3ebc0b70fad486e1628362912f0c7c874889711620bbc90cc7b106c919460228650a42f1ec461752158aaa1132909c335020602dc0a851798cc245e2906c56d21b1217642e856d11664362902c2d706cd47f605481d8a3f710346d951f98d561abc2eb51f38b2211ea8f6c335046205f40df81f6a3b702a48da46ad8d5a1ac42eb4e59892639622d9c3bd0b6540e63b39038a36715ec8ed50e38b1a438a645c3c7191533ee30591fc99ef33dc67d43a7878e0e9a048c3d3012143161a690c49df3108477c4c8d8bd63232169c57d2365097e169825ea3a317cc8e84edf86463b7a3dfc06902290676028819c848700e43df416582ca090a33ec3270cf93b3e1a58ecea39316348e450fb8b1a43ea817c32b205d404e2b89012830317fc0c0402589fa00923dbc05d0f6d3f4e18f8fd281d709ac07546a9809a1aa28cdc3332335468e2c091a2a2d310248b44fc980e63f2284fc04d213d47ae2b184890b3d19f62b5867ca3b70fc42fd8185239704040a8517b865615b43e88fc7028e45ec7e74ecf8b123b3a8e4c421094211ea8bec571095e16c28abc31b06bd32f62b58cbca23b161c2ce4ef99df2113a88ac54902a144062c285670b3930be16c8366985b30bc616855ea1f715c425085b085133f143c8878d0a760a2440650e3895211ec2a385b0a10b167481b878ea0bf14cc29883470e4a13cc3c74ee9844a08a40498ee8a05f15b40a45013884212842285009891a037a72ec1491a271f64458877899ff12a42d84ce18a4e16c2652cca508f5331e346903e9987128c89e4cbd814e0522652cf3300da11d2223c3590d6a1e5a21ec43d088e157a075c0eb0df532562bb84210fc12ec629285230a3a2ec2646c25d02f1322e02f83a6990f00e488e4c8380e2476a34cc49f0d3131c609f814112c2257c01147df8bda1f7a62dc06108ed301e02f8c068fbf00e43ef489b80be226a623c06b01a5302e00b90848fbf0e3c3ef905c980f18548174bd98bbe0e3a1f6c3ed07f121d68048778888321543bc43f988824072155c2ab19a90fc60228c468557354c5ec83f1191631c42f781eb241231a402286e30556170c349905f093e191a1f8c6e30bde47a443a83f917f20fc45ee91f310ea0fc437185ef060e0c3463b8be122020aec43a86e30bde440460583f921c6301a1f8c87518b60fc45f08c77809248221f8c3f90dc617bc09f85530ab244041f8917d000e0454283861b0c810fc643a85ef2202302c1f88c0698b70fe4371854b0ab2316c27083f18aba154c1f88647015a4722634c04d2411316e1fc91ca97b3354c8fd887517b231466288c5b18ed31465f48c6917f92f6643a83f9241201246288be917b204b45fc4c5198a234cc0978ce498a306cc628812b19c10fe643a855d0a9639748fd83f90bf648240f58045009a113c6438c6b23da320a643c6e3222a483a635cc6b17fa2f8c0d48be89907157472e83f92412001c2a9920487f347ec72e88750aba154c5f091ed19062fa463483f917f9320e72e887523f62f848f6855d0aa6320c1fc8c769907397443a91fb17c247b42ae855318b60fe632183f908ed2f866418be117c606845f44c719922068c6574c6b98d631c2641cc87035a069c6414c879932068c6434c7799ca06c46434c5b8366316a638cce503563262636cd13078633fa635c1b3034e)) (q (ReplayFast.packedGroup 6 0x6b471953458ada4ce47f253438ada3b7a147c241116e22e4401880b0f56098414781210ebd4d068ec88b322f14cfe70f90a31da51ef602687bca67b08cc951533b8be21c6a99cc8af0b463b7a99bc00b00260212956c56d06564ab4817484b808a212a99ac01b001a02ea999c3870702137296dc045008609da71bce1925b638da998c47f075612ca997c27b009209e2996c011000e02f2032c0c300c94cae00e800f01714ca619c87170f014c9e253863b075a105a992c57708a61554272531fa60a00fc13b44ff8d8213fa8d3c6b7234d4bfe0d48db0a473091498b52118cd22efa032c06502b9454605480e28b770714058915080cb2c0c032819b80f62a32032c06506e648e41198b0103364bfc3318157151a0b6c6e38f63011a16ec908849f24c63b4c042881100c2019c7888479034a02b47b0523f8bea17c413e406582ba2c0c546807b03362a8454680651602198c8c2923f1e85019698f836f02ae48ac6dd923921fe018403286b7044d463e8c782268b97172c2e18744a6470e4c80553218bee1a4298fc15d02ae0cdc9519238a63b05ac0b48224a37b44b48de531b884e1f8298cc5930f394c5e19b922b262b040c983530584ee4c140c153138bf61a42869c76f21a51aee35d86bf0bad4c4625a85290aee0e4c26e523f8bde19042e18690a37b089c8de81930045407e3b6923e9c3715dc80f4d75a1fe00ec00880b88f8f038c3e386d09acb35946ba80d501b2386a96bc7050f41498e2bf833724c54aee88390ff02a148e695d815d06e60b745468ab325ae48e4569530f8fa24362766c7291d994c3625a84e509c214a4225482b905613c2985c4bd0abd4c2618d83649de711ec23c84271de54c1e9828e5b04ed4c1613b85ff04f54c0e2ca86b30842128c65252cf8e3a1442355c421094611ec35592cea5774aec0ae52ff83362a82211c423062d4a4e19b9292a577055c19b929325fe2acc546807b05b6371c70f836d228e00ec4088df925763c42980c07b01b94bfe0ab833706ea0d3c56982cb1e51497e92f81d885130d343fe8288a5fb0d740af52fb868e0d9297cc06902254bde16d807b0271080e1a48fc51012080c40652f5837a074a979c04721394bc6799800721394bbe24980e2a5db18cc36a52eb85b604da974c5310f2149863819260a5cf18943a052e58c4e1d02930d26124194b8e1a98374a5c3497c0e952df835e3c1a956c7d9255936b61a992729b5717dc2f886e89b3b36ac6ce81af1b594b3e251847b0d5e175c33885fd089948de2ab854909bd35e630b8d78a35321043e2843901be107c8d4502b8d7248da75bceb702713a9e7538ebd205636e2753d2cf035606c475352dd80c2019411152db81aa36ca93fc1f302a13b6e3418edb06e9449e1a4927e84cb1da419a8581234643bc1398265224e0542940cdbb1e16068c7604263866a098c94052cf9b3e06946d4529586a24b3a0bdc33502f64a5296cc6230d854ad62ca879b0f321ae491452378d7a1c3a44ac3350e2a1a243c0419b833622541a8815ca3b30cac65e4895833622541a9815c9fab0cac7ea4d99875a11e244ac15d03360dac0cd834f1b32067c85a81992326065c91b806f069e2b4c5469137160a2be403d88949b33066c1a792b48337066c0ae48958e5e04346cc419b8336225411781bf151a01ec8ec4895833608bc44a819aa5ab0f046eb4895837e088c06881bf112a4b52967c22f06e9225619a88949bf30914158419b833637e4967815d25af0b7491b92d5a5322a32969c07d0a4a04da967c15d1bf2066c16e8a8d259e2b4a968cdbb00c238ea967d23915654ac604e92b0a59736ec733811d1d1d3976195856d1cb94ab6458877aa503079418b4e49a50236ea71ccfc51d9d37e6724815c9aeb35d46fc80db1c714a362a1854708fd4a2e5f38cb9036633226b2cd751aca035c6da5289884211fa861c55b08fd392619a819b06e935e630c879c9aef414c79981fa98a30eac3cbc59108e9066e0cd879705ba057260cd28d1b611e5e861819a856b0cd460c81e904de44520cdc15d046a4a2c3cb8245151a4a2415a8627033601ac0328c509ae735cc6bb81af1af13146122833518a219040be85f104f13146122833518a24b2c18b8b0103ba18d46f88f61035a3bea628cc5103d2392460780d518714a269458797151a091419a806f205a066c2e392ad02ae04f407f92cb062e07749449088a59b33d46a681af19254b2e67a8d4d036630427dec62700d6066a3cbd28b1826057411a90b50332065c8c9806f0f2e2acc5698b01160a44dc3508af90e5e3ef2724cd7b1c9206cc71f528ba56a091454682b125164aba93ed27d1c3d4abe03d92aea56b4ad454652c980c24b0c04252c78c8241a430c8796a58b18643a052c38012034a93cc69b24f14b0624992bf8c661b4a95acad315664aec95a52bd8d3645c295dc18b15a54ae61a6902882630cac0988fd484cf099c18b52b7883e10e295ac2c71e214a2e19a806325160212959cf111b6206b475a52b18b4640ba957c2db1b8d4ab619a8811251705ec94540ff866a05ec07f8276a5571a6c3cd52a98c3e42f43a052a7807607d28ecc3351b76019444ad1d901091f1e3e38894a54b01a482952a386a20dd2950d0b503321e5a8ecd0ff23b14a7e31a82db1ec23d9430b86c2a53b1a6c3c6529b8e4e) (ReplayFast.packedGroup 6 0x486680e827ca3a7278433e89f8a30f029c525516f848e45ba845c5c10b9e1a5a7ccc5b923a53e26388908a9da315942b18a3e8013002400380d2899b13347684a6394c6029c0548a5e9e1f1f4433e4edd9f123e641e78ddc9847308c6a94ec9866a3b72758c0a9014a294a754c03f227509b6136922c9b471dac12291869b3b368c7588ea9034a06c46ce4eb19b4606cc0d48d9c9d5336840d58ea89b47368c75881a1035a3672758cf0f034637126d1cec91d62069c6d151cb8922120c50751858c0a18e2783d1851e023c1c0d98da8a30b46146dc81a91b6546160d581a71e45454e2b2856315e9427e18d831f13053d8e2b292849e5b0cdc09e8fed24a20c5a777c8470b3d1f5e34284a30fad3afe2a384749d1b0c7c90c92849ccf24c448790e9129539968748a009cb3122c59a4e3d8d661654030802323de129c0434e338aaa11fa6dbce8d1b6e04747324e31908e16826b9c7ab19a7148c3b04bcd8a4201f424883e4913b22742d04bc1890a4bb25dfc347104240a25d4c6a9229e428c22a4b258a964d641554b018af241343c1482fa0d2185c41741cf93fa05ce0ae806502e61dac0ab833106a604f47f685950f32410435c86bd172e2c945808b03151a073c5624b2586e605cc2ca876b02ae0cc41a9813d1fda1e6482086b90d7a2e5c5928ba8972f04f45cb4b2585b60b545924ba982e60d4c5808b0302e62a349a58ac4972f160493a4b958cb21f5a5c6c5ff0e350bce1ab82f28437086c1524b518d3e2d442eb4b7f80c24b0c0434b7581aa389a153c3cf217d0956153825496d349f471f4b638bea4b1a5a9c0190026034a5a8cc0b003a034a599cd73036638ca455ce311c7a06c46b948a182da007c00a811505751f1e2ca845f20810bde75f914f0efd095607686ff049d073e38486351e8e4d2479f41cd83160b249198eee83370cec9254173960a0194562817302b905d62bd833b0166472a0b9c1cd04aa331c3b48b01065e01940ab813d0b02468c877865902e606fc1a8822f062e073c1ba809d05c20a447fa819b15e21a6c24687c682e7073412a8b0102ae43bc33b91a30bee331c54682db00f618d417b83731b763cfc046808f0812103c1fe91e91d823cac79a8f2d1e1605cc0ba8e5885ef18d403d929f1b8e3d84350808d081e2dfc2468f5c84ab07341978157027a09541a8822f06ea019417082bd037e335c18b829104462c0c0cd80c50e1236ec96890ff1155097e037901084ab055c5808b0304be0dcc12a425f9606066c5468325039a36ec0468ab30d4222845788635016e15fc24f8f3f0812456212acb01033607345598a8d064a1a844508af105a202dc2108b331b8d073e0a88e4b03e90736032825f06ba0d1c11e81cd172a2d7c0ac8cd72612205c7e292fd039e2e5c2c091a321de2f048148b90839f0d1c0328b5f261220647e388171f8a0c6c66b835d02b2225c3318b8d0ef214c48658c950e4a2e420e6c25f06ba08f41a380650632056466b8365102e3f140e692fd0b020cfc8d190ef272a3b040e7817120522efa0e7d02917822d2a0e6c319068e0d9440c88171f8a0d7411e8cd702b21d9c03292fd16a207345bb90291fa62dc464a8b68839b334c0e68b5302e23b048a9934d1d7e3aac0e78f471cce095417b41cd9f8e334c33191530eea09749088e67039a053470e4b5186ba08f40328b5116ea2f340b892551d823afc8a790a3213e3aac992425f84be4dba599d21f0119097e032815704be2ccc11e8ba916c605c48c28e851d812efe5e08b7084bf2a84198806504be4e545df8a8d02e2445c7604bc18bee4dda5dfc0650662097c9ca8a8d02e24e6212fc0651ec64dc40b89269013a02a499f8bbf04be2f029b8cb5116a61c2433191171e8e40347a14f63866201949b8817105b63d8a9b8cb5116a61c2433182d526e14e6616d8ed2a72f0b44769533f866215fc0a883731d563b02934c37326993d8e99f8ed31ec60274755926902a215fc5b44f639ec6453c76953959d7e453c3c05247813a491a6b3d0a302fe00fc6b3537b8cc64dea9c9ce3b27230814785538f827a3252309c60f0c261e329c6c1ef04714e2e18c8364a7130c7c3bc42039f8a080c29d8ecaa70f15ec3f05385a65a43f2836c62520d94e0e24380e2a703149409c537f837a0c8417b537d8ad221629bdc7090ee94de6342921ca6ef1f8464a84270d254cc62c8933123e54dd615f8260a6e702cc0a853719ec640347b3536f80ca2b129b6cfc70eea48463fa82f704a7094c0ea4b69a42219845b45211a4222dd2663c33d198d416619e83169fe717ec347469f80360054069462d8d3e18b436948ab864a3fcc0fd88050cb222ac82c4ec586923b1209ac51d02694dae2ca85d724521af43ce534186564d028a0c54322810fde1fb8086a6d336ec70e80db1e694d9e197868326cb15e4801477b8cb21c0c3bd42038482080a9b1c7250ebd3f8e18e8fe28dd71bcc23386eaa6c30c948bc535f8b721b0a848c10d2121080e3b3872704054d7632c86d085a70e041c2932b05a54d6e37b8740a6b319648ca528386ae4a0a9abc61b0bad4d562bc8782a6a715e48ca4fd980863f62848c34b0e5e4244767500d8bee40329a8c045269f17d40c2534d9c3a428c760413181ee04c29a5c7090c6a3d9c7b093498be24b1a9a3c5f503f1410e25690429c67)))) (q (q (q (ReplayFast.packedGroup 6 0x1e9e1ee8bfb09a21d2c60446a7a7d21884602901d08561aa40e586010f822ffc189830107da110c0fd8c01280243c21c4c1670eda1dbc1c183890bae188430185510a92156c18a906d26de1e9c1e983db0bbe0de41dd90b117ee2f946068c0508c22f5c102805717ce058ca0093131802192c3538885111621bc3f586f5031a30240d48b8d17d50e263d383d307ae0f6c1dd804f21622fda027c5ff0bf6177c1bc84610712013c038807300ce2f7c5f28bfb180230245eb860b08be301432582050322509c606419182c61bd414585b70fd606421c4c5ff071215242ab91e7011630423d3c7c10f4e2ffc1dd90b08f83059c2fa93568f4f0f641ea83890776349469a93ff0f4e1f0463c94271a92442c653828b06260c2422f84611a8a08b4620820501022c523e0d42706260c2418782bb1826395c80a47a7a84e35245c68d470dea17a41bc838900e21e9c27d912b219a180c2308ca71a8a31040b18051040a408414181910fca1f9c43787c10c96350c1f88c3101aa41ea810c5490aae408427253ff80ee0eec1898309061e339c9ff941d00e21e9c27d8d49219a18a48c684611a8a329c1168c41034e0a1c1028b14a7fb1db43b5862527f94ffe9ff8ce6a86b339c677875719c550ce0168eaca6df1dbc3b6838326dd4e7e269939ea8631b2c666542f89fa50a2a16c75919b150a63b6876b285150ae3ac8cf4a853189c39f54278eda1daca104cad8aa20e040b386010a921dbc2ad831520da32b45c6874b19554b9e3b6876b25cd50961e09162a8472e3460454218c4a13e439f541f8e963eea8ebc5dd199d397e02683130602397a5c6c76d0ed22e3268dc76d0ed2346c3a58d19171b09c45c64e5f9cbe475c0fd541d877644848aa541b8eda1dac39f874109d20a0c85054198e4a3582a0bd3f51a3d42868509080a6af1dbc3b6838326ad505602281e91e6142ee1e7805321754c4e3729312a8271dbc2ad83150aa215246838cf928230e0c836540f8bbe342aa06c7591a75502e097812918b150260138029182d501e0968bdaa80b1d4c7dd53ef825e328a9f3c74b27ce4fbaa01c433071d4c4e3b78769262550063b787690d8a1b1c600931383d64c4a9ffc12318f14ff627c8748a7f70f3c1ed8cf8a7f3048c5ff53f79a6a0f3c5fd53f59a160f0c60852c58eda1dac96253f399ea1d4c6b053e3a7c6338a9f8ccdd00be326a9f7c7530ea2338a9f6ccb90ea633429f5c62119994fa63b7876d02ce0e0430085d6a7cf134467753e58eba1d4467853e38ea634f28aacd151a020f0c5ff449d885a17948aa849ca7c30ccc3c14a438912198443a4a3f947e290c3348a3c947f19943318a3ea2b715dc8ad84e4a7bf09bc8515285868e159494253dd8d4240e29edc3290cc621d2441c42111054f6601685e521cd4f4620690fc909709c442553cfa79e4f446ed53d7861a0c1c15853d5850643429e9d3d31bd604b46c453d3825e04a473a52b3a566069c0d08da6a7934f247c78f7107a23e4a73dc25704b239ea9e8cf7107b23e4a9e7d3cf1bd60f0c7bf53cf877e0f346ea53c9a7923dfc1de8f9ca7930e8c1e293c8a79b07a435453cb83d2490a840c61521014f267bc83bf1f1d4f1e2498485141d1f0e1a385890f86472a410c82121953d5e2b784dc9bbb3bb46ee81ad1ead4f162aa854709b94f0e08284e2a7834f0451b848314794f06248848b17594efe247849514654ef629185a0a77715d40a84fcb8ade149c7e551c18ada166442a8fcea2534704347876f225142461209090859318d41648762a50b0c7c88e908510c221ac7e387b1250a1d3c1b1489991324a129dcc6d10f5a219228fc51f0b414ede2cb8cb519292efe199903e8ceb0c641678bbe8caf19d432b46878d0e1c4c3c353b58b0a14542ce534d80d640b2599d34d08f122ae59988aaa4ff0d348425115866e04f4137911504d9323609e82630a9249fa01ac035191946fe19191be9dd34c7477451a58b224692409c34b102521d62b28874a31b01c48c640f9866e03e435a827ea767254483c93b1869a244a83cc58720f216729d7c4fb26ed37367b68edd1b9a0f4c6f353ad86521dda9d5c5650ace24029d4c32702914e9e2c38a92a28b05a48a253a5a5722a02781cdb503463c0a9d1c55108ed4e862699244a73f134413d539d8b0e280a9cdc8b321d14e662a8855b08f538ce2c885088a9b1534719537780e20ee29b8c011000e02e29b7c6290bad4d6627084df0e32011c1d0534da3e60ee2505c2d9141549fe19a826f24fd4d2e2aa8547243348642724eef9dde22f283cd07910bd4d262c390caa1ef43dc23f533f8b42411c1b340198032002c05e527d82ce49f2982c5810f0d3a9e753826d19922f9c0d58c96a5fb0d1c81c52fb87064b6a976cacd236e2bb296dc5510ab611d284ed2db2139091e2918db681fb002c12380fd260948ae19b922aa5a3186c863516f897245ba963c07d026d3e261248f88a5871a0c994529f91ba120c46b4f918a3e2cfa7bdc31d02913db67b68f7b07863e4293ec16b03ed3db61e783db1ed9472e18f92fa947729042418a3a9cb3472c72c8a0c9ccb39944f652758be217d413c5269868e3a3292ac8550eed49468bd8a009d7f150c75f50858b0e4212925c57d089947962de91e4a4670cdc35a827b04f2059c07c522d8afe11328e9d1d313d9) (ReplayFast.packedGroup 6 0xe2436280e90bca00cc01b80251a2a0e8c001876d02ce34942168b3512ca0e3c20b8829007e22040c181cb21e247e46a2438b8bca182431c887b20023ab43df8c2a81d300940748d30871318248a440e9806603c491b803301e2009468a80030a92155c27285ff01d2059c2a8876d0ab61dbc00183a30bfe0e24294852712c22cd459c85d709122cec357847487132e342ff83a30ede156c3b6855106121dac18783890e3a0e2c4b38b4f0e4e2cac159907d08e90e2e38e876f0eda0c243b5830f0e4a1ca44bb8b2f056641f496d43898bfe1dbc3b483890d2e07ac668876b22be33221c4c76b1a86457c7dd40e98ede1da430491490d8a1a3c6aa4033804a345400185490ed6155c0748e4b09ba226c1c48033085e2cd44b28b49071a14a4296882520022d045a187e310f61c9451b8c17071618240488495141d305e3b7876d0ed2059c2fa85d70c3218ec3478fba946f000c6208a3707171dac6a494290e864f546534389913603a472585570a9213740128d1500060e2460b8c35085a0e2c800887b1a9a310630486cd221930d661a8e0d04de17ec7558c3303d2332a61ace4b185a0e2461a83f118421d646184c3599d21d646a14c2d9aa20fc461a4c178bbe17a46a34389809228dc2fa838907e219446654a378bea000c3b7876d0ed6059c2168b3512ca2d2429485d716821864a0c489b804a34c23f4c1e902351efe0199402871330cc9048c1e81d3009462b87bf1a2a000c2a4855709ca48dc2ff838901d231723dfc42d085e317c1f88c1687131dac59a8b490a522d048af872518c503a63b787690c1203a460b80910d8a1b343478c5e81d319446274025804a03a42898c2c81d300942898e7c804b03a401287e9285503a683d83891a9234d43f4876d06121dac18780e90b721cfc3a084fd18f20ac43df90c317fd1efe0918ce681d341ec1c48d490fd2339c69a80250ede1db451b804901d2189ca178c0b18f241cc9fc40e999ce000c65380e90f762ffa074c1a72836187c6a2889b1882048c63c84fd01d21efa51bc7031a6d0096858940f004921ce2ad85510a92155c9898a36804b45843f480031abe392c0128d0b19ea319c01b90e7104a1f8c0948c1127ee320443990c31961009672586090fd241ec0018cfd19e23364629803721ce209483091e7004a50a463984e900ba0ea28f3c6090746000c184876b061e4fc464d83a9035613a45f5874327ee0ac267ec1b3035233f43dd8be499fb392c8618c0d17b6009408f8bde8fd341ec6b08cfd0fd142363b6876b0c4e0a7c3a04cfd971a15242ab8cfd09c934f6418900123cd33f61c480030eda1dac706826f1d5617642dc85fb05c21cfc14f84e90f7633f46808bff1a86329c01690811062332480081e9071e10cc6184cfd982232c40d5941a98b34f9c31c47e9a0f60e8c001876d0aa21dac2ab8cfd1a7a2e3469d87e918b238342dc873f211a1d023f4c3a30eda155c3b5855111461fa46514d378a92155c2724a379a6e194451b4b2d994e1c74184830f19ce0acc0d3828716594fee3b7876b04264b629fbc03f081a416a9f3cc11248706ac658508783d230ea83dd0b1210e41ea8f3cd5f1a1650946334e0d809238328b0cc2d1a7544ae67481b31801430e01f840d22c142c61c48d4ca10f2e3438e93f2a0f70e248195073881a022a819cd4d202b1d2c6af4cc5825e33121c4c38908163aa66168e7d8aae152426e4e57834e421a616ce4b246d28e6474866111b928de2198c2c92eb28e44b243898712000c3b4876b12ea335c98986e71cae40cc51b8b3f167a2cec59a86a1147319846038ca8946f1da403d8a39146e28cc3308d54962f2cfc59d86a1162d25d62fa8e7d1c0e33321c4cc11081e3aa42a883a30bea39f48614003877625d41c4901d000539f630b8e7c9caf34542ad854926264f2c2294d158ab6152422783f108990e261c485f50776191c32286171a2a0fc492181e91cae38443774e5792ea000e00194169a2b156c2a48d150d52113c37084529a2b0c4c2ad83010a921a1422886e703f50e2672b897500060eec180830f22aa2ffc68a86a90f7a40741e683c923da4fdc692838909a2134c709827a9caf000c4ba90210776407472b901520e62fcc1e585af17f541ce1e783e30b5e3442810d3fb17e60f045f75015800625d472b8301061e40845f983cb07822fec80a8beea043000c4ba8e5706020c3c1ed83cf07c633e468890158d521ef41c491ed09a2134c0af837304f5395e8398bf7079e343258ac801203925d61dd808c8713397c354400387760e24858800291171f0466448018ab6152463493cd08a10e261c487e78f8235321c4c38907c61e9e35387a70ea61d2c9f38b8d1abd1e9e2a8838302ce15243b7855b062a18048368d608d4f1db43b58cfd0c5e5084683462f8ea61d2c66c8b8d1a090fb632586c70cd9000e3e08bff0c5e0e245f785510706059c2a4876f0ab60c54300906d181a1f045ff80030f4e2fda001c3ed07122fbc9f485510706059c2a4876f0ab60c54300906d181a4dbc5f283bb0c061f045ff876b0d4e21fc3f186370006063c393897487db059c1c48bef0c024dbc5f2816327d218846028551070615243b7855b062a41b46068603077601343e08bff0f4e2fdc1f686a71802220432588010dea302472584f717d613445ed812d17f5)) (q (ReplayFast.packedGroup 6 0x3454001876b0bbe415c41290010fc621ec1fa8b490c0a2ce428086c5230918161fa804f01221814654860b00a2063c141872727fa3eea302c04f02ce4dbc2ff860487eb013c0488033090234541fa81b30e5a33a45c68605a84e507c6a845b3809e1f04048803309023454001855b166a0fd43968d43035632a4609862900e63fdc1088b3287eb013c3e0809102ce332466581ab0bf64dbc64b4091804a02443e083f48123009404883f597e600fc04280330902156c2a88c5a812300cc2408d1501220fd4600872d17cd0fd61fa8ea88a030e0c01984811a2a1dbc3b681670bf61cb49f585d687eb019c01f83f48937350c3968cc8812307fc04843fb9fee0fde108939887eb0fec045409181220e0c3b7876d02ce2ffc60286210bae17fc604838f8e961d5c606942717f5024601980030c961b240ff8bff17de176c302842d17ce0e3c5e98091211e20944148881109a19ac1fa8bd707ee2f941088c1287ef2fbc1bc816303521e845f5870528450fd6364849a871f00cc34d84811a2a50549cc41ff807e07fa019c04f0fce00cc027c0251a3d00ce027803308be35621c6cd39025e33b21c5c7570eba33ba027c0330716176c31580030c9618141c685b3071e013c65d8be719724a2c1bc8501024631bc662876b07ea13ec59f895d22422cdc437872b19a1013e019838f0b660e34302838b0d8e176c0018769009e140480086510d4e144c1fa83f703662cf43d3802d0f7e2f643349087161d1a9e1c585db004a000c0b386a7036618e443c87e30fd234142ff936f2826395c64e47e9800600b45ec812f1a7617fc43946a799b2338c67788231c96314a328c033071e50aa1fbc38b0bb6000c180830f19b200b43df8bd907ee3082280c6050d8e192c2ed800310f6221431c8cfb0366209c64d404f8716176c0018beb009e21ec31c87590ea61d746048cfd17f5013e5f7838b0bb6000c2a4855720021efc5e986510bfe013c28984dc871f16cc1c6860507161b1c32585db00061a9c43d887920021f8c2808cd7171a209c1c78bef18121efc8b18bd30fd22f6a413d0f518250e3e5c690010716176c001838f033a327465587bf22c6307462687e983d24f7a1c7c605071e06ac028818f050640041c580030c5e4b9c9ec8d068d4f2e341c1838b00061dbc2ad83150aa215240b3862f0fd21d5c6b0906d284e42346518cfb009e1a9a3f4cc091ab633ec8468caa8c5f2e3480a45b3871a0e2c36385db004a000c67c8cbf17e616cc317900110f633ec64f908d1a3518be00187bf184e07a442590a31a3209bc8b18c548b6700b430286c70bb6000c180830f19ba06cc886887b20021efc5ec8c2707ef10ac0f480bf262a428a1c6c02507ee16cc2068d11071a1d7466e45b3807e1a6c2ad8551227611fa1fbc03f00ce0fda027cbfb07ea013a1c7c46118790e362a48557011e1eec26e438b99ae4c4c6aa40598c5e504a019c0251a1a1f046928033004a34343e08d2507061dbc2ad83150aa215240b385ff20da2e34696875319bd00ce695874b0eae34b4a138d20804b226c68580251a2a0e8c3b7855b0eda15443b58167146e00cc2fa86170bae01641c586c308ee0864665842d12610e2e36f8cd680b31dbc3b486d70d1d00ce6858059085a10bc0198d4307e230c2019c5b3146e342c02c842d085e00cc0128d150746000c2ad85510e5a0e2c6a18c33195207a432894150352428c2ff8c4319d209bc69e838c80b328dc68580251a2a01641c78cc91672350c2f2800327f6329c4b19415104e30c21c7c059004a34541d18003071e2eb420b803f10ee259a1c7ca3700b216cc9fd80251a2a2ce401983a30ab615443668ca9035630041c784768b6700945a18a3680b328dc0128d1500b21fa41f8872d18622fdc2d98c1496870e8c2ad855108ee16ce0658c97006606ac2d947e980b228dc01980251a2a0e8c2ad85510de60e2c5a18bf70fd2505460e81ab071e2f4a3f4cc3d182a06ac3f48bd697ef0e8c2ad855123fd2d0e1d1855b0aa230c402281e91e6211da02cc6c5146e342c01283a30006156c2a88b43071601646a18ca70bca209e41387be80b315442ad83a3004a28dc1c58d0b00b2423c800887b1a16177c3048003188a0e3c62c4b43804a34543968cd68b670e3c5f3405980b2035c2d94b398ede1da47f94a378746009496d4967804a258e1d1855b2745126e21880d709351cb63b787690bf607ac34b438f807e21da1c6c059225d0e2e0658476871318bc68340e98c2e4b6a019cd0b004a34541bd80030ede1db43b4876b02ce00cc01b80e90bca0e242fa838b085a2cd45a3896512c62d241c785d7104a180c30b86190c762d14364865b1aae1c7c3d0438b871217d407485e5006600dc078802500060e2c91b90e7171a209466f906102522fdc01f841120b6459463a87b71a590e2e0788d36871300cc07885490aae473c07485e5006600dc0128d1506f6000c3b7876d0ed21dac0b38389071634942168b4712ca258c5a4838f168a196c2eb88250d92180c3f18d450f4241f430f8ca71a921cb4868438b871203a40128d15071610b43668b448717182407485e5006600dc0128d1506f6000c3b7876d0ed21dac0b3838d0ca20e2c61586c708661efc6948b4712ca258c5a488250cb6175c3d0861f0e3e34b21c6c02519810e2601980030d8a) (ReplayFast.packedGroup 6 0xa400186011c1a15242ab84e0800700a40128003080250d401280030802100c014804f00520132027c759071634ea001c029011a000c0278cf5011a00a4608812f2819000e01283010d520fe41898601088607ec046802927d2180c00187c10c2e186430e86e700b22fac66e8ce919c633b46788c9b06f6192c82a8163106233bc2f186f510dd016618783090c321874159876b00e60e3402c8b29162e0b0c1178b3080e715442ab850717ca30345f98bfb050e13ac5cf40598c3a069c9f7404f99ce013669a812f17fd00a601480250f7a0c04187939e805300949f480290c4e3584317802527d200a430e80270d52013472f8d248053009c01293e90d52013c72f80291a4a185c202901d0c8e1a1437740298052009c01286a9009e397c69687bd04e21d2c695404f8052013c026862f1ac1013e01284051bfa2c52026c0250f7a0c5418486a9056a009c7098d24805300949f486191a9a00940148c6927d2187c312804d196235640b1802507fe40743de827127d2180c35481cb009e00941ff80030ed22cf40d58053811a3042027c42b1a3e357c6aa837b0bba192c1f692d710fd01360138d308053009401386a91cbe3302013c025009a156c2a88481004e00a420391f5011500a601293e900521894240861f25b500a6014804f27ca00a49f1804f804e009430085490aae023c0394029804e00940148409009e350c6348cc880531204012802703fe01342ad855118b6022a013c04f004a009c01480530f82222c6348d4280a7014c0124029804a009c027802900a7345c6348cbe8053014c240802500522c541f7815a8053059c012860126de014c656802527d21884a1887bd0122059c300936f0c5605fc02c8551070215243b7855b062a41b40298271009e180c00180510052020c15c887d23ae18e2048c0250f7a014c138802717e630243e0838f17fd014e02980270122222c65f409180a6009c65f80250c020e043b7855b062a15442a4816720da4fb2029c027009e009430083810ede156c18a85510a92059c6348d1719d21f048368052804f013c01293e919ae4f346348c011866009c67480911a9e382489581a71a861874654409199d2185c30f8053a80a350a013c04f004a4f346348c3301b6009c2408b1527d2180c001815b080a350c0298d4f0c4632a40d5907680a70094634804f09022c540ad84051a8618047068c5f009a13dc02981ab023a32a463d83732261014e029804f1c120e9c2ee8c2c80b3013c06d8ccb07e2307a014c62b004a1804014805907e23eec62f87531c1a33a202cc0250c02009ca048e0d0759013e02c804f17ce12040ff8025009a156c2a8887708ed013e240802527d2013c3e080e8809f00942408059162a0e240ad809127d2013c30f826e8713101c608426fa7e63532048c02509022c5402c860107021dbc2ad83150aa215240b3906d07de0fcc5fd815b27ca2ffa02cc659090200949f4807700b202441378b150c760e221d6cc31186e1d4c610426f890200949f4826f0f821884376426f804a12049f480e9004a120430083810eda059c8fc86ec8123016403b8659090200949f483ad0122222c1fa83f7083609ba1fac6c91992185c666409180b201dc240802527d22c540ad83f50d920e3420d862101210e3630b838c87eb0164012848102b62c541d693e90c020e040b383f50f820fde30b804e87eb01dc3b7855b062a15442a4841b26de41b45968d48875b016403b8659090200949f4862b0d9a09bc1c4c3ad083509be01286010006156c2a48557203a2c5459d84512516212c706911e82b70094300804d0a92155c58840739c1a138202cc481004a4fa402c840500e6188c0ad826f279a20041fa8389248635321fac6cd1a990e265a28431187509be01293e900e6188c02c83ef080a180c3de800304de1b342ed817f0c7221e48308cbf2106325a137c02500b21014664417f80ee0c4c18a83091d4e4a2a0adc0590a5a009402c84050cb2120435487bd02b64f34379415b86260c040fd922b02b5024636686c91a8901ce012805907de013a02cc0770cb2120401293e90f7a180400183130ab60c541808309061e059c80e8b152742134413d80590f82222c9b786210dda1b347538b3a80b300942688481162a4fa402786170c3e40cc668404f89024b6a019c0b702ad00960198481009e0164609807307f6013c3e08cc902ce013c02c936f0bfe442c01287c1012201dc01984811a2a000c0bf842d199e09bc945829f20e909be59a874b083a509c668417f82ce013c02c936f0bfe3414a16804f00b2442c14f838880b3013c3e08d4d1a16000c048802500661b34a19900110f633ec6584025809e1f041c180910066120468a80030ede1db40b383f5004a340c6a1802d085e30cc02280591a9e18842eb85ff1aa20fdc65481ab00a2332ca0a81e9188605fc06c80830f6a40048b1875918be09bc67443f7804a013c02c8d4f00e63fdc6654059804a332c0128033009e01646548c130d3612041fb4059804a00cc1fa8d03085e30cc02787c11a86024401684811a2a000c0d587b318865054665402587ea00cc2408d1507e21cb4012842f183d00960b3804f0bf61f0401280591a010fd601984811a2a0fd4681872d19750fd602787c10066120468a849b012200b403b804f0f8200cc24085b3083a))) (q (q (ReplayFast.packedGroup 6 0x176e1a69078823304647ef82ff0f064ccc09e8cb50bab09bc296840e841f0d1c8424119a6660e046858003192600e42f483831a3e0c043b5830f0b8e008400b85d1070e13942ea825104f2040c2ed83bb0a52088439f8825105a3584830820f0f6e05e4640903302320a742088cb1034630422edc7690b66103a2eac5d50bb614a42d9898e8bb71dac4cd85c70ba21cfca0c89928bab000c64983811a1617a41c18d1f0ed6171c01080170ba2096467a85d5077614a4110873f104a358483087b71902046414e9083196117563b485b30e1227022d9c3831a3e0e042d6c017001e021c9fa45a9870a0e1c6ae8d5f0abd169e2bf80b708a5147e245859e8a0308bc7f54443a06e1662085c56f0216110c258911089370e141c091a08887110c085849b07e6003c1c28387003a140437385a70dc212bc66a88d71376157c3b483010626000c4e081f712fa02f433480a918651406888844387e6110a085c58d021612947ff44f7800a240a085c10b093513b62b9858f0b61133e1178ffa89370e0c1c08451094a104a228c3f31255110e2b98575081f270400288fa880b10144e5866913011016330866312fd0ffe1a8907087e7003c1dd8017010e0fca1fdce31115d0fe67b683cd07c60f647b743f387020e0c9e743d1877e0f2c6e743ad800a23f21c6c383070e133a1c5c8e511d2198c46843899de24eb21bbc571237500de2c691ee800b001401b826f84de0e0c1c2838706ee07fc2d285ab077a347468f855e86ef09bc1c1838906ee34fc1df8d1c871309bc1c18d41077e347a1bbc383070a0e041c393c90b5a169c2af426f87060e04137848127920a5e1c085a50b56342c6848fde8217171c2df863e81170f6c96a404d8aee113a01bc0050776005c007808b006e0014026810a82c70f441df8dd682170eec2e385bf07060e040b18dcb1bae0f0408541638776171c2df838302c60ef41e986451bb1058e1dd85c70b7e0e0c1c08dc9078e19146e7404d806e00141dd85c70b7e0e0c1c08297009a21840b185a107aa0f241f086451edd058e1ec8162809b00141c087d11f8e01348178c1b013a196422a808112c90a5e002808112d1013600283bb0b8e16fc1c18381075a01347b583cf021719147b94037806e042a143c38b1fa901fe9cd867c806f12041c0807f006e21843e88fc71faa40bc7e78c1b01e202743818296806f1684289803680ff00141dd84b30902171c2df828706ee237415c864512ca01fc7414377800a0134430851e862b0e3c8ec4287800a0eec14382b9802e003c0434287800a0e0c1c08f711baa0f3c7c286e7050d0ad643085a0850f0e0479541ff8b5e16942d58d2f1a623f7a002c92b000a14b418a4005800a042e9a283f2806f0e041c3900b07120ae2002c287125600dc002810b0b42144c24f81fe821700dc002892b070221843e88fc7205e306c04e8659244900de15a803710c201363e88fc7205e10cc60d4037850e4ef2002c287277a0ad4495838110c2218c3e88fc70f963f548178c1b006e01341c688250a2614a44e288dd1faa03cc81788c106ee027c002807902164bac4b2438f814e3b0a15cc57726650ad614383811ef20e04143826f056a24ac0a182b90a26102c2d08f8510c23f1c7e787591ea2057c1b98f2a85730e047bf828704de148c15a426f857216b413742b987023de215ac2b50ada1dc42df85d10702238c1f9806510b21c6c45784e30b4603c47ea42b5850e1dc42df85d1056a238c1f980650e121c6c0a18021001e0e0407b81051cdd0ad61c082b51ef10a1e49583f905720e3c2408286871f0e3c15c832b0a5a0fec45785a3197a238a1fdc56d10b20fca15cc38f0a2615b415c83ad10c20fea15cc38f0ada0ae443083fe85730e3c240856d07060e043e88fc7205e306c04e865908aa0ffc42f852905723f144e2840f1d7e1a6c202440f8fa23f1c2408381205e027460d865908aa272c203c49511b910163c586b313a10ffe28983fb8a520fd21fcc52d071d0a1e4e38577050d0fd61fa859c87ef0d1c1b1438f871e0e040a187710b7e008400785d1062a238c032871b27850fce471806513290e3e1c083f7071e0fca1fbc48107020e0c20a85830b0e0fdc4a884810baa0e0c010800f070a007471e847687ef2334240848b092a07fc4e543f58b0e16142c1848107060e144ea84750d66274c24a88de87e715b41f6c5230b390eb619587d11f8e4a4481743a7919a122c498438f90c20e363e88fc724463f521c5c8b318350c561c083870ade0c5426f83898e0603c4932431587020e1c7ab42b987020e1c3e88fc71faa3f3c078870309c90ad62d4826e852f19649924287870a0e048dd844f0cb209c604e8e5c84df0e046848d0b0b4e3f7a0ffc38507020e1c2bb84dd248a113c3818659013a4ab20bfc5171379058e1c1838107be0f347b5415b881e381a074c297227d02462dc85c30d25023e2f0863880e70ca433185650ef10166707815c809b17943df40298c6e18cc54740278c9a4d7c34740258ae64f82001c029004e000c690802527d21ef402c8cdf04e234ac3ab874d009901663aa875d009b34b430c8d24800701cc02c804d0006392c014940b280d020e2768c8080b3013401287bd000609c47258c5300b201ce0128403011901660958bea809f33d43ae8d4c809b00a46a04003804a) (ReplayFast.packedGroup 6 0x3f1410943a5865a18e2169c5df237d052635b815e809b13dc0af8385070201342a1922d0db63cd2026c15f05a613dc0af87e90d360e141c083a50b0e150c2d685672072167c17388610fa2052404e804c8b5b150c0af87e9074a161c27b869b070a0e0448085652072167c17388611f8e1de432c92448a87128c0af44f7870a0e04240924502be1b5c34286590902126c3f4869b07060e0427b89df11d6159424889c308261adc28993b289ef252c27b88b71f8e15943bc8329121d13de2c3815f0d361e441a686b71225084e3c88347069a1adc4c4415f82be2134109440f881e13dc7dc874f1ec113de3a587591ed1103e7b38fbf0ea63eda203c5cd0b7e22143494405880a27644c2866513990eee4aa896510d225c2109c15f104a084c0ff81568523171c2df8383002e003c1c0840e82bf251414885c70b9a1b0c0af85bf07060e141dd858d0ae20ddc23b821919aa3f7c3b4869111821eca1ddc8cd0522057c10985130d360e141c0893d092a101c1dd922d0cb211ce9dc85a0880f12542c3847307020e142bf844f013a48b432c88c1080e243c44787f5111a0bbc17381d888e70e141c0888b11361eca203c38507024d7491643bb870a0e04445889b07490a460af82130522101c239852d0a8613dc4e588e5090e0eea27bc5cd0b7e1a3c27b88dd147212143198f9e89ef0ae427b4543937e26ec46b848d03fd13de41484870926272a239c5bf0b8e14b431f4463800607da203c29102be171c2e686c3042624f42e685bf0d1e144c2038d311a5e16844ae815d037e16fc0078351045e0cbc1ba81f7245e061215ac2b50bc50eee1c183811ef23e3c1e08fa2852317342e383bb0b1a24f423985530a861b0c109869b0521103e320923a8523144c20787690b9a171c2df801706a20ccc8ca8693037e08bc18b837504460a44870440f881e158c498440f92a21e9c83c43bb8b8e1734361815f070a0e0c23b87690432335446f415f842616bc231840f02be0eec15c84b309ee1edc3d944f78776171c2df8383070215f47ef863f19ee31b45f6415f9256103c2e685c708c61b0c109869b093e13dc0af4501870a0e041c3802f099a18ba27bc49f127a120428985cd0b7e168442f88611f8a3f1c2d6868f09ee04f41988fdf12ba053c28044f7874a13dc2c3879111fe23f448082e722f116b665a88de82bf24f423184810426144c34d85a110be21944358fc50f5a1ec42d685ff02bd16b649e8451090225a42d685870f22472c17389b1148626b22d6c9db13a21984368440f927a118c24085c70b9a1b0c10082130d3616fc1c180170ed20c041898003081e347c64985ad02be23c425984510d1e103420589691aaa30446a68405036207dc4b68ff712e9103e207893c8b670eec15c8878881f1da428985cd0b7e16cc2d6840f093e1a3c27b89030bc516b61c18d1f07020eec2d645b38902249424f85b311e124963b485cd0b7e1a3c4b34879a04245523d3c3471249114643c87690f7d084e10984510c0b0fcc24f892a89ef00143d38481074a27342c390390b3e0b9c474922110c1084e27b82130042003c30280c30209237e2bc8fde89ef084c085893d0b9a16fc34784f711fe240447e86610a463eba27bc213000a2734085893d001e007405d88e9014e148c71443a589ee277a109c451027a118c92d810b127a114446f84630bfe1a6c1f985cd0b8e1b0c47887bf0b7e1a3c24083830702007418083130006259c6aa8d0b1a3e324c2f38969080a07dc0fe82130a1e32c41d28c6692d326d497e89de92cf1efc481895d0b3e258e2c3895092bb21847e38e669207000c1898301045e07da478c5ff0902127c3db89bf1382270c1808313000615942c3903927b60d1c4be89a911c708bc05b81f491bf1dac09e845108c6496a228c5c70b7e0e0c1c084510c82104a460c385070215fc05b844e9167005c007808487ff08bc1ff489b8d1a492a445c5cd0b7e0e141c0932b089e1154442c57d0d2121ce3d385872072167c1738861119a23c49108930880f101c439488182523942203c489080d21ee18f917890f315843d3813d1fbd21ce4e5848b11c92136240884c87eb0fd42d0484d8b2a0e0c00b8385003a41bc23a484b9096239424889be9097125424788d6908b4f0424493be90530e0c1c088291ee60f04416c3cf1b9520a61c183811ed6022c7c548278b3621144324825827a1dac2ca925a9047411c1b148019e1e2182169ccc705a51ece3d988f08fd30e0c00b8385003a1654359847f200e034a3f3c3fb10b11f0634090ee8f7f15942b189cc8f6f04f42bf8fde8f6700144a547a78ace158c47e466ba34643bc19f85810cd6054400b87b30f6e441c3d347b7a3460cfc2c0866b0f6b13540a847b3925613541f947a787060e0420a86e123b91d7619e8ee4893715f424d472d82721f2c40d83628b4f0e141c086850b4d1bd61b98d9e8d4f1a0c8ca466b801e00745df80bd0d0643ba328c33f02a118e616e87b88bd30cb42f4462f8af21392313c31f1fc118161c083870c0715e426f45ff8ed204f42c08fde8bd3091416e827a8bc723f448085cd0b7e003c1c0801d01821a5c47b90e90cd222bc7c38e2d108e10bc2d042b5800a27342e685bf001e0e0400e80c10d2e2614055867d1c4238b43e8842d0569177e7fe85a08bbb23ec4dd80ab12f9)) (q (ReplayFast.packedGroup 6 0x34c829800311c503361bb8297000a00dc49e804d019a22fc062821b12c60fd443287c5128a1254484807b01c1086e0268005070e22fc09e832f0b8e005c3b59125043643821fac03707da24f2066c037127a01342e685c70b7e0e0c1c285d116a211fc2c185950b22148c1fa885f1f8a0a5c4a880cd1225057e1a7815e87830b7481243bb8b0e43121d3c495071b0d349ee438b9c764e447a2438786a208bc7fa42978fd225440028037127a0a5c1c387e912c60fb442f8fc510c23f1c11a894b1d96216448f83a512350e1e0028037127a1efc2d393aa8573161c28f42b588863b1a14bd367000b00dc002815685231e9c457415f85ba37fa002c291052e04f40af857b1fbe00dc002893d0f7e160c240895d0b3d0a5e148857b0b9a16fc335869323290a4609e815f0af63f7c00280370522164429786048523127c002426f8aca4eb2109cc19034606c478e4183a61e21820bfd01b0c72068496f40cda18a2512060c8590a2a3b8a002c005121d0086381800f848a0b7432a4005804201341c18381019a01341c18ebf070200848c48659070a0014628800f006e24f44a28bbf052e144c4a58565065211041fa400f8d8a0a44002c92b001e001401b893d0b8e16fc425863f1051003e0108005001e005c87e400f870a0e04227840708a900160028021009a0e0c0078381003a02e406640058042057c3db8583070a0e049168659000a0fcc2898bbf006e24f406084910bc50306468826f11d1001601b893d0fd200845df815f070a0e044be89c31382161c2b28329000a23ec91687b70cb21de445788470aca0e0c1c3859d0a2605fc1c685031c65008601b893d030618bc0c18383002e003c1c082b500423e347ba80891bc20f0c1c54021806e17342df86930d2e008490781830cd603041f98cd502be14bc2c885008183003c00e80c10bba389a010c1830b9a16fc0108017001e00741d386970d260ae4119866b241202f404491451dda20a44b085dd04250e9e15a818307060e047c68f751f3e0f041c5c9bb12fa003c00e80bd1c4a235a15ac183009a19641c586e90b5a0ad21c5c1830b8e16fc32242b592fa26ec33289be830717342df81830d260e2c0268383056a17342df8693080a3ea20c1c383002e003c1c0923b071617340c1920f1e69060e0c1804d07060ad675f9194830722cc0c18037127a0e0c1c084150a260ad20c1c037127a1fa41c5804d0b9a16fc1c18017001e0e0433586971166105420b851303063bb41d386ef046640b46f281a31e2d0e9e1dd858712ed0e2e01b83a712790dde01b815685730134378415f809a0e0c0af92da852f0e0c00b838121fe10520afc7690ed600dc15c815f07e624f41bb8481093e25f44e0829713850dde3b482b90b9a0dda15cc4a70946057c1f98769138225f42e685bf0d2e26ec3348d54852f161c9ed89be82bf057c24d846302be1da42e685bf052e128c3484297852e118c0af854907060e141c08453199616cc215838119760e0c6648cbf0bca000c02680170c12321466680390d8e216c0d893d117cd0a5e2318297018a057c24085130a921da401b893d07060e141c082b9071613dc2298d171a06350c04e83c1096113de2e685bf0dca1a421c5c15f093e118a15cc29702be118c06284810a2615243b48037127a0e141c0865908a6027415c84ad235a0e2a15cc2b9070a0e0423185490cb2114c04e829702be03142408513006e24f41c18879096346b446b4463852e057c3b485cd0b7e0e0c00783810d2e118c6aa849b094e44ec43c89bb12fa19a44e0449b8b8e16fc205864488c717343b483778b7e1a5c2028d54852f154402691c684df159419481ff8f521de20afc04d25f50526189846282330f1c1f08dc8806f01342d5803682173c0c776404d809a24f40a4815302be0464026893d029215d409e85d51fbe042c1c183811a16347c69883bd10e5057e08c804d127a05242ba813d0baa3f7c0af84b10b5226a208cc4f7068e126c2ea804d127a05242ba810b0d3616bc13781ff052e04643818377114a3f143a9852b12550dde18f810b0eea196421683770a5a26ea2eac04d127a169408545a982be0e0c00b800f07021b740438878893720944a54119823216a20a4c15f0292013449e84af0936175408543ad86e636720a4c825110a05241d689cc8b5716bc0854149911620940aa804d127a042c0af85cd0b7e003c1c0801d0b56169405d884d0d2e308c7ef81490156470a0a4c381029230cc2168c24911720940aa804d127a042c0af800f003a22142d585a50176231c445884d846a2132445c9010b9a16fc1c0869711ee308c33480a918663f7a442c04d127a12a40af48738a5a26a2426ccd51fbe0c04189800303e92096026893d021616942d5815f0ed23f7c17f8cd50db6400a3a9c7910b1224da31ccf01034a3c8a109ce17034a388a0a4c10b0b5e042c6148c2b0b5616947ef404d829201341098563104a26b2109c213029318e427b8587009a057c34d8149109a19ac3df8752909b18e427b804d0d3621ca109c63909ee161c109859e904b18e427b869b0b0e0d1c3c887b3917a1e9e42393bc8ea73bbc9d887908c7301341d3462fa53e122c24889ba8bff135413b45e385720e0c1c08f791f1e0f0c6f245ad857220a22a1c085256513de0af87e912a1084e0af869b10be) (ReplayFast.packedGroup 6 0xc430c92c501060a8411085088063016c0298d4d0072347c2a885570062141c288818d00bb44e460883c907ad00c601c8d1f00a6353402d805d1ac200c40478d4106120c3c3938b2b05761874110d1d10319023e6408d6106120c3c2208cb105760a2c595403180b6014c6a680391a3e013c8678cb10e4e43443f287dd011e35041e680311821023e02d80531a9a00e468f808f031b0a049fa408f8006023c649405d80a63534274808300ba3582047c4d109a6357c01a8c6681071db43b586190e7d01760298d4d0c8e00e468f805b09d213ac6a0852f095234c496d83bd0c2e4744685405b8ed6016c274805d196250a4a0c8b3e80bb00140298d4d00ba356430b805b09d200e468f800319261dbc3b6876b12be2cfc2eb85d90be6342c64387e521a20a0c39787491ac101760298d4d0072347c34d8cd7011e301a02dc0531a9a00e468f804f166e020c6ac860d00ba20dc3f5805b1962017c0c68cd7011f08042ad85510ed62c5c373847480b715442ab805a80bb42041d48cb100ba433c6404083800a2cdc0298d4d0072347c027800319261dbc3b685510aae185c4af85d70bb217cc6858c8710624204658805ba19e4234288405380a63504110804f0006324c02d81a5036232c426c8c1080b700e468f80531a820f2c027876b211a32c4a0d85b900b61d0c14182a10106428202dc0391a3e016c6ac80531a820f2c0018c930c1215442ab84e90a12420481d808f0056304202dc0391a3e014c6a0876d0aa21dac2ab805b1962228c02982211a81016e02d82218ea2358202dc003192606941e5840680a7014c0278221211a32c402d80391a3e18240018c930bc200ac1e7941b0b72187c6ac8c8b1a62023c50891e0811f000c649876f0ed220c441a87dd10fa21c404781cb0d8a1b1c3488d548443016c01c8d1f0aa2155c6b0808d18220f3c1108c810a2213bc59b42218072347c0468c11079e000c649802b1ac2016c30485e10c560dec0b087690ed6088465890bb011e40cc12b86c50506090c86890a11aaa1f943f587250e421f742db8bb70cba21c212bc0391a3e0f3c0018c93005618242f0876b04ae110c39483dd23c2418c82e4443a1421c945d143dd839618ac81983cf0006324c01586090bc20dec0b087690e521c8c8f08831106a1f74437887d02f2197404782511aaa1b1480642578ed21dac5db87271741090e0018c930ede1da499081cb09a2090c68542218072347c027876b053a0f3c59f87271651016e0018c930362014a01cc4050442350401c805b1a9a186c8e8405b8442350401c805b1ac2134480a40398442350402d8d61011a304401c82af1a9a095c64084fb110d095e08e8c6709aa405201cccd71a62023460882571a16016c6b0876f0ed20f7461d8039166a10b46aa81ef0d2e3814221403984ae023460883dd1876000c6498d0b0bda00e402d8d610ede156c2a48769085611340f78e051a9a181c42d874b0d8a4c846af44438bee40ca1eecd311a16156c2a4809d01b610bc2278a3284af342c12b8d4d07b6014a12bcd0b0442350412b8c1107aa0f5e69882af9bfa335a12bc61b0a92155c03384e721661392110c2211a16095c1ec805284af001402d8d6104421d446a6861b0ede1db412b895f0bad095e28985490aae17c426e422180b6358486f87511a99016ea13862500b6353486f85490aae42cc26e405ba242320402794271a82000c64982571822136465881a50c16016c11083dd07ae34c4685845f23aa11846ac8d55188a192c3638205223108860018c93009e095c60884d9196206942f091211902509c6a0875725ce357c14190a902421f94633900109b608846854257a2423204a1381251a81013e12b8cf5009e4b146b0874f0eaa357c2288d40809f33d4001876d06021da43b5830f1a9a013c3ac93f31a82357c221874084af095c1578d1f0c5202346088cf5024604bc64093af1a810abe002825702d21dbc3b682af1a9a187423185d6855f33d40468c1108aa095c15793f284af0a0c67a80031926023460881ad00560c243b5830f19620acc15891211a3e43443f287dd1c1604bc6af8d4104ae13f40bc915f0bc23532231ccf50006324c0468c11035a0c0418785f10be649d46af93f504b22c7a22ac12319011146001876d06021da418785ff2675110e2dc85ff2135095e0018c9304b2095c6af84d518cd110600281690ede1db41e583bf1a9a342c30e85f30bad00c60018c93078a0f2c1df8d311a9a342c70891d5187600c46aa443f8b721cfa203c61f28351016002800319261dbc3b685490aae335c0468c110362068c6a68cb121d605a430e8643188a175c85985f3080a37f426e44059a1635542ad85491a62113406c83d5085a28ca1fbc4a108421634360903509fe472423a87390e7603441dc43f5896a149c26e43f382a2137c27080470bfa10fc1d0438586a64c621c1c3b3226d075e0b881d687030b5416c8b1c806f00142fd91de8017002c8554005800a00dc49e4377892a4cfa14bd21710d500162cb800502b9086e16c8567223a411c00e40cd892a1682026c58f0f29007618e83f6802f0d5c3cd4005919a0ddc0028037127a0e141c080cd0ac215942b180170b2224c405b88c1093e114c297868d07e6270200bc561027a00141978037127a01341c18017070a007423f8fdf08a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205c7e2835b0e3a24448a6894c86b717f41ae80d30bc60b644a0835b0b9e1724361813d0ae61da40b48759056e18e4293894d0b161a7c48886a123921844496848d1eb51d6606985fd06ba173c2e486c30d3e1d4c19f8573002a1d6411d827302a243fc0b4816707164a044ab47598bfa0d741724753a346034a3a8c27305bd17f606981531241034e2a789210bfa1da4006816b002a05b4199873906da0c5c59280d3010a303c03e84a518e1034e0b58769066605b42fe873906da0c5c592855323361d442b985b10b9e17040068015003602146078bd500fa480c0698c71045e0fbc80c86928ea317f43b4800d02d600540b6875102aa0ccc8cd8739267a1a7c372836d010a2f5418b47518bfa05541b987388e9f0214940474b868e0d144c5474985c638da39fc9af130e1a844db422d82d205ac116473982d6059c19981f500711cde2a7898c8e0f05a4197836d196232bc7f643ad82d2059c1d645b78e161c1c2db472382da059c19a82768b071f4443085828d231c0c348472182da059c889470f8e4a1f0a373d02912651b762c7917c8d7b163c8ce46bb90aa4ed235ac523236d1ab66f58ea1023a39d2355c34312391a662c58ce08d2b15942ce469181e23f2a328c10302a917763af889f06cd104619b93ba87fb00c464a428b8b02194201cc03906a625342e9803906a60d3c2e4874105160d44482872702d23c240c5891085170a2c01c834f12b60be40b6816708220ff41b582788823059c76043fd869e174c1a985c90e8226940b48015003e059c2ee81a525023d2479f87252166044c4d083fd082214322eec1691e150a2e01c85dd122e0d3c00f801502260d3c48e82bf06a605a41b58f010b923a2c792828b26b63c9a2eec5dd00721c0c17c93548bbb14044a34449897e11222eac70913210dbe296850284b312b4918403986de00e412c85018e12245a12cc0390b82174c12c87690e36333a1b7c2590ed2251a01cc25906021da41b780390ba90dbe12c836f04b200e60b4850100710dbe16e836e8bab25bc0b6816704f209dc38180f102064994479436f92b6174c3b585c90e8225cc3938d6084b309640b5816d066619c212cc25902d605b41b7867084b3175412c832d130617042e9871b0bba0cb44bc833111ea059c9328f671dfe03c473d42598baa0cc412c86911c3a059c0e88ec08d23003400d80b88bab05ac0b6867084b333547f6825906620cb446188e711a615b499c8c1a84b333547f685cf0b823d0c348908b09460cc4006801b01720cb40b481670a020dbc2ea8e011c2a38640d088f312b225bc12c92ac8bab05a40b385d50216036c6d98d9f034236a2338ccd5062d19ae4cb870913ad195e473870911a51936346833d24f9190e2e785c102d6059c99a868f03f918e600a801f0229182630489168c5f24b48bc89408c23117487b460d903213ae3e88fc709d5182e0a181548c1324cc3028319059a0d8c40b8fc502d225344a090910b124a5c48e90cb12221c741aa88a08c0f163467f4605868e25322ffc00d003642dc81f80bc8bfb003400d80b9198e4cd22f6ccf51fd917960b481671b3a23ca2f1c13d0ed20cfc7f645e180fa4e022eec9790e12260a2ebc9590e1225ba116c355045917564a980a511e508a61aa81bf045204f419d83170496093401b80af0166008a2e8c0a9014e29ba2e6ca3f143a287c3308a2087f30fe46c98e910252393a1fcc3f91b06048c73443f9823e04746e043d180ca28d20b1c3f91b9a058c1e88dc88b8f0cb495140bb8022001c05d45bf8b220eac34c41c7838e195a2d9c4910b4116b68d580e08b5702dc8b945a989ee1e622d3c7370e62023a2c1c5172201155e18f8fd106c9076e19f85810202076a111c3ab1c6500de0df82231fd600dc0fa4551837e02bc067809a89df163c1a9879887d313bc1f445498cb24ada295c4e10d2a137228fc65900b5140e252911083e3163c2b9879909ee1e6a0c7c709059e2262028c6bd0d72023a015c02b03460144903818e83cb07940f883168a03003400a808489ff05cc4704217842e08ec1a986c2800b024c021800489f71c5c986932889ef187c801864d02f1113e3268621011d0e561ca80b5089d13ae8178c1b013a196480944e78b16450a26cc7451b461cfa002c0051d0112c6002923281f3001407c449b800a1ad223fc0051e59118e0028b0088ab00149b54451800a46f2226c0050d75110e002902a888300143554407800a3bca202c00523f10f7600292b487af001489643c5800a493a17ec00505f90efe0029228875300147744361800a477a187c00521c90abe00286ac84bb00148dc425b800a19c212bc0050e1d090e002900e8443001484a41ff800a42220d6c00520990636002878482f3001481e408f800a175a011c0050045020e3058051035a18442f081ad00561f943ee82d502f101762b28587210a1674173925480b715942c381fe80a7000c0298c89191e096c624405398c2096412e8c52809f229c1b040398006325c64281a317cd00c6202805b00a6353401c8d1f0aa21dac2ab8031009e01746a083cd078a304469891691896191c7c884af0a0e14645e4405d80a6353401c8d1f00b6013c2f985510ed6155c8b28d6100ba320428884ef169d013e68583bd077e34c41578d408063016c0298d4d0072347c02785510aae) (ReplayFast.packedGroup 6 0x24720b5c13d084231441fe40838842472411691f312722474499872f269100e601c8946803f020c2cb815d003e0dcc0b4800d002a059c2a1890482b3161c43740b9a00e006a041c03909fe020c00d80b902b224140b5816d02ce32442e785c90b82174c16783c50a9e1c6c39b89b30e123bfa0b6c0390106006c2e785c90b82059c10b8355042a05b44d789b323921a3c4d586611df905b60b382d705c63b4a0b5c00d002a02142e485c102d2059c320821282b305a400680150f7e32c448281a310f902e611e8083803600e42e485c1001a00541b9822f02a6021432083ad0bca233c4b7895310ba25aa00dc5c90b82003400a80b90036021432083ad1209007e1b98cf30bd9006e04180b9003600e400f816b1339007e01c80b9003e173c2e486c30106006c2e9816b0e7e26dc3a08ed88227149c87d401f810602e400d803902d6007c0418169001a00540b3899d06e60dc40ac865712b5007e01c801b0172020c0b58921002a007c1b9837102b21c1c0898cf3050a31fa0b5c9470a9e1aac18f836510323f1c0b6856902d647b418f862e82d714043ba892d0cb202dc0b5416d863e0d9440c8fc70a9e155c74686590e0605ac0a680b70e4219ac8bc85d48107020c0b68156810702e400d85c90b8204f411d82cf083a0dcc32087070bda020c3df441d82da057211dc41d02db02e40b68373047505b60b48015003e05b426b835705620acc39d811489af174c2e085cf0b922d4405c801b00721b0c26b815312424724347816b029a1c8c38d8fcb0c11135e2e785c901721b0c2e985c116a2006c01c854f12420dc48e486428173006c11a80b912410b3e09e833b1fd902e626b876b003600e42a7813d067602e47f68341128e175c46c85691d1a155c381865902d60b3c0a687208baf174c2e085cf0b922d440068015010a2444482807b02d2059c60c8db11af61b7c1028df489af006c11a803909ae26dc4c589dd0e96408c40c8fc70a9e02e44e785691d1a155c381865902d6053439088591331135e00d8235124200e44a38039003608d43a588c9001a00542a780b9010a24b42b492690aae1c0c32c816b029a1c842eb82e5255d02e605b868502d5006e46484d706da0dc41b98169003617b47f68cb10f7e0684482401b9216003400d813d017223b40528c3889af031c464890b1272248401c8239110a15d42e985c10b9e17245a8909f09ae18141b288171f8a21c425485b1122225344a39197125a472434d87910b12213226bc0390472174c2e085cf0b922d4400a88790d2e135a442c54f124121f60428c1089af165435984a921c6026485284d70dd121e6359927090e71c2474648718b1a05722f6c36d06e217b2041c00d002a35340428083182121be24a93da90b70cd46d1484d8a4e24ca32bc08517c10b3e47388d30cae0b3c313416b82d6059c19d81fc909712d4293850a807300e44644837a43a196443a42a985520a8c18b40ef849603ba41ac4b7110520c61188fea905320a41e783c90b5e3e8a414cf9507c216bc7c74825867e4c122c1c583237d208e735811d1b851fae2cb849688a30d5422842598aee09620f2c00303c90e562bf839489f715e427d408b87a6022a3f4c2bf21211f9600192cc8d3315bc34c436f8ade0dba343c03d1461139e29384e68afb0cbc94a43c1869e0f021fac56f07e90c062be868685fb0c1417e4149860205223eec679244d1efe0018c928f6f0c84908428f85820a3a1a4c769172d07361a481cc85131d9c1444451a63a1142203c591080d1ed61a28eb28f4f0c849bd445586ae11523c2c2cb1d9904d6165813484cb04f413242638006098a3acc32923f909b6001826c87bb0d5c1ee42fd86260bf23a9c39322b11d262c985a70f311ce62c986e786660d4c2d4469f896a14a411145a98b524102326c769271d18e62b28a908c2306fc9bc45ff904616722fec1691141178e291805a82b305ac0b6876b06a60c5a06bc76920b1034e03e84871bc900e6069876900720cf406b8fed02b22c9448240d78bc600e419e85cf0b9205a400a801f02ce006c06b836b06da0d441a78edb0e72193434f86c30a1e044c2fe93930c223a8c08f8e788bfb0d4448845e381a6035c1a985fc8073003400d85ff0172178c06b836d007117fe06b80d30e720db42fec5e302ad10761b6815c86b721949de4163864632f206bc15d01a700542b980d30bc60cfc06b85ff02a2468c877835b06aa1a7c0b19107095235920b1c4db001a005437186e5010a172400a84d50b6210742c583b902c6249a1adc0d3067e035c81f8573216e43bc8d185ff02a217f41ae82d906b61af434f86390dca13542764639802a441c3a4435b8b92174c3a0894d06b6242c4968727015238ba1adc2d906ba267c4bd80a905c6387a06bc5fd01a6178c06b894106aa0d641ad894d0e4e24721adc359129a0d641aa82d906ce205c7e2801f002a044c2e985c90e820d042e0800d0f1a1b9c34d8f49042a44dc1d5863f010e249c319807d1bdd035e4a080d306b643bc32c85fd0bc60d5c16c858f0d3e0d743a98341067e15cc1b3881d0f5a18e434d86d1090212342d889110eb2035c4968eb3198e242a3acce3b271a1ed231cc2d90d3e0d740b4861105be09cc0a8938d07162442308c1691e223d9471f820512210d6e2fe80d30bc60d0416c894106ce)) (q (ReplayFast.packedGroup 6 0x1504401884105da0bd421a864304c10bae64a842109461db40188259035a14a41c982ea8d1f11bc28846578a52429a28fc28b0b024c34412451b8e76195c94144fb820613ec145418f842a23bc0c789490a3623bc2c0851f07fa253a32bc4690a21192e29484e08a37085449a44378b02146a0c7c935129e232c1c7864b1246063c24a8657123215941bc837d245602749de886110823f1c21b8073125e47b448646578aca1f9a325c38f027a0b643b5856506ee192c40c881b103e3f1c3d588472712168432c84810916195c64a89c88caf4294359871d0dd218ac3b0464b863e164c90d836306821e6439d927313450c562b1837906fa0c541454215842a23ba2e5c5650d76216210ac38f042a147e017815c842b161419888cb0af608549158151123203c428f892f0ac6192c2ce451f8af60cc410a815101e248ac48c851f0c96168228fc48109221d4c494421586ba161404e8215125e02dc48686570902172c24a84911292250c49483291b5a108492c851f129d195e2e489068c97218c3e585d7120d08561bc837d0ac6122c10a46098e0613de39284f68b9724bc4918bbf119612544a144058af2101228dc59508090e3e017893a862b027410ac827086d063e6d68942805f00bc491838f129e023c10a836f126a24a430489491196146c2b68dad1286124c18a818f125e13ac41c44f785aa1d7a1c7c02f124618240178923071e192c1b7892f0a3a13dc392858906fe0dec2788853107a25244658bbf128624a424985ca89ef04ec2b684f70a3224a2325c13b0ad60e3c28e84f78ece0dfc1bd837d0b121c94428438f926a0856293838f042a00bc1b78525134d085601788d5005e0dbc10a89a6871f054c1c743e789521a621c7c4f707ce0dbc1c788cb125215ac1bc837d014e192c21b438f86de23e41c788c48c97210c41d85cb8a4a063a27bc4810d310c561bc837d06290f9e1b790fb0c9626e2026cfc70fa23f543488fce805f0dbc494804d08420f9c2d785130b1a0d742e58155027a195c27b894f0ed6401c9369273005e0be49dd45cb87ce16bc4a186330b96124c465404d809a24ba1f3c04d21f6236c29283e68cd7162c42546578b1a45f421084a10ae20dbc1bc837b006213d42af91a5041a3dc425d86b704862dfc2f988291bb5192e1c788da8b970de41bd8f8f1ef2435c7d143e7809a0dbc4dc821580fa0de41bd821487cb0e841fa404d87ca15bc026911087cb12a41f3438f86f20dec03e8525042b37ac7bf90af1f250136325894f009a23bc1b789291196121c1c7418f86f20dec03e83e4809b163c21583e7233a16bc0268949216e468c87784d50e1a0a2c10a86b3265a42943128098809b10ac29383e70b5e163c2ba813d0a260dbc1bc837b0ad21acc026879b0e3a0be41ab818f247a172c32b8f710c4a0b3c3a2846b02ee1bdc27281031231195e26983a1008e4eea1f3c3e71285193e8d190ef0bee19bc1e290a48c97144c29384f789ee24d2321c6590e062092317c2d9185e1f3496943e786de24a4242837906f6232c03e8633185e0f9c40a881e87330e6413a44f7868e0dfc1bd85890e4a20ac8144271872613dc381924d278a196413890508c13054c47741f1867e07c21c7c37906fa49bc2b5838e8c0b1964412401d85b200722fed0db18a117b60818fca8bd7196492c45e58cc2306a2ebc07b05a204e2136c32d20fd078e0f1826c8bab48ac0818337262e174e0f182768b9f1c0c3b145c98b4217068d591b48b774ca438b92488b53091472d827e809f0d1c3b381bd0636013a2d3cf611be2069c78e4381837e0bec12581f71062011400a43018af605e427241db85b60e020e3c421067e0c040ed813d0af21da42af8835050a071c25c801b047616ec94483b700290ae62b482b88a8712847ed45018a6614c439284f089ff0cac43a44f78aee49947e780f1115e4ac48ae44d780da22d2231c57907f9115631a807b05b63fc4369813701c206e40db87630ec2192c34e80550bd60642227c7ad0fe21f1431a807b236a0b6c7f881d1037111361a3831f250a15941b187550eb63b5c9a444438ac60ae21e8c3d117111106024934e86070c0c7f740398cc200e2106c58d0942435202fc05f0419107624a91ae880f17dc327801a801b00342d44405801a1b9a1fec00d0e710f760068748800b003400243d7801a113a028c00d00a10f1600685a6877f003427b41f1801a07c2114c00d04510eb6006935681f3003407c4349801a118a187c00d06910b3e0069410855f003422a4285801a113212ec00d0885096e006844084af00342034243801a101211ec00d07b908ee00683d6845b00341df4221801a0c3a10bc00d055d0856006825c835b003412d418d801a095a0bcc00d048505a6006822082cf00340d6408f801a0632011c00d02f1006e006808e802b008c006c905003605a4006801502ce1d3a109c1210256362a0d8c5232091068e6d281b11e36068c6f641b1836206946d7418b83163a220b6c3070aa61e6a0b5d2b31e223b4c0d18dc68173068478e40839ec23c440d28ed2807315a42ab401f8426306475a81ab1df5006e00d801f0466248405c801b003e00e4118816b010625320b5c31f0c0a0d9440c8fc7125a43a448540838072472c40b8fc5003e006c35b84a30a9e020c10a816b12661f0c767871d0bfa) (ReplayFast.packedGroup 6 0x15942cf885521d103e60d992fe81cf125493d40e1845e1adc25486ef0ce61bc2027c04f15f902d60468d9c809f27ec1388055009e038407381d3153e037498488190fa2483452a80550b1a09c44fd804f01c2039c0e98a9f01ba4c2440c8fc7027a081c57d91a70d6e02d432c80f8816b083409e8421094215c48099259016a00c4399846e81f3083406780d1027a12842b890671fa61c0c561926301f21ccc001846e840f10842c680dd261220743e2857121f614b4018855f097e406404e84ab15c9074e54f8c2f10321f440e9920d14a9074e09e858f0ed615c425084210d820fdc2af83950e65039e4fd827101c22a7c44b8aee81c30154138804f01c2039c2a741658eda409a073c0b7027a15c42c684a101ce3be414281618eda20d2073c19b0aa24724068817881c309c402a804f200e0d740708155200e27ec57786b70952037418f8365103a1fc419d8231037e15a42ab865903ee1bb40b7862b05b22a2c03d81b881c32bbc06e831f06ca20647e3917915f503761a38afe809f09c402a80dd0c1a03845588455095e0d7454f80e7009e0552073c42122e6027412c87b4809f06f44fd902310321fd440b87fd1f8a10842c68345095e0c7c308809d194a1ed40e9869b0cba199c0b0820715fe2b943c8878d0512184c03e85250c5e0b64298853b0e3e182c39680e7009e21cc0b24611837a408c40c83450ae2330c91586590c222b0a22ac57106ba055409e86dc81c3183406e827100aa2ac422a8afb14aa1a1454f902310321fd40de866311121844070460d80aa0374138860d06de00c2306c35d02aa10842c6872288ab1834811402f805e11522dbc02f0b6d1c8601787a48e0f00bc42b460b805e203a270c02f0f4112de01787a281bb0154138872106ba182c06e40e1813a48ac56140dd95621a1457789fb14aa408c40e87c510323f1c2b48e8d0e0612a418f857510e62b0c9158103013a2a2c39f807b15ca037429680c509c613841cb84b70e0d0376070929101b91c861388afb0d0a0c7c1b288191f8e45e45774685868a2ac2138c7390e761c8402a874f14aa09c42578685006215c44fd858d21f62a7c6898659240246243aac4bf11051a1625782350d0a1bbc37986170d0a12bc2b89189073619123a7c0550e4229543a782710eaa2bea3acc6330ec11d564fd885d153e08bc046929915151d3e02a8a550e4227ec3a784eb111e1d4e1b787488e9f01541b78055208a1a6c39089fb14aa2bec57284930c6613ac8cf474995622bec57f8ae50d424b02390caef0e9e015452a872113f647643ec88b1046612a435b8fdd0ddd19ce1198cd50bde0cbc2be81bf117e0e1c339861d2482006c3b680e88e432bbc4fd8dad095247643ec88b10faa1fe43e78fc5014e2ac457f87491fca0d3454f8ac31cba08d432c83a50dde1c8494e474f93f6295457d934115dd1d2e11a92e28e9306f43ac473f80fa4e0a39dc73902a912ae03e92ee84e312ac29682708e7301540a98ade8dbb10842c6876b0abe108425786dd24da12fc80c473786ae49ca399c177097208ea391c13d016e066c26390188e0f090c0bb46119f8e1d949c490670a6e1eda2f3c2310c2116ae05b859889b3407c26c4205892a122c5dd41b7864a290a02ac05502b9064605b84ce80ab01544fd870702e501562d58707040a1c8c0178afb13f612541008a8b00f6148c9de82db0c6a219443187c50fe21eb43e587ab01c206e40db8ff11fce04dc669876300aa179c307865b03211c8e8038bca840b1c1c4fd8afb15621254545807b277a0b6c31a88650f8a1fc43d680e1036e08147f347078b5636b457f45ab8b562be22fec6b7070d16ae391815713f617f43838afd037e08bc2c38afb0b56125442f88611f8a3f1c39982e7064a1e3c56185c705ba1c82399d179106e2bba383cafd0aca1c022d5c5650b0e0ae42cf8481092a12445dd85ab17651c0655883a715f517f6391815713f608d4383861115fa161c57782b910be3f142fe8ecb15a117f611a85fd0e011c1e0ab87230b0e27ec558834d0fae2bbc221885f1f8a1e3c39082350e0d1c8e3918af886b7113c1ad47238e46055a0c0cf4703023b02391c58715fa2a7c38085230aca16748db886115a23f1c16e82450caa1c0c13746319d8218c46dd47218e4e2b4212cc65904b11c1e1d2870195fa2b0c29185650d290e0611083808dcf160435346d3813a0a2a35dc48f257d08b61978da305ba08b40be92568d2b1ea442c4363902e217c45283630d2a1d6c7b146ab8b021a347f48421016e066c26d84528d3b07fc04d469182e20dcc9cb418f900247aa017c18f028600bc0ab464d877e0f5c283464b8d720f72321c333069117f616e85c68b33108490f454186ae1ccc3ce443589761c021f9c3451fc50e3e3a6877686ff0eac210849f0f2d063e0c7838e86fb0274078828a86f70fcc2af4315893e4962178c4b50b7e1084991800520a10bb61d587910f1e1a6c38e85fc842b186432085f10bde20920c7c523042a063c1c782ed126a15942c3876706fe0df43cf82f1210a1c742b2859d10ca20f418a43798af612d4325431586f20dec4658bcd125212d432b42ed842a0bb449a42f5977e0572176c18f071e161c3b388ef129213ec48c82d50c9a24bc17a831501e20bb217ac48b11950bb62b1837906fe0df42cc885f10c2))) (q (q (ReplayFast.packedGroup 6 0x3afc62888bf070e199c2aa80d1062e0e04808873b0dfe1a3a1c0c24d032a0e0239dd01125ca144232ec7690e750a5614a865c8e7715e43f044dda2061372301c4b50c051ce62f7934687630ec430c850c8e67158c5444415883610542f99068848f1be42458b4716422c645a491990b0e0d344528fc5048d1cb629487238756164420d92771af243b238fc52908351c1e004832f11264a94034826d1aee3ccc7fc46e58922122c2cb86e515c51c0660980cb00d60262014c647150e01f40148dde8c9316f432446f98c724e9c2cf88611f8e2a0c8cc8a9085fb0bf40ab46e58fae055a043c4b5239a194c04346dda0d6136c3c3465380c6019c7e645a7822203ba28dcab723322aa2087c591021e11e423b904b0a22146c39e8652821f0eac45440ef82ae096c0a6810f01dd06be24584910a460e148db8b9c834b3aec78281a51e6d06ae0cc9039163502e67858f3f034a3b02041c083017206a40d78eb481f3169c07c8dc703563c4236cceed0db206bc0d08f128db33d640d28f0c8d83440c27144418882077413340b981723bea06ac0d51d2907e61f581f881130e440fa403f837e4b74044803f254d081e01893b683f3298459a8b3f040e2cf20cfceaf03f10666549834d0d81065e0cf9193216a065c0cc928e8d834e4c81c46538ca61b0a35eca9315020e3454746a79eba224c0918e9e8d3b07d43428e0c8d174b7487f468583f617ec0fa468182d64d44783467986e6031a333c55b18a200c232ed267003507fe08781ff055118be24a848b1689184e12080f726e91846244838c8c1b164c8ce460b8a8a48521d3caf3155e0e9c57b40d99e6a38ec06c8dba8b833d7473981291bc916b609f930a85730ae47f5451b8b26146a2abc2cb164d153612282ba89931a2c33c801a88cb1cf439a8c0a88ab4d3c3de841881f303e42d3443ba46a3cd21fbc5ad0b41099e001826687d73dcc045882d1ed50e16248848b175d0c3e2cb84b30513211414442fd816e32542cc803085db1f7c76942899bca2dd4721403d807a0a2a139c54d1c6509ae2b1856509f62bd212dc0af08a9091e29482ec845706fc11881f4844b11bc96741cd8e4e0732109d0b503320e12105c0e9032a0884481418d894e0bb20c0c59701cd04061dd84950f6503ae7908f1f00f647ec29740e7801a055a04bc0e902ca085c112400d81ce013c00680d30b02465433791a30d4e2efc0a989fb012e0534996801902360454075818115f103ae337837315f22efc080818c812f039c02780d3001a468c2c091950d4e2efc0a9813d13f60a2c11584d5012e082c04880ea84170194139818c812f08ac3378bbf06660dcc1b686db012e06345c88b4b16e22ee416881710152380a0c6c48b16820b6c2918f5e812f12043b4806504d60634248848b062e2eac04b8d988303040412340fb82e20602073c0d3009e00345df85810d4e039c00c932d022a05348ca866f2346054c08d80fb020236dc5d88213094e398a080c52f09a24c9c32140fb86e61b941fc40eb97222d2c5b88bb902e202a470040e7809e0a2c06991a302a6039c26a809115f1039e069804f001a468c2c0919502a61b9426a8af90a463e72006c0d302a6013c2c089fb001a0a2c0738173232a0fc407d8289092a2dcc5a680eb1d8103ee02780d313f6054c0b9800d0516027454585c12779039e027800d0516034c0a9858113f60dcc0b9919503de0fc4073849516e62d3416d8ed301d705c42ab40e784b605ca06ac11d1cd9026e9e98f5e801b034c0a9804f13f605cc8d184d5001a02462918f38801b27ec0698153009e468c2c0814d09b60034240915901cd00364fd80d302a605cc291804f234605344fd80d30b02465426484d5027a1da47ce800d0876157c1ad80d4801b034c0a9814d001a0dcc4fd804f06a205cc2c09195245603ac8d184c909b61c3408080fb18ee08bc26a85f701221b6417e823b2192026a075c04f234627ec0698581232a31dc1a8813d06661da4075831721a61df41058097061e0d6e2cc808c861f05ac5b48b2b057e2c8a06acf9d1c5237ac23280d51c89096e57d8a9f06b62a2a006c0d3009e00341a7836d06d6045c8d184d51e523a3c0938f38801b05340698153009e16044fd800d04b62be42cc8523061e168443287ad0e910c3e24a84911765096e02780d30b0200340a989fb15f22bbc2b183f6840b03ec34e8178813705340278581027a1da40bc9107013610a4237855f08ca105429186471dba377459b40e781ce08145e3400d8666165400640d3809e05742b983eb216e034c34087c10efe12bc900858d1986096c06ed2f32311034e0aa8adf02ba0fac02790b72346163425485730b620b6418789fb06de1354145809d265a43f406e80d322ae20743e28aef0e7e2b92069cb6701a62d92187c4a90ae616342d890ef0cde468c19f90b70d7a1acc852830f0c4a11e492e84d50515155e0618b9287d7055456f815d07d6013c2ab858d13f630bc40e87ad038e1d4a2abc4210942163409e87692346133427643eb95f627ec0ae8adf15de0dbc16c8367103a1f1441e87ad15ca12343198525178201f4255843307d5096e21086f904b512de291821a88ab02cc00a43f78e022bfa1cac0a90cca076215cc6890cee006a144c6ab040909665958727169d081e8ec8ffd0571074e25b87068367) (ReplayFast.packedGroup 6 0x9c66a80c7000a46041978591075601d4004887702921b9c25386f1048e1c0404c934f01de01a40b5834f0159052600280c72302009c207800919aa0cbc077834f06ea052434f40efa3260b8407c934f02d501d605c83ab0b2e055c00280c7065e49ac94680750f764aec031827280eb02e4002926b094e12041d58027018e460419785971c9206bc1a780ef0b4e0dd489b829f00e906be72481af061d0526034829306c207946bb40b98062165c0ab802719aa031c0029181065e16440ef81ef069e0dd4383810b029202e20f7c009011a165c0ab919305c207bc37386e50df205ac9a78f0683df02342cb84b30609077e046859702ae009c063800523020cbc06c8e49090212cc37386f9035e0d3c07785a706ea0ed403a9135226d06be17081970d01052622d93868217165c065c4b3070102e637886ef0bde026c9688644815b1bc4377934d0bde18ec04d81af0441026e39a873d052902160f59352804f009c96480270012021406380050b2e0db41b98cb5046a191c8759171065e103c0b5800303ba17d49a783170c8209b413386ff076207f420585c0810b165c0ab80c706e6009c042845b090204f40029171046a0c3c3f29386810b031c01385910e0200148b8823506e603e431780f9061d009e06380050b2208d42cb93310aaa151c0138647075611e4205840109ba141a013c027018e08d400285972662151c2aa808d075611e4201840d1c661a1c13a40278b2e055c0638235000a165c998855b0aba151c8b8832f004e12042598457010a07bc8ca80ad0df2148c294810306e6026a056c1e903be007c0cb82a50b4e44da042c54722e20cbc0a8837302ea02148d184db0a521062042c54702a248ac34f8529040a115403780779b3a1be2014c55b0aba01bc0ff4027818e08d4002847918260eac422802703d20dcc0b58028804f08d4144400581724b2403b8cd50172119c0638005004e0214238846702161c7c1a780cb015a18f40a482430e0e1cd40d7c24d0575042e417871e810b001404280b8805714a420a402786a649cc3964005817201dc66a846d018e0cbc2cb82550172119c2388077019633542c880c7004e1abc002828302160884015410b869e1db439a8707218d00ae0e586eb0c8a17642fa802b25023962015ceed1bca3c5c7c786150055001601380b908ce01dc1ee80050d0602e4233847100ee032c1ee8cd50b2211b401386af000a08843b684bb0abe15840d786d705c2031c1b5889304c615ec7e684cb021607e2002c2e10d5e11c42c886eb0c8a42cc2de87390bea3b244488005218d009e05c846708e201dc1ee8cd50b22031c85e834108261da4013814888270dac1978707218e1cf484c81c30d850f76063835324e60e064228f3486c3414c79981f484ab0dd40ab8309270d01de05c80c7046a01dc323882f209e0216449869e80ef19e405c80c7019608d42388467018a095403b808d00c202141c880410826144c140862f07ed095605c847108ce1c7c05c846708e2031c0658255046a42f433c884506820a0c6f28fa31e2e3e3c07c82a6868311c42c888911126431a12ac6790172031c065823508e2119c82781e10682105c3008d9d0c5e09521a0d04f018e08d4182c84504ab1a9c6f241f382920cbc917837483c70dac0f141e186a6192a05cc5970172055a0cfc34f02c902e605c81e119aa07cc0cf85ad01b1067e7249287033d07ce2538459035700c49c3419f887638ea05cc1e10b22335405c9093033e185c361863f0ede109c1d5847709020e020cfc0b9217a424c06381e10b221a6c1978597033e0f74877858103e60d841eb83bf035612d42d3851083570cbc0fe81ab05c20dac13241ab86ea05fc1a08733035507ee23282ba833f02e485e90930b22031c197819f23460954877419f8172424c06381e10b220cbc2cb8027033e07ec18281c306ea1b0c70683b30c3e05442a288a90a0e12cc2068e4887bb078405c81fd19aa009c0a48380817316440f080c7065e0d4c82787990d720dd41ee82e102fa02e488187390bde053476440b9818e07848278353065e1ae41ee837505c205f4109876b0c9a02e4317464d99aa0e022d6c08d228e1a7a1c0c3811e69093e34f84b283fb12542458af283c3460c063813d046a093c849919103c207f40f485ad25b24fec21393868b5b031c11a83730106103e317830f8e661af20fec591046a0cbc18781fd212648ac0ba8184861f08d485e9093065e009c8d182558b020a2c26a84b50c99093e2cb81570d72164406383530f320f143b581e1065e04f418b830f03d202bc12783730a1e1c6413e424f83d2031c11a904f0b220d4c3cc873104261dac170824f1cfe095499b814f02d616b4317845907f10c3e0f080c7065e1dac1a9813d062e08d491585910f32095418743138b2e12cc42286d883c3165c0f0921302ad0c460cb904f25b107860f081c3018e08d41978311212642f436191910c3e4d9406383730e36103a188c1df06260c4418280c7046a165c0ab8671061d1b6632386d8861f1a7c046830e850305ac14080828ce316443cc904f215a13f41878723070311649c3419383260e04338403786a208bc19788bf07fe00dc0c980ee845308bc1ff819304511cee8a992ec8dff01a480846678d6e199c06788be8ccf0eac2c88351045e06fc19784a70d6e)) (q (ReplayFast.packedGroup 6 0x2a9c04d8665015207fe34d807483fb158c2c3859f10c21f440fc838d152a063c52641f9954619f452c41f38a523e720f7c1ef014e02a453341ef943227920f1c5d113d202ac51141e18af20e620efc463018d077602586dc835f0e1451d41ab8a520bc20d4c3390b7500ae85e802a834f04f49c341a183c245c20cbc3230c25064e3b8827080bf185402f4187861617520bfc34f04d905ee151825e82d700140c0415b845e171a065c70d0e26032a0a7c7030c0a1eda087c565063e17fa07cc3290cd2178a077d0a70d5e1cf4449926a819f05e428f40cb8486095a01fc13d007d02e60d990e90cd214e475c40b381521cfa056c3390e2a1e0204dc6650da1024629180838b0e0ad203ac8612352219201fd0ef234616042fb81490d2500f651e8a410d42289a01dc187009201141454037807600f2015d09307ad00162cb80c7000a08bc197835106ea00ac019c22f037e0cbc01f402b818e00142cb822f065e0d441ba80330c1a00dc65a80b3019e03443338031005500de0028033018e165c65a822f065e0d441ba81bf0d6e055c21285c501de0b82019c0c7000a165c0198cb506a20cbc0df8165006e08bc1ba80cf01a201d40154033818e00142cb8cb5045e0cbc1a88375037e024406780d102ae020c132817b08fe00cc0184091800a401c2c880c70b2e32d4117832f06a20dd40df88bf07fe1afc041901f1caa442c44890c681070014063832f045e0d441708374805306fc0c94005818e00a411a8083074a4d9c0028dad1402159429180611405020e29180050052031c9b38dad01064e742ce88611f8e018a041d1830fae3b42031c9f123322802030d1b713e5010683c834d13dd00a60208597196a031c1978061198e19740148429188d01860638041032e0d3c2cb8cb5065e12d40318375029e018417e802880c3018c0cb8591182643ac7de87e500c21442014c197182632d40ab857b02ea0524188933108f200a41274063832e16446099135053a1442030d2a5055101060208597196a031c197859100c2018c66384b50af2030c80187830292059c1d9808302ae46cc0bf8313042a195a041c32f0af2400c3448783018612d465a836b05c2026c283851109aa169c145815680c701842c880410b2e32d4063832f096a032c29490a70106055c031857b0ca64aea041c4b50b2e32d40208005019614a4853869f018e0dac15082e1112616fc768808325520e2c51286b51455020e34f852907561644197879b035e07841cb871903de1062030c0051426165c65a80610a52191c0188a0d192a123c31984b31f4501860488041818e0dcc020808500c2331c189816b0502020c204869f0d0e180a030ccc70b2200140638405035501062c880c706e60db42cb8cb5065e078c0a780b900c2144c25a869f214e018c329868714620e4402086c10105018e07c81df02d501861d58591196a02b40ad87bb05020e44030806324d6412c08792a90a21056e78c8f5f035206847d68ef502b620bc1c8806108f102b61d58cb501f205ac056882f03d2069c2058ebf02a2055a0d3cdeb1e32069c7af40b983c61644063832f0ed6413c3cc879b0172078499b81dd0502020c20491030d3e07be34384e283bb07740be8746829f00145098a070c72148c0a7814d142d053e2cb8cb50ed6053a0f1c647011a00c407c814e83bf186473041af8b26191c6bc85290c8217d439c85ef072e17c40fb84e32622070428741ab9426281c5078a170333158c308414f992a00145098a15141e148c24486610b4221847e38c1b233241944f18a090e064e1c08183792695053635085da8197165c0188c95019505263b7931a82174504272408993fe27bc1c68a02804f29142448a40800b031c002822f19aa0cbc1a8857d004e06fc2cb808902ae03bc170820b018e00142fe802681df15f41a8822f037e0cbc33f81f3191a05ec10b822b075219cc7eb86f1094e00c2059c8bf0d620d4411781bf065e022401b822105c2240c917408982ca407c1704027818e00142be822f037e0cbc2cb8027007f055c0cd80b70d39009e063832f000a08bc1a8802701a2022401f402b865e06fc0cf8351045e0c5c074802b070e1a141424089837e1a2c044403f804e031c002822f19aa165c03a832f037e0d4418b80d1019e15f41178157007e00ac170911503e901d61178cd6807f0344067857d06a208bc0df832f062e03a4015838708ce4da2019c5910afa0d4411781bf065e07cc646817b03ea08ec0a784bd0a5244a2015c1570166096c23f824b05c1009e063800507fe15f445f86231caa08bc1a8832f0d3e165c01f84b301b1001600292c9004d001601580050b2e01d424f803326d102e6827821301f22d8c0b540ad81f211040b5402b80ea00142df92c900ea00141bf83ab093e031c11a802a80eb081c0024027800a16fc1034005818e009c03a83a5000a02b404690ad07564b2493587bb04e502b6013859702ae335405680b901de129c22d81aa81df031c0138075074a02e444980ad1e6a1a7c37240b9818e009c03a83a5032e00148c080d909024a643998199150102b6063802700ea0e9405688930d3e042a056c59702ae031c0029181004e01d41d281fd032e335406c8e49266212cc0a6814f0aaa02e4056830e81730364205840109bd02b607c81e3003d01d605c859702ae) (ReplayFast.packedGroup 6 0x196438182bd00c2078403b813b154d01de2c091950cb204f400285630276148c03b41e18ac6460c43088630f56008c1198fc710ca1f143e581e30b0246548d1870306624cf415e80610cf619643b48351108204f41d28097038a04ec0028523152e29fc3b185d70c6e03c454d828b03c202f2030c0050a4627b450180610ec60e944f5914f13e218dc0b881ff13ed078e002856303c639942918587040e46dc0d04207840e082e16e9238840f161c2b1820710d2476c5484207954a216454b413b815204ec21c4205a20e4c7a0ffc5291de907f64f380a914d105fe0bf939d09164ef2020c6b1008107ce0bf93bd0b0e122458441a1953206cc56b418f8b9e2092001c00300510636583818f154905fe2b183ec82f7148c03f8aa309120fec2f2414985ba056a09dc41f0cb903e633e80ab24bd026e09d821d21b1020e54791db154500f61218040804f16041fe402380462abc01e8023018e009c041856122a60ff457b408393f204045794027818e008c0138dad15ed009e29180c70046001401e89f90ac2460c54e81bd066204f41a685370a6a14c48a9826b0cba05243b48ac10852190c190881303922b3c1a7873d062e009c11f937f0f9100f601180c70136020c01e852313f203e457b843715e903e60028a9d15e602b624a83fb00e500f604d80230a460d343c49079074e00f2041c5230046001404d80f90b22031c4fc817b015a020c24a85a110c21f4486c8a7d080a29ea056c59116d62db45b78a6b092a4104169869b03422d742398659015905ee0028af314a6217454e40f98a460d342c387890b3a41e4430803d0d421f445b590d914f1026e0638dad00462bdc29180c70046460c07c85871b5a026c93f859d0e3a218c3e58af5004f164425a80c3004e2b04283851105aa14a408392c715c503e601189f881372bdc04d85230b0e16744308fc704de02ce38191b723322b3c0078ac08137001454e4083978610145e24045857a1d8a011c0450912122c4ff80450916031c0118dad1405008e04180450916008c07c8a0081070114245800513d9011601180450106026c05980a901722e043328b810ac6165c29193bd235a218423980c510821a6c21c841f266102e62b180b88167026c0418023016628a204dc083008a00140118b5716b219849de88650f5a3fc45864083804601140bf8083000a063429185630b4221943d687c50152465c5838b0b02f600fc04d8593075607fa0c6c17f010600145528523031a168443287ad10c23f1c2b18aa3154e19848cc859308e62f0454b869b15360eac9498074831b148c2d0886110ca1f443d691d914da19847f88a5e82ff00149de80ef90c23f1c73240b3852243a2041c0050ac6161c1c6859f10c23f1c0ef4045808a001401180c7010636b429183fb01dd020e2918023000a01142c38a9510d22ada022c523230601140638dad000a008c2b185a110be21844328fc51f8e1f1404181e30b0e0d3493f818d016605ee8cb80a90e7e2baa059c71d154a466454b84b50af648ac08190a726b1020e0028023273a27b44348a00808b144c2d088611f8e031c6d680050046158c0f1834d20721a6c2898563004600140638dad0b4221847e381f303c649fc38e918310ca1f1402285290e7602cc03bc08315310116063834f066204f46d68591000a12d42bd8529029200c40d38429039205fc0b28317049601143478429027a15ec0a484b5226e0e0c1da8457003600541cf8dab06010116125857b096a031c1988005022205ec149801502f205449c28045008e0c0499d807683e7460c28985a110c23f1c0638dad000a008c2b181fd24fe1c9c0f98a0121d2286a0feca4721d2288a0f9c13d0a2616844308fc7000a15ec29481490062069c21481c902fe018a0f7c0a9230d078e58590e9154d077e58390e9154503be5c190e916b5033e2908aec81972c2c42c8aca81130cac1928a4e807f19843328aa48047148c011803f0906122c4fb403f818e00fc0ef87690ac61684430884123061b9c87786590112069c20f8439140602a45534089a30643bc2b18089234619642d08861108249fc38e8769034e009c20f90db0872135436940898b4221844208089018e00fc87786590dce158c2c0813d0ed21f8420f843913de02a454a40898b42218442080c70666158c00281ef017e30e42bc865d0a92400a01fc523007e008c42285a10b2e12cc00281df0112078c05f8e26811316440028027040900fe01188450b4221943e281df007e00142b18ae901122a8c03e9150807f008c4228597096600140ef8563071a00fc05f81ef1c4d00fe2b1838d000a009c1038088804f1da40d384290af204f40a483b3076a059c06740238756031c1998027094e00fc28985790046400c3c186e301964b2420d4023894e15e425a9003214e19bc1df8023008318ec378403f807e122c01384a7075616440ef87690ac6031c9b3939d0b3a21843e880ef00821a6c4f791d324d6314475f809924fe04f42aa8069044903be0ef803f0916280a01fc027094e031c697803f0a2615e425a869f029203bc321403f804e129c0f94027804e122424589fe804f009c002803f03f9081e2b185870b3e16441058a94804f077c103848b004d081e29182068417199405481ff08e5081e0ef85a1000a0eac2c882058ac621943d68a031612)))) (q (q (q (ReplayFast.packedGroup 6 0xb742e9885a81ff00846d6856302d6145c24585850b360d4c2ca80ff01af2c1c06b8a9081ff158c0b58517091616142cd88650f5a21847e380ff26c219847f88a8281ff466456340ef848a040c0d4922a81d704344f9406f80de05ec0c6406380c6460c0638021004627ec21b85630b0a145c077859c80df292c8748a5a80c7018c4fa80210046158c03789fb13fe145c2c2859d10c61eac4f987290596334c31a89ea80df27ec1a98117088e27bc95089f300de27aa041cdad004101be086818a80c727d4031833500420b74041874b01d601bc38184370ac6145c2c2859d10c23f1c4ff8ee7140101be1ab876b066a091409e83170382499c16e80ff045a12c40af806f204903ae0108063010603ac44a823c81d70cd416e85630a2e16142ce8861048a03aa06bc2db01ad03ae92889e080c703ac4fa80210ac6008c4fd85170b0a16744308fc7086e018a075c0230ac627ec2c285170b3a21843e889e11dbe27c206bc8630f5621943d686351fce49e466940cb8c3e1362041c02313f500be28b8725041d008606380212306008c006802f1406145c24585630b0a166c43287c51526476c553402f952600bc8c18a030916158c011800d0b0a145c2ce88650f8a4a4c8da402f8046460c0178a0280d72b6408681f2805f003401785630a2e16142ce848b152621847e380cb00c22c22017c48b0ac62a4c03582350b0a145c2ce88630f96165c0138ad905ba00ba013c10d004d01ae37385170b0a16744308fc7019500be16d80ea8043460c0f081b70042008c006844310be3f1495c902905ce0bbc22188630f561f2c43287ad0fe21f1443087f50916020c1ca817e8043078401181b700420034221885f1f8a3b3c43187ab0f9621943d687f10f8a122c2b18517257201ac56a802f150901ae3b4800d066204f41a781ff037e08bc11480d7033e092c3c5869b070e01ac0ca825b057107fe95c8517156a00bc35e41e1804600340db844310be218c3d588650f8a122c01085170dce468c381800d1f8a0cc40f0933d057a4d8a0f0c1e123b64e920dbc0230ac6003428b80210b0e167400691a30e06218c3d589eb0e4a0b6c3af41b38e5e13ca014c1b3036e2a5a010c563004600342c385170b3a217c7e28ecf0426122c01081a110ca1f144308fc7040d0086011800d0042158c2c385170b3a217c7e28ecf10c23f1c95c8029043a2b540ff8ad6843b15f40df8331027a1c943c5869b070e03a414f8d60805321847e3885f1f8a2ad40ff8ab68043008c11a800d0ac6161c28b859d10be3f14767802106a206fc0148ad7022e172c3c58abb0d3648ac0ba916f075100a60df8351046a217c7e28331027a067c3c5869b070e065411084cf120602bc01440218ac6161c00685170b3a21847e3885f1f8a078c39292b9156e146c010805c8427158c2c38023001a145c2ce88611f8e3994011800d0a2e084a10ac14913e1084e00685630b0e167442f8fc51d9e27cc2b185870b3a21847e3885f1f8a018c95c814913dd07fe8bc82e7205107e671c885e83e71ca475241e39d9e4ae455541e1a5722a520eac51d0e4a49fa0d7c31f068e161c942844d06c620647e28fc7071e4d22022c2cd0089008e2cb802302b903ee76f8b86808b0b0c5c2402780f60b1c09b402381f60014011804515e62bdc54e89f90a4612542d088610fa23f1c8d8807314a6009c57a40fb800a008c022858723062bcc54e89f90a4621bc24a8af50b42037e0308a8881232a74193814701e21c5c2f44023800a460c19880df0122008c3068481035e1adc93583ab1d7e03442c88fc1008a08cc99e86f10dde18f40ea80fb0d2d07565b78a4106620e945c78b4925763a140b8807b1b4d037e06f91830662008c0ea80fb2679075606f9153008a06c20c7c9f9031e2a7206fc02304660e94002804501be063c4fc41b18d6a2b3a0c7cac1151201ec0b886308307294c76f8ac08173060c2d04091804618340228af70046460c198933d0122454c05c80fb89f60b8205cd18300460114002809122a6468c3818331267a08cc1d28a9d158203ec5444091808a024405c918321de19ec32c87690b0e167c43087f500460cc499e813d04660d4402283a5012e06ec06f8ac115120c840b881d481bf00140228a9c8173161c2cf8045012221847e38023046601141d28af523322b02048c091159d01de2c38347036101162cb815d01be122c011804506b2164c0028597233a02e403b803f0a464aac23940b98916148c55185a10152218405c87d1160e009c0fc40df808a008c2cb815d0b2600148ce89ff09124ef443087d11f8e474c0138e6480ef009c0ab4045808a07cc02280050ac6165c430886510821f143d680df0916063c55380771611063e06f848b10ca1eb43e28861108201142b18597031e01dc0c78023000a21943e287f10f5a218c3e587ab01be122c100817e831f001402288650f8a037c245808282ff148c09dc02f14fd037e43287ad008a00144ff89ed091219947f889ea80ef02a4332843901be1b4420f80c50d364cc2030c8630f5621943d68ff10c6a0b6c32c818e808b05fc2cb815d10c61eac4308fc723060014011823306620184240848b0a46399435b86f123464cf43158703008901868c18331004608cc43187ab10ca1f144308fc7108204f4002856303c616048ca91a3267a) (ReplayFast.packedGroup 6 0x161406041618946058207fc32d01fd07fe36b867280470944011409786aa025a0fec39b055d07860f08ec083f327bc20e8a4c83e729644ff8b090922161c8d7415995d62bb40ac8ae883c707f453941e1959205c454841df83de3ac454e41a9897e10f2058c4d1035101be053806e8067165c0ae80b104a2008c02a85970066056a0eac59705e9073628b81b9836200320a6c19f001902c6058805481fb0c9c92f93a88163165c0ab922b0162498c081815d065a094401181b906e64c1c24d824501fa32d40cf81170476053406ac08d01a905362bb8393093e0ebc825814d08f106e6291859702ba0e94128802302ae48ac0589263020632d40cf811722de005411d81b90a5e023435641b98aee0e4c24f83af231e412c0a6c14d09c906b63928b2e83531aa442440d581aa06b20a6c7190e220a1203bc8811b2901ae003917e8047008c063806b025101ce3b5859508f901ae02a859703c201cc274811700aa01ac5df8dad03aa15949da885f1f8a078c03b406b80aa165c0f0806b00e7165c105815680d701cc28b84e9022e1d0c0d480c303be15940a6806a83532b5403a8b0880ef073456c407380ee15949da8073048a0cb443082dd22f601541a980c31f8e21943e281f3037209142b2813d245619546d181a9013a1c0c0f393ad154627b42558315153501ce274811700e607ce02a91ed230501ce2b293b510c23f1c03981cd153101ce03981cd15a901de06180550b2e077c03b81e1a3da055a03bc0c30a2e01dc0d041df89d2045c0eacad7039b04341658e8f06e63a520c0c1d51615003e215800e8047008c0c041b9837229620d0cb0714022a940d08a5a8047460c0d880228127024c00a41c1894646220dcca4b00e6296a0dbc635037101165df8044825304a455441b38726410c3bd915a8253031c0948597008a055c5df8ab703661f5c54a41b38aca148c1968dad1572161c8db859d1556218412282dd1f8e040c1c4412980aa460c06191ed025106c609e819e82532adc4f78ab502522a520d7c421062904a629180ac81ab035409481231ca506b66cd8dc7023e36220d5c729145d061e28a81868353156c21141a1892a177c8d8419f992a00c40c7c49f03561a7a0c6c08d1bc90586357842102c2090c0d6839b2489062e3eb8054830f1c9484241838a4216ca0bfc0811b4105ee192876526d905de17d916a81cb0394550417580e20452085c1770215059e55080e51589058e30f801a8293001c08240f9864e03e207fc2dd048a49d432091e90c320f0207dc28f0f1d03be28e80d681cb05c454640df8a321d6201dc33f0b02442401d40d78e4a3b5495c40cd8d42033489340518d72097402883c50869033645d87ff1172202c0e640b3848a09fa048cf511c3e10bc7ae4063814e40241b4816280bb05d40bc903100290156063802980c6165c011805500ba003c56791530a2e4ed44fc8a890052218a02ec0c7005e01748c18077866e04f46d182dd030d0176063805d00c7460c21b802e80bb003c0118aef01ae2b02022cdad005f003c57b802f00ba0244031800f0046034c28b8075174a2e6c1a3821b14e601149948717145a03341bb886b057a1ec4929930916c101160228377145901d628b858706961cbc03b85332109018e03a805d001e02440318add01de03fa03ac0910046034a031c0b30122017400780230186018c2b3807514e9018e9da81671ffa018a059c091001e008c5d384b714ed0246007802301222bbc00785170b0e02cc2998077159d02ce9da81f9159d024602e802f012202cc0078af30a2e003c06f80cd13f1037e00789f9092a145c06f40b381f6024602e802f001e02cc57980910ace294a048ca53276a217c4308fc50fa20eec0c18aaf02920242059c00f00462bba02ed15300b900be0078af7230602cc0178023001e003428b856101ca2b7407f80ef20be043456740ff8cea2b02072d1950186039456087e9159d0396373833f01de46cc54e8ac115121a440c740b3801e00bc2b28af480ef3b3c08681b2805f02cc8c180e501fe00bc072918302f603fc007802300ee0c6c9618b6682f703fc007802302cf00bc5c5831900ed03fe19f800f004603fc00693b510be3f1456e81b105ba4ae499e8aae81ff003c011833f0b02003428b93b51582218c3d586090f0503960078af700bb0174007802301c903ee011800c81cb00bc0d78bbc80bb0174059c00f15ed01768c1800f0046003428b93b510c23f1c56e8af50e4a02cc02e40d78b962bd2041c5230d2901d633a8a7080df28b40528b6080c703ec53a403f8d6e114201ec3330af246543c1867b0cde1c3401e816680531f2c013400f801e0d742b1802301a6145c2c282970b39008616e80e4801f018c2cb815d0042165c07f80830ac6008c0278517091616142cd88611f8e035c01081df00de00fc2ca85630a2e122c2c2859b10ca1eb4430884110be213c1a986d10d361e7438e800f154a02a421c80750a7a0e8c278400f807e158c28b848b0b0a166c4308fc710be202401487790ee60b9c17487030f0a003c0d040d78042035c0afc59701ff10dc0ab40d7804236b42b1816b0a2e122c2c2859b06a6165406b8021230636b407f816b0a2e122c0af8661257a11ca0afc13d0ac605ac28b848b0b0a166c43187cb020648ac0af8ad5004e2a3a0afc32f048a)) (q (ReplayFast.packedGroup 6 0x37e002849c81af00140e740cf800a2aca064c00516e1031e0028ae68183001452b40b9800a2bc205bc00515a502b60028ac4814700144fe40a1800a2d7a04fc00516ed02260028aa0810700145894079800a2a3203ac00514c901960028b0280c30014582405f88ba139a02dc46b09e901560028166806700140194049800a05ca022c58d0abd00ce3ae8172805f001403240238582080a007c725035500168c185970a4605740118033000a2b2c2c38049008a2b242b2859d10ca1f14007802f0bce2a5c194805b0cb201542bf84a3035e44f455f809d150612448da40498b2e125c030802300660014017800f00aa017c2c38ac7157a21bc0248a9680c3008c019805515920014017813d029a00cc0118517158e12549de80611505017e0118033000a2b2a02ac0ad00471fac01180c7001e01541198045000a00bc2f3857f00662a94198820b03c1015602f80238046015202fc005005e04f41148055000a00bc09e808300be01d456a405f800a00bc09e819f001e001401780c7010600cc0068049160e015416a800f000a00bc551828300f20804044849115d206bc2cc8659013a2a3c03d817103ae1fcc3fb87fb109e1fbc42381b5276a017c2804089813e2a3a041c005005e04f40cf800f000a00bc0638079092a168443187ab0f9621943d687f10f8a01540198049010602242278a908113003c02a80c7092a168442f8fc510ca1f143f8883d0f5a218c3e587ab000a00bc00680330092020c43087f50112027e2d088630f9617241be85d681130c8416a87252052086c3c5876105de2a1c363914b0b31020e100813a80f3001401781cd00f20154002802f027a067c00689ff13da0b54392808313ee123c44e80de81070b54002802f035e166432c809d13d6075c31a8d730fed01e60638033000a00bc024800e80eb01d40a64055800a01e402a802f027a020c17581928107172c03c405580f20014017813d018e015404183250aca00142c293b510c23f1c3bc8659011221bc5844089801e00140178191000a2a9a041c19f032501e603c80c7008a0014585407980aa00140638079092a2c2203cc00500f22f3c9de886500660014017800f00922de42278b5480f302240028b090a2e168400280c880ab00145014049867606fc0cd80b7045e07d434280490309000e19d813d0aa21adc11881bf06aa05941038195000608840fb402985aa1782007c00f000a2ae40148ab7004604a2007d183027a0154007814c804715942c38082801f003c04f834d0aca061a007c13d00aa05340078079013e01540c58023018e2efc5648aa5037a0d343b38005030214dc95c82d5116e22f407788470f6e060c32c81af15d5027e09e800500462b2c01780291616172c0a64079827a0014017814d004627c41098005004627c4501800f00f202e44f640798b2e1b9c0ae402980aa0754007c005013e00a400780c1160e01e452c8023158e160c0b58afb1546063c0f9815880f315942bb842b000a2c2455a834d0b0e24fc09e819f00462bec56393b50a2e0c94087886110ca218c2ed908500b62b847e387c50f961a94351872b0cb20cc43bb81af0e1616dc57484e1092201f443f80e30cda027405180a102a201e40788721021204ca060c029000a2c2404f8ab5001e10841a68587018229642b380cf154606f48d781f3014a03f424085eb15d1033e0028b09030e05aa060c769005200145848ab5001e108435581a700462a8c56380b9837a145c1a6876725720b540c388b701ae14dc0a7400f801e00a605c8587005205ac04f80c1020207e454a40c18052022205cc02902d6015404f800515fe2a9c0d88495000a29742b380b9031e033a014c09f092a03cc060812901ea00a455b40f58252125428b85a10b0629340308a8081e700140798033159503ce002809f092a03cc0148b0a81e7125428b85a1000a160c52e80c980c22a4a060c495077622f44238ee0813f027c056c03313e1027e002939d13fe27bc50190c5116e1f440cc89f9013e27ec8df81b113c1027e1098005273a27fc4f78a03218a22f442388b70fea06644fc834d0ece160c28b93b513c2168429b8481091e108435589f713da496416a8321037a4dfc32c825301ad02260dc8054800b001406340298aca0302002d00702be00140948023005236b456489f1158e148c24a80ad0b422a5c432886302d61eb43e585850c5a01e4044819b016e03c409a8abb0b5607f455f40898a4612542d088610fa224542b28a4f011213fc8e08147205e197c32d870501ea03cc04f81d280f301e406483f6800b06846d6821d000a172c027421d800a013c2c185170052280458384950b422194431883d0f961eac52d82d5043616ac57541a18ed60684112821c8453145c0a64225827a00a42e58c95001908760d08dad160e280455b80290ed62a9421081a7064212549de88630f561f2c432883d10c21fd416a852304362bac2cc81af013a441210dc07d25a618cc1f480de834f069c00641a19b5a086c0d0821d092a0a448cc421da68a27820d0c5230341086e6d68b07268a29620fec4210b2a18cc2bb86bb0daa1a6c32c87dd0a8207f422942138b962802000c5bf0001083e0de92e08417428c755815083c71f4c3e585d6813706f404d406f80de078a103c2311fe9003e0078af2821f0b341a2810e8183) (ReplayFast.packedGroup 6 0x8e479482df0ea21044222938500324cb415692ca81c719dc1e2851d01a503760268aac804f125c06e802702722ba206ec01d15d9009e00e8aed15d2009c24b80e314a20b64026864f15d62ab45718569068a189c43987030bda2afa013cae906ba034c28e801d15da27dc617881b0f962a1c01380dc81c727dc0718acd009a03b407983f30e6e2dea079c04d003a0fcc5be40ed81c62b3400e8baf0e6e2bca071c31d06860b141af88190fa203b206ec7371599013600e900715d9007600e804d13ee225c571842101ba2944018870f034d007600e8a9a81bb007402689f7068e15b43d78a9a809b0374575401d81ba2bac0718abf003a294438780f2803b0d1c24b835d003a205c40c8fc50099038e06e8aeb068e446c528938b10323f1c0718ae90fae4df457140dd81ba0c6c0718ae9092e42dc54d40dd81c62ba41ae80dd01ea034a06ec0dd092d019e2508069227a019c8e440e393ee038c24b811514a204f409f8aeb027604ac566413f827e038a08ac115068e0c741b288190fa2205c7e280e3092e051c7bd92e9150e0d1c18e8365092e038c08a81470942163440e87c50d3643cc0629300828f027405290130d1a2a6a08ac347063a0d9440c80e3092e13ac57540e3868e27dc071811514a1038e5718a8713ee125c902881d0f5a1f1403d808d0aea1b141a3848d0072038c19f809d0c8e0a2c31a8ff103ba10cc6e7413f998e2a6c1a39309102e3f1424b80310b1a10840e38aad252e069a095c19f025504ee8e588171f8a0d7476781b101a503ce12880f30aea0cdc09e803106ba034c2c581030a4e12d41bd40c18182045c3a1916d1d4904e687d9007094215c42c780310d664c0c8ac816d0ea9045618e8143022a0d92026c04d2052034a08ac8190fa22944076d26f15c503a60ca81e701d101c660982b7056601c4076811480732bac01c8ae281bb15cc06e40f58b1203d2095c031063e2b944fb8c2f10321f443fa8fc702562a6c906866314a204d4556835502721e9c55f4139827a091419b9247245504d67e38663271214dc3fa831f068a06f487c817b013a48ac55f412b985e20647e3887b15c6206c3e587d1026a2ab405491ed09d62942054c345157e04ac7e980a914a104d64fb803106ba2a1c16b807b23ee087c55f934314a2066c0788138818303047758bb481831c943948ba280471c9c1a58767058209047e28809004620343c6828d019e03540dd818880430cb401040a989422e5201ec15d00ca030c09a9367011202dc056813501462efc01e8095815202e201ec13b06420afc09a80a3177e0ccc3b480c1027a43bc8d186590cde051c00c86fb007a033c04a81bd21f20c5c3f9836b06da32cc65b8ec4807b03048778659027a2efc05c832104820ccc3b48351046636b418b806103761d9c1a5813f0fe61fec406883f0a7e14dc21c8481090e00f4063413f818243bc32c813e828f03048d1870321de196419082bf04820a2c0788261100e1fe409fc1d700f104ee0a181568273147409c4135809227fa099c5bd087d04be05682d100f104b679d86c91e7904ae9a28abe808b15c421080448097012c1f241298c1e44ca025c3f500963f2a08cc56f0fc1043e7a68f5307863702084c33b26e5040616c855681670cd405940fd84fe0914171408b81fa0fac045811881ff1ca40d640fd87d603f41ea83bd1bb103f66e783c91edd03d616c8725068e208202fc699004a1c3429384b50b1615cc8ca87690abe101c39e805f0a15039e07b81e31fa90376293860681ab033c11980d681a30c9c0a581d880ef00bc051406f82a64bc2015c421094216342a1802b08f501a6250857101ba404a033d371219a150a031c51d09ed010e0218077025e04b46be40439b1a3a4c0958e4c802b33541178233222e0344108822f0466010c1a8806300ce04fc17f830d0282005408a932f212e32d437b90c080cf01a42ae82ff027a152c186902500ce0aac32c80d5000e08145f086a9164a114c2e6807b17d22f44163806e81ab21dc073406780ce01a617f813d061a4272033cc3914fe019c05289ea80cf04f452440638086084409f85530ab20d44031902525f2142c2938cb480c7010c119822f04220804031806709f208648f140678aa6152c2ac850908c216c465a4063827e0bfc186806925f2141427e828301fe08146358066808708cc11782190422157409f813d061a0d4410080430506445c15882b300d20454282879709fa018c0ab84a5011a191c033c06717c62fc45fe8bf9079642fa033c067025e326466d82a719c9019e6878d3319420f3c6034063827a47c40334043846608bc65a9117043208cc108822f01ea04fc97c836f011a010c63e8c03024633aa021c08d027e2a3c09e80c50476035402580432032018c9e3810108c203f434c84d71a4504062ae855308ea16bc9e7406394c22c7c50680631669035609f92f901a903f63658d2e81eb157409e85530a9603d40468157094a30fc28140f5a22e019a073cbe1106631aa033cbe11d0a31aa01bc15306e601e41988581200619bc3c1834902a6028c1708153007601ec01b80551b3d00de0a98bbf0b021da4198813d006e4aec04680f51462046c00880670c760a2c0e484d521320694286851d01cd03d601b881081cb17cc2fc86f281bf0f5406f4005800a0392079c00507a1))) (q (q (ReplayFast.packedGroup 6 0x134003906a805b304c1dc806b016900a60608235000a028c0a984a900de023450e86db017e1b140148fb51c5637c401681d11f0a1aa477d406f811a08d400280a302a61b6c05f84a9018201bc0288ddf086235b2037c0511bd900a60608fa2800b00a4062800480971b6c9008160805300040a98029012200042578571177e08d41198dad0c0e10841b98043009601bc03491590db61b8c1b780b1041a2a0c60980b4809712bc21080430b1a43cc02586db0dbe29fc8098d751155012e257842100861634879869b0db61b7c8098d7511562a045488a4915260d3410440438d5245d41f8900480530dcc1288091000212bc2b88233000a01bc0048b5302a61634303901322b2041436d820d00da471426880530ea900160028091000212bc2b8823502a6163430390f30a861b6c0e083ef00cd00160488001095e1a62000c077046a001411a8077005202442bf833106e60944105823300f201ec1688da100964b242568000805301dc021809b00ea08d404180a500ee0254014856d01aa06f40688659035e0242021c0b900ee09440488bbf046a05c4039807b05a2010c04f910706e62fac5f4851d192a0322021c235149601dc03d809505a204c4083825101222efc0398513014e0dcc02140a780ee025411a8a4b26861f644588091177e405c1928d75014e023205cc09500ee0c9412880d5012208d405c8ba91dda036c08d8d7506b5036e06d807b00ea020c107920c823701dc11a86f51b420b4412880750106026c0528d7f1fb2358a05cc4a30121026e07b807480ef01dc056409581222efc0324091813612a404d8235012202540f780bf1c4e0dbc089409b82ae02560a98077046a015411a815306e601dc044809500f204bc03d8d671c06046c6d040918136024405c409b84662aba048cdad15ee0dcc1b884a9046a026c2b9919b0c0e19bc37180250ae6030c1b7864309a2448c04680911b3a2a2204dc153046a0dc41b98a5315ea049c0ef856d069a1d9c81787d50ff22a2454e809b25ea08fc0b781711582498413c406f846a08cc03741298c424dda093c32b0652292a092c6f702c502a605489fe8197032c3cd4121818202a4547401d87b2007208ac3db0039044e243801c821f149400e41018926007207dc3d5003903d61e9801c81e70f7c00e40ed8a320072073c3cd0039038e1e4801c81bf0f1c00e40dd87860072069c3bd003903361f1801c818f0f8400e40c18c6e0072054c633003900b601680de80af015c09440a7895a06ca04fc0130291008e0699195009d008601085310a761ddc01188a480fb01f400e408b8dda27fc797808b0259010e021809e81173cbc36586cd1e81010e04580428143013423886f080b7016c1dc409f8086208c09081251b010246314861d0099016602c801c811f121400e408b823e049c0918d8481030edc0408478810f12e427240818c2e0132014c0f7003a0c8c0a287d30f9600a2039ca4b01060284073809e801f003c4fd40639dbe03dc75b405f85b6040202cc10f1b7e36f41e48f4a80a3020400e404d882e022c00e404b803a02340bf403982f20162013c4bf0c1500861a580fa803b008400e81548043031c013801d14a200e45759343157e3f54078802115da40bc04e832b13ee32f40528ae3153613bc822861f00961324809404b89de15bc196871104921bf413d837319aa01ca010c789004e0074528803915d64d0c55f902f0656031c0108ae913ee32f40528ae3153612bc11a8699074a0302010c03915d6009c00e8a5126862afc196902f013a0084556835113ee217454d822f02b606fc2678cd504c607d2010c9f700422b340668a86804300e4575801d14a2009c9a18abf065a3f54078824505ba00848bd8a8702de1fb416d807b036d00e601c80c3157d00e6013801d14a20c8c76f80f70ad605145718cc700722a6a013c027157e030c57580c700961f64458801d14a2306c32c84ef208a187c2c7876b0ade36b457485e515c6128487d918910ce1d5469786cd1a95012e3ec88b1003a29445758fcf0e06031c2b780270fa61f2c55f804b0b16149c7e5808701e227dc54382db25ee01ec3a687571b8e37dc6f882dd0c924592025c02715d62afc3ec88b1003a29447e787030fa61f2c57280c10a3a17a407889f725ee2a1a01cc0a513ed009e01380c70fa600e4575808f15da1eac012870300c62b9201cc7d9116200747f28a50804f031c3e98805004e00e408980c680732b342c58251003a29440cb87030ade149c34c84b5009614ac2de85b90cd63f343e38740804f031c3ec88b10a4e43ec00e8a5101ee27dc5718fe5014e2bac02f814118ca143c61c401d803a2b6c0a980c6803b0074576854f092e013406e8345004e0b641b3881900722bac02891ed015101460138aeb026a2a6a026c027009a1b1424b835d0ae6038c28980ed03960cf40b48cc7200642e456687030a9e16bc7e182c310361eac02882c9271a07ac14581dd0ea23d4404882ec81db0d740aa8027009a1b141ae823900a3125c0f880e30a2603b43c98f4906ae2b3487791a30bee0d745cc87291e52034c02882de81db125c8d1870303e20d5c2c7835d0f2a1c745cc85dc81c7125c2c78027009a1b141ae84ed0902153c0f891a321de0d5c38185f70cb22e641b3881d10361eb43d586d10d361e5438e875f01c6) (ReplayFast.packedGroup 6 0x407400082e505c6027c06180b3066e02fc01a803b1ae2007c531403b806a02fc04689f90076007e00f8df11bca3f2406f80a4807702ac6b8403580a201f450a89f913da01fc4f1400180aa0234000401d805e134c2688055011a17cc32291650c3a007480e9167006a00060008022806b0b8c04f800b02ed008e0ed8098803b0e6c02a864521be023a009c6f119aa0582006c013003a0032007ca031402003c4f0401d802637cc0168f9701ce3eba009cdf30026008c00e802d1f5d008e6f9801301f63ea2009cd5300e6008c0098069007e029c8c5401380e6004c011cd431a0617cc1d6401380e6008c7c3803b1aa602b480e846108be3f2400981a3010600d201dcd5308ae0222011cf870092008c0398d53007602246a98013008e3e7c2af80f3097e3eaa01dd01d004601cc235846900763f240098f9f034603cc7d584d109a600d677b8e471f623c6c7d98e7700ae21b401a403b8a8e00bc04e402380e6354c6e88ded180217cc01183a1008e001c45a80610fc200bc22b803c804730046a9803b0842011425f8043004637a2039c0731be502b602484570989020e0248457098d01ce063808300a202c40178fc9015a4074269804709a212fc0168e71023a031c06683a31aa6349c78a8eed1f4e01cc23780350c4239043ed8fa50fc60672056cd53015902c60668fae815b00b469380a68107031c3158083005a3dd2053c4bf008902967ca80c71bb5028e07283a0813b012401e409783b60b9404d40919b26363c07a8d9680b701b402d408f8c2e01e2000c0b10001010e0218000811304640004045808a0002015c02b000101ee303800080f30834000406f86de0002012c025000101a687d800080cf404c0004065a1820002030c58b0001015629680008093163400040478ade0002020c58f000100fe2508000807b16c4000403b8ae2000201cc5a5000100de01b80391bc603d46f74039822a03ec7d040379f06374c0638f7680671294000402f8a4e0002016c5af000100a6053802913f100860a980018002028a009c8b5000e459a006cdf31f52038c7cb40038e320492000c15d02ae00b4001802f01ae000402a86308007035c0ae8dad02ba055c0098065005e02b4019806102ba035c010802f025e055c00180cf005a0004034800d1b76023429484b500dd00ce0ae80d700020cbc3dc802182ba035c6d6802f015a02dc06b86c5007a05740108060805b054c03d8078802743bc0198153005e035c024803b0026129c370807900aa030475e4013827a43bc019815300920cc42c087830bee1da43b88067069e0dd406b802f006e025c185866f002600b4088917703f500b6009803302a600bc06b83310ee2019c8778049069e0dd401b813d0b021e0c2fb8769012e0714185812f177e19bc32c81790072190c04e80bd008203a439e804700fa0aec30181070a2604dc3e480ad011201e43fa81d6802700cc0a9802f01ae0cc43b8806700920d3c1ba8037002604f419890ef0b021e0c2fb87690ee2019c1a7837501ae025c0e2830b0cde2efc38680390c86085c05e80e90de2002c01682ba8027004c003803e80cf035c362803c806716040a980328053023c05240158122019a007c029002a27fc05183e713e627ec3c48743001e043408b8ea4805300544ff8005074a27c47f288af0b46031401489ee818b028c00283a513e23f944528fc525720f9c4fd4029814627e4062866901c227b200ac32b13f219848bc88af0b46005406580c913f20cac3309179115a1eb44f586350051032e4fc832b22f222947e289f306964a6a00ac9f9065645e44528fc5019600544fd8ecf13e50056350869b13f20cac8bc88af0b4619842b5814301460a1c72e91d313de03c404e832f117e133c0df822f06a23b7c00a81f513e23f2c13481e481971a844fc832b22f222bc2d18661019327bc062c143050e474c07b821481731c9450b40ab940a02ac4f140b58bea027a058c56f0a5a134c25f84d12431029e080811315e5019e0338f78814b2bcc08989fe813f03f417240998132371c7ae80e3018e3d5486f8f608137027c04d80fb01ea371204fcf4d1b8204547ac409b9b7a031c7a740999b8e3d4407d8f5c812b3a6c07d8e988123024406980e31ba902466ed80fb1ee1020e0418f7d019a3e02041c115003a3eaa03bc0ff04b101d6065879880e73e6c7c693af1d3901be85382a1044501a638480ee80431c9c384832500410126002804880cf379406e8f8e809700c410f402381da008a021c58b1c3500b630c86f722be0bcc3a240298d421b3a002c00501460dbc00280a3095216340a98235046600a40468373005a012c05184a90842010c1068c131b3a27aa016c57109521b8c36f80690b6a019a014c0050146054c11a80290dc600b4046805105b60dcc6e3406b80a20234035806f1b9610c46e8406f885e10cc6f0406b80a202340358d6b085a35a2035c08d00a235ba016c0a3233602fc50289e3141e28540558e86805308d400280a302a602fc0148a0513c6283c055802d23363a1c50a402d800a283c051815313c608d45028233140e06f432c80f88053001405184a90b1a08d411980290dd2023403791e51f320dcc0358c13005a02d48bf85fb0012095a037c029000a028c25486e9011a163411a8233066601ac1b98c13016a030c9ca406b8132)) (q (ReplayFast.packedGroup 5 0x55419b81030006015430d8dfb216602d2003c055000600b4000808d000e01640ed805f048a055402a8647005a48ac32a8103066e42cc13b861727960fc4377400780aa000c016808d0c3619140118651247d000e016800100aa02340178047009a025c7e480030136017c122800705f20c1c1848155245619540819317098209dc23781e91e0e03645054007848a3f248c68df88007000c02a802d011a000404b804d005e011c0aa813d0206001c0058625284e443c02d810a8017001c02a802d00020554001802f007202340268fc9012e00dc00480311f1248ac09e82e3001600341aa854d02ea12e40228018801b08dc6dd400b866e040c915813d048a01340238109015e002c38c804b194a156c23584270036020402e8299062e07b40f380d90115002e023810b010e01b4049400780aa00b40468001012e055419b8103245604f400182e3048a00bc0268fc90072011c86681290c4211a40088007001600dc15d8009061213342af809f07e2009c05e81e91b75002e099829b09b2443c16781c30b51000e1718055005a02340008097007200bc8038357002e38d411e86b90006055409e922b02060cdc04f801d02fa1262004c07d13f6014405c400180aa0234000802d007200d403e803b0012002c01f8c0f00621122005c055011a00040168039006a00ec004807d007e002c32c80668017015401a802f011a1344000802d007201f401d800909a600f41b9800b007e0634080800d181e48240d4827d00a62b1a01fc0290319002e1ce800b00520fe201ec055011a00040168039006a00ec004807d024236e2004c055000a1bcc07286f1089633546b2800902c20e82004c6b7001100ee01a8001005a13440128055011a191c86f85f321ba00142e186170dde112c6b2803b073a00240ff8696807701e48b34035800200e4016802f09a2009402784d300aa02342898035007600f432390dd000a185c3778cd51b36002c01f9166807b144c26884d3000200bc012804f006a00ec0168055011a00f40208d97015200143784041806a00b402a808d005e002c0208bfd17ea320c06f8bf0807b144c26884d3000200bc012804f006a00ec01c802d097e01540468047007a002c094804117e22ff406f8bf4808300d401c802d000201540468041015237c2020c0050de6028c01fcbe7035100f65ef8bdd1b26365c2af80df08d2364201dc021004a03ac2f489eb13e2278450082db0ada018a01ac055003f01444f54001805a000426984d102aa066c354801f05ca0cdc04f401f8002134c0aa819b0d52134402a827d03b6023404c401d808201d2000c01d005e134c2688055011a) (ReplayFast.packedGroup 4 0x8e000404e8481006600140878011000e000c6ef802d1bcd000e0018120800f000c323400580de0232001c001008e01ea000c055005e0234000802d0006001c026800906e60db4002801502ea045c125918c800b0004003802d00aa0234001800906e6026c002800b0246047c0908d871bbe2ffc261804500510026017800900aa02340168001000e013400180210072003400986f1014243346d680bb1aca003a00ac091012a04540638e96801b0034008c07d003d00360908df08017000c9058055011a00b40008007009a320c04d8c7f0246303a004c02f00aa02340168001000e01347e4800300720094202870d00160dcc0068c0f19064f5c0048065006d00360238055011a000c003802f005a00040268fc90186002c1b9836d001a0094386871326a60f5c2608039080a1da4266846f080e189401b807705660c0c038400d9b3a021417b400b80aa02340168001000e013400180250e1a1c4c9a983d7098200e40178047080a1da47e486f119aa13342378407044e189401b80091b6a00ac014400780060154010802f005a00040468047000e17bc00a8647000a023426b88b5231202ec6b289f900d627aa003c055005a02346fd80010029000e016800100aa023400a800705ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29024 : (runProg 6 (evenMask 217) (s29024,get4 s29024 0) p29024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h60 h64 h72 h76 h79 h80 h84 h103 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29024 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1148,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1148,Z1148⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6947 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3813,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1359,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1359,Z1359⟩,⟨Z2030,(R (R Z6292 u64 64) u128 128),Z2030,Z2030⟩,⟨Z2774,Z7311,Z2774,Z2774⟩⟩,⟨⟨(R u106 Z503 106),Z4184,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1488 93),(R (R Z5303 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2230,Z6548,Z2230,Z2230⟩,⟨Z2942,(R Z7567 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R Z931 u84 84),Z4356,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5582,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),Z6753,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3206 u128 128),Z7754,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R Z4811 u72 72),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6060,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2613 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z250,Z3866,Z250,Z250⟩,⟨Z1396,(R (R Z5217 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u103 Z2058 103),Z6422,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2796,(R (R Z7382 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4210 u15 15) u79 79),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),(R Z5343 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u12 Z2260 12),Z6604,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3002 60),(R Z7636 u24 24),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z991,Z4490,Z991,Z991⟩,⟨Z1761,Z5670,Z1761,Z1761⟩,⟨(R (R Z2460 u16 16) u64 64),Z6795,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3318,Z7806,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),(R Z4875 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6148,Z1962,Z1962⟩,⟨(R (R Z2676 u84 84) u124 124),Z7147,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z298,Z3938,Z298,Z298⟩,⟨(R u60 Z1417 60),(R (R Z5238 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2165 106),(R Z6464 u24 24),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u103 Z2833 103),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4238 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R Z5384 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2312 45),(R (R Z6652 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u124 124),(R Z7678 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u93 Z1076 93),Z4584,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5809,Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z6831,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,(R Z5078 u84 84),Z1330,Z1330⟩,⟨(R u103 Z2010 103),Z6224,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2748,(R (R Z7214 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4030 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5264 u15 15) u79 79),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2185 106),Z6506,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2878,Z7532,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4276 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5445,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2329,(R (R Z6712 u64 64) u128 128),Z2329,Z2329⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7722 u64 64) u128 128),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z1125,(R (R (R Z4751 u15 15) u72 72) u79 79),Z1125,Z1125⟩,⟨Z1837,Z5974,Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6858,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1172 u24 24),(R (R Z4786 u72 72) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1860,Z6020,Z1860,Z1860⟩,⟨(R u49 Z2578 49),Z6952,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3823,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1375,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1375,Z1375⟩,⟨Z2044,Z6360,Z2044,Z2044⟩,⟨Z2778,(R (R Z7331 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z4192 u15 15) u79 79) u84 84),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1492 93),(R (R Z5309 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2237,(R (R Z6566 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u60 Z2959 60),(R Z7576 u24 24),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z936,Z4380,Z936,Z936⟩,⟨Z1712,Z5612,Z1712,Z1712⟩,⟨(R u45 Z2394 45),(R (R Z6763 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,Z7769,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1198,(R Z4824 u72 72),Z1198,Z1198⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6070,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2617 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨Z1403,(R (R Z5222 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u103 Z2064 103),Z6432,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2812 u39 39),Z7490,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4215 u15 15) u79 79),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1509 29),(R Z5353 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u106 Z2270 106),Z6616,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3009 60),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z998,Z4516,Z998,Z998⟩,⟨Z1789,Z5743,Z1789,Z1789⟩,⟨Z2472,(R Z6806 u24 24),Z2472,Z2472⟩,⟨Z3331,(R (R Z7811 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5057 u15 15) u79 79) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z6180,Z1968,Z1968⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7162 u64 64) u128 128),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z306,(R (R (R Z3982 u15 15) u72 72) u79 79),Z306,Z306⟩,⟨(R u60 Z1422 60),(R (R Z5245 u15 15) u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2172 106),(R Z6472 u24 24),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2843,Z7516,Z2843,Z2843⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4247 u15 15) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5389 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2316 109),Z6668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z1091,Z4607,Z1091,Z1091⟩,⟨Z1825,Z5856,Z1825,Z1825⟩,⟨(R u113 Z2514 113),Z6839,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1342,Z5090,Z1342,Z1342⟩,⟨(R u103 Z2015 103),Z6238,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2754,Z7240,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R Z4044 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),(R (R Z5273 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2189,Z6516,Z2189,Z2189⟩,⟨(R Z2887 u128 128),Z7536,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4296 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5476,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2337 45),Z6721,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7732 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1133,(R Z4767 u72 72),Z1133,Z1133⟩,⟨Z1843,Z5986,Z1843,Z1843⟩,⟨(R u49 Z2530 49),Z6864,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1180,(R (R Z4793 u72 72) u84 84),Z1180,Z1180⟩,⟨Z1864,(R (R Z6028 u64 64) u128 128),Z1864,Z1864⟩,⟨(R u49 Z2589 49),Z6957,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1388,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1388,Z1388⟩,⟨Z2048,(R (R Z6398 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2782,Z7345,Z2782,Z2782⟩⟩,⟨⟨Z558,(R (R Z4198 u15 15) u79 79),Z558,Z558⟩,⟨(R u93 Z1496 93),(R Z5318 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,Z6576,Z2241,Z2241⟩,⟨(R u106 Z2982 106),(R (R Z7587 u64 64) u128 128),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z962,Z4434,Z962,Z962⟩,⟨(R Z1736 u42 42),Z5638,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6770,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3235 u64 64),Z7776,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1231,(R Z4853 u72 72),Z1231,Z1231⟩,⟨Z1940,Z6080,Z1940,Z1940⟩,⟨(R u60 Z2643 60),Z7084,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z282,Z3879,Z282,Z282⟩,⟨Z1407,(R (R Z5229 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2073,(R (R Z6448 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2820,Z7495,Z2820,Z2820⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4220 u15 15) u79 79),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1529 93),(R Z5363 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2297 45),(R (R Z6628 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,(R Z7662 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z1005,Z4540,Z1005,Z1005⟩,⟨Z1799,Z5774,Z1799,Z1799⟩,⟨(R Z2482 u128 128),(R (R Z6817 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3339,Z7833,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R (R Z5063 u15 15) u79 79),Z1307,Z1307⟩,⟨Z1974,Z6190,Z1974,Z1974⟩,⟨(R u113 Z2714 113),Z7181,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z3992 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u12 Z1427 12),(R (R Z5252 u15 15) u79 79),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u106 Z2176 106),(R Z6488 u24 24),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7520,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z722,(R (R Z4252 u15 15) u79 79),Z722,Z722⟩,⟨(R u93 Z1581 93),(R Z5408 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2320 109),Z6680,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3060 60),(R (R Z7696 u64 64) u128 128),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z1114,Z4620,Z1114,Z1114⟩,⟨Z1829,Z5954,Z1829,Z1829⟩,⟨(R u113 Z2518 113),Z6843,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1348,Z5118,Z1348,Z1348⟩,⟨(R u103 Z2022 103),Z6250,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2763,Z7267,Z2763,Z2763⟩⟩,⟨⟨Z459,(R (R Z4124 u15 15) u79 79),Z459,Z459⟩,⟨(R u29 Z1475 29),(R (R Z5280 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2210,Z6528,Z2210,Z2210⟩,⟨(R Z2891 u128 128),Z7548,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z894,(R Z4308 u84 84),Z894,Z894⟩,⟨(R u80 Z1646 80),Z5494,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2357 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,(R (R Z7740 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z1139,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1139,Z1139⟩,⟨Z1847,Z5994,Z1847,Z1847⟩,⟨(R u113 Z2550 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,(R Z4799 u72 72),Z1184,Z1184⟩,⟨Z1868,Z6046,Z1868,Z1868⟩,⟨(R u113 Z2603 113),(R Z6971 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1392,(R (R Z5210 u15 15) u79 79),Z1392,Z1392⟩,⟨(R Z2052 u39 39),Z6406,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2786,Z7356,Z2786,Z2786⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4203 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5331 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2250 60),Z6592,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u106 Z2992 106),(R (R Z7617 u64 64) u128 128),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z984 u84 84),Z4466,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u106 Z1753 106),Z5653,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2456 u64 64),Z6777,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3260 u128 128),Z7797,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1251 u72 72),(R Z4866 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1948,(R (R Z6098 u64 64) u128 128),Z1948,Z1948⟩,⟨Z2651,(R Z7110 u24 24),Z2651,Z2651⟩⟩,⟨⟨(R Z294 u72 72),Z3883,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1411,(R (R Z5234 u15 15) u79 79),Z1411,Z1411⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6452 u24 24),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2827 103),(R Z7503 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4234 u15 15) u79 79),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1533 93),(R Z5377 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2303 45),Z6640,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,(R (R (R Z7672 u24 24) u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R Z1015 u24 24),Z4555,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1815,Z5802,Z1815,Z1815⟩,⟨(R u113 Z2506 113),(R Z6823 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,(R (R Z7842 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1322,(R (R Z5069 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u103 Z2006 103),Z6208,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2734,Z7205,Z2734,Z2734⟩⟩,⟨⟨Z360,(R Z4014 u72 72),Z360,Z360⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5257 u15 15) u79 79),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u106 Z2180 106),Z6496,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2869,Z7525,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4262 u84 84),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1594 93),Z5429,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2324 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3067 60),Z7706,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z1119 u24 24),Z4716,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1833,Z5962,Z1833,Z1833⟩,⟨Z2522,Z6850,Z2522,Z2522⟩,Z3458⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3793,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1355,Z5161,Z1355,Z1355⟩,⟨(R u103 Z2026 103),Z6272,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2770,(R (R Z7289 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z491,Z4151,Z491,Z491⟩,⟨(R u93 Z1484 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2223,Z6536,Z2223,Z2223⟩,⟨(R u113 Z2927 113),Z7555,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z907,Z4318,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5508,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6742,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3182 u64 64),(R (R Z7747 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1144,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1144,Z1144⟩,⟨Z1852,Z6002,Z1852,Z1852⟩,⟨(R u113 Z2554 113),(R Z6889 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1161,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1161,Z1161⟩,⟨Z1857,Z6014,Z1857,Z1857⟩,⟨Z2575,Z6948,Z2575,Z2575⟩⟩,⟨⟨Z164,Z3818,Z164,Z164⟩,⟨Z1360,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1360,Z1360⟩,⟨Z2041,Z6350,Z2041,Z2041⟩,⟨Z2775,Z7314,Z2775,Z2775⟩⟩,⟨⟨(R u106 Z504 106),Z4188,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1489 93),(R (R Z5305 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2234,Z6552,Z2234,Z2234⟩,⟨Z2946,(R Z7570 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R Z932 u84 84),Z4362,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5586,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,Z6756,Z2382,Z2382⟩,⟨(R Z3207 u128 128),Z7757,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1195,(R Z4812 u72 72),Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z6062,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z7010,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z259,Z3868,Z259,Z259⟩,⟨Z1400,(R (R Z5218 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u103 Z2059 103),Z6424,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2802,(R (R Z7394 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4211 u15 15) u79 79),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1506 29),(R Z5346 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6606,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3003 60),(R Z7637 u24 24),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z992,Z4499,Z992,Z992⟩,⟨Z1765,Z5671,Z1765,Z1765⟩,⟨(R (R Z2461 u16 16) u64 64),Z6800,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7807 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1278,(R Z4899 u72 72),Z1278,Z1278⟩,⟨Z1963,Z6152,Z1963,Z1963⟩,⟨(R Z2677 u84 84),(R (R Z7151 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z299 u72 72),(R Z3978 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u12 Z1419 12),(R (R Z5241 u15 15) u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u106 Z2166 106),(R Z6466 u24 24),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2835,Z7512,Z2835,Z2835⟩⟩,⟨⟨Z671,(R (R Z4239 u15 15) u79 79),Z671,Z671⟩,⟨(R u29 Z1554 29),(R Z5385 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),Z6656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u124 124),(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u93 Z1077 93),Z4588,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5812,Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z6832,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,(R Z5079 u84 84),Z1335,Z1335⟩,⟨(R u103 Z2011 103),Z6228,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2749,(R Z7230 u24 24),Z2749,Z2749⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4032 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5268 u15 15) u79 79),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2186 106),Z6508,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2879,Z7533,Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4277 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5459,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z6717,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7726 u64 64) u128 128),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z1127,(R (R Z4752 u72 72) u84 84),Z1127,Z1127⟩,⟨Z1838,Z5978,Z1838,Z1838⟩,⟨(R u49 Z2527 49),Z6861,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1175,(R (R Z4788 u72 72) u84 84),Z1175,Z1175⟩,⟨Z1861,Z6022,Z1861,Z1861⟩,⟨(R u49 Z2579 49),Z6953,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3825,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1380,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1380,Z1380⟩,⟨Z2045,Z6374,Z2045,Z2045⟩,⟨Z2779,(R Z7332 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4194 u15 15) u79 79),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1493 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2238,(R (R Z6568 u64 64) u128 128),Z2238,Z2238⟩,⟨Z2964,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z941,Z4418,Z941,Z941⟩,⟨(R Z1733 u42 42),Z5619,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u109 Z2409 109),(R Z6767 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3232 u64 64),Z7770,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1199,(R Z4825 u72 72),Z1199,Z1199⟩,⟨Z1924,Z6072,Z1924,Z1924⟩,⟨Z2628,(R (R Z7026 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨Z1404,(R (R Z5223 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2067,Z6440,Z2067,Z2067⟩,⟨(R u103 Z2816 103),Z7491,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4216 u15 15) u79 79),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1510 29),(R Z5357 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2273,Z6620,Z2273,Z2273⟩,⟨Z3011,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z999,Z4518,Z999,Z999⟩,⟨(R u103 Z1796 103),Z5755,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u80 Z2474 80),Z6807,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3333,Z7818,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1292 93),(R (R Z5058 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z6182,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z7174,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R (R Z3983 u15 15) u72 72) u79 79),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5246 u15 15) u79 79),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u106 Z2173 106),(R Z6476 u24 24),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2846,Z7517,Z2846,Z2846⟩⟩,⟨⟨Z696,(R (R Z4248 u15 15) u79 79),Z696,Z696⟩,⟨(R u29 Z1566 29),(R Z5403 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2317 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3054 60),Z7688,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z1095,Z4608,Z1095,Z1095⟩,⟨Z1826,Z5862,Z1826,Z1826⟩,⟨(R u113 Z2515 113),Z6840,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,Z5093,Z1343,Z1343⟩,⟨(R u103 Z2016 103),Z6242,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2755,Z7241,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z440 65),(R Z4048 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),(R (R Z5275 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2197,Z6518,Z2197,Z2197⟩,⟨(R Z2888 u128 128),(R (R Z7538 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4298 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1638 80),Z5477,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2338 45),Z6723,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7733,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1134,(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),Z1134,Z1134⟩,⟨Z1844,Z5988,Z1844,Z1844⟩,⟨(R u49 Z2531 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,(R (R Z4795 u72 72) u84 84),Z1181,Z1181⟩,⟨Z1865,Z6030,Z1865,Z1865⟩,⟨(R u49 Z2590 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1389,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1389,Z1389⟩,⟨Z2049,(R (R Z6400 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2783,Z7346,Z2783,Z2783⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4200 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),(R Z5322 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,Z6578,Z2242,Z2242⟩,⟨(R u106 Z2989 106),Z7606,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z979,Z4448,Z979,Z979⟩,⟨(R u106 Z1749 106),Z5639,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u109 Z2420 109),Z6771,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3255,(R (R Z7781 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R Z4859 u72 72),Z1236,Z1236⟩,⟨Z1943,Z6084,Z1943,Z1943⟩,⟨(R u60 Z2645 60),Z7089,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨Z1408,(R (R Z5230 u15 15) u79 79),Z1408,Z1408⟩,⟨(R Z2082 u72 72),(R Z6449 u24 24),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2821 103),Z7496,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4230 u15 15) u79 79),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1530 93),(R Z5368 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2298 45),Z6630,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3038,(R Z7663 u24 24),Z3038,Z3038⟩⟩,⟨⟨Z1009,Z4546,Z1009,Z1009⟩,⟨(R u103 Z1808 103),Z5775,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2490 49),(R Z6818 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,Z7834,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1316,(R (R Z5064 u15 15) u79 79),Z1316,Z1316⟩,⟨Z1975,Z6192,Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z3998 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u60 Z1428 60),(R (R Z5253 u15 15) u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2177 106),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7521 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4254 u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1583 93),(R Z5410 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2321 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3061 60),Z7697,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z1116 u24 24),Z4680,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1830,Z5956,Z1830,Z1830⟩,⟨(R u113 Z2519 113),Z6846,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,Z5129,Z1349,Z1349⟩,⟨(R u103 Z2023 103),Z6252,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2764,(R (R Z7271 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z460 12),(R Z4126 u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1477 29),(R (R Z5281 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2212,(R (R Z6530 u64 64) u128 128),Z2212,Z2212⟩,⟨(R Z2892 u128 128),Z7550,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z897,(R Z4310 u84 84),Z897,Z897⟩,⟨(R u80 Z1649 80),Z5495,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2358 109),Z6734,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),Z7742,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1140,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1140,Z1140⟩,⟨Z1848,Z5996,Z1848,Z1848⟩,⟨(R u113 Z2551 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1186,(R Z4801 u72 72),Z1186,Z1186⟩,⟨Z1869,Z6048,Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R Z6974 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1393,(R (R Z5212 u15 15) u79 79),Z1393,Z1393⟩,⟨(R Z2053 u39 39),Z6408,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2787,Z7371,Z2787,Z2787⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4204 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),(R Z5339 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u12 Z2251 12),Z6596,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2994 u124 124),Z7618,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4468,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u106 Z1755 106),Z5654,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2457 u16 16),(R (R Z6778 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3261 u128 128),Z7798,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4867 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1953,(R (R Z6100 u64 64) u128 128),Z1953,Z1953⟩,⟨Z2660,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z295 u72 72),Z3884,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1412,(R (R Z5235 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u109 Z2121 109),(R Z6456 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),(R Z7505 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4235 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5378 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2305 45),Z6644,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,(R Z7673 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z1042,Z4556,Z1042,Z1042⟩,⟨Z1818,Z5803,Z1818,Z1818⟩,⟨(R u113 Z2507 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,(R (R Z7848 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1323,(R (R Z5071 u15 15) u79 79),Z1323,Z1323⟩,⟨(R u103 Z2007 103),Z6210,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2736,Z7206,Z2736,Z2736⟩⟩,⟨⟨Z366,(R Z4015 u72 72),Z366,Z366⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5258 u15 15) u79 79),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u106 Z2182 106),Z6498,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2870,Z7528,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4266 u84 84),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R Z1604 u79 79),Z5430,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2325 109),Z6704,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3068 60),Z7708,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z1121 u24 24),Z4720,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,Z5964,Z1834,Z1834⟩,⟨(R u49 Z2523 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3794,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1356,Z5163,Z1356,Z1356⟩,⟨(R u103 Z2027 103),Z6276,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2771,(R (R Z7291 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u106 Z492 106),Z4152,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1485 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2224,Z6538,Z2224,Z2224⟩,⟨(R u113 Z2928 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z926,Z4322,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5547,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3183,Z7748,Z3183,Z3183⟩⟩,⟨⟨Z1145,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1145,Z1145⟩,⟨Z1853,Z6004,Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z6903,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R (R Z4784 u72 72) u84 84),Z1167,Z1167⟩,⟨Z1858,Z6016,Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z6949,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3820,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1368,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1368,Z1368⟩,⟨Z2042,(R Z6356 u24 24),Z2042,Z2042⟩,⟨Z2776,Z7315,Z2776,Z2776⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4190 u15 15) u79 79) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2235,Z6560,Z2235,Z2235⟩,⟨(R u60 Z2947 60),(R Z7571 u24 24),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z933 u84 84),Z4364,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5589,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),Z6757,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3208 u128 128),(R (R Z7758 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z1196,(R Z4814 u72 72),Z1196,Z1196⟩,⟨(R u109 Z1906 109),Z6064,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z7011,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z261,Z3873,Z261,Z261⟩,⟨Z1401,(R (R Z5220 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u103 Z2061 103),Z6426,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2805,(R (R Z7397 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4212 u15 15) u79 79),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1507 29),(R Z5347 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6608,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3005 60),(R Z7640 u24 24),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z993,Z4510,Z993,Z993⟩,⟨(R Z1787 u39 39),Z5676,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u80 Z2468 80),Z6801,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3327,Z7808,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),(R Z4900 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,(R (R Z6168 u64 64) u128 128),Z1966,Z1966⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7157 u64 64) u128 128),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z300,(R Z3979 u72 72),Z300,Z300⟩,⟨(R u60 Z1420 60),(R (R Z5242 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2170 106),(R Z6468 u24 24),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2840,Z7513,Z2840,Z2840⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4240 u15 15) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5386 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u93 Z1082 93),Z4600,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,Z5813,Z1823,Z1823⟩,⟨(R u113 Z2512 113),Z6833,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1337,(R Z5083 u84 84),Z1337,Z1337⟩,⟨(R u103 Z2012 103),(R (R Z6230 u64 64) u128 128),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2750,(R Z7231 u24 24),Z2750,Z2750⟩⟩,⟨⟨Z406,(R Z4036 u72 72),Z406,Z406⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5271 u15 15) u79 79),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2187 106),Z6510,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2882,Z7534,Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4280 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5467,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2332 45),(R Z6719 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7729 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1128,(R Z4754 u72 72),Z1128,Z1128⟩,⟨Z1840,Z5980,Z1840,Z1840⟩,⟨(R u49 Z2528 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1177,(R (R Z4789 u72 72) u84 84),Z1177,Z1177⟩,⟨Z1862,Z6024,Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z6955,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3826,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1382,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1382,Z1382⟩,⟨Z2046,Z6378,Z2046,Z2046⟩,⟨Z2780,(R Z7336 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4195 u15 15) u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1494 93),(R Z5313 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2239,Z6572,Z2239,Z2239⟩,⟨(R u106 Z2978 106),Z7580,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z959,Z4426,Z959,Z959⟩,⟨(R Z1734 u42 42),Z5620,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6768,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3233 u64 64),Z7771,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,(R Z4840 u72 72),Z1200,Z1200⟩,⟨Z1936,Z6074,Z1936,Z1936⟩,⟨(R u60 Z2633 60),(R (R Z7030 u64 64) u128 128),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z269,Z3877,Z269,Z269⟩,⟨Z1405,(R (R Z5225 u15 15) u79 79),Z1405,Z1405⟩,⟨Z2068,Z6444,Z2068,Z2068⟩,⟨Z2817,Z7492,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4218 u15 15) u79 79),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1527 93),(R Z5359 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u106 Z2279 106),Z6624,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3012,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z1003,Z4520,Z1003,Z1003⟩,⟨(R u103 Z1797 103),Z5757,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u80 Z2476 80),Z6812,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3335,(R (R Z7822 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1293 93),(R (R Z5059 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z6184,Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z7177,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z3984 u15 15) u72 72) u79 79),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u12 Z1425 12),(R (R Z5248 u15 15) u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u106 Z2174 106),(R Z6480 u24 24),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2852,Z7518,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4250 u15 15) u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1568 29),(R Z5404 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2318 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3055 60),Z7689,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z1101,Z4616,Z1101,Z1101⟩,⟨Z1827,Z5864,Z1827,Z1827⟩,⟨(R u113 Z2516 113),Z6841,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,Z5098,Z1344,Z1344⟩,⟨(R u103 Z2019 103),(R Z6246 u24 24),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2757,(R (R Z7247 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4122 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1471 29),(R (R Z5276 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2198,Z6520,Z2198,Z2198⟩,⟨Z2889,(R (R Z7545 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4300 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1640 80),Z5479,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2339 45),Z6725,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7734,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1135,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1135,Z1135⟩,⟨Z1845,Z5990,Z1845,Z1845⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,(R (R Z4797 u72 72) u84 84),Z1182,Z1182⟩,⟨Z1866,Z6032,Z1866,Z1866⟩,⟨(R u49 Z2591 49),(R Z6959 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1390,(R (R Z5208 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2050,(R Z6402 u24 24),Z2050,Z2050⟩,⟨Z2784,(R (R Z7352 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4201 u15 15) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1498 93),(R Z5328 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2248 60),Z6580,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2990,Z7607,Z2990,Z2990⟩⟩,⟨⟨Z980,Z4452,Z980,Z980⟩,⟨Z1751,Z5643,Z1751,Z1751⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6772,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3258 u128 128),(R (R Z7786 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1242,(R Z4863 u72 72),Z1242,Z1242⟩,⟨Z1945,Z6092,Z1945,Z1945⟩,⟨(R u60 Z2646 60),(R (R Z7094 u64 64) u128 128),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨Z1409,(R (R Z5231 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6450 u24 24),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2822,(R (R Z7500 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4231 u15 15) u79 79),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1531 93),(R Z5373 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2300 45),Z6632,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3041,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R Z1010 u24 24),Z4548,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1809 103),Z5778,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2491 49),(R Z6821 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3352,(R (R Z7836 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3722,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1317,(R (R Z5067 u15 15) u79 79),Z1317,Z1317⟩,⟨Z1976,Z6200,Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z7202,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,(R Z4007 u72 72),Z354,Z354⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5254 u15 15) u79 79),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u106 Z2178 106),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7522,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4256 u84 84),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1590 93),(R Z5417 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2322 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3062 60),(R (R Z7704 u64 64) u128 128),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z1117 u24 24),Z4692,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1831,Z5958,Z1831,Z1831⟩,⟨(R u113 Z2520 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3455⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨Z1353,Z5139,Z1353,Z1353⟩,⟨(R u103 Z2024 103),Z6264,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2768,(R (R Z7277 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z470 12),Z4130,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1478 29),(R (R Z5283 u15 15) u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2217,(R (R Z6532 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u49 Z2895 49),(R (R Z7551 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z898,(R Z4311 u84 84),Z898,Z898⟩,⟨(R Z1654 u128 128),Z5499,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2359 109),(R Z6736 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3180 u64 64),Z7743,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1142,(R (R (R Z4773 u15 15) u72 72) u79 79),Z1142,Z1142⟩,⟨Z1849,Z5998,Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1187,(R Z4804 u72 72),Z1187,Z1187⟩,⟨Z1870,Z6052,Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨Z1394,(R (R Z5213 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2056,Z6412,Z2056,Z2056⟩,⟨Z2792,Z7372,Z2792,Z2792⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4206 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),(R Z5341 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z6598 u64 64) u128 128),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2999,(R (R Z7622 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z986 u84 84),Z4470,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u106 Z1756 106),Z5663,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6793,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3263,(R (R Z7802 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4872 u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1956,Z6120,Z1956,Z1956⟩,⟨Z2666,Z7122,Z2666,Z2666⟩⟩,⟨⟨(R Z296 u72 72),Z3885,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1413,(R (R Z5236 u15 15) u79 79),Z1413,Z1413⟩,⟨(R u109 Z2122 109),(R Z6458 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2830 103),(R Z7506 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4236 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5380 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2306 45),Z6648,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,(R Z7674 u24 24),Z3045,Z3045⟩⟩,⟨⟨(R u29 Z1044 29),Z4568,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5805,Z1819,Z1819⟩,⟨(R u113 Z2508 113),Z6829,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3382,(R (R Z7851 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,(R (R Z5072 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u103 Z2008 103),Z6212,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2743,Z7209,Z2743,Z2743⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4016 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1440,(R (R Z5259 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u106 Z2183 106),Z6500,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2872,Z7529,Z2872,Z2872⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z4273 u84 84),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z1606,Z5434,Z1606,Z1606⟩,⟨(R u109 Z2326 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3072 60),(R (R Z7711 u64 64) u128 128),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z1122,Z4730,Z1122,Z1122⟩,⟨Z1835,Z5966,Z1835,Z1835⟩,⟨(R u49 Z2524 49),Z6856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3799,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1357,Z5164,Z1357,Z1357⟩,⟨(R u103 Z2028 103),Z6278,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2772,Z7307,Z2772,Z2772⟩⟩,⟨⟨(R u106 Z495 106),Z4156,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1486 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2225,Z6544,Z2225,Z2225⟩,⟨(R u113 Z2933 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z927,Z4332,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5550,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),Z6748,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3202,Z7749,Z3202,Z3202⟩⟩,⟨⟨Z1146,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1146,Z1146⟩,⟨Z1854,Z6006,Z1854,Z1854⟩,⟨(R u113 Z2556 113),Z6918,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1170 u24 24),(R (R Z4785 u72 72) u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1859,Z6018,Z1859,Z1859⟩,⟨(R u49 Z2577 49),Z6950,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3821,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1369,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1369,Z1369⟩,⟨Z2043,Z6358,Z2043,Z2043⟩,⟨Z2777,(R (R Z7319 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z512,(R (R (R Z4191 u15 15) u79 79) u84 84),Z512,Z512⟩,⟨(R u93 Z1491 93),(R (R Z5308 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2236,Z6564,Z2236,Z2236⟩,⟨Z2953,(R Z7572 u24 24),Z2953,Z2953⟩⟩,⟨⟨Z934,Z4378,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5599,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2385 45),Z6758,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,(R (R Z7762 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1197,(R Z4817 u72 72),Z1197,Z1197⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6068,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2616 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z262,Z3874,Z262,Z262⟩,⟨Z1402,(R (R Z5221 u15 15) u79 79),Z1402,Z1402⟩,⟨(R u103 Z2062 103),Z6428,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2810 u39 39),(R Z7489 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4214 u15 15) u79 79),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1508 29),(R Z5352 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u106 Z2269 106),Z6612,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3006 60),(R Z7641 u24 24),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z997,Z4515,Z997,Z997⟩,⟨(R Z1788 u39 39),Z5719,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u80 Z2470 80),(R (R Z6805 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3328,Z7809,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),(R Z4903 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z6178,Z1967,Z1967⟩,⟨(R (R Z2679 u84 84) u124 124),Z7158,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z303,(R Z3980 u72 72),Z303,Z303⟩,⟨(R u12 Z1421 12),(R (R Z5243 u15 15) u79 79),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u106 Z2171 106),(R Z6470 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2841,Z7515,Z2841,Z2841⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4246 u15 15) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5388 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2315 109),Z6664,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u124 124),(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u93 Z1083 93),Z4604,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z5853,Z1824,Z1824⟩,⟨(R u113 Z2513 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,Z5088,Z1341,Z1341⟩,⟨(R u103 Z2013 103),(R (R Z6232 u64 64) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2752,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),(R Z4042 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),(R (R Z5272 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2188 106),Z6512,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2885,Z7535,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4292 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5475,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2333 45),Z6720,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7731 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1131,(R Z4756 u72 72),Z1131,Z1131⟩,⟨Z1841,(R Z5984 u24 24),Z1841,Z1841⟩,⟨(R u49 Z2529 49),Z6863,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1179,(R (R Z4790 u72 72) u84 84),Z1179,Z1179⟩,⟨Z1863,(R (R Z6026 u64 64) u128 128),Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z6956,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3827,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1383,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1383,Z1383⟩,⟨Z2047,Z6392,Z2047,Z2047⟩,⟨Z2781,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z554,(R (R Z4196 u15 15) u79 79),Z554,Z554⟩,⟨(R u93 Z1495 93),(R Z5317 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2240,Z6574,Z2240,Z2240⟩,⟨Z2979,Z7582,Z2979,Z2979⟩⟩,⟨⟨Z960,Z4432,Z960,Z960⟩,⟨Z1735,Z5624,Z1735,Z1735⟩,⟨(R u109 Z2411 109),Z6769,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3234 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1229,(R Z4848 u72 72),Z1229,Z1229⟩,⟨Z1937,Z6076,Z1937,Z1937⟩,⟨(R u60 Z2642 60),(R (R Z7036 u64 64) u128 128),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z281,Z3878,Z281,Z281⟩,⟨Z1406,(R (R Z5226 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2070,(R (R Z6446 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u103 Z2819 103),Z7494,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4219 u15 15) u79 79),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1528 93),(R Z5362 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6626 u64 64) u128 128),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3018,(R Z7661 u24 24),Z3018,Z3018⟩⟩,⟨⟨Z1004,Z4538,Z1004,Z1004⟩,⟨(R u103 Z1798 103),Z5760,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u80 Z2479 80),Z6813,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3337,(R (R Z7826 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z1304,(R (R Z5060 u15 15) u79 79),Z1304,Z1304⟩,⟨Z1972,(R Z6188 u24 24),Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z7180,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z3986 u72 72) u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1426 60),(R (R Z5249 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2175 106),(R Z6484 u24 24),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7519,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4251 u15 15) u79 79),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1580 93),(R Z5407 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2319 109),Z6676,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3056 60),Z7691,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z1105,Z4618,Z1105,Z1105⟩,⟨Z1828,Z5871,Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z6842,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1347,Z5101,Z1347,Z1347⟩,⟨(R u103 Z2021 103),(R Z6248 u24 24),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2762,Z7254,Z2762,Z2762⟩⟩,⟨⟨Z455,(R (R Z4123 u15 15) u79 79),Z455,Z455⟩,⟨(R u29 Z1474 29),(R (R Z5279 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2209,Z6524,Z2209,Z2209⟩,⟨(R Z2890 u128 128),Z7546,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z883,(R Z4306 u84 84),Z883,Z883⟩,⟨(R u80 Z1644 80),Z5480,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6726,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7735,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1137,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1137,Z1137⟩,⟨Z1846,Z5992,Z1846,Z1846⟩,⟨(R u113 Z2549 113),Z6872,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1183,(R (R Z4798 u72 72) u84 84),Z1183,Z1183⟩,⟨Z1867,Z6036,Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z6963,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1391,(R (R Z5209 u15 15) u79 79),Z1391,Z1391⟩,⟨(R Z2051 u39 39),(R Z6404 u24 24),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2785,Z7354,Z2785,Z2785⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4202 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),(R Z5330 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u12 Z2249 12),Z6584,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u106 Z2991 106),(R (R Z7611 u64 64) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z983 u84 84),Z4454,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u106 Z1752 106),Z5645,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2435,Z6773,Z2435,Z2435⟩,⟨(R Z3259 u128 128),(R (R Z7790 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4864 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1946,Z6096,Z1946,Z1946⟩,⟨(R u60 Z2648 60),(R Z7107 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨Z1410,(R (R Z5233 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6451 u24 24),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2823 103),(R Z7501 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4232 u15 15) u79 79),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1532 93),(R Z5376 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2301 45),Z6636,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3042,(R Z7667 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R Z1014 u24 24),Z4550,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z1810 103),Z5788,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2505 49),(R Z6822 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R (R Z7841 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1321,(R (R Z5068 u15 15) u79 79),Z1321,Z1321⟩,⟨(R u103 Z2004 103),Z6204,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2731,Z7204,Z2731,Z2731⟩⟩,⟨⟨Z357,(R Z4012 u72 72),Z357,Z357⟩,⟨(R u12 Z1430 12),(R (R Z5256 u15 15) u79 79),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u106 Z2179 106),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2867,Z7524,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4258 u84 84),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1592 93),Z5427,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3066 60),Z7705,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z1118 u24 24),Z4714,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1832,Z5960,Z1832,Z1832⟩,⟨(R u113 Z2521 113),Z6848,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨Z1354,Z5159,Z1354,Z1354⟩,⟨(R u103 Z2025 103),Z6270,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2769,Z7278,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z471 12),Z4132,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1483 29),(R (R Z5284 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2220,Z6534,Z2220,Z2220⟩,⟨(R u113 Z2921 113),Z7552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z906,(R Z4312 u84 84),Z906,Z906⟩,⟨Z1659,Z5501,Z1659,Z1659⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6737,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3181 u64 64),Z7746,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1143,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1143,Z1143⟩,⟨Z1851,Z6000,Z1851,Z1851⟩,⟨(R u113 Z2553 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1192,(R Z4809 u72 72),Z1192,Z1192⟩,⟨Z1871,(R Z6056 u24 24),Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z249,Z3864,Z249,Z249⟩,⟨Z1395,(R (R Z5216 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u103 Z2057 103),Z6416,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2794,(R (R Z7376 u64 64) u128 128),Z2794,Z2794⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4208 u15 15) u79 79),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),(R Z5342 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2259 60),(R (R Z6600 u64 64) u128 128),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3000 60),(R Z7635 u24 24),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z988,Z4478,Z988,Z988⟩,⟨(R u106 Z1758 106),Z5666,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6794 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,Z7803,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3658,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,(R Z4874 u72 72),Z1254,Z1254⟩,⟨Z1957,Z6138,Z1957,Z1957⟩,⟨(R Z2675 u124 124),(R (R Z7127 u64 64) u128 128),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z297 u72 72),Z3886,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u12 Z1416 12),(R (R Z5237 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u106 Z2164 106),(R Z6460 u24 24),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u103 Z2832 103),(R Z7510 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4237 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5381 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2310 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3046 u124 124),(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u93 Z1070 93),Z4576,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z5807,Z1820,Z1820⟩,⟨(R u113 Z2509 113),Z6830,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3384,(R (R Z7852 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1329,(R Z5073 u84 84),Z1329,Z1329⟩,⟨(R u103 Z2009 103),Z6216,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2745,Z7210,Z2745,Z2745⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4028 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5262 u15 15) u79 79),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u106 Z2184 106),Z6504,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2873,(R (R Z7530 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4274 u84 84),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5438,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2328 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7717 u64 64) u128 128),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z1124,Z4732,Z1124,Z1124⟩,⟨Z1836,Z5968,Z1836,Z1836⟩,⟨(R u49 Z2525 49),Z6857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩⟩,⟨⟨⟨Z160,Z3810,Z160,Z160⟩,⟨Z1358,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1358,Z1358⟩,⟨(R u103 Z2029 103),(R (R Z6290 u64 64) u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2773,Z7310,Z2773,Z2773⟩⟩,⟨⟨Z502,Z4176,Z502,Z502⟩,⟨(R u93 Z1487 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2229,Z6546,Z2229,Z2229⟩,⟨(R u113 Z2934 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z930 u84 84),Z4336,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),Z6750,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3205 u128 128),(R (R Z7753 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1147,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1147,Z1147⟩,⟨Z1855,Z6008,Z1855,Z1855⟩,⟨(R u113 Z2557 113),Z6946,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29024 ok29024)
